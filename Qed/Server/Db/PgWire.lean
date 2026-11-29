import Std.Data.HashMap.Basic
import Qed.Server.Core
import Qed.Server.Db.Core
import Qed.Server.Net
import Qed.Server.Prim

namespace Qed.Server.Db.PgWire

/-! ## Total, Verified PostgreSQL v3 Wire Protocol Codec & Pooled Client (`PgWire`) -/

abbrev pushU16BE := Net.pushU16BE
abbrev pushU32BE := Net.pushU32BE
abbrev readU16BE := Net.readU16BE
abbrev readU32BE := Net.readU32BE
def pushI32BE (ba : ByteArray) (i : Int) : ByteArray := pushU32BE ba (if 0 ≤ i then i.toNat else (4294967296 + i).toNat)
def pushCString (ba : ByteArray) (s : String) : ByteArray := (ba ++ s.toUTF8).push 0
def readI32BE (ba : ByteArray) (off : Nat) : Option Int :=
  (readU32BE ba off).map fun n => if n >= 2147483648 then (Int.ofNat n) - 4294967296 else Int.ofNat n
def encodeMsg (tag : UInt8) (payload : ByteArray) : ByteArray := pushU32BE (ByteArray.empty.push tag) (payload.size + 4) ++ payload
theorem encodeMsg_size (tag : UInt8) (payload : ByteArray) : (encodeMsg tag payload).size = payload.size + 5 := by
  unfold encodeMsg pushU32BE Net.pushU32BE Net.pushU16BE; simp [ByteArray.size_append, ByteArray.size_push]; omega
def encodeStartup (user database : String) : ByteArray :=
  let body := (["user", user, "database", database, "client_encoding", "UTF8"].foldl pushCString (pushU32BE ByteArray.empty 196608)).push 0
  pushU32BE ByteArray.empty (body.size + 4) ++ body
def encodeSaslInitialResponse (mech : String) (initialResp : ByteArray) : ByteArray :=
  encodeMsg 0x70 (pushI32BE (pushCString ByteArray.empty mech) (Int.ofNat initialResp.size) ++ initialResp)
def sqlValToPgText : SqlVal → Option ByteArray
  | .null => none | .int i => some (toString i).toUTF8 | .text s => some s.toUTF8
  | .bool b => some (if b then "t" else "f").toUTF8 | .bytes bs => some ("\\x" ++ Proto.encodeHex bs).toUTF8
  | .float b =>
      let f := Float.ofBits b
      let txt := if f.isNaN then "NaN" else if f.isInf then (if f < 0.0 then "-Infinity" else "Infinity") else toString f
      some txt.toUTF8
def encodeParse (sql : String) : ByteArray := encodeMsg 0x50 (pushU16BE (pushCString (pushCString ByteArray.empty "") sql) 0)
def encodeBind (params : Array SqlVal) : ByteArray :=
  let p0 := pushU16BE (pushU16BE (pushCString (pushCString ByteArray.empty "") "") 0) params.size
  let p := params.foldl (init := p0) fun acc v => match sqlValToPgText v with
    | none => pushI32BE acc (-1) | some bs => pushI32BE acc (Int.ofNat bs.size) ++ bs
  encodeMsg 0x42 (pushU16BE p 0)
private def describePortalBytes : ByteArray := encodeMsg 0x44 (pushCString (ByteArray.empty.push 0x50) "")
private def executePortalBytes : ByteArray := encodeMsg 0x45 (pushU32BE (pushCString ByteArray.empty "") 0)
private def syncBytes : ByteArray := encodeMsg 0x53 ByteArray.empty
private def rlsSetConfigSql : String :=
  "SELECT set_config('qed.user_id', $1, true), set_config('qed.principal', $2, true), set_config('qed.claims', $3, true)"
def encodeExtStep (sql : String) (params : Array SqlVal) (withDescribe : Bool) : ByteArray :=
  let head := encodeParse sql ++ encodeBind params
  if withDescribe then head ++ describePortalBytes ++ executePortalBytes else head ++ executePortalBytes
def encodeSessionPipeline (userId principalTag claimsJson sql : String) (params : Array SqlVal) (withCommit : Bool) : ByteArray :=
  let body := encodeExtStep "BEGIN" #[] false ++
    encodeExtStep rlsSetConfigSql #[.text userId, .text principalTag, .text claimsJson] false ++
    encodeExtStep sql params true
  (if withCommit then body ++ encodeExtStep "COMMIT" #[] false else body) ++ syncBytes

/-! ### Backend Message Framing & Decoding -/

structure PgFrame where
  tag     : UInt8
  payload : ByteArray
inductive DecodeFrameRes where | needMore | frame (f : PgFrame) (nextOff : Nat) | err (msg : String)

def decodeFrame (buf : ByteArray) (off : Nat) : DecodeFrameRes :=
  if h : off + 5 ≤ buf.size then
    match readU32BE buf (off + 1) with
    | none => .needMore
    | some len =>
        if len < 4 then .err s!"invalid postgres frame length {len}"
        else if len > 64 * 1024 * 1024 then .err s!"postgres frame too large ({len} bytes)"
        else if off + 1 + len ≤ buf.size then .frame { tag := buf[off]'(by omega), payload := buf.extract (off + 5) (off + 1 + len) } (off + 1 + len)
        else .needMore
  else .needMore
private def findZeroByte (ba : ByteArray) (i : Nat) : Nat :=
  if h : i < ba.size then if ba[i]'h == 0 then i else findZeroByte ba (i + 1) else ba.size
termination_by ba.size - i
def parseErrorResponse (payload : ByteArray) : String :=
  let finish (msg? sqlstate? : Option String) : String :=
    match sqlstate?, msg? with
    | some c, some m => s!"[{c}] {m}" | none, some m => m
    | some c, none => s!"postgres error [{c}]" | none, none => "postgres error"
  let rec go (off : Nat) (msg? sqlstate? : Option String) : Nat → String
    | 0 => finish msg? sqlstate?
    | fuel + 1 => if h : off < payload.size then
        let code := payload[off]'h
        if code == 0 then finish msg? sqlstate?
        else let zPos := findZeroByte payload (off + 1)
             let txt? := String.fromUTF8? (payload.extract (off + 1) zPos)
             if code == 0x4D then go (zPos + 1) (txt?.orElse fun _ => msg?) sqlstate? fuel
             else if code == 0x43 then go (zPos + 1) msg? (txt?.orElse fun _ => sqlstate?) fuel
             else go (zPos + 1) msg? sqlstate? fuel
      else finish msg? sqlstate?
  go 0 none none (payload.size + 1)
def parseRowDescription (payload : ByteArray) : Array Nat :=
  let rec go (off : Nat) (acc : Array Nat) : Nat → Array Nat
    | 0 => acc | n + 1 => let afterName := min (findZeroByte payload off + 1) payload.size
                          go (afterName + 18) (acc.push ((readU32BE payload (afterName + 6)).getD 25)) n
  (readU16BE payload 0).map (go 2 #[]) |>.getD #[]
def decodePgCell (oid : Nat) (raw : ByteArray) : Except String SqlVal :=
  match String.fromUTF8? raw with
  | none => .ok (.bytes raw)
  | some s =>
      if oid == 16 then .ok (.bool (s == "t" || s == "true" || s == "1"))
      else if oid == 20 || oid == 21 || oid == 23 then (s.toInt?).elim (.error s!"postgres invalid int cell: {s}") (.ok ∘ .int)
      else if oid == 700 || oid == 701 then
        let sl := s.toLower
        if sl == "nan" then .ok (.float 0x7ff8000000000000)
        else if sl == "infinity" || sl == "+infinity" || sl == "inf" || sl == "+inf" then .ok (.float 0x7ff0000000000000)
        else if sl == "-infinity" || sl == "-inf" then .ok (.float 0xfff0000000000000)
        else (Qed.Str.parseFloat? s).elim (.error s!"postgres invalid float cell: {s}") (.ok ∘ SqlVal.ofFloat)
      else if oid == 17 then if s.startsWith "\\x" then (decodeSqlHex s).map .bytes else .ok (.bytes raw)
      else .ok (.text s)
def parseDataRow (oids : Array Nat) (payload : ByteArray) : Except String DbRow :=
  let rec go (off colIdx : Nat) (acc : Array SqlVal) : Nat → Except String DbRow
    | 0 => .ok acc
    | rem + 1 => do
        let some colLen := readI32BE payload off | .error "truncated postgres DataRow column length"
        if colLen < 0 then go (off + 4) (colIdx + 1) (acc.push .null) rem
        else let n := colLen.toNat
             if off + 4 + n > payload.size then .error "truncated postgres DataRow column payload"
             else go (off + 4 + n) (colIdx + 1) (acc.push (← decodePgCell (oids.getD colIdx 25) (payload.extract (off + 4) (off + 4 + n)))) rem
  (readU16BE payload 0).elim (.error "truncated postgres DataRow header") (go 2 0 #[])
def parseCommandTag (payload : ByteArray) : String :=
  let trimmed := if payload.size > 0 && payload[payload.size - 1]! == 0 then payload.extract 0 (payload.size - 1) else payload
  (String.fromUTF8? trimmed).getD ""

/-! ### `postgres://` URL Parser & SCRAM-SHA-256 Auth -/

inductive PgSslMode where | disable | prefer | require deriving Inhabited, BEq
structure PgConnParams where
  user      : String := "postgres"
  password  : String := ""
  host      : String := "127.0.0.1"
  port      : UInt16 := 5432
  database  : String := "postgres"
  sslMode   : PgSslMode := .prefer
  ssrfGuard : Bool := false
deriving Inhabited

def parsePgUrl (rawUrl : String) : Except String PgConnParams := do
  let split2 (s sep : String) : String × Option String := match s.splitOn sep with | a :: b :: _ => (a, some b) | _ => (s, none)
  let rest ←
    if rawUrl.startsWith "postgresql://" then .ok (String.Pos.Raw.extract rawUrl ⟨13⟩ ⟨rawUrl.utf8ByteSize⟩)
    else if rawUrl.startsWith "postgres://" then .ok (String.Pos.Raw.extract rawUrl ⟨11⟩ ⟨rawUrl.utf8ByteSize⟩)
    else .error "PostgreSQL URL must start with `postgres://` or `postgresql://`"
  let (beforeQ, queryOpt) := split2 rest "?"; let (authAndHost, dbOpt) := split2 beforeQ "/"
  let (userInfo?, hostPort) := match split2 authAndHost "@" with | (a, some b) => (some a, b) | (_, none) => (none, authAndHost)
  let (user, password) := match userInfo? with
    | none => ("postgres", "") | some ui => let (u, p?) := split2 ui ":"; (Qed.decodeSeg u, (p?.map Qed.decodeSeg).getD "")
  let (host, _, port) ← Net.parseHostPort hostPort hostPort 5432
  let sslMode : PgSslMode := (queryOpt.getD "").splitOn "&" |>.foldl (init := .prefer) fun acc kv => match kv.splitOn "=" with
    | ["sslmode", "disable"] => .disable | ["sslmode", "require"] | ["sslmode", "verify-ca"] | ["sslmode", "verify-full"] => .require | _ => acc
  let dbPart := dbOpt.getD "postgres"
  .ok { user := if user.isEmpty then "postgres" else user, password, host, port,
        database := if dbPart.isEmpty then "postgres" else Qed.decodeSeg dbPart, sslMode }

private def xorBytes (a b : ByteArray) : ByteArray := ByteArray.mk <| (Array.range (min a.size b.size)).map fun i => a.get! i ^^^ b.get! i

/-! ### Live Wire Execution & Per-DSN Connection Pool -/

open Qed.Server.Net (liftE liftP)
private abbrev PgM := ExceptT String IO
private def mapErr {α : Type} (pfx : String) (x : PgM α) : PgM α := ExceptT.mk ((·.mapError fun e => s!"{pfx}: {e}") <$> x.run)

private def readNextFrame (handle : UInt64) (buf : ByteArray) (off : Nat) : Nat → PgM (PgFrame × ByteArray × Nat)
  | 0 => throw "postgres read frame fuel exceeded"
  | fuel + 1 => do
      match decodeFrame buf off with
      | .frame f nextOff => return (f, if nextOff >= buf.size then (ByteArray.empty, 0) else (buf, nextOff))
      | .err msg => throw msg
      | .needMore =>
          let chunk ← liftE (Prim.outboundReadSome handle 16384)
          if chunk.isEmpty then throw "unexpected EOF from PostgreSQL server"
          else readNextFrame handle (if off > 0 then buf.extract off buf.size ++ chunk else buf ++ chunk) 0 fuel

private def parseScramServerFirst (s : String) : Except String (String × ByteArray × Nat) :=
  let (r?, s?, i?) := (s.splitOn ",").foldl (init := (none, none, none)) fun (r?, s?, i?) p =>
    let rest := String.ofList (p.toList.drop 2)
    if p.startsWith "r=" then (some rest, s?, i?) else if p.startsWith "s=" then (r?, some rest, i?)
    else if p.startsWith "i=" then (r?, s?, rest.toNat?) else (r?, s?, i?)
  match r?, s?, i? with
  | some r, some sb, some it => .ok (r, (Qed.Base64.decode (String.ofList (sb.toList.filter (!·.isWhitespace)))).toOption.getD ByteArray.empty, it)
  | _, _, _ => .error "invalid SCRAM-SHA-256 server-first-message"

private def authLoop (handle : UInt64) (cfg : PgConnParams) (buf : ByteArray) (off : Nat)
    (clientNonce clientFirstBare : String) : Nat → PgM (ByteArray × Nat)
  | 0 => throw "postgres auth loop exceeded limit"
  | fuel + 1 => do
      let (f, b1, o1) ← readNextFrame handle buf off 65536
      let sendNext (wire : ByteArray) (cNonce := clientNonce) (cBare := clientFirstBare) := do
        liftE (Prim.outboundWriteAll handle wire); authLoop handle cfg b1 o1 cNonce cBare fuel
      match f.tag with
      | 0x45 => throw (parseErrorResponse f.payload) | 0x5A => return (b1, o1)
      | 0x52 => match readU32BE f.payload 0 with
          | some 0 | some 12 => authLoop handle cfg b1 o1 clientNonce clientFirstBare fuel
          | some 3 => sendNext (encodeMsg 0x70 (pushCString ByteArray.empty cfg.password))
          | some 10 => let nonce ← Prim.randomHex 12; let bare := s!"n=,r={nonce}"
                       sendNext (encodeSaslInitialResponse "SCRAM-SHA-256" s!"n,,{bare}".toUTF8) nonce bare
          | some 11 =>
              let serverFirst := (String.fromUTF8? (f.payload.extract 4 f.payload.size)).getD ""
              let (srvNonce, salt, iters) ← liftP (parseScramServerFirst serverFirst)
              if !srvNonce.startsWith clientNonce then throw "SCRAM-SHA-256 server nonce mismatch"
              let clientKey ← Prim.hmacSha256 (← Prim.pbkdf2HmacSha256 cfg.password.toUTF8 salt (UInt32.ofNat iters)) "Client Key".toUTF8
              let finalNoProof := s!"c=biws,r={srvNonce}"
              let clientSig ← Prim.hmacSha256 (← Prim.sha256 clientKey) s!"{clientFirstBare},{serverFirst},{finalNoProof}".toUTF8
              sendNext (encodeMsg 0x70 s!"{finalNoProof},p={Qed.Base64.encode (xorBytes clientKey clientSig)}".toUTF8)
          | some code => throw s!"unsupported PostgreSQL auth method {code} (supported: trust, cleartext, SCRAM-SHA-256)"
          | none => throw "truncated PostgreSQL Authentication packet"
      | _ => authLoop handle cfg b1 o1 clientNonce clientFirstBare fuel

private structure WireOutcome where
  res       : DbResult
  lastTag   : String
  err?      : Option (Nat × String)
  txStatus  : UInt8
  completed : Nat

private inductive WireRunRes where
  | writeErr (msg : String)
  | readErr  (msg : String)
  | ok       (out : WireOutcome)

private def collectQueryResultLoop (handle : UInt64) (buf : ByteArray) (off : Nat) (captureStep : Nat)
    (stepIdx : Nat) (oids : Array Nat) (rows : Array DbRow) (affected : Nat) (lastTag : String)
    (err? : Option (Nat × String)) :
    Nat → PgM (WireOutcome × ByteArray × Nat)
  | 0 => throw "postgres query response exceeded frame limit"
  | fuel + 1 => do
      let (f, b1, o1) ← readNextFrame handle buf off 65536
      let next (st := stepIdx) (o := oids) (rs := rows) (aff := affected) (tag := lastTag) (e := err?) :=
        collectQueryResultLoop handle b1 o1 captureStep st o rs aff tag e fuel
      match f.tag with
      | 0x5A => return ({ res := { rows, affected }, lastTag, err?, txStatus := f.payload.data.getD 0 0, completed := stepIdx }, b1, o1)
      | 0x45 => next (e := err?.orElse fun _ => some (stepIdx, parseErrorResponse f.payload))
      | 0x54 => if stepIdx == captureStep then next (o := parseRowDescription f.payload) else next
      | 0x44 =>
          if stepIdx == captureStep then
            match parseDataRow oids f.payload with
            | .ok row => next (rs := rows.push row)
            | .error e => next (e := err?.orElse fun _ => some (stepIdx, e))
          else next
      | 0x43 =>
          let tag := parseCommandTag f.payload
          let aff' := if stepIdx == captureStep then (tag.splitOn " ").reverse.head?.bind String.toNat? |>.getD 0 else affected
          next (st := stepIdx + 1) (aff := aff') (tag := tag)
      | 0x49 => next (st := stepIdx + 1)
      | _ => next

def PgConnParams.poolKey (cfg : PgConnParams) : String :=
  s!"{cfg.user}:{cfg.password}@{cfg.host.toLower}:{cfg.port}/{cfg.database}?ssl={match cfg.sslMode with | .disable => "disable" | .prefer => "prefer" | .require => "require"}&ssrf={if cfg.ssrfGuard then "1" else "0"}"

structure PgConn where
  poolKey  : String
  handle   : UInt64
  buf      : ByteArray
  off      : Nat
  txStatus : UInt8 := 0x49
  healthy  : Bool := true

private def pgPoolMaxIdlePerDsn : Nat := 8
private def pgPoolIdleTimeoutMs : Nat := 60000
initialize pgPoolBox : IO.Ref (Std.HashMap String (Array (UInt64 × Nat))) ← IO.mkRef {}
private def closePgHandle (handle : UInt64) (sendTerm : Bool := true) : IO Unit := do
  if sendTerm then discard <| Prim.outboundWriteAll handle (encodeMsg 0x58 ByteArray.empty)
  Prim.outboundRelease handle 0
private def partitionPoolEntries (arr : Array (UInt64 × Nat)) (nowMs : Nat) : Array (UInt64 × Nat) × List UInt64 :=
  arr.foldl (init := (#[], [])) fun (l, ex) e => if nowMs - e.2 ≤ pgPoolIdleTimeoutMs then (l.push e, ex) else (l, e.1 :: ex)

private def connectPg (cfg : PgConnParams) : PgM PgConn := do
  let (handleNat, _) ← mapErr "postgres connect failed" <| liftE (Prim.outboundAcquire 0 cfg.host cfg.port (if cfg.ssrfGuard then 1 else 0) (if cfg.ssrfGuard then Net.isBlockedIpBytes else fun _ => false))
  let handle := UInt64.ofNat handleNat
  let writeOr (lbl : String) (bs : ByteArray) := mapErr s!"postgres {lbl} write failed" <| liftE (Prim.outboundWriteAll handle bs)
  try
    if cfg.sslMode != .disable then
      writeOr "SSLRequest" (pushU32BE (pushU32BE ByteArray.empty 8) 80877103)
      let reply ← mapErr "postgres SSLRequest read failed" <| liftE (Prim.outboundReadSome handle 1)
      if reply.size >= 1 && reply[0]! == 0x53 then liftE (Prim.outboundUpgradeTls handle cfg.host)
      else if cfg.sslMode == .require then throw "PostgreSQL server rejected TLS but sslmode=require"
    writeOr "startup" (encodeStartup cfg.user cfg.database)
    let (b, o) ← mapErr "postgres auth failed" <| authLoop handle cfg ByteArray.empty 0 "" "" 64
    return { poolKey := cfg.poolKey, handle, buf := b, off := o, txStatus := 0x49, healthy := true }
  catch e => Prim.outboundRelease handle 0; throw e

private def acquirePooledLoop (cfg : PgConnParams) (key : String) (nowMs : Nat) : Nat → PgM (PgConn × Bool)
  | 0 => (·, false) <$> connectPg cfg
  | fuel + 1 => do
      let (cand?, expired) ← pgPoolBox.modifyGet fun m => match m[key]? with
        | none => ((none, []), m)
        | some arr =>
            let (live, ex) := partitionPoolEntries arr nowMs
            if h : live.size > 0 then
              let rest := live.pop; ((some live[live.size - 1].1, ex), if rest.isEmpty then m.erase key else m.insert key rest)
            else ((none, ex), m.erase key)
      expired.forM (closePgHandle · true)
      match cand? with
      | none => (·, false) <$> connectPg cfg
      | some h =>
          if ← Prim.outboundIsAlive h then return ({ poolKey := key, handle := h, buf := ByteArray.empty, off := 0, txStatus := 0x49, healthy := true }, true)
          else closePgHandle h false; acquirePooledLoop cfg key nowMs fuel

def acquireConn (cfg : PgConnParams) : IO (Except String (PgConn × Bool)) := do
  (acquirePooledLoop cfg cfg.poolKey (← Prim.nowMs).toNat (pgPoolMaxIdlePerDsn + 2)).run
def releaseConn (conn : PgConn) : IO Unit := do
  if !conn.healthy || conn.txStatus != 0x49 || conn.off < conn.buf.size then closePgHandle conn.handle conn.healthy; return
  let nowMs := (← Prim.nowMs).toNat
  let evicted ← pgPoolBox.modifyGet fun m =>
    let (live, expired) := partitionPoolEntries (m[conn.poolKey]?.getD #[]) nowMs
    let (ev, kept) := if h : pgPoolMaxIdlePerDsn ≤ live.size ∧ 0 < live.size then (live[0].1 :: expired, live.extract 1 live.size) else (expired, live)
    (ev, m.insert conn.poolKey (kept.push (conn.handle, nowMs)))
  evicted.forM (closePgHandle · true)

private def runWire (conn : PgConn) (wire : ByteArray) (captureStep : Nat) (errPfx : String) (fuel : Nat) : IO (WireRunRes × PgConn) := do
  match ← Prim.outboundWriteAll conn.handle wire with
  | .error e => return (.writeErr s!"{errPfx}: {e}", { conn with healthy := false })
  | .ok () =>
      match ← (collectQueryResultLoop conn.handle conn.buf conn.off captureStep 0 #[] #[] 0 "" none fuel).run with
      | .error e => return (.readErr e, { conn with healthy := false })
      | .ok (out, b', o') => return (.ok out, { conn with buf := b', off := o', txStatus := out.txStatus, healthy := true })

private def runWireProj {α : Type} (conn : PgConn) (wire : ByteArray) (errPfx : String) (fuel : Nat)
    (proj : DbResult → String → PgConn → α) : IO (Except String α × PgConn) := do
  match ← runWire conn wire 0 errPfx fuel with
  | (.writeErr e, c') | (.readErr e, c') => return (.error e, c')
  | (.ok out, c') =>
      match out.err? with
      | some (_, e) => return (.error e, c')
      | none => return (.ok (proj out.res out.lastTag c'), c')
def execOnConn (conn : PgConn) (sql : String) (params : Array SqlVal) : IO (Except String (DbResult × PgConn) × PgConn) :=
  runWireProj conn (encodeExtStep sql params true ++ syncBytes) "postgres query write failed" 65536 fun r _ c => (r, c)
def execSimpleOnConnTag (conn : PgConn) (sql : String) : IO (Except String (String × PgConn) × PgConn) :=
  runWireProj conn (encodeMsg 0x51 (pushCString ByteArray.empty sql)) "postgres simple query write failed" 65536 fun _ tag c => (tag, c)
def execSimpleOnConn (conn : PgConn) (sql : String) : IO (Except String PgConn × PgConn) :=
  (fun (res, c) => (res.map Prod.snd, c)) <$> execSimpleOnConnTag conn sql

private def formatSessionStepErr (step : Nat) (msg : String) : String :=
  match step with
  | 0 => s!"postgres BEGIN failed: {msg}"
  | 1 => s!"postgres RLS session setup failed: {msg}"
  | 3 => s!"postgres COMMIT failed: {msg}"
  | _ => msg

private def cleanupSessionConn (c : PgConn) : IO Unit := do
  if c.healthy && c.txStatus != 0x49 then
    let (_, cRb) ← execSimpleOnConn c "ROLLBACK"
    releaseConn cRb
  else releaseConn c

private def runWireWithRetry (cfg : PgConnParams) (initConn? : Option (PgConn × Bool)) (wire : ByteArray)
    (captureStep fuel : Nat) (isReadOnly : Bool) : Nat → IO (Except String (WireOutcome × PgConn))
  | 0 => return .error "postgres query failed after retry"
  | attemptsLeft + 1 => do
      let (conn, wasReused) ← match initConn? with
        | some p => pure p
        | none => match ← acquireConn cfg with | .ok p => pure p | .error e => return .error e
      match ← runWire conn wire captureStep "postgres query write failed" fuel with
      | (.ok out, c') => return .ok (out, c')
      | (.writeErr e, c') =>
          releaseConn c'
          if wasReused && attemptsLeft > 0 then runWireWithRetry cfg none wire captureStep fuel isReadOnly attemptsLeft else return .error e
      | (.readErr e, c') =>
          releaseConn c'
          if isReadOnly && wasReused && attemptsLeft > 0 then runWireWithRetry cfg none wire captureStep fuel isReadOnly attemptsLeft else return .error e

def execParameterized (pgUrl : String) (sql : String) (params : Array SqlVal) (ssrfGuard : Bool := false)
    (isReadOnly : Bool := false) : IO (Except String DbResult) := ExceptT.run do
  let cfg ← liftP (parsePgUrl pgUrl)
  let (out, c') ← liftE (runWireWithRetry { cfg with ssrfGuard } none (encodeExtStep sql params true ++ syncBytes) 0 65536 isReadOnly 2)
  releaseConn c'
  match out.err? with | some (_, e) => throw e | none => return out.res

def execParameterizedWithSession (pgUrl : String) (sql : String) (params : Array SqlVal)
    (userId principalTag : String) (ssrfGuard : Bool := false) (claimsJson : String := "{}")
    (isReadOnly : Bool := false) : IO (Except String DbResult) := ExceptT.run do
  let cfg ← liftP (parsePgUrl pgUrl)
  let wire := encodeSessionPipeline userId principalTag claimsJson sql params true
  let (out, c') ← liftE (runWireWithRetry { cfg with ssrfGuard } none wire 2 65568 isReadOnly 2)
  match out.err? with
  | some (step, msg) => cleanupSessionConn c'; throw (formatSessionStepErr step msg)
  | none =>
      if out.completed != 4 || out.txStatus != 0x49 || out.lastTag != "COMMIT" then
        cleanupSessionConn c'; throw s!"postgres COMMIT rolled back ({out.lastTag})"
      releaseConn c'; return out.res

/-- Pipeline `BEGIN` + transaction-local RLS `set_config` + the first query of an explicit transaction
    in a single round-trip. On query error after RLS setup, returns `some cAborted` so transaction
    commit/rollback semantics (including `25P02`) match eager `BEGIN`. -/
def beginSessionExec (cfg : PgConnParams) (conn : PgConn) (wasReused : Bool)
    (userId principalTag claimsJson sql : String) (params : Array SqlVal) (isReadOnly : Bool := false) :
    IO (Except (String × Option PgConn) (DbResult × PgConn)) := do
  let wire := encodeSessionPipeline userId principalTag claimsJson sql params false
  match ← runWireWithRetry cfg (some (conn, wasReused)) wire 2 65568 isReadOnly 2 with
  | .error e => return .error (e, none)
  | .ok (out, c') =>
      match out.err? with
      | some (step, msg) =>
          if step == 2 && c'.healthy && c'.txStatus == 0x45 then return .error (msg, some c')
          else cleanupSessionConn c'; return .error (formatSessionStepErr step msg, none)
      | none =>
          if out.completed != 3 || c'.txStatus != 0x54 then
            cleanupSessionConn c'; return .error ("postgres transaction did not enter active state", none)
          return .ok (out.res, c')
def clearPool : IO Unit := do
  (← pgPoolBox.modifyGet fun m => (m.toList.foldl (init := []) (fun acc (_, arr) => arr.foldl (init := acc) fun a e => e.1 :: a), {})).forM (closePgHandle · true)
def execDdl (pgUrl : String) (ddl : String) (ssrfGuard : Bool := false) : IO (Except String Unit) :=
  ExceptT.run do
    if ddl.trimAscii.toString.isEmpty then return ()
    let cfg ← liftP (parsePgUrl pgUrl)
    let (conn, _) ← liftE (acquireConn { cfg with ssrfGuard })
    let (res, conn') ← execSimpleOnConn conn ddl; releaseConn conn'; discard <| liftP res

/-! ## Auto-Managed Local PostgreSQL 19 Cluster (`LocalPg`) -/

namespace LocalPg

def pgVersion : String := "19.0.0"

private def pgArchiveSpec (os arch : String) : Option (String × String) :=
  match os, arch with
  | "Linux", "x86_64" | "Linux", "amd64" =>
      some ("postgresql-19.0.0-x86_64-unknown-linux-gnu.tar.gz",
            "ec7044fb9e2f1126383a869e463c8028d403d161c6a4a88501f43ca64112b623")
  | "Linux", "aarch64" | "Linux", "arm64" =>
      some ("postgresql-19.0.0-aarch64-unknown-linux-gnu.tar.gz",
            "256ae47d0e9e0e6e22586643e10ed554b54d5679b6f401ef63d09a0fbc3368d2")
  | "Darwin", "arm64" | "Darwin", "aarch64" =>
      some ("postgresql-19.0.0-aarch64-apple-darwin.tar.gz",
            "3165a453906bb345f54e189f65db828a76d60e7696191afd26fca6dc73ba51a4")
  | "Darwin", "x86_64" =>
      some ("postgresql-19.0.0-x86_64-apple-darwin.tar.gz",
            "f255a9c1a3489b4125794c7d2221ff6d82466d5da24876a3a9655c5a596e2efd")
  | _, _ => none

private def runCmd (cmd : String) (args : Array String) : IO (Except String String) := do
  let out ← IO.Process.output { cmd, args, stdin := .null }
  if out.exitCode == 0 then return .ok out.stdout.trimAscii.toString
  else
    let err := out.stderr.trimAscii.toString
    let msg := if err.isEmpty then out.stdout.trimAscii.toString else err
    return .error s!"{cmd} failed (exit {out.exitCode}): {msg}"

private def hasPgBins (binDir : String) : IO Bool := do
  let hasInit ← System.FilePath.pathExists (System.FilePath.mk s!"{binDir}/initdb")
  if !hasInit then return false
  System.FilePath.pathExists (System.FilePath.mk s!"{binDir}/pg_ctl")

private def pgCacheRoot : IO String := do
  if let some dir ← IO.getEnv "QED_PG_CACHE_DIR" then
    let t := dir.trimAscii.toString
    if !t.isEmpty then return t
  if let some home ← IO.getEnv "HOME" then
    let t := home.trimAscii.toString
    if !t.isEmpty then return s!"{t}/.qed/pg"
  return "/tmp/qed-pg-cache"

/-- Locate or auto-download pinned PostgreSQL 19.0.0 binaries (`initdb`, `pg_ctl`, `postgres`). -/
def ensurePgBinDir : IO (Except String String) := ExceptT.run do
  if let some custom ← IO.getEnv "QED_PG_BIN_DIR" then
    let t := custom.trimAscii.toString
    if !t.isEmpty then
      if ← hasPgBins t then return t
      throw s!"QED_PG_BIN_DIR `{t}` does not contain `initdb` and `pg_ctl`"
  let cacheRoot ← pgCacheRoot
  let verDir := s!"{cacheRoot}/{pgVersion}"
  let binDir := s!"{verDir}/bin"
  if ← hasPgBins binDir then return binDir
  let os ← liftE (runCmd "uname" #["-s"])
  let arch ← liftE (runCmd "uname" #["-m"])
  let some (archive, expectedSha) := pgArchiveSpec os arch
    | throw s!"no prebuilt PostgreSQL {pgVersion} binary for platform {os}/{arch} (set QED_PG_BIN_DIR to a local PostgreSQL bin directory)"
  let url := s!"https://github.com/theseus-rs/postgresql-binaries/releases/download/{pgVersion}/{archive}"
  let rand ← Prim.randomHex 8
  let tmpDir := s!"{cacheRoot}/.tmp-{rand}"
  let extractDir := s!"{tmpDir}/extract"
  let tarPath := s!"{tmpDir}/{archive}"
  IO.FS.createDirAll (System.FilePath.mk extractDir)
  try
    discard <| liftE (runCmd "curl" #["-fsSL", "--retry", "2", "-o", tarPath, url])
    let bytes ← IO.FS.readBinFile (System.FilePath.mk tarPath)
    let actualSha := Qed.Proto.encodeHex (← Prim.sha256 bytes)
    if actualSha != expectedSha then
      throw s!"SHA-256 mismatch for {archive}: expected {expectedSha}, got {actualSha}"
    discard <| liftE (runCmd "tar" #["-xzf", tarPath, "--strip-components=1", "-C", extractDir])
    if !(← hasPgBins binDir) then
      try IO.FS.rename (System.FilePath.mk extractDir) (System.FilePath.mk verDir)
      catch _ => pure ()
    if ← hasPgBins binDir then return binDir
    throw s!"downloaded PostgreSQL {pgVersion} into {verDir}, but `initdb`/`pg_ctl` not found"
  finally
    try IO.FS.removeDirAll (System.FilePath.mk tmpDir) catch _ => pure ()

def pgvectorVersion : String := "0.8.7"
private def pgvectorSha256 : String := "cac0b10c360f05b2d521200105ba3697e773d4cd3731f5a915a7e37ebe0bea85"
initialize pgvectorEnsuredRef : IO.Ref Bool ← IO.mkRef false

private def ensureControlTrusted (controlPath : System.FilePath) : IO Unit := do
  if ← controlPath.pathExists then
    let txt ← try IO.FS.readFile controlPath catch _ => pure ""
    if !txt.isEmpty && !txt.contains "trusted = true" then
      try IO.FS.writeFile controlPath (txt ++ "\ntrusted = true\n") catch _ => pure ()

/-- Auto-build and cache pinned `pgvector` against the local PostgreSQL 19 installation
    on first use of a `Vector(N)` column. Marks `vector.control` trusted so the non-superuser
    `qed_app` role can run `CREATE EXTENSION IF NOT EXISTS "vector"` under `FORCE RLS`. -/
def ensurePgvectorInstalled : IO (Except String Unit) := ExceptT.run do
  if ← pgvectorEnsuredRef.get then return ()
  let binDir ← liftE ensurePgBinDir
  let pgConfig := s!"{binDir}/pg_config"
  if !(← System.FilePath.pathExists (System.FilePath.mk pgConfig)) then
    throw s!"`pg_config` not found in `{binDir}` (required to build `pgvector`)"
  let shareDir ← liftE (runCmd pgConfig #["--sharedir"])
  let libDir ← liftE (runCmd pgConfig #["--pkglibdir"])
  let controlPath := System.FilePath.mk s!"{shareDir}/extension/vector.control"
  let soPath := System.FilePath.mk s!"{libDir}/vector.so"
  let dylibPath := System.FilePath.mk s!"{libDir}/vector.dylib"
  let hasLib ← do
    if ← soPath.pathExists then pure true
    else dylibPath.pathExists
  if hasLib then
    if ← controlPath.pathExists then
      ensureControlTrusted controlPath
      pgvectorEnsuredRef.set true
      return ()
  let cacheRoot ← pgCacheRoot
  let rand ← Prim.randomHex 8
  let tmpDir := s!"{cacheRoot}/.tmp-pgvector-{rand}"
  let tarPath := s!"{tmpDir}/v{pgvectorVersion}.tar.gz"
  let srcDir := s!"{tmpDir}/pgvector-{pgvectorVersion}"
  IO.FS.createDirAll (System.FilePath.mk tmpDir)
  try
    let url := s!"https://github.com/pgvector/pgvector/archive/refs/tags/v{pgvectorVersion}.tar.gz"
    discard <| liftE (runCmd "curl" #["-fsSL", "--retry", "2", "-o", tarPath, url])
    let bytes ← IO.FS.readBinFile (System.FilePath.mk tarPath)
    let actualSha := Qed.Proto.encodeHex (← Prim.sha256 bytes)
    if actualSha != pgvectorSha256 then
      throw s!"SHA-256 mismatch for pgvector v{pgvectorVersion}: expected {pgvectorSha256}, got {actualSha}"
    discard <| liftE (runCmd "tar" #["-xzf", tarPath, "-C", tmpDir])
    discard <| liftE (runCmd "make" #["-C", srcDir, s!"PG_CONFIG={pgConfig}", "OPTFLAGS=", "-j4"])
    discard <| liftE (runCmd "make" #["-C", srcDir, s!"PG_CONFIG={pgConfig}", "OPTFLAGS=", "install"])
    ensureControlTrusted controlPath
    pgvectorEnsuredRef.set true
  finally
    try IO.FS.removeDirAll (System.FilePath.mk tmpDir) catch _ => pure ()

structure ClusterHandle where
  binDir     : String
  dataDir    : String
  sockDir    : String
  port       : UInt16
  suUrl      : String
  appBaseUrl : String
deriving Inhabited

def sanitizeDbName (raw : String) : String :=
  let cleaned := String.ofList <| raw.toList.map fun c =>
    let lc := c.toLower
    let n := lc.toNat
    if (97 ≤ n && n ≤ 122) || (48 ≤ n && n ≤ 57) || n == 95 then lc else '_'
  let prefixed := match cleaned.toList with
    | [] => "qed_local"
    | c :: _ => if (97 ≤ c.toNat && c.toNat ≤ 122) || c == '_' then cleaned else "qed_" ++ cleaned
  String.ofList (prefixed.toList.take 63)

def replaceUrlDatabase (baseUrl newDb : String) : String :=
  let (beforeQ, qPart) := match baseUrl.splitOn "?" with
    | a :: b :: _ => (a, "?" ++ b)
    | _ => (baseUrl, "")
  let schemePrefix :=
    if beforeQ.startsWith "postgresql://" then "postgresql://"
    else if beforeQ.startsWith "postgres://" then "postgres://"
    else ""
  let rest := String.Pos.Raw.extract beforeQ ⟨schemePrefix.utf8ByteSize⟩ ⟨beforeQ.utf8ByteSize⟩
  let authAndHost := match rest.splitOn "/" with | a :: _ => a | [] => rest
  s!"{schemePrefix}{authAndHost}/{Qed.encodeSeg newDb}{qPart}"

private def localSuPass : String := "qed_local_su"
private def localAppUser : String := "qed_app"
private def localAppPass : String := "qed_local"

private def mkLocalUrl (user pass : String) (port : UInt16) (db : String := "postgres") : String :=
  s!"postgres://{user}:{pass}@127.0.0.1:{port}/{db}?sslmode=disable"

/-- Start (and initialize if needed) a local PostgreSQL 17 cluster with a non-superuser
    `qed_app` role (`NOSUPERUSER NOBYPASSRLS CREATEDB`) so `FORCE ROW LEVEL SECURITY`
    is genuinely enforced in local dev and tests. -/
def startCluster (dataDir : String) : IO (Except String ClusterHandle) := ExceptT.run do
  let binDir ← liftE ensurePgBinDir
  let dataPath := System.FilePath.mk dataDir
  let pgVerPath := System.FilePath.mk s!"{dataDir}/PG_VERSION"
  let rand ← Prim.randomHex 6
  let sockDir := s!"/tmp/qed-pg-{rand}"
  IO.FS.createDirAll (System.FilePath.mk sockDir)
  let logFile := s!"{dataDir}/qed-pg.log"
  let needsInit := !(← pgVerPath.pathExists)
  if needsInit then
    IO.FS.createDirAll dataPath
    let pwFile := s!"{sockDir}/pw"
    IO.FS.writeFile (System.FilePath.mk pwFile) (localSuPass ++ "\n")
    try
      discard <| liftE (runCmd s!"{binDir}/initdb" #[
        "-D", dataDir, "-U", "postgres", "--auth=scram-sha-256",
        s!"--pwfile={pwFile}", "-E", "UTF8", "--no-locale", "--no-sync"])
    finally
      try IO.FS.removeFile (System.FilePath.mk pwFile) catch _ => pure ()
  let port ← Prim.freePort
  let pgOpts := s!"-k {sockDir} -h 127.0.0.1 -p {port} -c fsync=off -c synchronous_commit=off -c full_page_writes=off -c max_connections=100"
  match ← (MonadLift.monadLift (m := IO) (runCmd s!"{binDir}/pg_ctl" #["-D", dataDir, "-l", logFile, "-w", "-t", "15", "-o", pgOpts, "start"]) : PgM (Except String String)) with
  | .error e =>
      let logTail ← try IO.FS.readFile (System.FilePath.mk logFile) catch _ => pure ""
      try IO.FS.removeDirAll (System.FilePath.mk sockDir) catch _ => pure ()
      throw s!"{e}{if logTail.isEmpty then "" else "\n" ++ logTail}"
  | .ok _ => pure ()
  let suUrl := mkLocalUrl "postgres" localSuPass port
  let appBaseUrl := mkLocalUrl localAppUser localAppPass port
  let ensureRoleSql :=
    s!"DO $$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_roles WHERE rolname = '{localAppUser}') THEN " ++
    s!"CREATE ROLE {localAppUser} LOGIN NOSUPERUSER NOBYPASSRLS CREATEDB NOCREATEROLE PASSWORD '{localAppPass}'; " ++
    "END IF; END $$;"
  if let .error e ← (MonadLift.monadLift (m := IO) (execDdl suUrl ensureRoleSql) : PgM (Except String Unit)) then
    discard <| (MonadLift.monadLift (m := IO) (runCmd s!"{binDir}/pg_ctl" #["-D", dataDir, "-m", "immediate", "stop"]) : PgM (Except String String))
    try IO.FS.removeDirAll (System.FilePath.mk sockDir) catch _ => pure ()
    throw s!"failed creating local role `{localAppUser}`: {e}"
  return { binDir, dataDir, sockDir, port, suUrl, appBaseUrl }

def stopCluster (h : ClusterHandle) : IO Unit := do
  clearPool
  discard <| runCmd s!"{h.binDir}/pg_ctl" #["-D", h.dataDir, "-m", "immediate", "stop"]
  try IO.FS.removeDirAll (System.FilePath.mk h.sockDir) catch _ => pure ()

initialize sharedBaseUrlRef : IO.Ref (Option String) ← IO.mkRef none
initialize ensuredDbsRef : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

def setSharedBaseUrl? (url? : Option String) : IO Unit := do
  sharedBaseUrlRef.set url?
  ensuredDbsRef.set {}

def getSharedBaseUrl? : IO (Option String) := sharedBaseUrlRef.get

/-- Ensure database `dbName` exists on the PostgreSQL server identified by `appBaseUrl`,
    returning a connection URL targeting that database. -/
def ensureDatabase (appBaseUrl dbName : String) : IO (Except String String) := ExceptT.run do
  let safe := sanitizeDbName dbName
  let cacheKey := s!"{appBaseUrl}|{safe}"
  if let some cached := (← ensuredDbsRef.get)[cacheKey]? then
    return cached
  let checkRes ← liftE (execParameterized appBaseUrl "SELECT 1 FROM pg_database WHERE datname = $1" #[.text safe])
  if checkRes.rows.isEmpty then
    match ← (MonadLift.monadLift (m := IO) (execDdl appBaseUrl s!"CREATE DATABASE \"{safe}\"") : PgM (Except String Unit)) with
    | .ok () => pure ()
    | .error e =>
        if !(e.contains "42P04" || e.contains "23505" || e.contains "already exists") then
          throw s!"CREATE DATABASE \"{safe}\" failed: {e}"
  let dbUrl := replaceUrlDatabase appBaseUrl safe
  ensuredDbsRef.modify (·.insert cacheKey dbUrl)
  return dbUrl

private def ensurePersistentBaseUrl : IO (Except String String) := ExceptT.run do
  let dataDir := ".qed/pgdata"
  let portFile := System.FilePath.mk s!"{dataDir}/qed.port"
  if ← portFile.pathExists then
    let raw ← try IO.FS.readFile portFile catch _ => pure ""
    if let some p := raw.trimAscii.toString.toNat? then
      if p > 0 && p ≤ 65535 then
        let cand := mkLocalUrl localAppUser localAppPass (UInt16.ofNat p)
        let pingRes : Except String DbResult ← MonadLift.monadLift (m := IO) (execParameterized cand "SELECT 1" #[])
        if pingRes.isOk then
          sharedBaseUrlRef.set (some cand)
          return cand
  let h ← liftE (startCluster dataDir)
  IO.FS.writeFile portFile (toString h.port ++ "\n")
  sharedBaseUrlRef.set (some h.appBaseUrl)
  return h.appBaseUrl

/-- Resolve a `local` database endpoint to a live local PostgreSQL connection URL. -/
def resolveLocalUrl (dbName : String) : IO (Except String String) := ExceptT.run do
  let baseUrl ←
    if let some u ← sharedBaseUrlRef.get then pure u
    else if let some envU ← IO.getEnv "QED_LOCAL_PG_URL" then
      let t := envU.trimAscii.toString
      if !t.isEmpty then pure t else liftE ensurePersistentBaseUrl
    else liftE ensurePersistentBaseUrl
  liftE (ensureDatabase baseUrl dbName)

end LocalPg

end Qed.Server.Db.PgWire
