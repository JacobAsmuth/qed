import Std.Data.HashMap.Basic
import Std.Sync.Mutex
import Std.Sync.SharedMutex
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

@[inline] private def u16BEAt (ba : ByteArray) (off : Nat) (h : off + 2 ≤ ba.size) : Nat :=
  ((ba[off]'(by omega)).toNat <<< 8) ||| (ba[off + 1]'(by omega)).toNat

@[inline] private def u32BEAt (ba : ByteArray) (off : Nat) (h : off + 4 ≤ ba.size) : Nat :=
  ((ba[off]'(by omega)).toNat <<< 24) ||| ((ba[off + 1]'(by omega)).toNat <<< 16) |||
    ((ba[off + 2]'(by omega)).toNat <<< 8) ||| (ba[off + 3]'(by omega)).toNat

@[inline] private def appendBytes (dst src : ByteArray) : ByteArray :=
  if src.size == 0 then dst else src.copySlice 0 dst dst.size src.size

@[inline] private def appendStrUtf8 (dst : ByteArray) (s : String) : ByteArray :=
  let n := s.utf8ByteSize
  if n == 0 then dst
  else if n >= 256 then appendBytes dst s.toUTF8
  else
    let rec go (i : Nat) (acc : ByteArray) : Nat → ByteArray
      | 0 => acc
      | rem + 1 => if h : i < s.utf8ByteSize then go (i + 1) (acc.push (s.getUTF8Byte ⟨i⟩ h)) rem else acc
    go 0 dst n

@[inline] private def setU32BE (ba : ByteArray) (off n : Nat) : ByteArray :=
  (((ba.set! off (UInt8.ofNat ((n >>> 24) &&& 0xFF))).set! (off + 1) (UInt8.ofNat ((n >>> 16) &&& 0xFF))).set!
    (off + 2) (UInt8.ofNat ((n >>> 8) &&& 0xFF))).set! (off + 3) (UInt8.ofNat (n &&& 0xFF))

def pushI32BE (ba : ByteArray) (i : Int) : ByteArray := pushU32BE ba (if 0 ≤ i then i.toNat else (4294967296 + i).toNat)
def pushCString (ba : ByteArray) (s : String) : ByteArray := (appendStrUtf8 ba s).push 0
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

private def floatToPgStr (b : UInt64) : String :=
  let f := Float.ofBits b
  if f.isNaN then "NaN" else if f.isInf then (if f < 0.0 then "-Infinity" else "Infinity") else toString f

private def natDecLenAux (n acc : Nat) : Nat :=
  if _ : n < 10 then acc else natDecLenAux (n / 10) (acc + 1)
termination_by n

@[inline] private def natDecLen (n : Nat) : Nat :=
  if n < 10 then 1 else if n < 100 then 2 else if n < 1000 then 3 else natDecLenAux (n / 1000) 4

@[inline] private def intDecLen (i : Int) : Nat :=
  if i < 0 then 1 + natDecLen i.natAbs else natDecLen i.toNat

private def pushNatAsciiPos (dst : ByteArray) (n : Nat) : ByteArray :=
  if _ : n < 10 then dst.push (UInt8.ofNat (48 + n))
  else (pushNatAsciiPos dst (n / 10)).push (UInt8.ofNat (48 + n % 10))
termination_by n

@[inline] private def pushIntAscii (dst : ByteArray) (i : Int) : ByteArray :=
  if i < 0 then pushNatAsciiPos (dst.push 45) i.natAbs else pushNatAsciiPos dst i.toNat

@[inline] private def hexNibble (v : UInt8) : UInt8 :=
  if v < 10 then 48 + v else 87 + v

private def pushBytesPgHex (dst bs : ByteArray) : ByteArray :=
  let rec go (i : Nat) (acc : ByteArray) : Nat → ByteArray
    | 0 => acc
    | rem + 1 =>
        if h : i < bs.size then
          let b := bs[i]
          go (i + 1) ((acc.push (hexNibble (b >>> 4))).push (hexNibble (b &&& 0x0f))) rem
        else acc
  go 0 ((dst.push 0x5c).push 0x78) bs.size

private def pushCloseStmtInto (dst : ByteArray) (stmtName : String) : ByteArray :=
  pushCString ((pushU32BE (dst.push 0x43) (stmtName.utf8ByteSize + 6)).push 0x53) stmtName

private def pushParseNamedInto (dst : ByteArray) (stmtName sql : String) : ByteArray :=
  let d := pushCString (pushCString (pushU32BE (dst.push 0x50) (stmtName.utf8ByteSize + sql.utf8ByteSize + 8)) stmtName) sql
  (d.push 0).push 0

private def pushDescribeStmtInto (dst : ByteArray) (stmtName : String) : ByteArray :=
  pushCString ((pushU32BE (dst.push 0x44) (stmtName.utf8ByteSize + 6)).push 0x53) stmtName

private def pushBindNamedInto (dst : ByteArray) (stmtName : String) (params : Array SqlVal) : ByteArray :=
  if params.isEmpty then
    let d := pushCString ((pushU32BE (dst.push 0x42) (stmtName.utf8ByteSize + 12)).push 0) stmtName
    (((((d.push 0).push 0).push 0).push 0).push 0).push 0
  else
    let lenOff := dst.size + 1
    let d0 := pushU16BE (((pushCString ((pushU32BE (dst.push 0x42) 0).push 0) stmtName).push 0).push 0) params.size
    let rec go (i : Nat) (acc : ByteArray) : Nat → ByteArray
      | 0 => acc
      | rem + 1 =>
          if h : i < params.size then
            let acc' := match params[i] with
              | .null => (((acc.push 0xFF).push 0xFF).push 0xFF).push 0xFF
              | .bool b => (pushU32BE acc 1).push (if b then 0x74 else 0x66)
              | .int v => pushIntAscii (pushU32BE acc (intDecLen v)) v
              | .text s => appendStrUtf8 (pushU32BE acc s.utf8ByteSize) s
              | .bytes bs => pushBytesPgHex (pushU32BE acc (2 + bs.size * 2)) bs
              | .float b => let t := floatToPgStr b; appendStrUtf8 (pushU32BE acc t.utf8ByteSize) t
            go (i + 1) acc' rem
          else acc
    let out := ((go 0 d0 params.size).push 0).push 0
    setU32BE out lenOff (out.size - lenOff)

private def pushBind3TextsNamedInto (dst : ByteArray) (stmtName a b c : String) : ByteArray :=
  let payloadSz := 20 + stmtName.utf8ByteSize + a.utf8ByteSize + b.utf8ByteSize + c.utf8ByteSize
  let d := ((((pushCString ((pushU32BE (dst.push 0x42) (payloadSz + 4)).push 0) stmtName).push 0).push 0).push 0).push 3
  let d := appendStrUtf8 (pushU32BE d a.utf8ByteSize) a
  let d := appendStrUtf8 (pushU32BE d b.utf8ByteSize) b
  let d := appendStrUtf8 (pushU32BE d c.utf8ByteSize) c
  (d.push 0).push 0

private def describePortalBytes : ByteArray := encodeMsg 0x44 (pushCString (ByteArray.empty.push 0x50) "")
private def executePortalBytes : ByteArray := encodeMsg 0x45 (pushU32BE (pushCString ByteArray.empty "") 0)
private def describeExecuteBytes : ByteArray := describePortalBytes ++ executePortalBytes
private def syncBytes : ByteArray := encodeMsg 0x53 ByteArray.empty
private def rlsSetConfigSql : String :=
  "SELECT set_config('qed.user_id', $1, true), set_config('qed.principal', $2, true), set_config('qed.claims', $3, true)"

def encodeExtStep (sql : String) (params : Array SqlVal) (withDescribe : Bool) (withSync : Bool := false) : ByteArray :=
  let tail := if withDescribe then describeExecuteBytes else executePortalBytes
  let out := ByteArray.emptyWithCapacity (sql.utf8ByteSize + 24 + params.size * 24 + tail.size + if withSync then syncBytes.size else 0)
  let out := appendBytes (pushBindNamedInto (pushParseNamedInto out "" sql) "" params) tail
  if withSync then appendBytes out syncBytes else out

private def beginAndRlsParseBytes : ByteArray := pushParseNamedInto (encodeExtStep "BEGIN" #[] false) "" rlsSetConfigSql
private def commitSyncBytes : ByteArray := encodeExtStep "COMMIT" #[] false true

def encodeSessionPipeline (userId principalTag claimsJson sql : String) (params : Array SqlVal) (withCommit : Bool) : ByteArray :=
  let rlsBindSz := 25 + userId.utf8ByteSize + principalTag.utf8ByteSize + claimsJson.utf8ByteSize
  let tailBytes := if withCommit then commitSyncBytes else syncBytes
  let out := ByteArray.emptyWithCapacity (beginAndRlsParseBytes.size + rlsBindSz + executePortalBytes.size +
    sql.utf8ByteSize + 24 + params.size * 24 + describeExecuteBytes.size + tailBytes.size)
  let out := appendBytes (pushBind3TextsNamedInto (appendBytes out beginAndRlsParseBytes) "" userId principalTag claimsJson) executePortalBytes
  appendBytes (appendBytes (pushBindNamedInto (pushParseNamedInto out "" sql) "" params) describeExecuteBytes) tailBytes

/-! ### Per-Connection Prepared Statement Cache -/

private def pgStmtCacheMax : Nat := 64
private def pgStmtMaxSqlBytes : Nat := 4096
private def pgStmtNames : Array String := (Array.range pgStmtCacheMax).map fun i => s!"s{i}"

private def rlsInitParsesBytes : ByteArray :=
  pushParseNamedInto (pushParseNamedInto (pushParseNamedInto ByteArray.empty "q_b" "BEGIN") "q_r" rlsSetConfigSql) "q_c" "COMMIT"
private def beginBindExecBytes : ByteArray := appendBytes (pushBindNamedInto ByteArray.empty "q_b" #[]) executePortalBytes
private def commitBindExecSyncBytes : ByteArray := appendBytes (appendBytes (pushBindNamedInto ByteArray.empty "q_c" #[]) executePortalBytes) syncBytes

private structure PgStmtEntry where
  sql  : String
  name : String
  oids : Array Nat

structure PgStmtCache where
  rlsReady  : Bool := false
  nextEvict : Nat := 0
  entries   : Array PgStmtEntry := #[]

private structure StmtPlan where
  initRls      : Bool
  sql          : String
  stmtName     : String
  slot         : Nat
  needClose    : Bool
  needParse    : Bool
  needDescribe : Bool
  initOids     : Array Nat

private def sqlMayReturnRows (sql : String) : Bool :=
  !((sql.startsWith "INSERT " || sql.startsWith "UPDATE " || sql.startsWith "DELETE ") &&
    !Qed.Str.containsBytes sql "RETURNING" && !Qed.Str.containsBytes sql "returning" && !Qed.Str.containsBytes sql "Returning")

private def findStmtEntry (entries : Array PgStmtEntry) (sql : String) : Option PgStmtEntry :=
  let rec go (i : Nat) : Nat → Option PgStmtEntry
    | 0 => none
    | rem + 1 =>
        if h : i < entries.size then
          let e := entries[i]
          if e.sql == sql then some e else go (i + 1) rem
        else none
  go 0 entries.size

private def planStmt (cache : PgStmtCache) (sql : String) (withSession : Bool) : StmtPlan :=
  let initRls := withSession && !cache.rlsReady
  match findStmtEntry cache.entries sql with
  | some e =>
      { initRls, sql, stmtName := e.name, slot := 0, needClose := false, needParse := false, needDescribe := false, initOids := e.oids }
  | none =>
      let needDescribe := sqlMayReturnRows sql
      if sql.utf8ByteSize == 0 || sql.utf8ByteSize > pgStmtMaxSqlBytes then
        { initRls, sql, stmtName := "", slot := 0, needClose := false, needParse := true, needDescribe, initOids := #[] }
      else if cache.entries.size < pgStmtCacheMax then
        let slot := cache.entries.size
        { initRls, sql, stmtName := pgStmtNames.getD slot "", slot, needClose := false, needParse := true, needDescribe, initOids := #[] }
      else
        let slot := cache.nextEvict % pgStmtCacheMax
        { initRls, sql, stmtName := pgStmtNames.getD slot "", slot, needClose := true, needParse := true, needDescribe, initOids := #[] }

private def pushPlannedStepInto (dst : ByteArray) (plan : StmtPlan) (params : Array SqlVal) : ByteArray :=
  let d := if plan.needClose then pushCloseStmtInto dst plan.stmtName else dst
  let d := if plan.needParse then pushParseNamedInto d plan.stmtName plan.sql else d
  let d := if plan.needDescribe then pushDescribeStmtInto d plan.stmtName else d
  appendBytes (pushBindNamedInto d plan.stmtName params) executePortalBytes

private def encodeCachedExtStep (cache : PgStmtCache) (sql : String) (params : Array SqlVal) : ByteArray × StmtPlan :=
  let plan := planStmt cache sql false
  let cap := (if plan.needParse then sql.utf8ByteSize + 36 else 24) + params.size * 24 + executePortalBytes.size + syncBytes.size
  (appendBytes (pushPlannedStepInto (ByteArray.emptyWithCapacity cap) plan params) syncBytes, plan)

private def encodeCachedSessionPipeline (cache : PgStmtCache) (userId principalTag claimsJson sql : String)
    (params : Array SqlVal) (withCommit : Bool) : ByteArray × StmtPlan :=
  let plan := planStmt cache sql true
  let tailBytes := if withCommit then commitBindExecSyncBytes else syncBytes
  let cap := (if plan.initRls then rlsInitParsesBytes.size else 0) + beginBindExecBytes.size +
    28 + userId.utf8ByteSize + principalTag.utf8ByteSize + claimsJson.utf8ByteSize + executePortalBytes.size +
    (if plan.needParse then sql.utf8ByteSize + 36 else 24) + params.size * 24 + executePortalBytes.size + tailBytes.size
  let d := ByteArray.emptyWithCapacity cap
  let d := if plan.initRls then appendBytes d rlsInitParsesBytes else d
  let d := appendBytes d beginBindExecBytes
  let d := appendBytes (pushBind3TextsNamedInto d "q_r" userId principalTag claimsJson) executePortalBytes
  (appendBytes (pushPlannedStepInto d plan params) tailBytes, plan)

/-! ### Backend Message Framing & Decoding -/

structure PgFrame where
  tag     : UInt8
  payload : ByteArray
inductive DecodeFrameRes where | needMore | frame (f : PgFrame) (nextOff : Nat) | err (msg : String)

def decodeFrame (buf : ByteArray) (off : Nat) : DecodeFrameRes :=
  if h : off + 5 ≤ buf.size then
    let len := u32BEAt buf (off + 1) (by omega)
    if len < 4 then .err s!"invalid postgres frame length {len}"
    else if len > 64 * 1024 * 1024 then .err s!"postgres frame too large ({len} bytes)"
    else if off + 1 + len ≤ buf.size then .frame { tag := buf[off]'(by omega), payload := buf.extract (off + 5) (off + 1 + len) } (off + 1 + len)
    else .needMore
  else .needMore

private def findZeroByteInRange (ba : ByteArray) (i hi : Nat) : Nat :=
  let lim := min hi ba.size
  let rec go (k : Nat) : Nat → Nat
    | 0 => lim
    | rem + 1 =>
        if h : k < lim then
          if ba[k]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)) == 0 then k else go (k + 1) rem
        else lim
  go i (lim - i)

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
        else let zPos := findZeroByteInRange payload (off + 1) payload.size
             let txt? := String.fromUTF8? (payload.extract (off + 1) zPos)
             if code == 0x4D then go (zPos + 1) (txt?.orElse fun _ => msg?) sqlstate? fuel
             else if code == 0x43 then go (zPos + 1) msg? (txt?.orElse fun _ => sqlstate?) fuel
             else go (zPos + 1) msg? sqlstate? fuel
      else finish msg? sqlstate?
  go 0 none none (payload.size + 1)

private def parseRowDescriptionSlice (buf : ByteArray) (pStart pEnd : Nat) : Array Nat :=
  let lim := min pEnd buf.size
  if h2 : pStart + 2 ≤ lim then
    let numCols := u16BEAt buf pStart (by omega)
    let rec go (off : Nat) (acc : Array Nat) : Nat → Array Nat
      | 0 => acc
      | n + 1 =>
          if off >= lim then acc
          else
            let afterName := min (findZeroByteInRange buf off lim + 1) lim
            let oid := if h10 : afterName + 10 ≤ lim then u32BEAt buf (afterName + 6) (by omega) else 25
            go (afterName + 18) (acc.push oid) n
    go (pStart + 2) (Array.mkEmpty (min numCols ((lim - pStart) / 19))) numCols
  else #[]

private def decodePgCellSlow (oid : Nat) (raw : ByteArray) : Except String SqlVal :=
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

/-- Unboxed ASCII unsigned integer parser returning `0` on invalid input and `val + 1` on success. -/
private def parseUIntAsciiPlus1 (buf : ByteArray) (i e acc : Nat) (he : e ≤ buf.size) : Nat → Nat
  | 0 => acc + 1
  | rem + 1 =>
      if h : i < e then
        let b := buf[i]'(Nat.lt_of_lt_of_le h he)
        if 48 ≤ b && b ≤ 57 then parseUIntAsciiPlus1 buf (i + 1) e (acc * 10 + (b - 48).toNat) he rem
        else 0
      else acc + 1

@[inline] private def hexValByte (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else if 65 ≤ b && b ≤ 70 then some (b - 55)
  else none

private def decodeHexSlice (buf : ByteArray) (s e : Nat) (he : e ≤ buf.size) : Option ByteArray :=
  let len := e - s
  if len % 2 != 0 then none
  else
    let rec go (i : Nat) (out : ByteArray) : Nat → Option ByteArray
      | 0 => some out
      | rem + 1 =>
          if h : i + 1 < e then
            match hexValByte (buf[i]'(by omega)), hexValByte (buf[i + 1]'(by omega)) with
            | some hi, some lo => go (i + 2) (out.push ((hi <<< 4) ||| lo)) rem
            | _, _ => none
          else some out
    go s (ByteArray.emptyWithCapacity (len / 2)) (len / 2)

@[inline] private def decodeTextSlice (buf : ByteArray) (s rawLen : Nat) : SqlVal :=
  if rawLen == 0 then .text ""
  else
    let raw := buf.copySlice s (ByteArray.emptyWithCapacity (rawLen + 1)) 0 rawLen
    match String.fromUTF8? raw with | some str => .text str | none => .bytes raw

private def parseDataRowSlice (oids : Array Nat) (buf : ByteArray) (pStart pEnd : Nat) (he : pEnd ≤ buf.size) : Except String DbRow :=
  if h2 : pStart + 2 ≤ pEnd then
    let numCols := u16BEAt buf pStart (by omega)
    let rec go (off colIdx : Nat) (acc : Array SqlVal) : Nat → Except String DbRow
      | 0 => .ok acc
      | rem + 1 =>
          if h4 : off + 4 ≤ pEnd then
            let rawLen := u32BEAt buf off (by omega)
            if rawLen >= 0x80000000 then go (off + 4) (colIdx + 1) (acc.push .null) rem
            else
              let s := off + 4
              let e := s + rawLen
              if hc : e ≤ pEnd then
                have he' : e ≤ buf.size := Nat.le_trans hc he
                let oid := if ho : colIdx < oids.size then oids[colIdx] else 25
                if oid == 25 then go e (colIdx + 1) (acc.push (decodeTextSlice buf s rawLen)) rem
                else if oid == 20 || oid == 23 || oid == 21 then
                  let isNeg := if hs : s < e then buf[s]'(Nat.lt_of_lt_of_le hs he') == 45 else false
                  let dStart := if isNeg then s + 1 else s
                  let p1 := if dStart < e then parseUIntAsciiPlus1 buf dStart e 0 he' (e - dStart) else 0
                  if p1 > 0 then
                    go e (colIdx + 1) (acc.push (.int (if isNeg then Int.negOfNat (p1 - 1) else Int.ofNat (p1 - 1)))) rem
                  else match decodePgCellSlow oid (buf.extract s e) with | .ok v => go e (colIdx + 1) (acc.push v) rem | .error err => .error err
                else if oid == 16 then
                  let b : UInt8 := if h1 : rawLen = 1 then buf[s]'(by omega) else 0
                  if b == 0x74 || b == 0x31 then go e (colIdx + 1) (acc.push (.bool true)) rem
                  else if b == 0x66 || b == 0x30 then go e (colIdx + 1) (acc.push (.bool false)) rem
                  else match decodePgCellSlow 16 (buf.extract s e) with | .ok v => go e (colIdx + 1) (acc.push v) rem | .error err => .error err
                else if oid == 17 then
                  if h2b : s + 2 ≤ e then
                    if buf[s]'(by omega) == 0x5c && buf[s + 1]'(by omega) == 0x78 then
                      match decodeHexSlice buf (s + 2) e he' with
                      | some bs => go e (colIdx + 1) (acc.push (.bytes bs)) rem
                      | none => match decodePgCellSlow 17 (buf.extract s e) with | .ok v => go e (colIdx + 1) (acc.push v) rem | .error err => .error err
                    else go e (colIdx + 1) (acc.push (.bytes (buf.extract s e))) rem
                  else go e (colIdx + 1) (acc.push (.bytes (buf.extract s e))) rem
                else if oid == 700 || oid == 701 then
                  match decodePgCellSlow oid (buf.extract s e) with | .ok v => go e (colIdx + 1) (acc.push v) rem | .error err => .error err
                else go e (colIdx + 1) (acc.push (decodeTextSlice buf s rawLen)) rem
              else .error "truncated postgres DataRow column payload"
          else .error "truncated postgres DataRow column length"
    go (pStart + 2) 0 (Array.mkEmpty (min numCols ((pEnd - pStart) / 4))) numCols
  else .error "truncated postgres DataRow header"

@[inline] private def sliceTrimNulEnd (buf : ByteArray) (pStart pEnd : Nat) (he : pEnd ≤ buf.size) : Nat :=
  if h : pStart < pEnd then if buf[pEnd - 1]'(by omega) == 0 then pEnd - 1 else pEnd else pEnd

private def eqSliceAscii (buf : ByteArray) (s e : Nat) (he : e ≤ buf.size) (lit : String) : Bool :=
  if hlen : e - s = lit.utf8ByteSize then
    let rec go (i : Nat) : Nat → Bool
      | 0 => true
      | rem + 1 =>
          if h : i < lit.utf8ByteSize then
            if buf[s + i]'(by omega) == lit.getUTF8Byte ⟨i⟩ h then go (i + 1) rem else false
          else true
    go 0 lit.utf8ByteSize
  else false

private def parseCommandTagSlice (buf : ByteArray) (pStart pEnd : Nat) (he : pEnd ≤ buf.size) : String :=
  let e := sliceTrimNulEnd buf pStart pEnd he
  have he' : e ≤ buf.size := by unfold e sliceTrimNulEnd; split <;> first | (split <;> omega) | omega
  if eqSliceAscii buf pStart e he' "COMMIT" then "COMMIT"
  else if eqSliceAscii buf pStart e he' "BEGIN" then "BEGIN"
  else if eqSliceAscii buf pStart e he' "SELECT 1" then "SELECT 1"
  else (String.fromUTF8? (buf.extract pStart e)).getD ""

private def parseAffectedFromTagSlice (buf : ByteArray) (pStart pEnd : Nat) (he : pEnd ≤ buf.size) : Nat :=
  let e := sliceTrimNulEnd buf pStart pEnd he
  have he' : e ≤ buf.size := by unfold e sliceTrimNulEnd; split <;> first | (split <;> omega) | omega
  let rec findLastSpace (i : Nat) (hi : i ≤ e) : Nat → Nat
    | 0 => pStart
    | rem + 1 =>
        if h : pStart < i then
          if buf[i - 1]'(by omega) == 0x20 then i else findLastSpace (i - 1) (by omega) rem
        else pStart
  let numStart := findLastSpace e (Nat.le_refl _) (e - pStart)
  if numStart >= e then 0
  else
    let p1 := parseUIntAsciiPlus1 buf numStart e 0 he' (e - numStart)
    if p1 > 0 then p1 - 1 else 0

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
@[inline] private def liftIO {α : Type} (x : IO α) : PgM α := MonadLift.monadLift (m := IO) x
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
    let rest := if p.utf8ByteSize >= 2 then String.Pos.Raw.extract p ⟨2⟩ ⟨p.utf8ByteSize⟩ else ""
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
  oids      : Array Nat
  gotDesc   : Bool
  parses    : Nat
  closes    : Nat
  lastTag   : String
  err?      : Option (Nat × String)
  txStatus  : UInt8
  completed : Nat

private inductive WireRunRes where
  | writeErr (msg : String)
  | readErr  (msg : String)
  | ok       (out : WireOutcome)

private inductive DrainRes where
  | done (out : WireOutcome) (nextBuf : ByteArray) (nextOff : Nat)
  | needMore (off stepIdx parses closes : Nat) (gotDesc : Bool) (oids : Array Nat) (rows : Array DbRow)
             (affected : Nat) (lastTag : String) (err? : Option (Nat × String)) (fuel : Nat)
  | err (msg : String)

private def drainFramesPure (buf : ByteArray) (off captureStep stepIdx parses closes : Nat) (gotDesc : Bool)
    (oids : Array Nat) (rows : Array DbRow) (affected : Nat) (lastTag : String)
    (err? : Option (Nat × String)) : Nat → DrainRes
  | 0 => .err "postgres query response exceeded frame limit"
  | fuel + 1 =>
      if h5 : off + 5 ≤ buf.size then
        let len := u32BEAt buf (off + 1) (by omega)
        if len < 4 then .err s!"invalid postgres frame length {len}"
        else if len > 64 * 1024 * 1024 then .err s!"postgres frame too large ({len} bytes)"
        else if hEnd : off + 1 + len ≤ buf.size then
          let tag := buf[off]'(by omega)
          let pStart := off + 5
          let pEnd := off + 1 + len
          match tag with
          | 0x5A =>
              let txStatus := if hp : pStart < pEnd then buf[pStart]'(by omega) else 0
              let (b1, o1) := if pEnd >= buf.size then (ByteArray.empty, 0) else (buf, pEnd)
              .done { res := { rows, affected }, oids, gotDesc, parses, closes, lastTag, err?, txStatus, completed := stepIdx } b1 o1
          | 0x31 =>
              drainFramesPure buf pEnd captureStep stepIdx (parses + 1) closes gotDesc oids rows affected lastTag err? fuel
          | 0x33 =>
              drainFramesPure buf pEnd captureStep stepIdx parses (closes + 1) gotDesc oids rows affected lastTag err? fuel
          | 0x45 =>
              let err' := err?.orElse fun _ => some (stepIdx, parseErrorResponse (buf.extract pStart pEnd))
              drainFramesPure buf pEnd captureStep stepIdx parses closes gotDesc oids rows affected lastTag err' fuel
          | 0x54 =>
              if stepIdx == captureStep then
                drainFramesPure buf pEnd captureStep stepIdx parses closes true (parseRowDescriptionSlice buf pStart pEnd) rows affected lastTag err? fuel
              else
                drainFramesPure buf pEnd captureStep stepIdx parses closes gotDesc oids rows affected lastTag err? fuel
          | 0x6E =>
              drainFramesPure buf pEnd captureStep stepIdx parses closes (gotDesc || stepIdx == captureStep) oids rows affected lastTag err? fuel
          | 0x44 =>
              if stepIdx == captureStep then
                match parseDataRowSlice oids buf pStart pEnd hEnd with
                | .ok row =>
                    let rows0 := if rows.isEmpty && pEnd < buf.size then
                      Array.mkEmpty (min 128 (max 1 ((buf.size - off) / max 1 (pEnd - off))))
                    else rows
                    drainFramesPure buf pEnd captureStep stepIdx parses closes gotDesc oids (rows0.push row) affected lastTag err? fuel
                | .error e =>
                    let err' := err?.orElse fun _ => some (stepIdx, e)
                    drainFramesPure buf pEnd captureStep stepIdx parses closes gotDesc oids rows affected lastTag err' fuel
              else
                drainFramesPure buf pEnd captureStep stepIdx parses closes gotDesc oids rows affected lastTag err? fuel
          | 0x43 =>
              let skipTag := if hn : pEnd < buf.size then let nb := buf[pEnd]'hn; nb == 0x31 || nb == 0x32 else false
              let tagStr := if skipTag then lastTag else parseCommandTagSlice buf pStart pEnd hEnd
              let aff' := if stepIdx == captureStep then parseAffectedFromTagSlice buf pStart pEnd hEnd else affected
              drainFramesPure buf pEnd captureStep (stepIdx + 1) parses closes gotDesc oids rows aff' tagStr err? fuel
          | 0x49 =>
              drainFramesPure buf pEnd captureStep (stepIdx + 1) parses closes gotDesc oids rows affected lastTag err? fuel
          | _ =>
              drainFramesPure buf pEnd captureStep stepIdx parses closes gotDesc oids rows affected lastTag err? fuel
        else .needMore off stepIdx parses closes gotDesc oids rows affected lastTag err? (fuel + 1)
      else .needMore off stepIdx parses closes gotDesc oids rows affected lastTag err? (fuel + 1)

private def collectQueryResultLoop (handle : UInt64) (buf : ByteArray) (off captureStep stepIdx parses closes : Nat)
    (gotDesc : Bool) (oids : Array Nat) (rows : Array DbRow) (affected : Nat) (lastTag : String)
    (err? : Option (Nat × String)) (frameFuel : Nat) : Nat → PgM (WireOutcome × ByteArray × Nat)
  | 0 => throw "postgres read frame fuel exceeded"
  | readFuel + 1 => do
      match drainFramesPure buf off captureStep stepIdx parses closes gotDesc oids rows affected lastTag err? frameFuel with
      | .done out b1 o1 => return (out, b1, o1)
      | .err msg => throw msg
      | .needMore o1 st1 p1 c1 gd1 oids1 rows1 aff1 tag1 err1 fRem =>
          let chunk ← liftE (Prim.outboundReadSome handle 65536)
          if chunk.isEmpty then throw "unexpected EOF from PostgreSQL server"
          else
            let nextBuf :=
              if o1 >= buf.size then chunk
              else if o1 > 0 then appendBytes (buf.extract o1 buf.size) chunk
              else appendBytes buf chunk
            collectQueryResultLoop handle nextBuf 0 captureStep st1 p1 c1 gd1 oids1 rows1 aff1 tag1 err1 fRem readFuel

def PgConnParams.poolKey (cfg : PgConnParams) : String :=
  s!"{cfg.user}:{cfg.password}@{cfg.host.toLower}:{cfg.port}/{cfg.database}?ssl={match cfg.sslMode with | .disable => "disable" | .prefer => "prefer" | .require => "require"}&ssrf={if cfg.ssrfGuard then "1" else "0"}"

private structure CachedPgUrl where
  rawUrl   : String
  cfgNoSsr : PgConnParams
  keyNoSsr : String
  cfgSsrf  : PgConnParams
  keySsrf  : String

private def pgUrlCacheMax : Nat := 128
initialize pgUrlCacheBox : Std.SharedMutex (Array CachedPgUrl) ← Std.SharedMutex.new #[]

@[inline, specialize] private def findArrIdx {α : Type} (arr : Array α) (p : α → Bool) : Option Nat :=
  let rec go (i : Nat) : Nat → Option Nat
    | 0 => none
    | rem + 1 => if h : i < arr.size then if p arr[i] then some i else go (i + 1) rem else none
  go 0 arr.size

private def findCachedPgUrl (arr : Array CachedPgUrl) (rawUrl : String) : Option CachedPgUrl :=
  (findArrIdx arr (·.rawUrl == rawUrl)).bind (arr[·]?)

private def resolvePgUrlCached (rawUrl : String) (ssrfGuard : Bool) : IO (Except String (PgConnParams × String)) := do
  let hit? ← pgUrlCacheBox.atomicallyRead (fun arr => pure (findCachedPgUrl arr rawUrl) : ReaderT (Array CachedPgUrl) IO (Option CachedPgUrl))
  if let some hit := hit? then
    return .ok (if ssrfGuard then (hit.cfgSsrf, hit.keySsrf) else (hit.cfgNoSsr, hit.keyNoSsr))
  match parsePgUrl rawUrl with
  | .error e => return .error e
  | .ok cfg0 =>
      let cfgNoSsr := { cfg0 with ssrfGuard := false }
      let cfgSsrf := { cfg0 with ssrfGuard := true }
      let entry : CachedPgUrl := { rawUrl, cfgNoSsr, keyNoSsr := cfgNoSsr.poolKey, cfgSsrf, keySsrf := cfgSsrf.poolKey }
      pgUrlCacheBox.atomically fun ref => ref.modify fun arr =>
        if (findCachedPgUrl arr rawUrl).isSome then arr
        else if arr.size >= pgUrlCacheMax then (arr.extract (pgUrlCacheMax / 2) arr.size).push entry
        else arr.push entry
      return .ok (if ssrfGuard then (entry.cfgSsrf, entry.keySsrf) else (entry.cfgNoSsr, entry.keyNoSsr))

structure PgConn where
  poolKey        : String
  handle         : UInt64
  buf            : ByteArray
  off            : Nat
  txStatus       : UInt8 := 0x49
  healthy        : Bool := true
  stmts          : PgStmtCache := {}
  closeOnRelease : Bool := false

private structure PooledPgEntry where
  handle   : UInt64
  idleAtMs : Nat
  stmts    : PgStmtCache

private def pgPoolMaxIdlePerDsn : Nat := 64
private def pgPoolIdleTimeoutMs : Nat := 60000
initialize pgPoolBox : Std.Mutex (Array (String × Array PooledPgEntry)) ← Std.Mutex.new #[]

private def closePgHandle (handle : UInt64) (sendTerm : Bool := true) : IO Unit := do
  if sendTerm then discard <| Prim.outboundWriteAll handle (encodeMsg 0x58 ByteArray.empty)
  Prim.outboundRelease handle 0

private def partitionPoolEntries (arr : Array PooledPgEntry) (nowMs : Nat) : Array PooledPgEntry × List UInt64 :=
  if (findArrIdx arr fun e => nowMs - e.idleAtMs > pgPoolIdleTimeoutMs).isNone then (arr, [])
  else
    let rec go (i : Nat) (live : Array PooledPgEntry) (ex : List UInt64) : Nat → Array PooledPgEntry × List UInt64
      | 0 => (live, ex)
      | rem + 1 =>
          if h : i < arr.size then
            let e := arr[i]
            if nowMs - e.idleAtMs ≤ pgPoolIdleTimeoutMs then go (i + 1) (live.push e) ex rem
            else go (i + 1) live (e.handle :: ex) rem
          else (live, ex)
    go 0 (Array.mkEmpty arr.size) [] arr.size

private def connectPg (cfg : PgConnParams) (key : String) : PgM PgConn := do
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
    return { poolKey := key, handle, buf := b, off := o, txStatus := 0x49, healthy := true }
  catch e => Prim.outboundRelease handle 0; throw e

private def eraseBucketSwapPop (buckets : Array (String × Array PooledPgEntry)) (idx : Nat) : Array (String × Array PooledPgEntry) :=
  let lastIdx := buckets.size - 1
  if h : idx < lastIdx then (buckets.set idx (buckets[lastIdx]'(by omega)) (by omega)).pop else buckets.pop

private def poolPop (key : String) (nowMs : Nat) : IO (Option PooledPgEntry × List UInt64) :=
  pgPoolBox.atomically fun ref => ref.modifyGet fun buckets =>
    match findArrIdx buckets (·.1 == key) with
    | none => ((none, []), buckets)
    | some idx =>
        if h : idx < buckets.size then
          let arr := buckets[idx].2
          let buckets := buckets.set idx ("", #[]) h
          let (live, ex) := partitionPoolEntries arr nowMs
          if hl : live.size > 0 then
            let entry := live[live.size - 1]
            let rest := live.pop
            let buckets' := if rest.isEmpty && buckets.size > 16 then eraseBucketSwapPop buckets idx
                            else buckets.set idx (key, rest) (by simp [buckets]; omega)
            ((some entry, ex), buckets')
          else ((none, ex), eraseBucketSwapPop buckets idx)
        else ((none, []), buckets)

private def acquirePooledLoop (cfg : PgConnParams) (key : String) (nowMs : Nat) : Nat → PgM (PgConn × Bool)
  | 0 => (·, false) <$> connectPg cfg key
  | fuel + 1 => do
      let (cand?, expired) ← poolPop key nowMs
      if !expired.isEmpty then expired.forM (closePgHandle · true)
      match cand? with
      | none => (·, false) <$> connectPg cfg key
      | some e =>
          if ← Prim.outboundIsAlive e.handle then
            return ({ poolKey := key, handle := e.handle, buf := ByteArray.empty, off := 0, txStatus := 0x49, healthy := true, stmts := e.stmts }, true)
          else closePgHandle e.handle false; acquirePooledLoop cfg key nowMs fuel

private def acquireConnWithKey (cfg : PgConnParams) (key : String) : IO (Except String (PgConn × Bool)) := do
  (acquirePooledLoop cfg key (← Prim.nowMs).toNat (pgPoolMaxIdlePerDsn + 2)).run

def acquireConn (cfg : PgConnParams) : IO (Except String (PgConn × Bool)) :=
  acquireConnWithKey cfg cfg.poolKey

def releaseConn (conn : PgConn) : IO Unit := do
  if !conn.healthy || conn.closeOnRelease || conn.txStatus != 0x49 || conn.off < conn.buf.size then
    closePgHandle conn.handle conn.healthy; return
  let nowMs := (← Prim.nowMs).toNat
  let entry : PooledPgEntry := { handle := conn.handle, idleAtMs := nowMs, stmts := conn.stmts }
  let evicted ← pgPoolBox.atomically fun ref => ref.modifyGet fun buckets =>
    match findArrIdx buckets (·.1 == conn.poolKey) with
    | none => ([], buckets.push (conn.poolKey, (Array.mkEmpty pgPoolMaxIdlePerDsn).push entry))
    | some idx =>
        if h : idx < buckets.size then
          let arr := buckets[idx].2
          let buckets := buckets.set idx ("", #[]) h
          let (live, expired) := partitionPoolEntries arr nowMs
          let (ev, kept) :=
            if hl : pgPoolMaxIdlePerDsn ≤ live.size ∧ 0 < live.size then
              (live[0].handle :: expired, live.extract 1 live.size)
            else (expired, live)
          (ev, buckets.set idx (conn.poolKey, kept.push entry) (by simp [buckets]; omega))
        else ([], buckets)
  if !evicted.isEmpty then evicted.forM (closePgHandle · true)

def clearPool : IO Unit := do
  let handles ← pgPoolBox.atomically fun ref => ref.modifyGet fun buckets =>
    (buckets.foldl (init := []) (fun acc (_, arr) => arr.foldl (init := acc) fun a e => e.handle :: a), #[])
  if !handles.isEmpty then handles.forM (closePgHandle · true)

def clearPoolKey (key : String) : IO Unit := do
  let handles ← pgPoolBox.atomically fun ref => ref.modifyGet fun buckets =>
    match findArrIdx buckets (·.1 == key) with
    | none => ([], buckets)
    | some idx =>
        if h : idx < buckets.size then
          (buckets[idx].2.foldl (init := []) (fun a e => e.handle :: a), eraseBucketSwapPop buckets idx)
        else ([], buckets)
  if !handles.isEmpty then handles.forM (closePgHandle · true)

private def applyStmtPlan (conn : PgConn) (plan : StmtPlan) (out : WireOutcome) : PgConn :=
  let initParses := if plan.initRls then 3 else 0
  let (rlsReady', badInit) :=
    if plan.initRls then if out.parses >= 3 then (true, false) else (false, true)
    else (conn.stmts.rlsReady, false)
  let (entries', nextEvict', badUser) :=
    if plan.needParse && !plan.stmtName.isEmpty then
      let userParseDone := out.parses >= initParses + 1
      let closeDone := !plan.needClose || out.closes >= 1
      if userParseDone && closeDone && (!plan.needDescribe || out.gotDesc) then
        let e : PgStmtEntry := { sql := plan.sql, name := plan.stmtName, oids := if plan.needDescribe then out.oids else #[] }
        if plan.slot < conn.stmts.entries.size then
          (conn.stmts.entries.set! plan.slot e, (plan.slot + 1) % pgStmtCacheMax, false)
        else
          (conn.stmts.entries.push e, conn.stmts.nextEvict, false)
      else if !userParseDone && (!plan.needClose || out.closes == 0) then
        (conn.stmts.entries, conn.stmts.nextEvict, false)
      else
        let cleared := if plan.needClose && out.closes >= 1 && plan.slot < conn.stmts.entries.size then
          conn.stmts.entries.set! plan.slot { sql := "", name := plan.stmtName, oids := #[] }
        else conn.stmts.entries
        (cleared, conn.stmts.nextEvict, true)
    else (conn.stmts.entries, conn.stmts.nextEvict, false)
  { conn with
      stmts := { rlsReady := rlsReady', nextEvict := nextEvict', entries := entries' },
      closeOnRelease := conn.closeOnRelease || badInit || badUser }

private def isStmtCacheErr (msg : String) : Bool :=
  Qed.Str.containsBytes msg "[26000]" || Qed.Str.containsBytes msg "[42P05]" ||
    (Qed.Str.containsBytes msg "[0A000]" && Qed.Str.containsBytes msg "cached plan")

private def runWire (conn : PgConn) (wire : ByteArray) (captureStep : Nat) (initOids : Array Nat)
    (errPfx : String) (fuel : Nat) : IO (WireRunRes × PgConn) := do
  match ← Prim.outboundWriteAll conn.handle wire with
  | .error e => return (.writeErr s!"{errPfx}: {e}", { conn with healthy := false })
  | .ok () =>
      match ← (collectQueryResultLoop conn.handle conn.buf conn.off captureStep 0 0 0 false initOids #[] 0 "" none fuel 65536).run with
      | .error e => return (.readErr e, { conn with healthy := false })
      | .ok (out, b', o') => return (.ok out, { conn with buf := b', off := o', txStatus := out.txStatus, healthy := true })

def execOnConn (conn : PgConn) (sql : String) (params : Array SqlVal) : IO (Except String (DbResult × PgConn) × PgConn) := do
  let (wire, plan) := encodeCachedExtStep conn.stmts sql params
  match ← runWire conn wire 0 plan.initOids "postgres query write failed" 65536 with
  | (.writeErr e, c') | (.readErr e, c') => return (.error e, c')
  | (.ok out, c') =>
      let c'' := applyStmtPlan c' plan out
      match out.err? with
      | some (_, e) =>
          if isStmtCacheErr e then
            clearPoolKey c''.poolKey
            return (.error e, { c'' with closeOnRelease := true })
          else return (.error e, c'')
      | none => return (.ok (out.res, c''), c'')

def execSimpleOnConnTag (conn : PgConn) (sql : String) : IO (Except String (String × PgConn) × PgConn) := do
  match ← runWire conn (encodeMsg 0x51 (pushCString ByteArray.empty sql)) 0 #[] "postgres simple query write failed" 65536 with
  | (.writeErr e, c') | (.readErr e, c') => return (.error e, c')
  | (.ok out, c') =>
      match out.err? with
      | some (_, e) => return (.error e, c')
      | none => return (.ok (out.lastTag, c'), c')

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

private def runPlannedWithRetry (cfg : PgConnParams) (poolKey : String) (initConn? : Option (PgConn × Bool))
    (buildWire : PgStmtCache → ByteArray × StmtPlan) (captureStep fuel : Nat) (isReadOnly : Bool)
    (forceFresh : Bool := false) : Nat → IO (Except String (WireOutcome × PgConn))
  | 0 => return .error "postgres query failed after retry"
  | attemptsLeft + 1 => do
      let (conn, wasReused) ← match initConn? with
        | some p => pure p
        | none =>
            if forceFresh then
              match ← (connectPg cfg poolKey).run with | .ok c => pure (c, false) | .error e => return .error e
            else
              match ← acquireConnWithKey cfg poolKey with | .ok p => pure p | .error e => return .error e
      let (wire, plan) := buildWire conn.stmts
      let usedCache := !plan.needParse || (captureStep == 2 && !plan.initRls)
      match ← runWire conn wire captureStep plan.initOids "postgres query write failed" fuel with
      | (.ok out, c') =>
          let c'' := applyStmtPlan c' plan out
          match out.err? with
          | some (_, msg) =>
              if usedCache && isStmtCacheErr msg && attemptsLeft > 0 then
                releaseConn { c'' with healthy := false }
                clearPoolKey poolKey
                runPlannedWithRetry cfg poolKey none buildWire captureStep fuel isReadOnly true attemptsLeft
              else return .ok (out, c'')
          | none => return .ok (out, c'')
      | (.writeErr e, c') =>
          releaseConn c'
          if wasReused && attemptsLeft > 0 then runPlannedWithRetry cfg poolKey none buildWire captureStep fuel isReadOnly false attemptsLeft
          else return .error e
      | (.readErr e, c') =>
          releaseConn c'
          if isReadOnly && wasReused && attemptsLeft > 0 then runPlannedWithRetry cfg poolKey none buildWire captureStep fuel isReadOnly false attemptsLeft
          else return .error e

def execParameterized (pgUrl : String) (sql : String) (params : Array SqlVal) (ssrfGuard : Bool := false)
    (isReadOnly : Bool := false) : IO (Except String DbResult) := ExceptT.run do
  let (cfg, key) ← liftE (resolvePgUrlCached pgUrl ssrfGuard)
  let (out, c') ← liftE (runPlannedWithRetry cfg key none (fun st => encodeCachedExtStep st sql params) 0 65536 isReadOnly false 2)
  releaseConn c'
  match out.err? with | some (_, e) => throw e | none => return out.res

def execParameterizedWithSession (pgUrl : String) (sql : String) (params : Array SqlVal)
    (userId principalTag : String) (ssrfGuard : Bool := false) (claimsJson : String := "{}")
    (isReadOnly : Bool := false) : IO (Except String DbResult) := ExceptT.run do
  let (cfg, key) ← liftE (resolvePgUrlCached pgUrl ssrfGuard)
  let build := fun st => encodeCachedSessionPipeline st userId principalTag claimsJson sql params true
  let (out, c') ← liftE (runPlannedWithRetry cfg key none build 2 65568 isReadOnly false 2)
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
  let build := fun st => encodeCachedSessionPipeline st userId principalTag claimsJson sql params false
  match ← runPlannedWithRetry cfg conn.poolKey (some (conn, wasReused)) build 2 65568 isReadOnly false 2 with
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

def execDdl (pgUrl : String) (ddl : String) (ssrfGuard : Bool := false) : IO (Except String Unit) :=
  ExceptT.run do
    if ddl.trimAscii.toString.isEmpty then return ()
    let (cfg, key) ← liftE (resolvePgUrlCached pgUrl ssrfGuard)
    let (conn, _) ← liftE (acquireConnWithKey cfg key)
    let (res, conn') ← execSimpleOnConn conn ddl
    releaseConn { conn' with closeOnRelease := true }
    clearPoolKey key
    discard <| liftP res

/-! ## Auto-Managed Local PostgreSQL 19 Cluster (`LocalPg`) -/

namespace LocalPg

def pgVersion : String := "19.0.0"

private def pgArchiveSpec (os arch : String) : Option (String × String) :=
  match os, arch with
  | "Linux", "x86_64" | "Linux", "amd64" =>
      some ("postgresql-19.0.0-x86_64-unknown-linux-gnu.tar.gz", "ec7044fb9e2f1126383a869e463c8028d403d161c6a4a88501f43ca64112b623")
  | "Linux", "aarch64" | "Linux", "arm64" =>
      some ("postgresql-19.0.0-aarch64-unknown-linux-gnu.tar.gz", "256ae47d0e9e0e6e22586643e10ed554b54d5679b6f401ef63d09a0fbc3368d2")
  | "Darwin", "arm64" | "Darwin", "aarch64" =>
      some ("postgresql-19.0.0-aarch64-apple-darwin.tar.gz", "3165a453906bb345f54e189f65db828a76d60e7696191afd26fca6dc73ba51a4")
  | "Darwin", "x86_64" =>
      some ("postgresql-19.0.0-x86_64-apple-darwin.tar.gz", "f255a9c1a3489b4125794c7d2221ff6d82466d5da24876a3a9655c5a596e2efd")
  | _, _ => none

private def runCmd (cmd : String) (args : Array String) : IO (Except String String) := do
  let out ← IO.Process.output { cmd, args, stdin := .null }
  if out.exitCode == 0 then return .ok out.stdout.trimAscii.toString
  else
    let err := out.stderr.trimAscii.toString
    return .error s!"{cmd} failed (exit {out.exitCode}): {if err.isEmpty then out.stdout.trimAscii.toString else err}"

private def hasPgBins (binDir : String) : IO Bool := do
  if !(← System.FilePath.pathExists ⟨s!"{binDir}/initdb"⟩) then return false
  System.FilePath.pathExists ⟨s!"{binDir}/pg_ctl"⟩

private def pgCacheRoot : IO String := do
  if let some dir ← IO.getEnv "QED_PG_CACHE_DIR" then
    let t := dir.trimAscii.toString; if !t.isEmpty then return t
  if let some home ← IO.getEnv "HOME" then
    let t := home.trimAscii.toString; if !t.isEmpty then return s!"{t}/.qed/pg"
  return "/tmp/qed-pg-cache"

private def withDownloadedTarball {α : Type} (cacheRoot tag archive url expectedSha label : String)
    (extraDir? : Option String) (body : String → String → PgM α) : PgM α := do
  let rand ← Prim.randomHex 8
  let tmpDir := s!"{cacheRoot}/.tmp-{tag}-{rand}"
  let tarPath := s!"{tmpDir}/{archive}"
  IO.FS.createDirAll ⟨extraDir?.map (s!"{tmpDir}/{·}") |>.getD tmpDir⟩
  try
    discard <| liftE (runCmd "curl" #["-fsSL", "--retry", "2", "-o", tarPath, url])
    let actualSha := Qed.Proto.encodeHex (← Prim.sha256 (← IO.FS.readBinFile ⟨tarPath⟩))
    if actualSha != expectedSha then throw s!"SHA-256 mismatch for {label}: expected {expectedSha}, got {actualSha}"
    body tmpDir tarPath
  finally
    try IO.FS.removeDirAll ⟨tmpDir⟩ catch _ => pure ()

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
  withDownloadedTarball cacheRoot "pg" archive url expectedSha archive (some "extract") fun tmpDir tarPath => do
    let extractDir := s!"{tmpDir}/extract"
    discard <| liftE (runCmd "tar" #["-xzf", tarPath, "--strip-components=1", "-C", extractDir])
    if !(← hasPgBins binDir) then try IO.FS.rename ⟨extractDir⟩ ⟨verDir⟩ catch _ => pure ()
    if ← hasPgBins binDir then return binDir
    throw s!"downloaded PostgreSQL {pgVersion} into {verDir}, but `initdb`/`pg_ctl` not found"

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
  if !(← System.FilePath.pathExists ⟨pgConfig⟩) then
    throw s!"`pg_config` not found in `{binDir}` (required to build `pgvector`)"
  let shareDir ← liftE (runCmd pgConfig #["--sharedir"])
  let libDir ← liftE (runCmd pgConfig #["--pkglibdir"])
  let controlPath : System.FilePath := ⟨s!"{shareDir}/extension/vector.control"⟩
  let hasLib ← do if ← System.FilePath.pathExists ⟨s!"{libDir}/vector.so"⟩ then pure true else System.FilePath.pathExists ⟨s!"{libDir}/vector.dylib"⟩
  if hasLib then
    if ← controlPath.pathExists then ensureControlTrusted controlPath; pgvectorEnsuredRef.set true; return ()
  let cacheRoot ← pgCacheRoot
  let archive := s!"v{pgvectorVersion}.tar.gz"
  let url := s!"https://github.com/pgvector/pgvector/archive/refs/tags/{archive}"
  withDownloadedTarball cacheRoot "pgvector" archive url pgvectorSha256 s!"pgvector v{pgvectorVersion}" none fun tmpDir tarPath => do
    let srcDir := s!"{tmpDir}/pgvector-{pgvectorVersion}"
    discard <| liftE (runCmd "tar" #["-xzf", tarPath, "-C", tmpDir])
    discard <| liftE (runCmd "make" #["-C", srcDir, s!"PG_CONFIG={pgConfig}", "OPTFLAGS=", "-j4"])
    discard <| liftE (runCmd "make" #["-C", srcDir, s!"PG_CONFIG={pgConfig}", "OPTFLAGS=", "install"])
    ensureControlTrusted controlPath
    pgvectorEnsuredRef.set true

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
    let lc := c.toLower; let n := lc.toNat
    if (97 ≤ n && n ≤ 122) || (48 ≤ n && n ≤ 57) || n == 95 then lc else '_'
  let prefixed := match cleaned.toList with
    | [] => "qed_local"
    | c :: _ => if (97 ≤ c.toNat && c.toNat ≤ 122) || c == '_' then cleaned else "qed_" ++ cleaned
  String.ofList (prefixed.toList.take 63)

def replaceUrlDatabase (baseUrl newDb : String) : String :=
  let (beforeQ, qPart) := match baseUrl.splitOn "?" with | a :: b :: _ => (a, "?" ++ b) | _ => (baseUrl, "")
  let schemePrefix := if beforeQ.startsWith "postgresql://" then "postgresql://" else if beforeQ.startsWith "postgres://" then "postgres://" else ""
  let rest := String.Pos.Raw.extract beforeQ ⟨schemePrefix.utf8ByteSize⟩ ⟨beforeQ.utf8ByteSize⟩
  let authAndHost := match rest.splitOn "/" with | a :: _ => a | [] => rest
  s!"{schemePrefix}{authAndHost}/{Qed.encodeSeg newDb}{qPart}"

private def localSuPass : String := "qed_local_su"
private def localAppUser : String := "qed_app"
private def localAppPass : String := "qed_local"
private def mkLocalUrl (user pass : String) (port : UInt16) (db : String := "postgres") : String :=
  s!"postgres://{user}:{pass}@127.0.0.1:{port}/{db}?sslmode=disable"

/-- Start (and initialize if needed) a local PostgreSQL 19 cluster with a non-superuser
    `qed_app` role (`NOSUPERUSER NOBYPASSRLS CREATEDB`) so `FORCE ROW LEVEL SECURITY`
    is genuinely enforced in local dev and tests. -/
def startCluster (dataDir : String) : IO (Except String ClusterHandle) := ExceptT.run do
  let binDir ← liftE ensurePgBinDir
  let rand ← Prim.randomHex 6
  let sockDir := s!"/tmp/qed-pg-{rand}"
  IO.FS.createDirAll ⟨sockDir⟩
  let logFile := s!"{dataDir}/qed-pg.log"
  if !(← System.FilePath.pathExists ⟨s!"{dataDir}/PG_VERSION"⟩) then
    IO.FS.createDirAll ⟨dataDir⟩
    let pwFile := s!"{sockDir}/pw"
    IO.FS.writeFile ⟨pwFile⟩ (localSuPass ++ "\n")
    try
      discard <| liftE (runCmd s!"{binDir}/initdb" #["-D", dataDir, "-U", "postgres", "--auth=scram-sha-256",
        s!"--pwfile={pwFile}", "-E", "UTF8", "--no-locale", "--no-sync"])
    finally
      try IO.FS.removeFile ⟨pwFile⟩ catch _ => pure ()
  let port ← Prim.freePort
  let pgOpts := s!"-k {sockDir} -h 127.0.0.1 -p {port} -c fsync=off -c synchronous_commit=off -c full_page_writes=off -c max_connections=100"
  if let .error e ← liftIO (runCmd s!"{binDir}/pg_ctl" #["-D", dataDir, "-l", logFile, "-w", "-t", "15", "-o", pgOpts, "start"]) then
    let logTail ← try IO.FS.readFile ⟨logFile⟩ catch _ => pure ""
    try IO.FS.removeDirAll ⟨sockDir⟩ catch _ => pure ()
    throw s!"{e}{if logTail.isEmpty then "" else "\n" ++ logTail}"
  let suUrl := mkLocalUrl "postgres" localSuPass port
  let appBaseUrl := mkLocalUrl localAppUser localAppPass port
  let ensureRoleSql :=
    s!"DO $$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_roles WHERE rolname = '{localAppUser}') THEN " ++
    s!"CREATE ROLE {localAppUser} LOGIN NOSUPERUSER NOBYPASSRLS CREATEDB NOCREATEROLE PASSWORD '{localAppPass}'; END IF; END $$;"
  if let .error e ← liftIO (execDdl suUrl ensureRoleSql) then
    discard <| liftIO (runCmd s!"{binDir}/pg_ctl" #["-D", dataDir, "-m", "immediate", "stop"])
    try IO.FS.removeDirAll ⟨sockDir⟩ catch _ => pure ()
    throw s!"failed creating local role `{localAppUser}`: {e}"
  return { binDir, dataDir, sockDir, port, suUrl, appBaseUrl }

def stopCluster (h : ClusterHandle) : IO Unit := do
  clearPool
  discard <| runCmd s!"{h.binDir}/pg_ctl" #["-D", h.dataDir, "-m", "immediate", "stop"]
  try IO.FS.removeDirAll ⟨h.sockDir⟩ catch _ => pure ()

initialize sharedBaseUrlRef : IO.Ref (Option String) ← IO.mkRef none
initialize ensuredDbsRef : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

def setSharedBaseUrl? (url? : Option String) : IO Unit := do sharedBaseUrlRef.set url?; ensuredDbsRef.set {}
def getSharedBaseUrl? : IO (Option String) := sharedBaseUrlRef.get

/-- Ensure database `dbName` exists on the PostgreSQL server identified by `appBaseUrl`,
    returning a connection URL targeting that database. -/
def ensureDatabase (appBaseUrl dbName : String) : IO (Except String String) := ExceptT.run do
  let safe := sanitizeDbName dbName
  let cacheKey := s!"{appBaseUrl}|{safe}"
  if let some cached := (← ensuredDbsRef.get)[cacheKey]? then return cached
  let checkRes ← liftE (execParameterized appBaseUrl "SELECT 1 FROM pg_database WHERE datname = $1" #[.text safe])
  if checkRes.rows.isEmpty then
    if let .error e ← liftIO (execDdl appBaseUrl s!"CREATE DATABASE \"{safe}\"") then
      if !(e.contains "42P04" || e.contains "23505" || e.contains "already exists") then
        throw s!"CREATE DATABASE \"{safe}\" failed: {e}"
  let dbUrl := replaceUrlDatabase appBaseUrl safe
  ensuredDbsRef.modify (·.insert cacheKey dbUrl)
  return dbUrl

private def ensurePersistentBaseUrl : IO (Except String String) := ExceptT.run do
  let dataDir := ".qed/pgdata"
  let portFile : System.FilePath := ⟨s!"{dataDir}/qed.port"⟩
  if ← portFile.pathExists then
    let raw ← try IO.FS.readFile portFile catch _ => pure ""
    if let some p := raw.trimAscii.toString.toNat? then
      if p > 0 && p ≤ 65535 then
        let cand := mkLocalUrl localAppUser localAppPass (UInt16.ofNat p)
        if (← liftIO (execParameterized cand "SELECT 1" #[])).isOk then
          sharedBaseUrlRef.set (some cand); return cand
  let h ← liftE (startCluster dataDir)
  IO.FS.writeFile portFile (toString h.port ++ "\n")
  sharedBaseUrlRef.set (some h.appBaseUrl)
  return h.appBaseUrl

/-- Resolve a `local` database endpoint to a live local PostgreSQL connection URL. -/
def resolveLocalUrl (dbName : String) : IO (Except String String) := ExceptT.run do
  let baseUrl ←
    if let some u ← sharedBaseUrlRef.get then pure u
    else if let some envU ← IO.getEnv "QED_LOCAL_PG_URL" then
      let t := envU.trimAscii.toString; if !t.isEmpty then pure t else liftE ensurePersistentBaseUrl
    else liftE ensurePersistentBaseUrl
  liftE (ensureDatabase baseUrl dbName)

end LocalPg

end Qed.Server.Db.PgWire
