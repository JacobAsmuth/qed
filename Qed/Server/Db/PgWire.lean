module
prelude
public import Qed.Prelude
public import Std.Data.HashMap.Basic
public import Std.Sync.Mutex
public import Qed.Server.Core
public import Qed.Server.Db.Core
public import Qed.Server.Db.Runtime
public import Qed.Server.Net
public import Qed.Server.Prim

public section

namespace Qed.Server.Db.PgWire

/-! ## Total, Verified PostgreSQL v3 Wire Protocol Codec & Pooled Client (`PgWire`) -/

def pgMaxFrameBytes : Nat := 16 * 1024 * 1024
def pgMaxAuthFrameBytes : Nat := 64 * 1024
def pgMaxResultRows : Nat := 50000
def pgMaxResultBytes : Nat := 32 * 1024 * 1024
def scramMinIters : Nat := 4096
def scramMaxIters : Nat := 100000
abbrev pushU16BE := Net.pushU16BE
abbrev pushU32BE := Net.pushU32BE
abbrev readU16BE := Net.readU16BE
abbrev readU32BE := Net.readU32BE

@[inline] private def u16BEAt (ba : ByteArray) (off : Nat) (h : off + 2 ≤ ba.size) : Nat :=
  (((ba[off]'(by omega)).toUInt32 <<< 8) ||| (ba[off + 1]'(by omega)).toUInt32).toNat
@[inline] def u32BEAtU32 (ba : ByteArray) (off : Nat) (h : off + 4 ≤ ba.size) : UInt32 :=
  ((ba[off]'(by omega)).toUInt32 <<< 24) ||| ((ba[off + 1]'(by omega)).toUInt32 <<< 16) |||
    ((ba[off + 2]'(by omega)).toUInt32 <<< 8) ||| (ba[off + 3]'(by omega)).toUInt32
@[inline] private def pushU16BEU (ba : ByteArray) (v : UInt32) : ByteArray := (ba.push (v >>> 8).toUInt8).push v.toUInt8
@[inline] private def pushU32BEU (ba : ByteArray) (v : UInt32) : ByteArray :=
  (((ba.push (v >>> 24).toUInt8).push (v >>> 16).toUInt8).push (v >>> 8).toUInt8).push v.toUInt8
@[inline] private def setU32BEU (ba : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  (((ba.set! off (v >>> 24).toUInt8).set! (off + 1) (v >>> 16).toUInt8).set! (off + 2) (v >>> 8).toUInt8).set! (off + 3) v.toUInt8
@[inline] private def appendBytes (dst src : ByteArray) : ByteArray :=
  if src.size == 0 then dst else src.copySlice 0 dst dst.size src.size false
@[inline] private def appendStrUtf8 (dst : ByteArray) (s : String) : ByteArray :=
  let n := s.utf8ByteSize
  if n == 0 then dst else if n >= 64 then appendBytes dst s.toUTF8 else
    let rec go (i : Nat) (acc : ByteArray) : Nat → ByteArray
      | 0 => acc | rem + 1 => if h : i < s.utf8ByteSize then go (i + 1) (acc.push (s.getUTF8Byte ⟨i⟩ h)) rem else acc
    go 0 dst n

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
  let f := Float.ofBits b; if f.isNaN then "NaN" else if f.isInf then (if f < 0.0 then "-Infinity" else "Infinity") else toString f
private def u64DecLenAux (n : UInt64) (acc : Nat) : Nat → Nat
  | 0 => acc | fuel + 1 => if n < 10 then acc else u64DecLenAux (n / 10) (acc + 1) fuel
@[inline] private def natDecLen (n : Nat) : Nat :=
  if n < 10 then 1 else if n < 100 then 2 else if n < 1000 then 3
  else if n < 18446744073709551615 then u64DecLenAux (UInt64.ofNat n / 1000) 4 20 else (toString n).utf8ByteSize
@[inline] private def intDecLen (i : Int) : Nat := if i < 0 then 1 + natDecLen i.natAbs else natDecLen i.toNat
private def pushU64Ascii (dst : ByteArray) (n : UInt64) : Nat → ByteArray
  | 0 => dst | fuel + 1 => if n < 10 then dst.push (48 + n.toUInt8) else (pushU64Ascii dst (n / 10) fuel).push (48 + (n % 10).toUInt8)
@[inline] private def pushNatAsciiPos (dst : ByteArray) (n : Nat) : ByteArray :=
  if n < 18446744073709551615 then pushU64Ascii dst (UInt64.ofNat n) 20 else appendStrUtf8 dst (toString n)
@[inline] private def pushIntAscii (dst : ByteArray) (i : Int) : ByteArray :=
  if i < 0 then pushNatAsciiPos (dst.push 45) i.natAbs else pushNatAsciiPos dst i.toNat
@[inline] private def hexNibble (v : UInt8) : UInt8 := if v < 10 then 48 + v else 87 + v
private def pushBytesPgHex (dst bs : ByteArray) : ByteArray :=
  let rec go (i : Nat) (acc : ByteArray) : Nat → ByteArray
    | 0 => acc | rem + 1 => if h : i < bs.size then let b := bs[i]; go (i + 1) ((acc.push (hexNibble (b >>> 4))).push (hexNibble (b &&& 0x0f))) rem else acc
  go 0 ((dst.push 0x5c).push 0x78) bs.size
private def pushCloseStmtInto (dst : ByteArray) (stmtName : String) : ByteArray :=
  pushCString ((pushU32BEU (dst.push 0x43) (UInt32.ofNat (stmtName.utf8ByteSize + 6))).push 0x53) stmtName
private def pushParseNamedInto (dst : ByteArray) (stmtName sql : String) : ByteArray :=
  ((pushCString (pushCString (pushU32BEU (dst.push 0x50) (UInt32.ofNat (stmtName.utf8ByteSize + sql.utf8ByteSize + 8))) stmtName) sql).push 0).push 0
private def pushDescribeStmtInto (dst : ByteArray) (stmtName : String) : ByteArray :=
  pushCString ((pushU32BEU (dst.push 0x44) (UInt32.ofNat (stmtName.utf8ByteSize + 6))).push 0x53) stmtName

@[inline] private def oneParamWireLen : SqlVal → Nat
  | .null => 4 | .bool _ => 5 | .int v => 4 + intDecLen v
  | .text s => 4 + s.utf8ByteSize | .bytes bs => 6 + bs.size * 2 | .float _ => 28

private def paramsWireLen (params : Array SqlVal) : Nat :=
  if h1 : params.size = 1 then oneParamWireLen params[0]
  else if h2 : params.size = 2 then oneParamWireLen params[0] + oneParamWireLen params[1]
  else
    let rec go (i acc : Nat) : Nat → Nat
      | 0 => acc | rem + 1 => if h : i < params.size then go (i + 1) (acc + oneParamWireLen params[i]) rem else acc
    go 0 0 params.size

private def pushOneParam (acc : ByteArray) : SqlVal → ByteArray
  | .null => (((acc.push 0xFF).push 0xFF).push 0xFF).push 0xFF
  | .bool b => (pushU32BEU acc 1).push (if b then 0x74 else 0x66)
  | .int v => pushIntAscii (pushU32BEU acc (UInt32.ofNat (intDecLen v))) v
  | .text s => appendStrUtf8 (pushU32BEU acc (UInt32.ofNat s.utf8ByteSize)) s
  | .bytes bs => pushBytesPgHex (pushU32BEU acc (UInt32.ofNat (2 + bs.size * 2))) bs
  | .float b => let t := floatToPgStr b; appendStrUtf8 (pushU32BEU acc (UInt32.ofNat t.utf8ByteSize)) t

private def pushParamsLoop (params : Array SqlVal) (i : Nat) (acc : ByteArray) : Nat → ByteArray
  | 0 => acc
  | rem + 1 => if h : i < params.size then pushParamsLoop params (i + 1) (pushOneParam acc params[i]) rem else acc

private def pushBindNamedInto (dst : ByteArray) (stmtName : String) (params : Array SqlVal) : ByteArray :=
  if params.isEmpty then
    let d := pushCString ((pushU32BEU (dst.push 0x42) (UInt32.ofNat (stmtName.utf8ByteSize + 12))).push 0) stmtName
    (((((d.push 0).push 0).push 0).push 0).push 0).push 0
  else
    let lenOff := dst.size + 1
    let d0 := pushU16BEU (((pushCString ((pushU32BEU (dst.push 0x42) 0).push 0) stmtName).push 0).push 0) (UInt32.ofNat params.size)
    let out := ((pushParamsLoop params 0 d0 params.size).push 0).push 0
    setU32BEU out lenOff (UInt32.ofNat (out.size - lenOff))

@[inline] private def pushNullableText (dst : ByteArray) (s : String) (sz : Nat) : ByteArray :=
  if sz == 0 then (((dst.push 0xFF).push 0xFF).push 0xFF).push 0xFF
  else appendStrUtf8 (pushU32BEU dst (UInt32.ofNat sz)) s

private def pushBind3TextsNamedInto (dst : ByteArray) (stmtName a b c : String) : ByteArray :=
  let payloadSz := 20 + stmtName.utf8ByteSize + a.utf8ByteSize + b.utf8ByteSize + c.utf8ByteSize
  let d := ((((pushCString ((pushU32BEU (dst.push 0x42) (UInt32.ofNat (payloadSz + 4))).push 0) stmtName).push 0).push 0).push 0).push 3
  let d := pushNullableText d a a.utf8ByteSize
  let d := appendStrUtf8 (pushU32BEU d (UInt32.ofNat b.utf8ByteSize)) b
  let d := appendStrUtf8 (pushU32BEU d (UInt32.ofNat c.utf8ByteSize)) c
  (d.push 0).push 0

private def describePortalBytes : ByteArray := encodeMsg 0x44 (pushCString (ByteArray.empty.push 0x50) "")
private def executePortalBytes : ByteArray := encodeMsg 0x45 (pushU32BE (pushCString ByteArray.empty "") 0)
private def describeExecuteBytes : ByteArray := describePortalBytes ++ executePortalBytes
private def syncBytes : ByteArray := encodeMsg 0x53 ByteArray.empty
private def pgStmtTimeoutSql : String := "SELECT set_config('statement_timeout', '30000', true)"
private def rlsSetConfigSql : String :=
  "SELECT set_config('qed.user_id', $1, true), set_config('qed.principal', $2, true), set_config('qed.claims', $3, true), set_config('statement_timeout', '30000', true)"

def encodeExtStep (sql : String) (params : Array SqlVal) (withDescribe : Bool) (withSync : Bool := false) : ByteArray :=
  let tail := if withDescribe then describeExecuteBytes else executePortalBytes
  let out := ByteArray.emptyWithCapacity (sql.utf8ByteSize + 24 + params.size * 24 + tail.size + if withSync then syncBytes.size else 0)
  let out := appendBytes (pushBindNamedInto (pushParseNamedInto out "" sql) "" params) tail
  if withSync then appendBytes out syncBytes else out

private def beginAndRlsParseBytes : ByteArray := pushParseNamedInto (encodeExtStep "BEGIN" #[] false) "" rlsSetConfigSql
private def beginRoAndRlsParseBytes : ByteArray := pushParseNamedInto (encodeExtStep "BEGIN TRANSACTION READ ONLY" #[] false) "" rlsSetConfigSql
private def commitSyncBytes : ByteArray := encodeExtStep "COMMIT" #[] false true

def encodeSessionPipeline (userId principalTag claimsJson sql : String) (params : Array SqlVal) (withCommit : Bool) (isReadOnly : Bool := false) : ByteArray :=
  let headBytes := if withCommit && isReadOnly then beginRoAndRlsParseBytes else beginAndRlsParseBytes
  let rlsBindSz := 25 + userId.utf8ByteSize + principalTag.utf8ByteSize + claimsJson.utf8ByteSize
  let tailBytes := if withCommit then commitSyncBytes else syncBytes
  let out := ByteArray.emptyWithCapacity (headBytes.size + rlsBindSz + executePortalBytes.size +
    sql.utf8ByteSize + 24 + params.size * 24 + describeExecuteBytes.size + tailBytes.size)
  let out := appendBytes (pushBind3TextsNamedInto (appendBytes out headBytes) "" userId principalTag claimsJson) executePortalBytes
  appendBytes (appendBytes (pushBindNamedInto (pushParseNamedInto out "" sql) "" params) describeExecuteBytes) tailBytes

/-! ### Per-Connection Prepared Statement Cache & Pre-Encoded Wire Templates -/

private def pgStmtCacheMax : Nat := 64
private def pgStmtMaxSqlBytes : Nat := 4096
private def pgStmtNames : Array String := (Array.range pgStmtCacheMax).map fun i => s!"s{i}"

private def rlsInitParsesBytes : ByteArray :=
  let b := pushParseNamedInto (pushParseNamedInto (pushParseNamedInto ByteArray.empty "q_b" "BEGIN") "q_br" "BEGIN TRANSACTION READ ONLY") "q_r" rlsSetConfigSql
  pushParseNamedInto (pushParseNamedInto b "q_to" pgStmtTimeoutSql) "q_c" "COMMIT"
private def beginBindExecBytes : ByteArray := appendBytes (pushBindNamedInto ByteArray.empty "q_b" #[]) executePortalBytes
private def beginRoBindExecBytes : ByteArray := appendBytes (pushBindNamedInto ByteArray.empty "q_br" #[]) executePortalBytes
private def beginRoAndToExecBytes : ByteArray := appendBytes (appendBytes beginRoBindExecBytes (pushBindNamedInto ByteArray.empty "q_to" #[])) executePortalBytes
private def commitBindExecSyncBytes : ByteArray := appendBytes (appendBytes (pushBindNamedInto ByteArray.empty "q_c" #[]) executePortalBytes) syncBytes
private def beginQrLenOff : Nat := beginBindExecBytes.size + 1
private def beginRoQrLenOff : Nat := beginRoBindExecBytes.size + 1
private def mkBeginAndQrHead (head : ByteArray) : ByteArray :=
  ((((pushCString ((pushU32BEU (head.push 0x42) 0).push 0) "q_r").push 0).push 0).push 0).push 3
private def beginAndQrBindHeadBytes : ByteArray := mkBeginAndQrHead beginBindExecBytes
private def beginRoAndQrBindHeadBytes : ByteArray := mkBeginAndQrHead beginRoBindExecBytes
/-- Pre-encoded `resultFmt=0 + Exec("")`. -/
private def bindTrailExecBytes : ByteArray := appendBytes (ByteArray.mk #[0, 0]) executePortalBytes
/-- Pre-encoded `claims="{}" + resultFmt=0 + Exec("")` for the common empty-claims RLS case. -/
private def rlsEmptyClaimsExecBytes : ByteArray := appendBytes (ByteArray.mk #[0, 0, 0, 2, 0x7b, 0x7d, 0, 0]) executePortalBytes
/-- Pre-encoded `resultFmt=0 + Exec("") + Sync` and `resultFmt=0 + Exec("") + Bind(q_c) + Exec(q_c) + Sync`. -/
private def bindTrailExecSyncBytes : ByteArray := appendBytes bindTrailExecBytes syncBytes
private def bindTrailExecCommitSyncBytes : ByteArray := appendBytes bindTrailExecBytes commitBindExecSyncBytes
private def execSyncExtraLen : Nat := executePortalBytes.size + syncBytes.size
private def execCommitSyncExtraLen : Nat := executePortalBytes.size + commitBindExecSyncBytes.size
private def pgStmtBindHeads : Array ByteArray :=
  pgStmtNames.map fun nm => ((pushCString ((pushU32BEU (ByteArray.empty.push 0x42) 0).push 0) nm).push 0).push 0
private def pgStmtBind1Heads : Array ByteArray := pgStmtBindHeads.map fun h => (h.push 0).push 1
private def pgStmtBind2Heads : Array ByteArray := pgStmtBindHeads.map fun h => (h.push 0).push 2
private def pgStmtZeroSync : Array ByteArray :=
  pgStmtNames.map fun nm => appendBytes (appendBytes (pushBindNamedInto ByteArray.empty nm #[]) executePortalBytes) syncBytes
private def pgStmtZeroCommitSync : Array ByteArray :=
  pgStmtNames.map fun nm => appendBytes (appendBytes (pushBindNamedInto ByteArray.empty nm #[]) executePortalBytes) commitBindExecSyncBytes

structure PgStmtEntry where (sql name : String) (slot : Nat) (colKinds : ByteArray)
structure PgStmtCache where (rlsReady : Bool := false) (nextEvict : Nat := 0) (entries : Array PgStmtEntry := #[])
private structure StmtMiss where (initRls : Bool) (sql stmtName : String) (slot : Nat) (needClose needParse needDescribe : Bool)

private def sqlMayReturnRows (sql : String) : Bool :=
  !((sql.startsWith "INSERT " || sql.startsWith "UPDATE " || sql.startsWith "DELETE ") &&
    !Qed.Str.containsBytes sql "RETURNING" && !Qed.Str.containsBytes sql "returning" && !Qed.Str.containsBytes sql "Returning")

@[inline, specialize] private def findArrIdx0 {α : Type} (arr : Array α) (p : α → Bool) : Option Nat :=
  if h0 : 0 < arr.size then
    if p arr[0] then some 0
    else
      let rec go (i : Nat) : Nat → Option Nat
        | 0 => none | rem + 1 => if h : i < arr.size then if p arr[i] then some i else go (i + 1) rem else none
      go 1 (arr.size - 1)
  else none

private def findStmtEntry (entries : Array PgStmtEntry) (sql : String) : Option PgStmtEntry :=
  (findArrIdx0 entries (·.sql == sql)).bind (entries[·]?)

@[inline] private def pushFastBindExecTail (dst : ByteArray) (slot : Nat) (params : Array SqlVal) (withCommit : Bool) : ByteArray :=
  if params.isEmpty then
    appendBytes dst (if withCommit then pgStmtZeroCommitSync.getD slot ByteArray.empty else pgStmtZeroSync.getD slot ByteArray.empty)
  else
    let lenOff := dst.size + 1
    let d1 :=
      if h1 : params.size = 1 then pushOneParam (appendBytes dst (pgStmtBind1Heads.getD slot ByteArray.empty)) params[0]
      else if h2 : params.size = 2 then pushOneParam (pushOneParam (appendBytes dst (pgStmtBind2Heads.getD slot ByteArray.empty)) params[0]) params[1]
      else pushParamsLoop params 0 (pushU16BEU (appendBytes dst (pgStmtBindHeads.getD slot ByteArray.empty)) (UInt32.ofNat params.size)) params.size
    let out := appendBytes d1 (if withCommit then bindTrailExecCommitSyncBytes else bindTrailExecSyncBytes)
    setU32BEU out lenOff (UInt32.ofNat (out.size - lenOff - if withCommit then execCommitSyncExtraLen else execSyncExtraLen))

@[noinline] private def mkMissPlan (cache : PgStmtCache) (sql : String) (initRls : Bool) : StmtMiss :=
  let needDescribe := sqlMayReturnRows sql
  if sql.utf8ByteSize == 0 || sql.utf8ByteSize > pgStmtMaxSqlBytes then
    { initRls, sql, stmtName := "", slot := 0, needClose := false, needParse := true, needDescribe }
  else if cache.entries.size < pgStmtCacheMax then
    let slot := cache.entries.size; { initRls, sql, stmtName := pgStmtNames.getD slot "", slot, needClose := false, needParse := true, needDescribe }
  else
    let slot := cache.nextEvict % pgStmtCacheMax; { initRls, sql, stmtName := pgStmtNames.getD slot "", slot, needClose := true, needParse := true, needDescribe }

@[noinline] private def pushMissStepAndTail (dst : ByteArray) (m : StmtMiss) (params : Array SqlVal) (withCommit : Bool) : ByteArray :=
  let d := if m.needClose then pushCloseStmtInto dst m.stmtName else dst
  let d := if m.needParse then pushParseNamedInto d m.stmtName m.sql else d
  let d := if m.needDescribe then pushDescribeStmtInto d m.stmtName else d
  appendBytes (appendBytes (pushBindNamedInto d m.stmtName params) executePortalBytes) (if withCommit then commitBindExecSyncBytes else syncBytes)

@[inline] private def pushRlsHeader (dst : ByteArray) (initRls readOnly : Bool) (userId principalTag claimsJson : String) (uSz pSz cSz : Nat) : ByteArray :=
  let d := if initRls then appendBytes dst rlsInitParsesBytes else dst
  let (headBytes, lenOff) := if readOnly then (beginRoAndQrBindHeadBytes, beginRoQrLenOff) else (beginAndQrBindHeadBytes, beginQrLenOff)
  let qrLenOff := d.size + lenOff
  let d := setU32BEU (appendBytes d headBytes) qrLenOff (UInt32.ofNat (27 + uSz + pSz + cSz))
  let d := pushNullableText d userId uSz
  let d := appendStrUtf8 (pushU32BEU d (UInt32.ofNat pSz)) principalTag
  if claimsJson == "{}" then appendBytes d rlsEmptyClaimsExecBytes
  else appendBytes (appendStrUtf8 (pushU32BEU d (UInt32.ofNat cSz)) claimsJson) bindTrailExecBytes

private def finishCachedPipeline (cache : PgStmtCache) (sql : String) (params : Array SqlVal)
    (initRls withCommit : Bool) (headSz : Nat) (mkHead : Nat → ByteArray) : ByteArray × ByteArray × Option StmtMiss :=
  let pLen := paramsWireLen params; let tailExtra := if withCommit then execCommitSyncExtraLen else execSyncExtraLen
  match findStmtEntry cache.entries sql with
  | some e =>
      let miss? := if initRls then some { initRls := true, sql, stmtName := e.name, slot := e.slot, needClose := false, needParse := false, needDescribe := false } else none
      (pushFastBindExecTail (mkHead (headSz + 20 + pLen + tailExtra)) e.slot params withCommit, e.colKinds, miss?)
  | none =>
      let m := mkMissPlan cache sql initRls
      (pushMissStepAndTail (mkHead (headSz + sql.utf8ByteSize + 40 + pLen + tailExtra)) m params withCommit, ByteArray.empty, some m)

private def encodeCachedExtStep (cache : PgStmtCache) (sql : String) (params : Array SqlVal) : ByteArray × ByteArray × Option StmtMiss :=
  finishCachedPipeline cache sql params false false 0 ByteArray.emptyWithCapacity

private def encodeCachedReadOnlyPipeline (cache : PgStmtCache) (sql : String) (params : Array SqlVal) : ByteArray × ByteArray × Option StmtMiss :=
  let initRls := !cache.rlsReady
  finishCachedPipeline cache sql params initRls true ((if initRls then rlsInitParsesBytes.size else 0) + beginRoAndToExecBytes.size) fun cap =>
    appendBytes (if initRls then appendBytes (ByteArray.emptyWithCapacity cap) rlsInitParsesBytes else ByteArray.emptyWithCapacity cap) beginRoAndToExecBytes

private def encodeCachedSessionPipeline (cache : PgStmtCache) (userId principalTag claimsJson sql : String)
    (params : Array SqlVal) (withCommit : Bool) (isReadOnly : Bool := false) : ByteArray × ByteArray × Option StmtMiss :=
  let initRls := !cache.rlsReady; let uSz := userId.utf8ByteSize; let pSz := principalTag.utf8ByteSize; let cSz := claimsJson.utf8ByteSize
  let rlsHeadSz := (if initRls then rlsInitParsesBytes.size else 0) + beginRoAndQrBindHeadBytes.size + uSz + pSz + cSz + 24
  finishCachedPipeline cache sql params initRls withCommit rlsHeadSz fun cap =>
    pushRlsHeader (ByteArray.emptyWithCapacity cap) initRls (withCommit && isReadOnly) userId principalTag claimsJson uSz pSz cSz

/-! ### Backend Message Framing & Fast Column-Kind Decoding -/

structure PgFrame where (tag : UInt8) (payload : ByteArray)
inductive DecodeFrameRes where | needMore | frame (f : PgFrame) (nextOff : Nat) | err (msg : String)

def decodeFrame (buf : ByteArray) (off : Nat) : DecodeFrameRes :=
  if h : off + 5 ≤ buf.size then
    let len := (u32BEAtU32 buf (off + 1) (by omega)).toNat
    if len < 4 then .err s!"invalid postgres frame length {len}"
    else if len > pgMaxFrameBytes then .err s!"postgres frame too large ({len} bytes)"
    else if off + 1 + len ≤ buf.size then .frame { tag := buf[off]'(by omega), payload := buf.extract (off + 5) (off + 1 + len) } (off + 1 + len)
    else .needMore
  else .needMore

private def findZeroByteInRange (ba : ByteArray) (i hi : Nat) : Nat :=
  let lim := min hi ba.size
  let rec go (k : Nat) : Nat → Nat
    | 0 => lim
    | rem + 1 => if h : k < lim then if ba[k]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)) == 0 then k else go (k + 1) rem else lim
  go i (lim - i)

def parseErrorResponse (payload : ByteArray) : String :=
  let finish (msg? sqlstate? : Option String) : String := match sqlstate?, msg? with
    | some c, some m => s!"[{c}] {m}" | none, some m => m | some c, none => s!"postgres error [{c}]" | none, none => "postgres error"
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

@[inline] private def oidToColKind (oid : UInt32) : UInt8 :=
  if oid == 25 then 0 else if oid == 20 || oid == 23 || oid == 21 then 1 else if oid == 16 then 2 else if oid == 17 then 3 else if oid == 700 || oid == 701 then 4 else 0

private def parseRowDescriptionSlice (buf : ByteArray) (pStart pEnd : Nat) : ByteArray :=
  let lim := min pEnd buf.size
  if h2 : pStart + 2 ≤ lim then
    let numCols := u16BEAt buf pStart (by omega)
    let rec go (off : Nat) (acc : ByteArray) : Nat → ByteArray
      | 0 => acc | n + 1 => if off >= lim then acc else
          let afterName := min (findZeroByteInRange buf off lim + 1) lim
          let kind : UInt8 := if h10 : afterName + 10 ≤ lim then oidToColKind (u32BEAtU32 buf (afterName + 6) (by omega)) else 0
          go (afterName + 18) (acc.push kind) n
    go (pStart + 2) (ByteArray.emptyWithCapacity (min numCols ((lim - pStart) / 19))) numCols
  else ByteArray.empty

private def decodePgCellSlow (kind : UInt8) (raw : ByteArray) : Except String SqlVal :=
  match String.fromUTF8? raw with
  | none => .ok (.bytes raw)
  | some s =>
      if kind == 2 then .ok (.bool (s == "t" || s == "true" || s == "1"))
      else if kind == 1 then (s.toInt?).elim (.error s!"postgres invalid int cell: {s}") (.ok ∘ .int)
      else if kind == 4 then
        let sl := s.toLower
        if sl == "nan" then .ok (.float 0x7ff8000000000000)
        else if sl == "infinity" || sl == "+infinity" || sl == "inf" || sl == "+inf" then .ok (.float 0x7ff0000000000000)
        else if sl == "-infinity" || sl == "-inf" then .ok (.float 0xfff0000000000000)
        else (Qed.Str.parseFloat? s).elim (.error s!"postgres invalid float cell: {s}") (.ok ∘ SqlVal.ofFloat)
      else if kind == 3 then if s.startsWith "\\x" then (decodeSqlHex s).map .bytes else .ok (.bytes raw)
      else .ok (.text s)

private def parseUInt64Ascii (buf : ByteArray) (i e : Nat) (acc : UInt64) (he : e ≤ buf.size) : Nat → UInt64
  | 0 => acc | rem + 1 => if h : i < e then
      let b := buf[i]'(Nat.lt_of_lt_of_le h he)
      if 48 ≤ b && b ≤ 57 then parseUInt64Ascii buf (i + 1) e (acc * 10 + (b - 48).toUInt64) he rem else 0xFFFFFFFFFFFFFFFF
    else acc

@[inline] private def hexValByte (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48) else if 97 ≤ b && b ≤ 102 then some (b - 87) else if 65 ≤ b && b ≤ 70 then some (b - 55) else none

private def decodeHexSlice (buf : ByteArray) (s e : Nat) (he : e ≤ buf.size) : Option ByteArray :=
  let len := e - s; if len % 2 != 0 then none else
    let rec go (i : Nat) (out : ByteArray) : Nat → Option ByteArray
      | 0 => some out | rem + 1 => if h : i + 1 < e then
          match hexValByte (buf[i]'(by omega)), hexValByte (buf[i + 1]'(by omega)) with
          | some hi, some lo => go (i + 2) (out.push ((hi <<< 4) ||| lo)) rem | _, _ => none
        else some out
    go s (ByteArray.emptyWithCapacity (len / 2)) (len / 2)

@[inline] private def decodeTextSlice (buf : ByteArray) (s rawLen : Nat) : SqlVal :=
  if rawLen == 0 then .text "" else
    let raw := buf.copySlice s (ByteArray.emptyWithCapacity (rawLen + 1)) 0 rawLen false
    match String.fromUTF8? raw with | some str => .text str | none => .bytes raw

private def parseDataRowFast (colKinds : ByteArray) (buf : ByteArray) (pStart pEnd : Nat) (he : pEnd ≤ buf.size) : DbRow :=
  if h2 : pStart + 2 ≤ pEnd then
    let numCols := u16BEAt buf pStart (by omega); if numCols == 0 then #[] else
      let rec go (off colIdx : Nat) (acc : Array SqlVal) : Nat → DbRow
        | 0 => acc | rem + 1 => if h4 : off + 4 ≤ pEnd then
            let rawLenU := u32BEAtU32 buf off (by omega)
            if rawLenU >= 0x80000000 then go (off + 4) (colIdx + 1) (acc.push .null) rem else
              let rawLen := rawLenU.toNat; let s := off + 4; let e := s + rawLen
              if hc : e ≤ pEnd then
                have he' : e ≤ buf.size := Nat.le_trans hc he
                let kind : UInt8 := if hk : colIdx < colKinds.size then colKinds[colIdx] else 0
                if kind == 0 then go e (colIdx + 1) (acc.push (decodeTextSlice buf s rawLen)) rem
                else if kind == 1 then if hs : s < e then
                    let b0 := buf[s]'(Nat.lt_of_lt_of_le hs he')
                    if 48 ≤ b0 && b0 ≤ 57 then
                      if s + 1 == e then go e (colIdx + 1) (acc.push (.int (Int.ofNat (b0 - 48).toNat))) rem
                      else if e - s ≤ 18 then let v := parseUInt64Ascii buf (s + 1) e (b0 - 48).toUInt64 he' (e - s - 1); if v != 0xFFFFFFFFFFFFFFFF then go e (colIdx + 1) (acc.push (.int (Int.ofNat v.toNat))) rem else #[]
                      else #[]
                    else if b0 == 45 then let dLen := e - s - 1; if dLen > 0 && dLen ≤ 18 then let v := parseUInt64Ascii buf (s + 1) e 0 he' dLen; if v != 0xFFFFFFFFFFFFFFFF then go e (colIdx + 1) (acc.push (.int (Int.negOfNat v.toNat))) rem else #[] else #[]
                    else #[]
                  else #[]
                else if kind == 2 then if h1 : rawLen = 1 then
                    let b := buf[s]'(by omega)
                    if b == 0x74 || b == 0x31 then go e (colIdx + 1) (acc.push (.bool true)) rem else if b == 0x66 || b == 0x30 then go e (colIdx + 1) (acc.push (.bool false)) rem else #[]
                  else #[]
                else if kind == 3 then
                  if h2b : s + 2 ≤ e then
                    if buf[s]'(by omega) == 0x5c && buf[s + 1]'(by omega) == 0x78 then
                      match decodeHexSlice buf (s + 2) e he' with | some bs => go e (colIdx + 1) (acc.push (.bytes bs)) rem | none => #[]
                    else go e (colIdx + 1) (acc.push (.bytes (buf.extract s e))) rem
                  else go e (colIdx + 1) (acc.push (.bytes (buf.extract s e))) rem
                else #[]
              else #[]
          else #[]
      go (pStart + 2) 0 (Array.mkEmpty (min numCols ((pEnd - pStart) / 4))) numCols
  else #[]

private def parseDataRowSlow (colKinds : ByteArray) (buf : ByteArray) (pStart pEnd : Nat) (he : pEnd ≤ buf.size) : Except String DbRow :=
  if h2 : pStart + 2 ≤ pEnd then
    let numCols := u16BEAt buf pStart (by omega)
    let rec go (off colIdx : Nat) (acc : Array SqlVal) : Nat → Except String DbRow
      | 0 => .ok acc | rem + 1 => if h4 : off + 4 ≤ pEnd then
          let rawLenU := u32BEAtU32 buf off (by omega)
          if rawLenU >= 0x80000000 then go (off + 4) (colIdx + 1) (acc.push .null) rem else
            let s := off + 4; let e := s + rawLenU.toNat
            if hc : e ≤ pEnd then match decodePgCellSlow (if hk : colIdx < colKinds.size then colKinds[colIdx] else 0) (buf.extract s e) with
              | .ok v => go e (colIdx + 1) (acc.push v) rem | .error err => .error err
            else .error "truncated postgres DataRow column payload"
        else .error "truncated postgres DataRow column length"
    go (pStart + 2) 0 (Array.mkEmpty (min numCols ((pEnd - pStart) / 4))) numCols
  else .error "truncated postgres DataRow header"

@[inline] private def sliceTrimNulEnd (buf : ByteArray) (pStart pEnd : Nat) (he : pEnd ≤ buf.size) : Nat :=
  if h : pStart < pEnd then if buf[pEnd - 1]'(by omega) == 0 then pEnd - 1 else pEnd else pEnd

private def parseCommandTagSlice (buf : ByteArray) (pStart pEnd : Nat) (he : pEnd ≤ buf.size) : String :=
  let e := sliceTrimNulEnd buf pStart pEnd he; let n := e - pStart
  have he' : e ≤ buf.size := by unfold e sliceTrimNulEnd; split <;> first | (split <;> omega) | omega
  if h6 : n = 6 then if u32BEAtU32 buf pStart (by omega) == 0x434F4D4D && u16BEAt buf (pStart + 4) (by omega) == 0x4954 then "COMMIT" else (String.fromUTF8? (buf.extract pStart e)).getD ""
  else if h5 : n = 5 then if u32BEAtU32 buf pStart (by omega) == 0x42454749 && buf[pStart + 4]'(by omega) == 0x4E then "BEGIN" else (String.fromUTF8? (buf.extract pStart e)).getD ""
  else if h8 : n = 8 then if u32BEAtU32 buf pStart (by omega) == 0x53454C45 && u32BEAtU32 buf (pStart + 4) (by omega) == 0x43542031 then "SELECT 1" else (String.fromUTF8? (buf.extract pStart e)).getD ""
  else (String.fromUTF8? (buf.extract pStart e)).getD ""

private def parseAffectedFromTagSlice (buf : ByteArray) (pStart pEnd : Nat) (he : pEnd ≤ buf.size) : Nat :=
  let e := sliceTrimNulEnd buf pStart pEnd he
  have he' : e ≤ buf.size := by unfold e sliceTrimNulEnd; split <;> first | (split <;> omega) | omega
  let rec findLastSpace (i : Nat) (hi : i ≤ e) : Nat → Nat
    | 0 => pStart | rem + 1 => if h : pStart < i then if buf[i - 1]'(by omega) == 0x20 then i else findLastSpace (i - 1) (by omega) rem else pStart
  let numStart := findLastSpace e (Nat.le_refl _) (e - pStart)
  if numStart >= e then 0 else let dLen := e - numStart
    if dLen ≤ 18 then let v := parseUInt64Ascii buf numStart e 0 he' dLen; if v != 0xFFFFFFFFFFFFFFFF then v.toNat else 0
    else ((String.fromUTF8? (buf.extract numStart e)).bind String.toNat?).getD 0

/-! ### `postgres://` URL Parser & SCRAM-SHA-256 Auth -/

def isLoopbackHost (host : String) : Bool :=
  let h := host.toLower; h == "localhost" || h == "127.0.0.1" || h == "::1" || h == "[::1]"

private def hasNulByte (s : String) : Bool := s.toUTF8.data.any (· == 0)

inductive PgSslMode where | disable | prefer | require | verifyCa | verifyFull deriving Inhabited, BEq
def PgSslMode.toVerifyMode : PgSslMode → UInt8 | .verifyFull => 0 | .verifyCa => 1 | _ => 2
def PgSslMode.requiresTls : PgSslMode → Bool | .require | .verifyCa | .verifyFull => true | _ => false

structure PgConnParams where
  (user : String := "postgres") (password : String := "") (host : String := "127.0.0.1") (port : UInt16 := 5432)
  (database : String := "postgres") (sslMode : PgSslMode := .prefer) (ssrfGuard : Bool := false)
  (connectTimeoutMs : Nat := 10000) (ioTimeoutMs : Nat := 30000)
deriving Inhabited

def parsePgUrl (rawUrl : String) : Except String PgConnParams := do
  let split2 (s sep : String) : String × Option String := match s.splitOn sep with | a :: b :: _ => (a, some b) | _ => (s, none)
  let rest ←
    if rawUrl.startsWith "postgresql://" then .ok (String.Pos.Raw.extract rawUrl ⟨13⟩ ⟨rawUrl.utf8ByteSize⟩)
    else if rawUrl.startsWith "postgres://" then .ok (String.Pos.Raw.extract rawUrl ⟨11⟩ ⟨rawUrl.utf8ByteSize⟩)
    else .error "PostgreSQL URL must start with `postgres://` or `postgresql://`"
  let (beforeQ, queryOpt) := split2 rest "?"; let (authAndHost, dbOpt) := split2 beforeQ "/"
  let (userInfo?, hostPort) := match authAndHost.splitOn "@" with
    | [hp] => (none, hp) | xs => (some ("@".intercalate xs.dropLast), xs.getLastD "")
  let (user, password) := match userInfo? with
    | none => ("postgres", "") | some ui => let (u, p?) := split2 ui ":"; (Qed.decodeSeg u, (p?.map Qed.decodeSeg).getD "")
  let (host, _, port) ← Net.parseHostPort hostPort hostPort 5432
  if host.isEmpty then throw "PostgreSQL URL missing host"
  let defaultSsl : PgSslMode := if isLoopbackHost host then .prefer else .require
  let (sslMode, connectTimeoutMs) ← (queryOpt.getD "").splitOn "&" |>.foldlM (init := (defaultSsl, (10000 : Nat))) fun (sm, cto) kv =>
    if kv.isEmpty then .ok (sm, cto)
    else match kv.splitOn "=" with
      | [k, v] =>
          let kl := k.toLower; let vl := v.toLower
          if kl == "sslmode" then match vl with
            | "disable" => .ok (.disable, cto) | "prefer" => .ok (.prefer, cto) | "require" => .ok (.require, cto)
            | "verify-ca" => .ok (.verifyCa, cto) | "verify-full" => .ok (.verifyFull, cto)
            | _ => .error s!"unsupported PostgreSQL sslmode `{v}`"
          else if kl == "connect_timeout" then match vl.toNat? with
            | some secs => .ok (sm, max 1 (min 60 secs) * 1000)
            | none => .error s!"invalid PostgreSQL connect_timeout `{v}`"
          else .ok (sm, cto)
      | _ => .ok (sm, cto)
  let user' := if user.isEmpty then "postgres" else user
  let db' := let d := dbOpt.getD "postgres"; if d.isEmpty then "postgres" else Qed.decodeSeg d
  if hasNulByte user' || hasNulByte password || hasNulByte host || hasNulByte db' then throw "PostgreSQL URL contains NUL byte"
  .ok { user := user', password, host, port, database := db', sslMode, connectTimeoutMs }

private def xorBytes (a b : ByteArray) : ByteArray := ByteArray.mk <| (Array.range (min a.size b.size)).map fun i => a.get! i ^^^ b.get! i

private def scramStepFirst (st : Except String (Option String × Option String × Option Nat)) (p : String) :
    Except String (Option String × Option String × Option Nat) := do
  let (r?, s?, i?) ← st
  let rest := if p.utf8ByteSize >= 2 then String.Pos.Raw.extract p ⟨2⟩ ⟨p.utf8ByteSize⟩ else ""
  if p.startsWith "r=" then if r?.isSome || rest.isEmpty then .error "invalid SCRAM-SHA-256 nonce" else .ok (some rest, s?, i?)
  else if p.startsWith "s=" then if s?.isSome || rest.isEmpty then .error "invalid SCRAM-SHA-256 salt" else .ok (r?, some rest, i?)
  else if p.startsWith "i=" then
    if i?.isSome then .error "duplicate SCRAM-SHA-256 iteration count"
    else match rest.toNat? with | some it => .ok (r?, s?, some it) | none => .error "invalid SCRAM-SHA-256 iteration count"
  else if p.startsWith "m=" then .error "unsupported SCRAM-SHA-256 mandatory extension"
  else .ok (r?, s?, i?)

def parseScramServerFirst (s : String) : Except String (String × ByteArray × Nat) := do
  let (r?, s?, i?) ← (s.splitOn ",").foldl scramStepFirst (.ok (none, none, none))
  match r?, s?, i? with
  | some r, some sb, some it =>
      if it < scramMinIters || it > scramMaxIters then .error s!"SCRAM-SHA-256 iteration count {it} out of allowed range [{scramMinIters}, {scramMaxIters}]"
      else match Qed.Base64.decode sb with
        | .ok salt => if salt.isEmpty then .error "empty SCRAM-SHA-256 salt" else .ok (r, salt, it)
        | .error _ => .error "invalid base64 in SCRAM-SHA-256 salt"
  | _, _, _ => .error "invalid SCRAM-SHA-256 server-first-message"

def parseScramServerFinal (s : String) : Except String ByteArray :=
  let (v?, e?) := (s.splitOn ",").foldl (init := (none, none)) fun (v?, e?) p =>
    let rest := if p.utf8ByteSize >= 2 then String.Pos.Raw.extract p ⟨2⟩ ⟨p.utf8ByteSize⟩ else ""
    if p.startsWith "v=" && v?.isNone then (some rest, e?) else if p.startsWith "e=" && e?.isNone then (v?, some rest) else (v?, e?)
  match e?, v? with
  | some err, _ => .error s!"SCRAM-SHA-256 server error: {err}"
  | none, some vb =>
      if vb.isEmpty then .error "empty SCRAM-SHA-256 server signature"
      else match Qed.Base64.decode vb with
        | .ok sig => if sig.isEmpty then .error "empty SCRAM-SHA-256 server signature" else .ok sig
        | .error _ => .error "invalid base64 in SCRAM-SHA-256 server-final-message"
  | none, none => .error "missing SCRAM-SHA-256 server signature"

def verifyScramServerFinal (serverFinal : String) (expectedServerSig : ByteArray) : Except String Unit := do
  let got ← parseScramServerFinal serverFinal
  if Qed.Crypto.constEqBytes got expectedServerSig then .ok () else .error "SCRAM-SHA-256 server signature verification failed"

/-! ### Live Wire Execution & Per-DSN Connection Pool -/

open Qed.Server.Net (liftE liftP)
private abbrev PgM := ExceptT String IO
@[inline] private def liftIO {α : Type} (x : IO α) : PgM α := MonadLift.monadLift (m := IO) x
private def mapErr {α : Type} (pfx : String) (x : PgM α) : PgM α := ExceptT.mk ((·.mapError fun e => s!"{pfx}: {e}") <$> x.run)

private def readNextFrame (handle : UInt64) (buf : ByteArray) (off maxBytes : Nat) : Nat → PgM (PgFrame × ByteArray × Nat)
  | 0 => throw "postgres read frame fuel exceeded"
  | fuel + 1 => do
      match decodeFrame buf off with
      | .frame f nextOff =>
          if f.payload.size + 4 > maxBytes then throw s!"postgres auth frame too large ({f.payload.size + 4} bytes)"
          return (f, if nextOff >= buf.size then (ByteArray.empty, 0) else (buf, nextOff))
      | .err msg => throw msg
      | .needMore =>
          let rem := buf.size - off
          if rem >= maxBytes + 1 then throw s!"postgres auth buffer exceeded limit ({maxBytes} bytes)"
          let chunk ← liftE (Prim.outboundReadSome handle (UInt32.ofNat (min 16384 (maxBytes + 1 - rem))))
          if chunk.isEmpty then throw "unexpected EOF from PostgreSQL server"
          if rem + chunk.size > maxBytes + 1 then throw s!"postgres auth buffer exceeded limit ({maxBytes} bytes)"
          readNextFrame handle (if off > 0 then buf.extract off buf.size ++ chunk else buf ++ chunk) 0 maxBytes fuel

private def saslOffersMech (payload : ByteArray) (mech : String) : Bool :=
  let rec go (off : Nat) : Nat → Bool
    | 0 => false
    | fuel + 1 => if off < payload.size then
        let z := findZeroByteInRange payload off payload.size
        if z == off then false else if String.fromUTF8? (payload.extract off z) == some mech then true else go (z + 1) fuel
      else false
  go 4 (payload.size + 1)

private inductive ScramAuthState where
  | init | sentFirst (cNonce cBare : String) | awaitingFinal (expectedServerSig : ByteArray) | verified

private def authLoop (handle : UInt64) (cfg : PgConnParams) (isTlsActive : Bool) (buf : ByteArray) (off : Nat)
    (st : ScramAuthState) : Nat → PgM (ByteArray × Nat)
  | 0 => throw "postgres auth loop exceeded limit"
  | fuel + 1 => do
      let (f, b1, o1) ← readNextFrame handle buf off pgMaxAuthFrameBytes 64
      let sendNext (wire : ByteArray) (st' : ScramAuthState) := do
        liftE (Prim.outboundWriteAll handle wire); authLoop handle cfg isTlsActive b1 o1 st' fuel
      match f.tag with
      | 0x45 => throw (parseErrorResponse f.payload)
      | 0x5A => match st with
          | .init | .verified => return (b1, o1)
          | _ => throw "SCRAM-SHA-256 server skipped server-final verification"
      | 0x52 => match readU32BE f.payload 0 with
          | some 0 => match st with
              | .init | .verified => authLoop handle cfg isTlsActive b1 o1 st fuel
              | _ => throw "SCRAM-SHA-256 server sent AuthenticationOk without ServerSignature"
          | some 3 =>
              match st with | .init => pure () | _ => throw "unexpected cleartext auth during SCRAM-SHA-256"
              if !isTlsActive && !isLoopbackHost cfg.host then throw "refusing cleartext password authentication over non-TLS non-loopback PostgreSQL connection"
              sendNext (encodeMsg 0x70 (pushCString ByteArray.empty cfg.password)) .init
          | some 10 =>
              match st with | .init => pure () | _ => throw "unexpected duplicate AuthenticationSASL"
              if !saslOffersMech f.payload "SCRAM-SHA-256" then throw "PostgreSQL server does not offer SCRAM-SHA-256"
              let nonce ← Prim.randomHex 16; let bare := s!"n=,r={nonce}"
              sendNext (encodeSaslInitialResponse "SCRAM-SHA-256" s!"n,,{bare}".toUTF8) (.sentFirst nonce bare)
          | some 11 =>
              let .sentFirst cNonce cBare := st | throw "unexpected SCRAM-SHA-256 AuthenticationSASLContinue"
              let some serverFirst := String.fromUTF8? (f.payload.extract 4 f.payload.size) | throw "invalid UTF-8 in SCRAM-SHA-256 server-first-message"
              let (srvNonce, salt, iters) ← liftP (parseScramServerFirst serverFirst)
              if !srvNonce.startsWith cNonce || srvNonce.utf8ByteSize ≤ cNonce.utf8ByteSize then throw "SCRAM-SHA-256 server nonce mismatch"
              let saltedPw ← Prim.pbkdf2HmacSha256 cfg.password.toUTF8 salt (UInt32.ofNat iters)
              let clientKey ← Prim.hmacSha256 saltedPw "Client Key".toUTF8
              let serverKey ← Prim.hmacSha256 saltedPw "Server Key".toUTF8
              let finalNoProof := s!"c=biws,r={srvNonce}"
              let authMsg := s!"{cBare},{serverFirst},{finalNoProof}".toUTF8
              let clientSig ← Prim.hmacSha256 (← Prim.sha256 clientKey) authMsg
              let expectedSrvSig ← Prim.hmacSha256 serverKey authMsg
              sendNext (encodeMsg 0x70 s!"{finalNoProof},p={Qed.Base64.encode (xorBytes clientKey clientSig)}".toUTF8) (.awaitingFinal expectedSrvSig)
          | some 12 =>
              let .awaitingFinal expSig := st | throw "unexpected SCRAM-SHA-256 AuthenticationSASLFinal"
              let some serverFinal := String.fromUTF8? (f.payload.extract 4 f.payload.size) | throw "invalid UTF-8 in SCRAM-SHA-256 server-final-message"
              liftP (verifyScramServerFinal serverFinal expSig)
              authLoop handle cfg isTlsActive b1 o1 .verified fuel
          | some code => throw s!"unsupported PostgreSQL auth method {code} (supported: trust, cleartext, SCRAM-SHA-256)"
          | none => throw "truncated PostgreSQL Authentication packet"
      | _ => authLoop handle cfg isTlsActive b1 o1 st fuel

private structure WireOutcome where
  (res : DbResult) (colKinds : ByteArray) (gotDesc : Bool) (parses closes : Nat)
  (lastTag : String) (err? : Option (Nat × String)) (txStatus : UInt8) (completed : Nat)

private inductive WireRunRes where | writeErr (msg : String) | readErr (msg : String) | ok (out : WireOutcome)

private inductive DrainRes where
  | done (out : WireOutcome) (nextBuf : ByteArray) (nextOff : Nat)
  | needMore (off stepIdx parses closes : Nat) (gotDesc : Bool) (colKinds : ByteArray) (rows : Array DbRow)
             (totalBytes affected : Nat) (lastTag : String) (err? : Option (Nat × String)) (fuel : Nat)
  | err (msg : String)

@[inline] private def pushOneDataRow (colKinds : ByteArray) (buf : ByteArray) (pStart pEnd : Nat) (he : pEnd ≤ buf.size)
    (rows : Array DbRow) (err? : Option (Nat × String)) (stepIdx : Nat) : Array DbRow × Option (Nat × String) :=
  let row := parseDataRowFast colKinds buf pStart pEnd he
  if !row.isEmpty then (if rows.isEmpty then #[row] else rows.push row, err?)
  else match parseDataRowSlow colKinds buf pStart pEnd he with
    | .ok r => (if rows.isEmpty then #[r] else rows.push r, err?)
    | .error e => (rows, err?.orElse fun _ => some (stepIdx, e))

private def drainDataRowsLoop (colKinds : ByteArray) (buf : ByteArray) (stepIdx : Nat)
    (off : Nat) (rows : Array DbRow) (totalBytes : Nat) (err? : Option (Nat × String)) :
    Nat → Nat × Array DbRow × Nat × Option (Nat × String) × Nat
  | 0 => (off, rows, totalBytes, err?, 0)
  | rem + 1 =>
      if h5 : off + 5 ≤ buf.size then
        if buf[off]'(by omega) == 0x44 then
          let len := (u32BEAtU32 buf (off + 1) (by omega)).toNat
          if len >= 4 && len ≤ pgMaxFrameBytes && rows.size < pgMaxResultRows && totalBytes + len ≤ pgMaxResultBytes then
            if hEnd : off + 1 + len ≤ buf.size then
              let p := pushOneDataRow colKinds buf (off + 5) (off + 1 + len) hEnd rows err? stepIdx
              drainDataRowsLoop colKinds buf stepIdx (off + 1 + len) p.1 (totalBytes + len) p.2 rem
            else (off, rows, totalBytes, err?, rem + 1)
          else (off, rows, totalBytes, err?, rem + 1)
        else (off, rows, totalBytes, err?, rem + 1)
      else (off, rows, totalBytes, err?, rem + 1)

private theorem drainDataRowsLoop_fuel_le (colKinds : ByteArray) (buf : ByteArray) (stepIdx : Nat) :
    ∀ (rem off : Nat) (rows : Array DbRow) (totalBytes : Nat) (err? : Option (Nat × String)),
      (drainDataRowsLoop colKinds buf stepIdx off rows totalBytes err? rem).2.2.2.2 ≤ rem
  | 0, _, _, _, _ => Nat.le_refl 0
  | rem + 1, _, _, _, _ => by
      unfold drainDataRowsLoop; dsimp only
      repeat (split; rotate_left; exact Nat.le_refl _)
      exact Nat.le_trans (drainDataRowsLoop_fuel_le colKinds buf stepIdx rem _ _ _ _) (Nat.le_succ _)

private def drainFramesPure (buf : ByteArray) (off captureStep stepIdx parses closes : Nat) (gotDesc : Bool)
    (colKinds : ByteArray) (rows : Array DbRow) (totalBytes affected : Nat) (lastTag : String)
    (err? : Option (Nat × String)) (fuel : Nat) : DrainRes :=
  match fuel with
  | 0 => .err "postgres query response exceeded frame limit"
  | fuel' + 1 =>
      if h5 : off + 5 ≤ buf.size then
        let len := (u32BEAtU32 buf (off + 1) (by omega)).toNat
        if len < 4 then .err s!"invalid postgres frame length {len}"
        else if len > pgMaxFrameBytes then .err s!"postgres frame too large ({len} bytes)"
        else if hEnd : off + 1 + len ≤ buf.size then
          let tag := buf[off]'(by omega); let pStart := off + 5; let pEnd := off + 1 + len
          match tag with
          | 0x5A =>
              let txStatus := if hp : pStart < pEnd then buf[pStart]'(by omega) else 0
              let (b1, o1) := if pEnd >= buf.size then (ByteArray.empty, 0) else (buf, pEnd)
              .done { res := { rows, affected }, colKinds, gotDesc, parses, closes, lastTag, err?, txStatus, completed := stepIdx } b1 o1
          | 0x31 => drainFramesPure buf pEnd captureStep stepIdx (parses + 1) closes gotDesc colKinds rows totalBytes affected lastTag err? fuel'
          | 0x33 => drainFramesPure buf pEnd captureStep stepIdx parses (closes + 1) gotDesc colKinds rows totalBytes affected lastTag err? fuel'
          | 0x45 =>
              let err' := err?.orElse fun _ => some (stepIdx, parseErrorResponse (buf.extract pStart pEnd))
              drainFramesPure buf pEnd captureStep stepIdx parses closes gotDesc colKinds rows totalBytes affected lastTag err' fuel'
          | 0x54 =>
              if stepIdx == captureStep then drainFramesPure buf pEnd captureStep stepIdx parses closes true (parseRowDescriptionSlice buf pStart pEnd) rows totalBytes affected lastTag err? fuel'
              else drainFramesPure buf pEnd captureStep stepIdx parses closes gotDesc colKinds rows totalBytes affected lastTag err? fuel'
          | 0x6E => drainFramesPure buf pEnd captureStep stepIdx parses closes (gotDesc || stepIdx == captureStep) colKinds rows totalBytes affected lastTag err? fuel'
          | 0x44 =>
              if stepIdx == captureStep then
                if rows.size >= pgMaxResultRows then .err s!"postgres result exceeded max rows ({pgMaxResultRows})"
                else if totalBytes + len > pgMaxResultBytes then .err s!"postgres result exceeded max bytes ({pgMaxResultBytes})"
                else
                  let tb1 := totalBytes + len
                  let hasMore := if hNext : pEnd < buf.size then buf[pEnd]'hNext == 0x44 else false
                  if !hasMore then
                    let p := pushOneDataRow colKinds buf pStart pEnd hEnd rows err? stepIdx
                    drainFramesPure buf pEnd captureStep stepIdx parses closes gotDesc colKinds p.1 tb1 affected lastTag p.2 fuel'
                  else
                    let rows0 := if rows.isEmpty then Array.mkEmpty (min 512 (((buf.size - off) / max 1 (pEnd - off)) + 8)) else rows
                    let p := pushOneDataRow colKinds buf pStart pEnd hEnd rows0 err? stepIdx
                    match hDr : drainDataRowsLoop colKinds buf stepIdx pEnd p.1 tb1 p.2 fuel' with
                    | (off2, rows2, tb2, err2, fuel2) =>
                        have hle : fuel2 ≤ fuel' := by have h := drainDataRowsLoop_fuel_le colKinds buf stepIdx fuel' pEnd p.1 tb1 p.2; rw [hDr] at h; exact h
                        drainFramesPure buf off2 captureStep stepIdx parses closes gotDesc colKinds rows2 tb2 affected lastTag err2 fuel2
              else drainFramesPure buf pEnd captureStep stepIdx parses closes gotDesc colKinds rows totalBytes affected lastTag err? fuel'
          | 0x43 =>
              let skipTag := if hn : pEnd < buf.size then let nb := buf[pEnd]'hn; nb == 0x31 || nb == 0x32 else false
              let tagStr := if skipTag then lastTag else parseCommandTagSlice buf pStart pEnd hEnd
              let aff' := if stepIdx == captureStep then parseAffectedFromTagSlice buf pStart pEnd hEnd else affected
              drainFramesPure buf pEnd captureStep (stepIdx + 1) parses closes gotDesc colKinds rows totalBytes aff' tagStr err? fuel'
          | 0x49 => drainFramesPure buf pEnd captureStep (stepIdx + 1) parses closes gotDesc colKinds rows totalBytes affected lastTag err? fuel'
          | _ => drainFramesPure buf pEnd captureStep stepIdx parses closes gotDesc colKinds rows totalBytes affected lastTag err? fuel'
        else .needMore off stepIdx parses closes gotDesc colKinds rows totalBytes affected lastTag err? (fuel' + 1)
      else .needMore off stepIdx parses closes gotDesc colKinds rows totalBytes affected lastTag err? (fuel' + 1)
termination_by fuel
decreasing_by all_goals omega

private def collectQueryResultLoop (handle : UInt64) (buf : ByteArray) (off captureStep stepIdx parses closes : Nat)
    (gotDesc : Bool) (colKinds : ByteArray) (rows : Array DbRow) (totalBytes affected : Nat) (lastTag : String)
    (err? : Option (Nat × String)) (frameFuel : Nat) : Nat → PgM (WireOutcome × ByteArray × Nat)
  | 0 => throw "postgres read frame fuel exceeded"
  | readFuel + 1 => do
      match drainFramesPure buf off captureStep stepIdx parses closes gotDesc colKinds rows totalBytes affected lastTag err? frameFuel with
      | .done out b1 o1 => return (out, b1, o1)
      | .err msg => throw msg
      | .needMore o1 st1 p1 c1 gd1 ck1 rows1 tb1 aff1 tag1 err1 fRem =>
          let chunk ← liftE (Prim.outboundReadSome handle 65536)
          if chunk.isEmpty then throw "unexpected EOF from PostgreSQL server"
          else
            let nextBuf := if o1 >= buf.size then chunk else if o1 > 0 then appendBytes (buf.extract o1 buf.size) chunk else appendBytes buf chunk
            if nextBuf.size > pgMaxFrameBytes + 65536 then throw s!"postgres read buffer exceeded limit ({pgMaxFrameBytes} bytes)"
            collectQueryResultLoop handle nextBuf 0 captureStep st1 p1 c1 gd1 ck1 rows1 tb1 aff1 tag1 err1 fRem readFuel

def PgConnParams.poolKey (cfg : PgConnParams) : String :=
  let ssl := match cfg.sslMode with | .disable => "disable" | .prefer => "prefer" | .require => "require" | .verifyCa => "verify-ca" | .verifyFull => "verify-full"
  s!"{cfg.user}:{cfg.password}@{cfg.host.toLower}:{cfg.port}/{cfg.database}?ssl={ssl}&ssrf={if cfg.ssrfGuard then "1" else "0"}"

structure CachedPgUrl where (rawUrl : String) (cfgNoSsr : PgConnParams) (keyNoSsr : String) (cfgSsrf : PgConnParams) (keySsrf : String)
private def pgUrlCacheMax : Nat := 128

structure PgConn where
  (poolKey : String) (handle : UInt64) (buf : ByteArray) (off : Nat)
  (txStatus : UInt8 := 0x49) (healthy : Bool := true) (stmts : PgStmtCache := {}) (closeOnRelease : Bool := false)
structure PooledPgEntry where (handle : UInt64) (idleAtMs : Nat) (stmts : PgStmtCache)
structure PoolBucket where (key : String) (entries : Array PooledPgEntry)
structure PgPoolState where (urls : Array CachedPgUrl := #[]) (buckets : Array PoolBucket := #[]) deriving Inhabited

private def pgPoolMaxIdlePerDsn : Nat := 64
private def pgPoolIdleTimeoutMs : Nat := 60000
private def emptyPoolBucket : PoolBucket := ⟨"", #[]⟩
initialize pgPoolBox : Std.Mutex PgPoolState ← Std.Mutex.new {}

private def closePgHandle (handle : UInt64) (sendTerm : Bool := true) : IO Unit := do
  if sendTerm then discard <| Prim.outboundWriteAll handle (encodeMsg 0x58 ByteArray.empty)
  Prim.outboundRelease handle 0

private def findCachedPgUrl (arr : Array CachedPgUrl) (rawUrl : String) : Option CachedPgUrl := (findArrIdx0 arr (·.rawUrl == rawUrl)).bind (arr[·]?)
private def findBucketIdx (buckets : Array PoolBucket) (key : String) : Option Nat := findArrIdx0 buckets (·.key == key)

/-- O(1) fast path when the oldest (index 0) and newest (top) entries are within the idle TTL. -/
private def partitionPoolEntries (arr : Array PooledPgEntry) (nowMs : Nat) : Array PooledPgEntry × List UInt64 :=
  if h : 0 < arr.size then
    if nowMs - arr[0].idleAtMs ≤ pgPoolIdleTimeoutMs && nowMs - arr[arr.size - 1].idleAtMs ≤ pgPoolIdleTimeoutMs then (arr, [])
    else
      let rec go (i : Nat) (live : Array PooledPgEntry) (ex : List UInt64) : Nat → Array PooledPgEntry × List UInt64
        | 0 => (live, ex)
        | rem + 1 =>
            if hi : i < arr.size then
              let e := arr[i]
              if nowMs - e.idleAtMs ≤ pgPoolIdleTimeoutMs then go (i + 1) (live.push e) ex rem
              else go (i + 1) live (e.handle :: ex) rem
            else (live, ex)
      go 0 (Array.mkEmpty arr.size) [] arr.size
  else (arr, [])

private def connectPg (cfg : PgConnParams) (key : String) : PgM PgConn := do
  if hasNulByte cfg.user || hasNulByte cfg.password || hasNulByte cfg.database then throw "PostgreSQL connection parameters contain NUL byte"
  let (handleNat, _) ← mapErr "postgres connect failed" <| liftE (Prim.outboundAcquireTimeout 0 cfg.host cfg.port (if cfg.ssrfGuard then 1 else 0) (if cfg.ssrfGuard then Net.isBlockedIpBytes else fun _ => false) (UInt32.ofNat cfg.connectTimeoutMs) (UInt32.ofNat cfg.ioTimeoutMs))
  let handle := UInt64.ofNat handleNat
  let writeOr (lbl : String) (bs : ByteArray) := mapErr s!"postgres {lbl} write failed" <| liftE (Prim.outboundWriteAll handle bs)
  try
    let isTlsActive ← if cfg.sslMode != .disable then
      writeOr "SSLRequest" (pushU32BE (pushU32BE ByteArray.empty 8) 80877103)
      let reply ← mapErr "postgres SSLRequest read failed" <| liftE (Prim.outboundReadSome handle 1)
      if reply.size == 1 && reply[0]! == 0x53 then liftE (Prim.outboundUpgradeTls handle cfg.host cfg.sslMode.toVerifyMode); pure true
      else if reply.size == 1 && reply[0]! == 0x4E then
        if cfg.sslMode.requiresTls then throw "PostgreSQL server rejected TLS" else pure false
      else throw "invalid PostgreSQL SSLRequest response"
    else pure false
    writeOr "startup" (encodeStartup cfg.user cfg.database)
    let (b, o) ← mapErr "postgres auth failed" <| authLoop handle cfg isTlsActive ByteArray.empty 0 .init 64
    return { poolKey := key, handle, buf := b, off := o, txStatus := 0x49, healthy := true }
  catch e => Prim.outboundRelease handle 0; throw e

private def eraseBucketSwapPop (buckets : Array PoolBucket) (idx : Nat) : Array PoolBucket :=
  let lastIdx := buckets.size - 1
  if h : idx < lastIdx then (buckets.set idx (buckets[lastIdx]'(by omega)) (by omega)).pop else buckets.pop

@[inline] private def popFromBuckets (buckets : Array PoolBucket) (key : String) (nowMs : Nat) :
    (Option PooledPgEntry × List UInt64) × Array PoolBucket :=
  match findBucketIdx buckets key with
  | none => ((none, []), buckets)
  | some idx =>
      if h : idx < buckets.size then
        let b := buckets[idx]
        let buckets := buckets.set idx emptyPoolBucket h
        match b with
        | ⟨bKey, arr⟩ =>
            let (live, ex) := partitionPoolEntries arr nowMs
            if hl : live.size > 0 then
              let entry := live[live.size - 1]; let rest := live.pop
              let buckets' := if rest.isEmpty && buckets.size > 16 then eraseBucketSwapPop buckets idx
                              else buckets.set idx ⟨bKey, rest⟩ (by simp [buckets]; omega)
              ((some entry, ex), buckets')
            else ((none, ex), eraseBucketSwapPop buckets idx)
      else ((none, []), buckets)

private def insertCachedUrl (urls : Array CachedPgUrl) (entry : CachedPgUrl) : Array CachedPgUrl :=
  if (findCachedPgUrl urls entry.rawUrl).isSome then urls
  else if urls.size >= pgUrlCacheMax then (urls.extract (pgUrlCacheMax / 2) urls.size).push entry else urls.push entry

private def resolvePgUrlCached (rawUrl : String) (ssrfGuard : Bool) : IO (Except String (PgConnParams × String)) := do
  let hit? ← pgPoolBox.atomically fun ref => ref.modifyGet fun st => (findCachedPgUrl st.urls rawUrl, st)
  if let some hit := hit? then return .ok (if ssrfGuard then (hit.cfgSsrf, hit.keySsrf) else (hit.cfgNoSsr, hit.keyNoSsr))
  match parsePgUrl rawUrl with
  | .error e => return .error e
  | .ok cfg0 =>
      let cfgNoSsr := { cfg0 with ssrfGuard := false }; let cfgSsrf := { cfg0 with ssrfGuard := true }
      let entry : CachedPgUrl := { rawUrl, cfgNoSsr, keyNoSsr := cfgNoSsr.poolKey, cfgSsrf, keySsrf := cfgSsrf.poolKey }
      pgPoolBox.atomically fun ref => ref.modify fun st => match st with | ⟨urls, buckets⟩ => ⟨insertCachedUrl urls entry, buckets⟩
      return .ok (if ssrfGuard then (entry.cfgSsrf, entry.keySsrf) else (entry.cfgNoSsr, entry.keyNoSsr))

private def poolPop (key : String) (nowMs : Nat) : IO (Option PooledPgEntry × List UInt64) :=
  pgPoolBox.atomically fun ref => ref.modifyGet fun st => match st with | ⟨urls, buckets⟩ => let (res, b') := popFromBuckets buckets key nowMs; (res, ⟨urls, b'⟩)

private def acquirePooledLoop (cfg : PgConnParams) (key : String) (nowMs skipAliveMs : Nat)
    (initPop? : Option (Option PooledPgEntry × List UInt64) := none) : Nat → PgM (PgConn × Bool)
  | 0 => (·, false) <$> connectPg cfg key
  | fuel + 1 => do
      let (cand?, expired) ← match initPop? with | some p => pure p | none => poolPop key nowMs
      if !expired.isEmpty then expired.forM (closePgHandle · true)
      match cand? with
      | none => (·, false) <$> connectPg cfg key
      | some e =>
          if ← (if skipAliveMs > 0 && nowMs - e.idleAtMs < skipAliveMs then pure true else Prim.outboundIsAlive e.handle) then
            return ({ poolKey := key, handle := e.handle, buf := ByteArray.empty, off := 0, txStatus := 0x49, healthy := true, stmts := e.stmts }, true)
          else closePgHandle e.handle false; acquirePooledLoop cfg key nowMs skipAliveMs none fuel

private def acquireUrlConn (rawUrl : String) (ssrfGuard : Bool) (skipAliveMs : Nat) : IO (Except String (PgConnParams × String × PgConn × Bool)) := ExceptT.run do
  let nowMs := (← Prim.nowMs).toNat
  let fastHit ← pgPoolBox.atomically fun ref => ref.modifyGet fun st => match st with
    | ⟨urls, buckets⟩ => match findCachedPgUrl urls rawUrl with
        | none => (none, ⟨urls, buckets⟩)
        | some hit => let (cfg, key) := if ssrfGuard then (hit.cfgSsrf, hit.keySsrf) else (hit.cfgNoSsr, hit.keyNoSsr)
                      let (popped, buckets') := popFromBuckets buckets key nowMs; (some (cfg, key, popped), ⟨urls, buckets'⟩)
  match fastHit with
  | some (cfg, key, popped) => let (c, r) ← acquirePooledLoop cfg key nowMs skipAliveMs (some popped) (pgPoolMaxIdlePerDsn + 2); return (cfg, key, c, r)
  | none => let (cfg, key) ← liftE (resolvePgUrlCached rawUrl ssrfGuard); let (c, r) ← acquirePooledLoop cfg key nowMs skipAliveMs none (pgPoolMaxIdlePerDsn + 2); return (cfg, key, c, r)

private def acquireConnWithKey (cfg : PgConnParams) (key : String) (skipAliveMs : Nat := 0) : IO (Except String (PgConn × Bool)) := do
  (acquirePooledLoop cfg key (← Prim.nowMs).toNat skipAliveMs none (pgPoolMaxIdlePerDsn + 2)).run
def acquireConn (cfg : PgConnParams) : IO (Except String (PgConn × Bool)) := acquireConnWithKey cfg cfg.poolKey

def releaseConn (conn : PgConn) : IO Unit := do
  if !conn.healthy || conn.closeOnRelease || conn.txStatus != 0x49 || conn.off < conn.buf.size then closePgHandle conn.handle conn.healthy; return
  let nowMs := (← Prim.nowMs).toNat
  let entry : PooledPgEntry := { handle := conn.handle, idleAtMs := nowMs, stmts := conn.stmts }
  let evicted ← pgPoolBox.atomically fun ref => ref.modifyGet fun st => match st with
    | ⟨urls, buckets⟩ => match findBucketIdx buckets conn.poolKey with
        | none => ([], ⟨urls, buckets.push ⟨conn.poolKey, (Array.mkEmpty pgPoolMaxIdlePerDsn).push entry⟩⟩)
        | some idx =>
            if h : idx < buckets.size then
              let b := buckets[idx]; let buckets := buckets.set idx emptyPoolBucket h
              match b with
              | ⟨bKey, arr⟩ =>
                  let (live, expired) := partitionPoolEntries arr nowMs
                  let (ev, kept) := if hl : pgPoolMaxIdlePerDsn ≤ live.size ∧ 0 < live.size then (live[0].handle :: expired, live.extract 1 live.size) else (expired, live)
                  (ev, ⟨urls, buckets.set idx ⟨bKey, kept.push entry⟩ (by simp [buckets]; omega)⟩)
            else ([], ⟨urls, buckets⟩)
  if !evicted.isEmpty then evicted.forM (closePgHandle · true)

def clearPool : IO Unit := do
  let handles ← pgPoolBox.atomically fun ref => ref.modifyGet fun st => match st with
    | ⟨urls, buckets⟩ => (buckets.foldl (init := []) (fun acc b => b.entries.foldl (init := acc) fun a e => e.handle :: a), ⟨urls, #[]⟩)
  if !handles.isEmpty then handles.forM (closePgHandle · true)

def clearPoolKey (key : String) : IO Unit := do
  let handles ← pgPoolBox.atomically fun ref => ref.modifyGet fun st => match st with
    | ⟨urls, buckets⟩ => match findBucketIdx buckets key with
        | none => ([], ⟨urls, buckets⟩)
        | some idx => if h : idx < buckets.size then (buckets[idx].entries.foldl (init := []) (fun a e => e.handle :: a), ⟨urls, eraseBucketSwapPop buckets idx⟩) else ([], ⟨urls, buckets⟩)
  if !handles.isEmpty then handles.forM (closePgHandle · true)

private def applyStmtPlan (conn : PgConn) (miss? : Option StmtMiss) (out : WireOutcome) : PgConn :=
  match miss? with
  | none => conn
  | some m =>
      let initParses := if m.initRls then 5 else 0
      let (rlsReady', badInit) := if m.initRls then if out.parses >= 5 then (true, false) else (false, true) else (conn.stmts.rlsReady, false)
      let (entries', nextEvict', badUser) :=
        if m.needParse && !m.stmtName.isEmpty then
          let userParseDone := out.parses >= initParses + 1; let closeDone := !m.needClose || out.closes >= 1
          if userParseDone && closeDone && (!m.needDescribe || out.gotDesc) then
            let e : PgStmtEntry := { sql := m.sql, name := m.stmtName, slot := m.slot, colKinds := if m.needDescribe then out.colKinds else ByteArray.empty }
            if m.slot < conn.stmts.entries.size then (conn.stmts.entries.set! m.slot e, (m.slot + 1) % pgStmtCacheMax, false) else (conn.stmts.entries.push e, conn.stmts.nextEvict, false)
          else if !userParseDone && (!m.needClose || out.closes == 0) then (conn.stmts.entries, conn.stmts.nextEvict, false)
          else
            let cleared := if m.needClose && out.closes >= 1 && m.slot < conn.stmts.entries.size then conn.stmts.entries.set! m.slot { sql := "", name := m.stmtName, slot := m.slot, colKinds := ByteArray.empty } else conn.stmts.entries
            (cleared, conn.stmts.nextEvict, true)
        else (conn.stmts.entries, conn.stmts.nextEvict, false)
      { conn with stmts := { rlsReady := rlsReady', nextEvict := nextEvict', entries := entries' }, closeOnRelease := conn.closeOnRelease || badInit || badUser }

private def isStmtCacheErr (msg : String) : Bool :=
  Qed.Str.containsBytes msg "[26000]" || Qed.Str.containsBytes msg "[42P05]" ||
    (Qed.Str.containsBytes msg "[0A000]" && Qed.Str.containsBytes msg "cached plan")

private def runWire (conn : PgConn) (wire : ByteArray) (captureStep : Nat) (initColKinds : ByteArray)
    (errPfx : String) (fuel : Nat) : IO (WireRunRes × PgConn) := do
  match ← Prim.outboundWriteAll conn.handle wire with
  | .error e => return (.writeErr s!"{errPfx}: {e}", { conn with healthy := false })
  | .ok () =>
      match ← (collectQueryResultLoop conn.handle conn.buf conn.off captureStep 0 0 0 false initColKinds #[] 0 0 "" none fuel 65536).run with
      | .error e => return (.readErr e, { conn with healthy := false })
      | .ok (out, b', o') => return (.ok out, { conn with buf := b', off := o', txStatus := out.txStatus, healthy := true })

def execOnConn (conn : PgConn) (sql : String) (params : Array SqlVal) : IO (Except String (DbResult × PgConn) × PgConn) := do
  let (wire, colKinds, miss?) := encodeCachedExtStep conn.stmts sql params
  match ← runWire conn wire 0 colKinds "postgres query write failed" 65536 with
  | (.writeErr e, c') | (.readErr e, c') => return (.error e, c')
  | (.ok out, c') =>
      let c'' := applyStmtPlan c' miss? out
      match out.err? with
      | some (_, e) =>
          if isStmtCacheErr e then clearPoolKey c''.poolKey; return (.error e, { c'' with closeOnRelease := true })
          else return (.error e, c'')
      | none => return (.ok (out.res, c''), c'')

def execSimpleOnConnTag (conn : PgConn) (sql : String) : IO (Except String (String × PgConn) × PgConn) := do
  match ← runWire conn (encodeMsg 0x51 (pushCString ByteArray.empty sql)) 0 ByteArray.empty "postgres simple query write failed" 65536 with
  | (.writeErr e, c') | (.readErr e, c') => return (.error e, c')
  | (.ok out, c') =>
      match out.err? with | some (_, e) => return (.error e, c') | none => return (.ok (out.lastTag, c'), c')

def execSimpleOnConn (conn : PgConn) (sql : String) : IO (Except String PgConn × PgConn) :=
  (fun (res, c) => (res.map Prod.snd, c)) <$> execSimpleOnConnTag conn sql

private def formatSessionStepErr : Nat → String → String
  | 0, msg => s!"postgres BEGIN failed: {msg}" | 1, msg => s!"postgres RLS session setup failed: {msg}"
  | 3, msg => s!"postgres COMMIT failed: {msg}" | _, msg => msg

private def cleanupSessionConn (c : PgConn) : IO Unit := do
  if c.healthy && c.txStatus != 0x49 then let (_, cRb) ← execSimpleOnConn c "ROLLBACK"; releaseConn cRb
  else releaseConn c

private def runPlannedWithRetry (cfg : PgConnParams) (poolKey : String) (initConn? : Option (PgConn × Bool))
    (buildWire : PgStmtCache → ByteArray × ByteArray × Option StmtMiss) (captureStep fuel : Nat) (isReadOnly : Bool)
    (forceFresh : Bool := false) : Nat → IO (Except String (WireOutcome × PgConn))
  | 0 => return .error "postgres query failed after retry"
  | attemptsLeft + 1 => do
      let (conn, wasReused) ← match initConn? with
        | some p => pure p
        | none =>
            if forceFresh then
              match ← (connectPg cfg poolKey).run with | .ok c => pure (c, false) | .error e => return .error e
            else
              let skipAliveMs := if isReadOnly && attemptsLeft > 0 then 500 else 0
              match ← acquireConnWithKey cfg poolKey skipAliveMs with | .ok p => pure p | .error e => return .error e
      let (wire, colKinds, miss?) := buildWire conn.stmts
      let usedCache := match miss? with | none => true | some m => !m.needParse || (captureStep == 2 && !m.initRls)
      match ← runWire conn wire captureStep colKinds "postgres query write failed" fuel with
      | (.ok out, c') =>
          let c'' := applyStmtPlan c' miss? out
          match out.err? with
          | some (_, msg) =>
              if usedCache && isStmtCacheErr msg && attemptsLeft > 0 then
                releaseConn { c'' with healthy := false }; clearPoolKey poolKey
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

private def finishTxPipeline (out : WireOutcome) (c : PgConn) : PgM DbResult := do
  match out.err? with
  | some (step, msg) => cleanupSessionConn c; throw (formatSessionStepErr step msg)
  | none =>
      if out.completed != 4 || out.txStatus != 0x49 || out.lastTag != "COMMIT" then cleanupSessionConn c; throw s!"postgres COMMIT rolled back ({out.lastTag})"
      releaseConn c; return out.res

def execParameterized (pgUrl : String) (sql : String) (params : Array SqlVal) (ssrfGuard : Bool := false)
    (isReadOnly : Bool := false) : IO (Except String DbResult) := ExceptT.run do
  let (cfg, key, conn, wasReused) ← liftE (acquireUrlConn pgUrl ssrfGuard (if isReadOnly then 500 else 0))
  if isReadOnly then
    let (out, c') ← liftE (runPlannedWithRetry cfg key (some (conn, wasReused)) (fun st => encodeCachedReadOnlyPipeline st sql params) 2 65568 true false 2)
    finishTxPipeline out c'
  else
    let (out, c') ← liftE (runPlannedWithRetry cfg key (some (conn, wasReused)) (fun st => encodeCachedExtStep st sql params) 0 65536 false false 2)
    releaseConn c'; match out.err? with | some (_, e) => throw e | none => return out.res

def execParameterizedWithSession (pgUrl : String) (sql : String) (params : Array SqlVal)
    (userId principalTag : String) (ssrfGuard : Bool := false) (claimsJson : String := "{}")
    (isReadOnly : Bool := false) : IO (Except String DbResult) := ExceptT.run do
  let (cfg, key, conn, wasReused) ← liftE (acquireUrlConn pgUrl ssrfGuard (if isReadOnly then 500 else 0))
  let (out, c') ← liftE (runPlannedWithRetry cfg key (some (conn, wasReused)) (fun st => encodeCachedSessionPipeline st userId principalTag claimsJson sql params true isReadOnly) 2 65568 isReadOnly false 2)
  finishTxPipeline out c'

/-- Pipeline `BEGIN` + transaction-local RLS `set_config` + the first query of an explicit transaction
    in a single round-trip. On query error after RLS setup, returns `some cAborted` so transaction
    commit/rollback semantics (including `25P02`) match eager `BEGIN`. -/
def beginSessionExec (cfg : PgConnParams) (conn : PgConn) (wasReused : Bool)
    (userId principalTag claimsJson sql : String) (params : Array SqlVal) (isReadOnly : Bool := false) :
    IO (Except (String × Option PgConn) (DbResult × PgConn)) := do
  match ← runPlannedWithRetry cfg conn.poolKey (some (conn, wasReused)) (fun st => encodeCachedSessionPipeline st userId principalTag claimsJson sql params false) 2 65568 isReadOnly false 2 with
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

def execDdl (pgUrl : String) (ddl : String) (ssrfGuard : Bool := false) : IO (Except String Unit) := ExceptT.run do
  if ddl.trimAscii.toString.isEmpty then return ()
  let (_, key, conn, _) ← liftE (acquireUrlConn pgUrl ssrfGuard 0)
  let (res, conn') ← execSimpleOnConn conn ddl
  releaseConn { conn' with closeOnRelease := true }; clearPoolKey key; discard <| liftP res

/-! ## Auto-Managed Local PostgreSQL 19 Cluster (`LocalPg`) -/

namespace LocalPg

def pgVersion : String := "19.0.0"

private def pgArchiveSpec : String → String → Option (String × String)
  | "Linux", "x86_64" | "Linux", "amd64" => some ("postgresql-19.0.0-x86_64-unknown-linux-gnu.tar.gz", "ec7044fb9e2f1126383a869e463c8028d403d161c6a4a88501f43ca64112b623")
  | "Linux", "aarch64" | "Linux", "arm64" => some ("postgresql-19.0.0-aarch64-unknown-linux-gnu.tar.gz", "256ae47d0e9e0e6e22586643e10ed554b54d5679b6f401ef63d09a0fbc3368d2")
  | "Darwin", "arm64" | "Darwin", "aarch64" => some ("postgresql-19.0.0-aarch64-apple-darwin.tar.gz", "3165a453906bb345f54e189f65db828a76d60e7696191afd26fca6dc73ba51a4")
  | "Darwin", "x86_64" => some ("postgresql-19.0.0-x86_64-apple-darwin.tar.gz", "f255a9c1a3489b4125794c7d2221ff6d82466d5da24876a3a9655c5a596e2efd")
  | _, _ => none

private def runCmd (cmd : String) (args : Array String) : IO (Except String String) := do
  let out ← IO.Process.output { cmd, args, stdin := .null }
  if out.exitCode == 0 then return .ok out.stdout.trimAscii.toString
  else let err := out.stderr.trimAscii.toString; return .error s!"{cmd} failed (exit {out.exitCode}): {if err.isEmpty then out.stdout.trimAscii.toString else err}"
private def hasPgBins (binDir : String) : IO Bool := do
  if !(← System.FilePath.pathExists ⟨s!"{binDir}/initdb"⟩) then return false else System.FilePath.pathExists ⟨s!"{binDir}/pg_ctl"⟩
private def getNonEmptyEnv (name : String) : IO (Option String) := do
  match ← IO.getEnv name with | none => return none | some v => let t := v.trimAscii.toString; return if t.isEmpty then none else some t
private def rmQuiet (p : String) (isDir := true) : IO Unit := do
  try if isDir then IO.FS.removeDirAll ⟨p⟩ else IO.FS.removeFile ⟨p⟩ catch _ => pure ()
private def readFileQuiet (p : System.FilePath) : IO String := try IO.FS.readFile p catch _ => pure ""
private def pgCacheRoot : IO String := do
  if let some dir ← getNonEmptyEnv "QED_CACHE_DIR" then return s!"{dir}/pg"
  if let some home ← getNonEmptyEnv "HOME" then return s!"{home}/.qed/pg"
  return "/tmp/qed-pg-cache"
private def withDownloadedTarball {α : Type} (cacheRoot tag archive url expectedSha label : String) (extraDir? : Option String) (body : String → String → PgM α) : PgM α := do
  let tmpDir := s!"{cacheRoot}/.tmp-{tag}-{← Prim.randomHex 8}"; let tarPath := s!"{tmpDir}/{archive}"
  IO.FS.createDirAll ⟨extraDir?.map (s!"{tmpDir}/{·}") |>.getD tmpDir⟩
  try
    discard <| liftE (runCmd "curl" #["-fsSL", "--proto", "=https", "--tlsv1.2", "--retry", "2", "-o", tarPath, url])
    let actualSha := Qed.Proto.encodeHex (← Prim.sha256 (← IO.FS.readBinFile ⟨tarPath⟩))
    if actualSha != expectedSha then throw s!"SHA-256 mismatch for {label}: expected {expectedSha}, got {actualSha}"
    body tmpDir tarPath
  finally rmQuiet tmpDir

def ensurePgBinDir : IO (Except String String) := ExceptT.run do
  let cacheRoot ← pgCacheRoot; let verDir := s!"{cacheRoot}/{pgVersion}"; let binDir := s!"{verDir}/bin"
  if ← hasPgBins binDir then return binDir
  let os ← liftE (runCmd "uname" #["-s"]); let arch ← liftE (runCmd "uname" #["-m"])
  match pgArchiveSpec os arch with
  | none =>
      if let .ok p ← liftIO (runCmd "which" #["initdb"]) then
        let parent := (System.FilePath.parent ⟨p⟩).elim "" System.FilePath.toString
        if !parent.isEmpty then if ← hasPgBins parent then return parent
      throw s!"no prebuilt PostgreSQL {pgVersion} binary for platform {os}/{arch} and `initdb`/`pg_ctl` not found on PATH"
  | some (archive, expectedSha) =>
      withDownloadedTarball cacheRoot "pg" archive s!"https://github.com/theseus-rs/postgresql-binaries/releases/download/{pgVersion}/{archive}" expectedSha archive (some "extract") fun tmpDir tarPath => do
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
    let txt ← readFileQuiet controlPath
    if !txt.isEmpty && !txt.contains "trusted = true" then try IO.FS.writeFile controlPath (txt ++ "\ntrusted = true\n") catch _ => pure ()

def ensurePgvectorInstalled : IO (Except String Unit) := ExceptT.run do
  if ← pgvectorEnsuredRef.get then return ()
  let binDir ← liftE ensurePgBinDir; let pgConfig := s!"{binDir}/pg_config"
  if !(← System.FilePath.pathExists ⟨pgConfig⟩) then throw s!"`pg_config` not found in `{binDir}` (required to build `pgvector`)"
  let shareDir ← liftE (runCmd pgConfig #["--sharedir"]); let libDir ← liftE (runCmd pgConfig #["--pkglibdir"])
  let controlPath : System.FilePath := ⟨s!"{shareDir}/extension/vector.control"⟩
  let hasLib ← do if ← System.FilePath.pathExists ⟨s!"{libDir}/vector.so"⟩ then pure true else System.FilePath.pathExists ⟨s!"{libDir}/vector.dylib"⟩
  if hasLib then if ← controlPath.pathExists then ensureControlTrusted controlPath; pgvectorEnsuredRef.set true; return ()
  let cacheRoot ← pgCacheRoot; let archive := s!"v{pgvectorVersion}.tar.gz"
  withDownloadedTarball cacheRoot "pgvector" archive s!"https://github.com/pgvector/pgvector/archive/refs/tags/{archive}" pgvectorSha256 s!"pgvector v{pgvectorVersion}" none fun tmpDir tarPath => do
    let srcDir := s!"{tmpDir}/pgvector-{pgvectorVersion}"
    discard <| liftE (runCmd "tar" #["-xzf", tarPath, "-C", tmpDir])
    discard <| liftE (runCmd "make" #["-C", srcDir, s!"PG_CONFIG={pgConfig}", "OPTFLAGS=", "-j4"])
    discard <| liftE (runCmd "make" #["-C", srcDir, s!"PG_CONFIG={pgConfig}", "OPTFLAGS=", "install"])
    ensureControlTrusted controlPath; pgvectorEnsuredRef.set true

structure ClusterHandle where (binDir dataDir sockDir : String) (port : UInt16) (suUrl appBaseUrl : String) deriving Inhabited

def sanitizeDbName (raw : String) : String :=
  let cleaned := String.ofList <| raw.toList.map fun c => let lc := c.toLower; let n := lc.toNat; if (97 ≤ n && n ≤ 122) || (48 ≤ n && n ≤ 57) || n == 95 then lc else '_'
  let prefixed := match cleaned.toList with | [] => "qed_local" | c :: _ => if (97 ≤ c.toNat && c.toNat ≤ 122) || c == '_' then cleaned else "qed_" ++ cleaned
  String.ofList (prefixed.toList.take 63)

def replaceUrlDatabase (baseUrl newDb : String) : String :=
  let (beforeQ, qPart) := match baseUrl.splitOn "?" with | a :: b :: _ => (a, "?" ++ b) | _ => (baseUrl, "")
  let pfx := if beforeQ.startsWith "postgresql://" then "postgresql://" else if beforeQ.startsWith "postgres://" then "postgres://" else ""
  let rest := String.Pos.Raw.extract beforeQ ⟨pfx.utf8ByteSize⟩ ⟨beforeQ.utf8ByteSize⟩
  s!"{pfx}{match rest.splitOn "/" with | a :: _ => a | [] => rest}/{Qed.encodeSeg newDb}{qPart}"

private def localSuPass := "qed_local_su"
private def localAppUser := "qed_app"
private def localAppPass := "qed_local"
private def localMigUser := "qed_migrator"
private def localMigPass := "qed_local_mig"
private def mkLocalUrl (user pass : String) (port : UInt16) (db : String := "postgres") : String := s!"postgres://{user}:{pass}@127.0.0.1:{port}/{db}?sslmode=disable"
private def ensureLocalRolesSql : String :=
  s!"DO $$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_roles WHERE rolname = '{localAppUser}') THEN CREATE ROLE {localAppUser} LOGIN NOSUPERUSER NOBYPASSRLS CREATEDB NOCREATEROLE PASSWORD '{localAppPass}'; END IF; IF NOT EXISTS (SELECT 1 FROM pg_roles WHERE rolname = '{localMigUser}') THEN CREATE ROLE {localMigUser} LOGIN NOSUPERUSER NOBYPASSRLS CREATEDB NOCREATEROLE PASSWORD '{localMigPass}'; END IF; END $$;"

def startCluster (dataDir : String) : IO (Except String ClusterHandle) := ExceptT.run do
  let binDir ← liftE ensurePgBinDir; let sockDir := s!"/tmp/qed-pg-{← Prim.randomHex 6}"; IO.FS.createDirAll ⟨sockDir⟩; let logFile := s!"{dataDir}/qed-pg.log"
  if !(← System.FilePath.pathExists ⟨s!"{dataDir}/PG_VERSION"⟩) then
    IO.FS.createDirAll ⟨dataDir⟩; let pwFile := s!"{sockDir}/pw"; IO.FS.writeFile ⟨pwFile⟩ (localSuPass ++ "\n")
    try discard <| liftE (runCmd s!"{binDir}/initdb" #["-D", dataDir, "-U", "postgres", "--auth=scram-sha-256", s!"--pwfile={pwFile}", "-E", "UTF8", "--no-locale", "--no-sync"])
    finally rmQuiet pwFile false
  let port ← Prim.freePort
  let pgOpts := s!"-k {sockDir} -h 127.0.0.1 -p {port} -c fsync=off -c synchronous_commit=off -c full_page_writes=off -c max_connections=100"
  if let .error e ← liftIO (runCmd s!"{binDir}/pg_ctl" #["-D", dataDir, "-l", logFile, "-w", "-t", "15", "-o", pgOpts, "start"]) then
    let logTail ← readFileQuiet ⟨logFile⟩; rmQuiet sockDir; throw s!"{e}{if logTail.isEmpty then "" else "\n" ++ logTail}"
  let suUrl := mkLocalUrl "postgres" localSuPass port; let appBaseUrl := mkLocalUrl localAppUser localAppPass port
  if let .error e ← liftIO (execDdl suUrl ensureLocalRolesSql) then
    discard <| liftIO (runCmd s!"{binDir}/pg_ctl" #["-D", dataDir, "-m", "immediate", "stop"]); rmQuiet sockDir
    throw s!"failed creating local roles `{localAppUser}`/`{localMigUser}`: {e}"
  return { binDir, dataDir, sockDir, port, suUrl, appBaseUrl }

def stopCluster (h : ClusterHandle) : IO Unit := do
  clearPool; discard <| runCmd s!"{h.binDir}/pg_ctl" #["-D", h.dataDir, "-m", "immediate", "stop"]; rmQuiet h.sockDir

initialize sharedBaseUrlRef : IO.Ref (Option String) ← IO.mkRef none
initialize ensuredDbsRef : IO.Ref (Std.HashMap String String) ← IO.mkRef {}
initialize ensuredTwoRoleDbsRef : IO.Ref (Std.HashMap String (String × String)) ← IO.mkRef {}
def setSharedBaseUrl? (url? : Option String) : IO Unit := do sharedBaseUrlRef.set url?; ensuredDbsRef.set {}; ensuredTwoRoleDbsRef.set {}
def getSharedBaseUrl? : IO (Option String) := sharedBaseUrlRef.get

def ensureDatabase (appBaseUrl dbName : String) : IO (Except String String) := ExceptT.run do
  let safe := sanitizeDbName dbName; let cacheKey := s!"{appBaseUrl}|{safe}"
  if let some cached := (← ensuredDbsRef.get)[cacheKey]? then return cached
  let checkRes ← liftE (execParameterized appBaseUrl "SELECT 1 FROM pg_database WHERE datname = $1" #[.text safe])
  if checkRes.rows.isEmpty then
    if let .error e ← liftIO (execDdl appBaseUrl s!"CREATE DATABASE \"{safe}\"") then
      if !(e.contains "42P04" || e.contains "23505" || e.contains "already exists") then throw s!"CREATE DATABASE \"{safe}\" failed: {e}"
  let dbUrl := replaceUrlDatabase appBaseUrl safe; ensuredDbsRef.modify (·.insert cacheKey dbUrl); return dbUrl

private def ensurePersistentBaseUrl : IO (Except String String) := ExceptT.run do
  let dataDir := ".qed/pgdata"; let portFile : System.FilePath := ⟨s!"{dataDir}/qed.port"⟩
  if ← portFile.pathExists then
    if let some p := (← readFileQuiet portFile).trimAscii.toString.toNat? then
      if p > 0 && p ≤ 65535 then
        let cand := mkLocalUrl localAppUser localAppPass (UInt16.ofNat p)
        if (← liftIO (execParameterized cand "SELECT 1" #[])).isOk then sharedBaseUrlRef.set (some cand); return cand
  let h ← liftE (startCluster dataDir)
  IO.FS.writeFile portFile (toString h.port ++ "\n"); sharedBaseUrlRef.set (some h.appBaseUrl); return h.appBaseUrl

private def resolveLocalBaseUrl : IO (Except String String) := ExceptT.run do
  if let some u ← sharedBaseUrlRef.get then pure u else if let some envU ← getNonEmptyEnv "QED_LOCAL_PG_URL" then pure envU else liftE ensurePersistentBaseUrl

def resolveLocalUrl (dbName : String) : IO (Except String String) := ExceptT.run do
  liftE (ensureDatabase (← liftE resolveLocalBaseUrl) dbName)

/-- Provision a local two-role PostgreSQL database owned by `qed_migrator` (`NOSUPERUSER NOBYPASSRLS`)
    with `CONNECT` + `USAGE ON SCHEMA public` granted to `qed_app` (`NOSUPERUSER NOBYPASSRLS`, non-owner).
    Returns `(migratorDbUrl, appDbUrl)`. -/
def resolveLocalTwoRoleUrls (dbName : String) : IO (Except String (String × String)) := ExceptT.run do
  let appBaseUrl ← liftE resolveLocalBaseUrl
  let safe := sanitizeDbName dbName; let cacheKey := s!"{appBaseUrl}|{safe}"
  if let some cached := (← ensuredTwoRoleDbsRef.get)[cacheKey]? then return cached
  let parsed ← ExceptT.mk (pure (parsePgUrl appBaseUrl))
  let migBaseUrl := mkLocalUrl localMigUser localMigPass parsed.port "postgres"
  if !(← liftIO (execParameterized migBaseUrl "SELECT 1" #[])).isOk then
    let suUrl := mkLocalUrl "postgres" localSuPass parsed.port "postgres"
    liftE (execDdl suUrl ensureLocalRolesSql)
  let migDbUrl ← liftE (ensureDatabase migBaseUrl safe)
  let appDbUrl := replaceUrlDatabase appBaseUrl safe
  liftE (execDdl migDbUrl s!"GRANT CONNECT ON DATABASE \"{safe}\" TO \"{localAppUser}\"; GRANT USAGE ON SCHEMA public TO \"{localAppUser}\"")
  ensuredTwoRoleDbsRef.modify (·.insert cacheKey (migDbUrl, appDbUrl))
  return (migDbUrl, appDbUrl)

def resolveLocalMigratorUrl (dbName : String) : IO (Except String String) := (·.map Prod.fst) <$> resolveLocalTwoRoleUrls dbName
def resolveLocalTwoRoleAppUrl (dbName : String) : IO (Except String String) := (·.map Prod.snd) <$> resolveLocalTwoRoleUrls dbName

end LocalPg

/-! ### Wire & SCRAM Security Theorems -/

theorem parseScramServerFirst_bounds {s r : String} {salt : ByteArray} {it : Nat}
    (h : parseScramServerFirst s = .ok (r, salt, it)) : scramMinIters ≤ it ∧ it ≤ scramMaxIters ∧ 0 < salt.size := by
  unfold parseScramServerFirst at h
  cases hf : (s.splitOn ",").foldl scramStepFirst (.ok (none, none, none)) with
  | error e => rw [hf] at h; cases h
  | ok res =>
      rw [hf] at h; rcases res with ⟨_ | r', _ | sb, _ | it'⟩ <;> try cases h
      dsimp only [bind, Except.bind] at h
      by_cases hRng : (it' < scramMinIters || it' > scramMaxIters) = true
      · simp only [hRng, ↓reduceIte] at h; cases h
      · simp only [hRng] at h
        cases hb : Qed.Base64.decode sb with
        | error _ => rw [hb] at h; cases h
        | ok sl =>
            rw [hb] at h; by_cases hNe : sl.isEmpty = true
            · simp only [hNe, ↓reduceIte] at h; cases h
            · simp only [hNe] at h; cases h
              have h1 : ¬(it < scramMinIters ∨ it > scramMaxIters) := by simpa [Bool.or_eq_true] using hRng
              have h2 : ¬(salt.size = 0) := by simpa [ByteArray.isEmpty] using hNe
              omega

theorem verifyScramServerFinal_eq {s : String} {exp : ByteArray} (h : verifyScramServerFinal s exp = .ok ()) :
    ∃ got, parseScramServerFinal s = .ok got ∧ got = exp := by
  unfold verifyScramServerFinal at h; dsimp only [bind, Except.bind] at h
  cases hp : parseScramServerFinal s with
  | error _ => rw [hp] at h; cases h
  | ok got =>
      rw [hp] at h; dsimp only at h; split at h
      · rename_i hEq; rw [Qed.Crypto.constEqBytes_eq_beq, beq_iff_eq] at hEq; exact ⟨got, rfl, hEq⟩
      · cases h

theorem decodeFrame_rejects_oversized (buf : ByteArray) (off : Nat) (h : off + 5 ≤ buf.size)
    (hLen : (u32BEAtU32 buf (off + 1) (by omega)).toNat > pgMaxFrameBytes) : ∃ msg, decodeFrame buf off = .err msg := by
  unfold decodeFrame; simp only [h, ↓reduceDIte]
  have hge : ¬((u32BEAtU32 buf (off + 1) (by omega)).toNat < 4) := by unfold pgMaxFrameBytes at hLen; omega
  simp only [hge, hLen, ↓reduceIte]; exact ⟨_, rfl⟩

end Qed.Server.Db.PgWire

end
