import Qed.Field
import Qed.Json.Lawful
import Qed.Proto.Lawful
import Qed.Date
import Qed.Cloud.Env

namespace Qed.Server.Db

/-! ## Typed SQL Values & Wire Codecs (`SqlVal`, `ToSql`, `FromSql`) -/

inductive SqlVal where
  | null | int (v : Int) | text (v : String) | bool (v : Bool) | bytes (v : ByteArray) | float (bits : UInt64)
deriving Inhabited, DecidableEq

@[inline] def SqlVal.ofFloat (f : Float) : SqlVal := .float f.toBits
@[inline] def SqlVal.toFloat (bits : UInt64) : Float := Float.ofBits bits

private def sqlValToProtoFields : SqlVal → List (Nat × Proto.WireVal)
  | .null     => [(1, .varint 0)]
  | .int v    => [(2, ToProto.toProtoVal v)]
  | .text v   => [(3, ToProto.toProtoVal v)]
  | .bool v   => [(4, ToProto.toProtoVal v)]
  | .bytes v  => [(5, ToProto.toProtoVal v)]
  | .float b  => [(6, ToProto.toProtoVal b)]

private def sqlValFromProtoFields (fs : List (Nat × Proto.WireVal)) : Except String SqlVal :=
  match Proto.lookupField 1 fs, Proto.lookupField 2 fs, Proto.lookupField 3 fs, Proto.lookupField 4 fs, Proto.lookupField 5 fs, Proto.lookupField 6 fs with
  | some _, _, _, _, _, _ => .ok .null
  | none, some w, _, _, _, _ => (FromProto.fromProtoVal (α := Int) w).map .int
  | none, none, some w, _, _, _ => (FromProto.fromProtoVal (α := String) w).map .text
  | none, none, none, some w, _, _ => (FromProto.fromProtoVal (α := Bool) w).map .bool
  | none, none, none, none, some w, _ => (FromProto.fromProtoVal (α := ByteArray) w).map .bytes
  | none, none, none, none, none, some w => (FromProto.fromProtoVal (α := UInt64) w).map .float
  | none, none, none, none, none, none => .error "protobuf: missing SqlVal branch"

instance : ToProto SqlVal := .ofFields sqlValToProtoFields
instance : FromProto SqlVal := .ofFields sqlValFromProtoFields
instance : LawfulProto SqlVal := .ofFields sqlValToProtoFields sqlValFromProtoFields
  (by intro v _ h; cases v <;> (rw [List.mem_singleton.1 h]; exact Nat.zero_lt_succ _))
  (by intro v; cases v <;> simp [sqlValToProtoFields, sqlValFromProtoFields, Proto.lookupField, Except.map])

instance : ToJson SqlVal := ⟨fun
  | .null => .null | .int i => toJson i | .text s => .str s | .bool b => .bool b
  | .bytes bs => .obj [("bytes", toJson bs)]
  | .float b => toJson (Float.ofBits b)⟩
instance : FromJson SqlVal := ⟨fun
  | .null => .ok .null
  | j@(.num n) => match n.toInt? with | some i => .ok (.int i) | none => (fromJson (α := Float) j).map SqlVal.ofFloat
  | .str s => .ok (.text s) | .bool b => .ok (.bool b)
  | j@(.obj _) => (j.field "bytes" >>= fromJson).map .bytes
  | _ => .error "expected SQL JSON value"⟩

class ToSql (α : Type) where toSql : α → SqlVal
class FromSql (α : Type) where fromSql : SqlVal → Except String α

private def fromSqlErr {α : Type} (ty : String) : SqlVal → Except String α
  | .null => .error s!"expected {ty}, got NULL"
  | .bytes _ => .error s!"expected {ty}, got BLOB"
  | _ => .error s!"expected {ty}"

instance : ToSql String := ⟨.text⟩
instance : FromSql String := ⟨fun
  | .text s => .ok s | .int i => .ok (toString i) | .bool b => .ok (if b then "true" else "false") | v => fromSqlErr "TEXT" v⟩
instance : ToSql Int := ⟨.int⟩
instance : FromSql Int := ⟨fun
  | .int i => .ok i | .bool b => .ok (if b then 1 else 0)
  | .text s => (Qed.Str.parseInt? s).elim (.error s!"invalid INT: {s}") .ok | v => fromSqlErr "INT" v⟩
instance : ToSql Nat := ⟨fun n => .int (Int.ofNat n)⟩
instance : FromSql Nat := ⟨fun v => do
  let i ← FromSql.fromSql (α := Int) v
  if 0 ≤ i then .ok i.toNat else .error s!"expected non-negative Nat, got {i}"⟩
instance : ToSql Bool := ⟨.bool⟩
instance : FromSql Bool := ⟨fun
  | .bool b => .ok b | .int i => .ok (i != 0)
  | .text s => if s == "true" || s == "t" || s == "1" then .ok true
      else if s == "false" || s == "f" || s == "0" then .ok false else .error s!"invalid BOOL: {s}"
  | v => fromSqlErr "BOOL" v⟩
def decodeSqlHex (s : String) : Except String ByteArray :=
  Proto.decodeHex (if s.startsWith "\\x" then String.Pos.Raw.extract s ⟨2⟩ ⟨s.utf8ByteSize⟩ else s)

instance : ToSql ByteArray := ⟨.bytes⟩
instance : FromSql ByteArray := ⟨fun
  | .bytes bs => .ok bs | .text s => decodeSqlHex s | v => fromSqlErr "BLOB" v⟩
instance [ToSql α] : ToSql (Option α) := ⟨fun | none => .null | some a => ToSql.toSql a⟩
instance [FromSql α] : FromSql (Option α) := ⟨fun | .null => .ok none | v => (FromSql.fromSql (α := α) v).map some⟩
instance {α : Type} [Qed.StringEnum α] : ToSql α := ⟨fun x => .text (Qed.StringEnum.toWire x)⟩
instance {α : Type} [Qed.StringEnum α] : FromSql α := ⟨fun v => (FromSql.fromSql (α := String) v).bind Qed.StringEnum.ofWire⟩
instance : ToSql Qed.Date := ⟨fun d => .text (toString d)⟩
instance : FromSql Qed.Date := ⟨fun v => (FromSql.fromSql (α := String) v).bind fun s => (Qed.Date.parse? s).elim (.error s!"invalid Date '{s}' (expected YYYY-MM-DD)") .ok⟩
instance : ToSql Float := ⟨SqlVal.ofFloat⟩
instance : FromSql Float := ⟨fun
  | .float b => .ok (Float.ofBits b)
  | .int i => .ok (if i < 0 then -(Float.ofNat i.natAbs) else Float.ofNat i.toNat)
  | .text s => (Qed.Str.parseFloat? s).elim (.error s!"invalid FLOAT: {s}") .ok
  | v => fromSqlErr "FLOAT" v⟩
instance : ToSql Qed.Timestamp := ⟨fun t => .text t.toIsoString⟩
instance : FromSql Qed.Timestamp := ⟨fun v => (FromSql.fromSql (α := String) v).bind fun s => (Qed.Timestamp.parse? s).elim (.error s!"invalid Timestamp '{s}'") .ok⟩
instance : ToSql Qed.Uuid := ⟨fun u => .text u.raw⟩
instance : FromSql Qed.Uuid := ⟨fun v => (FromSql.fromSql (α := String) v).bind fun s => (Qed.Uuid.parse? s).elim (.error s!"invalid Uuid '{s}'") .ok⟩
instance : ToSql Qed.Json := ⟨fun j => .text (Qed.Json.render j)⟩
instance : FromSql Qed.Json := ⟨fun v => (FromSql.fromSql (α := String) v).bind fun s => Qed.Json.parse s⟩
instance {n : Nat} : ToSql (Qed.Vector n) := ⟨fun v => .text v.toString⟩
instance {n : Nat} : FromSql (Qed.Vector n) := ⟨fun v => (FromSql.fromSql (α := String) v).bind fun s => (Qed.Vector.parse? (n := n) s).elim (.error s!"invalid Vector({n}) '{s}'") .ok⟩

@[inline, specialize] private def findFirstByte (s : String) (p : UInt8 → Bool) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
      if h : i < s.utf8ByteSize then
        if p (s.getUTF8Byte ⟨i⟩ h) then some i else findFirstByte s p (i + 1) rem
      else none

@[inline, specialize] private def escapeAsciiWith (s : String) (escChar : Char) (p : UInt8 → Bool) : String :=
  match findFirstByte s p 0 s.utf8ByteSize with
  | none => s
  | some first =>
      let rec go (segStart i : Nat) (acc : String) : Nat → String
        | 0 => if segStart < s.utf8ByteSize then acc ++ String.Pos.Raw.extract s ⟨segStart⟩ ⟨s.utf8ByteSize⟩ else acc
        | rem + 1 =>
            if h : i < s.utf8ByteSize then
              let b := s.getUTF8Byte ⟨i⟩ h
              if p b then
                let acc := if segStart < i then acc ++ String.Pos.Raw.extract s ⟨segStart⟩ ⟨i⟩ else acc
                go (i + 1) (i + 1) ((acc.push escChar).push (Char.ofNat b.toNat)) rem
              else go segStart (i + 1) acc rem
            else if segStart < s.utf8ByteSize then acc ++ String.Pos.Raw.extract s ⟨segStart⟩ ⟨s.utf8ByteSize⟩ else acc
      go first first (if first > 0 then String.Pos.Raw.extract s ⟨0⟩ ⟨first⟩ else "") (s.utf8ByteSize - first)

private def escapePgArrayElem (s : String) : String :=
  escapeAsciiWith s '\\' fun b => b == 92 || b == 34

def encodePgArray (vals : List SqlVal) : String :=
  let encOne : SqlVal → String
    | .null => "NULL"
    | .int i => toString i
    | .bool b => if b then "t" else "f"
    | .float b => toString (Float.ofBits b)
    | .text s => "\"" ++ escapePgArrayElem s ++ "\""
    | .bytes bs => "\"\\\\x" ++ Proto.encodeHex bs ++ "\""
  "{" ++ String.intercalate "," (vals.map encOne) ++ "}"

private def parsePgArrQuoted : Nat → List Char → List Char → Except String (String × List Char)
  | 0, _, _ => .error "pg array literal: out of fuel"
  | _, [], _ => .error "pg array literal: unterminated quoted element"
  | _ + 1, '"' :: rest, acc => .ok (String.ofList acc.reverse, rest)
  | fuel + 1, '\\' :: c :: rest, acc => parsePgArrQuoted fuel rest (c :: acc)
  | _, ['\\'], _ => .error "pg array literal: trailing escape"
  | fuel + 1, c :: rest, acc => parsePgArrQuoted fuel rest (c :: acc)

private def parsePgArrUnquoted : List Char → List Char → String × List Char
  | [], acc => (String.ofList acc.reverse, [])
  | c :: rest, acc =>
      if c == ',' || c == '}' then (String.ofList acc.reverse, c :: rest)
      else parsePgArrUnquoted rest (c :: acc)

private def parsePgArrElems : Nat → List Char → List (Option String) → Except String (List (Option String))
  | 0, _, _ => .error "pg array literal: out of fuel"
  | _, [], _ => .error "pg array literal: expected '}'"
  | fuel + 1, cs, acc =>
      let res : Except String (Option String × List Char) := match cs with
        | '"' :: rest => (parsePgArrQuoted (fuel + 1) rest []).map fun (s, r) => (some s, r)
        | _ =>
            let (raw, r) := parsePgArrUnquoted cs []
            .ok (if Qed.Str.toUpper raw == "NULL" then none else some raw, r)
      res.bind fun (elem?, rest) =>
        match rest with
        | ['}'] => .ok (elem? :: acc).reverse
        | ',' :: more => parsePgArrElems fuel more (elem? :: acc)
        | _ => .error "pg array literal: expected ',' or '}'"

def parsePgArray (s : String) : Except String (List (Option String)) :=
  match s.toList with
  | '{' :: '}' :: [] => .ok []
  | '{' :: rest => parsePgArrElems (rest.length + 2) rest []
  | _ => .error s!"invalid PostgreSQL array literal '{s}'"

instance [ToSql α] : ToSql (Array α) := ⟨fun xs => .text (encodePgArray (xs.toList.map ToSql.toSql))⟩
instance [FromSql α] : FromSql (Array α) := ⟨fun v => do
  let s ← FromSql.fromSql (α := String) v
  let elems ← parsePgArray s
  let decoded ← elems.mapM fun
    | none => FromSql.fromSql (α := α) .null
    | some raw => FromSql.fromSql (α := α) (.text raw)
  return decoded.toArray⟩

instance {α : Type} {p : α → Prop} [ToSql α] : ToSql (Qed.Field p) := ⟨fun f => ToSql.toSql f.val⟩
instance {α : Type} {p : α → Prop} [FromSql α] [DecidablePred p] : FromSql (Qed.Field p) :=
  ⟨fun v => (FromSql.fromSql (α := α) v).bind (Qed.Field.parse p "database column value violated field constraint")⟩
@[inline] def toSqlLike {Row α : Type} [ToSql α] (_proj : Row → α) (v : α) : SqlVal := ToSql.toSql v

class ToSqlList (α : Type) where toSqlList : α → List SqlVal
instance [ToSql α] : ToSqlList (List α) := ⟨List.map ToSql.toSql⟩
instance [ToSql α] : ToSqlList (Array α) := ⟨fun xs => xs.toList.map ToSql.toSql⟩

def escapeLikePattern (s : String) : String :=
  escapeAsciiWith s '!' fun b => b == 33 || b == 37 || b == 95
def endsWithLikeVal (s : String) : SqlVal := .text ("%" ++ escapeLikePattern s)

/-! ## Validated SQL Identifiers (`SqlIdent` & Injection Closure) -/

@[inline] def isSqlIdentHeadChar (c : Char) : Bool := let n := c.toNat; (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 95
@[inline] def isSqlIdentBodyChar (c : Char) : Bool := let n := c.toNat; (48 ≤ n && n ≤ 57) || isSqlIdentHeadChar c
def isSafeSqlIdent (s : String) : Bool :=
  match s.toList with | [] => false | c :: cs => isSqlIdentHeadChar c && cs.all isSqlIdentBodyChar && decide (cs.length < 63)

/-- Extension names in PostgreSQL (e.g. `pg_trgm`, `vector`, `uuid-ossp`) allow hyphens in addition to identifier characters. -/
def isSafeExtName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isSqlIdentHeadChar c && cs.all (fun ch => isSqlIdentBodyChar ch || ch == '-') && decide (cs.length < 63)

def quotePgIdent (s : String) : String :=
  "\"" ++ s.replace "\"" "\"\"" ++ "\""

def escapeSqlLit (s : String) : String :=
  s.replace "'" "''"

def mkDollarTag (pfx body : String) : String :=
  let rec go (idx : Nat) : Nat → String
    | 0 => s!"${pfx}_{idx}$"
    | fuel + 1 =>
        let tag := if idx == 0 then s!"${pfx}$" else s!"${pfx}_{idx}$"
        if !body.contains tag then tag else go (idx + 1) fuel
  go 0 1000

def takeUtf8Bytes : List Char → Nat → List Char
  | [], _ => []
  | c :: cs, rem =>
      let w := c.utf8Size
      if w ≤ rem then c :: takeUtf8Bytes cs (rem - w) else []

def fnv1aHexN (digits : Nat) (bytes : ByteArray) : String :=
  let h : UInt64 := bytes.data.foldl (init := 14695981039346656037) fun acc b => (acc ^^^ b.toUInt64) * 1099511628211
  let hex : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  String.ofList <| (List.range digits).map fun i => hex[((h >>> UInt64.ofNat ((digits - 1 - i) * 4)) &&& 0xF).toNat]!

def fnv1aHex8 (bytes : ByteArray) : String := fnv1aHexN 8 bytes

/-- Fit a generated PostgreSQL identifier within `NAMEDATALEN` (63 bytes) without silent collision-prone truncation.
    Short ASCII identifiers (`≤ 63` chars and bytes) are returned unchanged. -/
def fitPgIdent (s : String) : String :=
  if s.length ≤ 63 && s.utf8ByteSize ≤ 63 then s
  else String.ofList (takeUtf8Bytes s.toList 54) ++ "_" ++ fnv1aHex8 s.toUTF8

structure SqlIdent where
  raw   : String
  valid : isSafeSqlIdent raw = true
deriving DecidableEq
instance : Inhabited SqlIdent := ⟨⟨"id", rfl⟩⟩
instance : Repr SqlIdent := ⟨fun id _ => repr id.raw⟩

/-- Safely validate a runtime string into a SQL-injection-proof `SqlIdent`. -/
def SqlIdent.ofString? (s : String) : Option SqlIdent :=
  if h : isSafeSqlIdent s = true then some ⟨s, h⟩ else none

@[simp] theorem SqlIdent.ofString?_isSome (s : String) :
    (SqlIdent.ofString? s).isSome = isSafeSqlIdent s := by
  unfold SqlIdent.ofString?; split <;> simp_all

@[simp] theorem SqlIdent.ofString?_isSome_iff (s : String) :
    (SqlIdent.ofString? s).isSome = true ↔ isSafeSqlIdent s = true := by
  rw [SqlIdent.ofString?_isSome]

theorem SqlIdent.ofString?_raw {s : String} {id : SqlIdent} (h : SqlIdent.ofString? s = some id) :
    id.raw = s := by
  unfold SqlIdent.ofString? at h; split at h
  · cases h; rfl
  · cases h

@[simp] theorem SqlIdent.ofString?_eq_some_iff (s : String) (id : SqlIdent) :
    SqlIdent.ofString? s = some id ↔ id.raw = s := by
  constructor
  · exact SqlIdent.ofString?_raw
  · intro heq; subst heq; unfold SqlIdent.ofString?; simp [id.valid]

@[simp] theorem SqlIdent.ofString?_raw_self (id : SqlIdent) :
    SqlIdent.ofString? id.raw = some id :=
  (SqlIdent.ofString?_eq_some_iff id.raw id).2 rfl

private def parseSqlIdentWire (pfx s : String) : Except String SqlIdent :=
  (SqlIdent.ofString? s).elim (.error s!"{pfx}invalid SQL identifier `{s}`") .ok
private theorem parseSqlIdentWire_raw (pfx : String) (id : SqlIdent) : parseSqlIdentWire pfx id.raw = .ok id := by
  simp [parseSqlIdentWire, SqlIdent.ofString?_raw_self]
instance : ToJson SqlIdent := .ofEquiv SqlIdent.raw
instance : FromJson SqlIdent := .ofRetract (parseSqlIdentWire "")
instance : LawfulJson SqlIdent := .ofRetract SqlIdent.raw (parseSqlIdentWire "") (parseSqlIdentWire_raw "")
instance : NonNullJson SqlIdent := ⟨nofun⟩
instance : ToProto SqlIdent := .ofEquiv SqlIdent.raw
instance : FromProto SqlIdent := .ofRetract (parseSqlIdentWire "protobuf: ")
instance : LawfulProto SqlIdent := .ofRetract SqlIdent.raw (parseSqlIdentWire "protobuf: ") (parseSqlIdentWire_raw "protobuf: ")

/-- Compile-time validated `SqlIdent` literal macro (`sql!"col_name"`).
    Uses `noWs` so `sql` remains unreserved as an ordinary identifier. -/
syntax:max "sql!" noWs str : term
macro_rules | `(sql!$s:str) => `(Qed.Server.Db.SqlIdent.mk $s rfl)

theorem isSafeSqlIdent_all_body {s : String} (h : isSafeSqlIdent s = true) :
    ∀ c ∈ s.toList, isSqlIdentBodyChar c = true := by
  unfold isSafeSqlIdent at h
  rcases hcs : s.toList with _ | ⟨hd, tl⟩
  · rw [hcs] at h; contradiction
  · rw [hcs] at h; simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact fun c hc => (List.mem_cons.1 hc).elim (fun h1 => by subst h1; simp [isSqlIdentBodyChar, h.1.1]) (h.1.2 c)

/-- No validated `SqlIdent` can ever contain quotes, semicolons, dashes, slashes, spaces, or NUL bytes. -/
theorem isSafeSqlIdent_no_inject (id : SqlIdent) :
    ∀ c ∈ id.raw.toList,
      c ≠ '\'' ∧ c ≠ '"' ∧ c ≠ ';' ∧ c ≠ '-' ∧ c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ ' ' ∧ c ≠ '\x00' := by
  intro c hc; have hb := isSafeSqlIdent_all_body id.valid c hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro heq; subst heq; simp [isSqlIdentBodyChar, isSqlIdentHeadChar] at hb)

theorem noAsciiChar_of_bytes (b : UInt8) (hb : b.toNat < 128) (s : String)
    (h : s.toByteArray.data.toList.all (· != b) = true) : ∀ c ∈ s.toList, c ≠ Char.ofNat b.toNat := by
  intro c hc heq; subst heq
  have hba : s.toByteArray = s.toList.utf8Encode := by rw [← String.toByteArray_ofList, String.ofList_toList]
  rw [hba, List.all_eq_true] at h
  have hval : (Char.ofNat b.toNat).val = b.toUInt32 := by
    have hv : Nat.isValidChar b.toNat := Or.inl (by omega)
    simp only [Char.ofNat, hv, ↓reduceDIte, UInt8.toUInt32]; rfl
  have henc : String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
    have hsz : (Char.ofNat b.toNat).utf8Size = 1 := by
      simp only [Char.utf8Size, hval]; split
      · rfl
      · rename_i hge; exfalso; apply hge; change b.toNat ≤ 0x7f; omega
    rw [String.utf8EncodeChar_eq_singleton hsz, hval]
    congr 1; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      simp only [UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32, BitVec.toNat_setWidth]; omega))
  have hmem : b ∈ s.toList.utf8Encode.data.toList := by
    simp only [List.utf8Encode, List.data_toByteArray, List.toList_toArray, List.mem_flatMap]
    exact ⟨Char.ofNat b.toNat, hc, by rw [henc]; exact List.mem_cons_self ..⟩
  simpa using h b hmem

private abbrev NoSemi (s : String) : Prop := ∀ c ∈ s.toList, c ≠ ';'
private theorem NoSemi.empty : NoSemi "" := fun _ h => nomatch h
private theorem NoSemi.app {a b : String} (ha : NoSemi a) (hb : NoSemi b) : NoSemi (a ++ b) := fun c hc =>
  (List.mem_append.1 (String.toList_append ▸ hc)).elim (ha c) (hb c)
private theorem NoSemi.lit {s : String} (h : s.toByteArray.data.toList.all (· != 59) = true := by decide +kernel) : NoSemi s :=
  noAsciiChar_of_bytes 59 (by decide) s h
private theorem NoSemi.appL {a s : String} (ha : NoSemi a) (h : s.toByteArray.data.toList.all (· != 59) = true := by decide +kernel) : NoSemi (a ++ s) :=
  ha.app (NoSemi.lit h)
private theorem NoSemi.lApp {s b : String} (hb : NoSemi b) (h : s.toByteArray.data.toList.all (· != 59) = true := by decide +kernel) : NoSemi (s ++ b) :=
  (NoSemi.lit h).app hb

def SqlIdent.quoteIdent (id : SqlIdent) : String := "\"" ++ id.raw ++ "\""
theorem SqlIdent.quoteIdent_no_semicolon (id : SqlIdent) : ∀ c ∈ id.quoteIdent.toList, c ≠ ';' :=
  (NoSemi.lApp fun c hc => (isSafeSqlIdent_no_inject id c hc).2.2.1).appL

/-! ## Typed Parameterized PostgreSQL AST (`SqlExpr`, `SqlQuery`) -/

inductive SqlBinOp      where | eq | ne | lt | le | gt | ge | and | or | add | sub | mul deriving Inhabited, DecidableEq
inductive SqlOrderDir   where | asc | desc deriving Inhabited, DecidableEq
inductive SqlAggOp      where | sum | min | max deriving Inhabited, DecidableEq
inductive SqlGroupAggOp where | count | sum | min | max deriving Inhabited, DecidableEq
inductive SqlLockMode   where | update | skipLocked | nowait deriving Inhabited, DecidableEq
inductive SqlJoinKind   where | inner | left | full deriving Inhabited, DecidableEq
inductive SqlSetOp      where | union | unionAll | intersect | except deriving Inhabited, DecidableEq
inductive SqlAggKind    where | count | sum | min | max | avg | arrayAgg | stringAgg deriving Inhabited, DecidableEq
inductive SqlWinKind    where | rowNumber | rank | denseRank | lag | lead | sum | count | avg | min | max deriving Inhabited, DecidableEq

def SqlBinOp.render : SqlBinOp → String
  | .eq  => " = "  | .ne  => " <> " | .lt  => " < "  | .le  => " <= "
  | .gt  => " > "  | .ge  => " >= " | .and => " AND " | .or  => " OR "
  | .add => " + "  | .sub => " - "  | .mul => " * "
def SqlOrderDir.render : SqlOrderDir → String | .asc => " ASC" | .desc => " DESC"
def SqlAggOp.render : SqlAggOp → String | .sum => "SUM" | .min => "MIN" | .max => "MAX"
def SqlGroupAggOp.render : SqlGroupAggOp → Option SqlIdent → String
  | .count, _ => "COUNT(*)"
  | .sum, some c => "SUM(" ++ c.quoteIdent ++ ")"
  | .min, some c => "MIN(" ++ c.quoteIdent ++ ")"
  | .max, some c => "MAX(" ++ c.quoteIdent ++ ")"
  | _, none => "COUNT(*)"
def SqlLockMode.render : SqlLockMode → String | .update => " FOR UPDATE" | .skipLocked => " FOR UPDATE SKIP LOCKED" | .nowait => " FOR UPDATE NOWAIT"
def SqlJoinKind.render : SqlJoinKind → String | .inner => " INNER JOIN " | .left => " LEFT JOIN " | .full => " FULL OUTER JOIN "
def SqlSetOp.render : SqlSetOp → String
  | .union => " UNION " | .unionAll => " UNION ALL " | .intersect => " INTERSECT " | .except => " EXCEPT "
def SqlAggKind.renderBase : SqlAggKind → Option SqlIdent → String
  | .count, none => "COUNT(*)"
  | .count, some c => "COUNT(" ++ c.quoteIdent ++ ")"
  | .sum, some c => "SUM(" ++ c.quoteIdent ++ ")"
  | .min, some c => "MIN(" ++ c.quoteIdent ++ ")"
  | .max, some c => "MAX(" ++ c.quoteIdent ++ ")"
  | .avg, some c => "AVG(" ++ c.quoteIdent ++ ")"
  | .arrayAgg, some c => "ARRAY_AGG(" ++ c.quoteIdent ++ ")"
  | .stringAgg, some c => "STRING_AGG(" ++ c.quoteIdent ++ ", ',')"
  | _, none => "COUNT(*)"
theorem SqlBinOp.render_no_semicolon (op : SqlBinOp) : ∀ c ∈ op.render.toList, c ≠ ';' := by cases op <;> exact NoSemi.lit
private theorem SqlOrderDir.render_no_semicolon (d : SqlOrderDir) : NoSemi d.render := by cases d <;> exact NoSemi.lit
theorem SqlAggOp.render_no_semicolon (op : SqlAggOp) : ∀ c ∈ op.render.toList, c ≠ ';' := by cases op <;> exact NoSemi.lit
private theorem SqlGroupAggOp.render_no_semicolon (op : SqlGroupAggOp) (col? : Option SqlIdent) : NoSemi (op.render col?) := by
  cases op <;> cases col? with
  | none => exact NoSemi.lit
  | some c => dsimp only [SqlGroupAggOp.render]; first | exact NoSemi.lit | exact (NoSemi.lApp c.quoteIdent_no_semicolon).appL
private theorem SqlLockMode.render_no_semicolon (m : SqlLockMode) : NoSemi m.render := by cases m <;> exact NoSemi.lit
private theorem SqlJoinKind.render_no_semicolon (k : SqlJoinKind) : NoSemi k.render := by cases k <;> exact NoSemi.lit
private theorem SqlSetOp.render_no_semicolon (op : SqlSetOp) : NoSemi op.render := by cases op <;> exact NoSemi.lit
private theorem SqlAggKind.renderBase_no_semicolon (k : SqlAggKind) (c? : Option SqlIdent) : NoSemi (k.renderBase c?) := by
  cases k <;> cases c? with
  | none => exact NoSemi.lit
  | some c => dsimp only [SqlAggKind.renderBase]; first | exact NoSemi.lit | exact (NoSemi.lApp c.quoteIdent_no_semicolon).appL

abbrev nat_toString_digits := Qed.Str.nat_toString_digits

private theorem nat_toString_no_semicolon (n : Nat) : NoSemi (toString n) :=
  fun c hc heq => absurd (heq ▸ nat_toString_digits n c hc) (by decide)

inductive SqlFn1 where | neg | arrLen deriving Inhabited, DecidableEq
def SqlFn1.parts : SqlFn1 → String × String
  | .neg => ("(-(", "))")
  | .arrLen => ("COALESCE(CARDINALITY(", "), 0)")
private theorem SqlFn1.parts_no_semicolon (op : SqlFn1) : NoSemi op.parts.1 ∧ NoSemi op.parts.2 := by
  cases op <;> exact ⟨NoSemi.lit, NoSemi.lit⟩

inductive SqlFn2 where
  | coalesce | regex | iregex | jsonbGetText | jsonbHasKey | jsonbContains
  | arrElemIn | arrContains | arrOverlaps | trgmSim | vecCosine | vecL2 | vecIp
deriving Inhabited, DecidableEq

def SqlFn2.parts : SqlFn2 → String × String × String
  | .coalesce => ("COALESCE(", ", ", ")")
  | .regex => ("(", " ~ ", ")")
  | .iregex => ("(", " ~* ", ")")
  | .jsonbGetText => ("(", " ->> ", ")")
  | .jsonbHasKey => ("jsonb_exists(", ", ", ")")
  | .jsonbContains => ("(", " @> CAST(", " AS JSONB))")
  | .arrElemIn => ("(", " = ANY(", "))")
  | .arrContains => ("(", " @> ", ")")
  | .arrOverlaps => ("(", " && ", ")")
  | .trgmSim => ("similarity(", ", ", ")")
  | .vecCosine => ("(", " <=> CAST(", " AS vector))")
  | .vecL2 => ("(", " <-> CAST(", " AS vector))")
  | .vecIp => ("(", " <#> CAST(", " AS vector))")

private theorem SqlFn2.parts_no_semicolon (op : SqlFn2) : NoSemi op.parts.1 ∧ NoSemi op.parts.2.1 ∧ NoSemi op.parts.2.2 := by
  cases op <;> exact ⟨NoSemi.lit, NoSemi.lit, NoSemi.lit⟩

inductive SqlNullsOrder where | default | first | last deriving Inhabited, DecidableEq
def SqlNullsOrder.render : SqlNullsOrder → String | .default => "" | .first => " NULLS FIRST" | .last => " NULLS LAST"
private theorem SqlNullsOrder.render_no_semicolon (n : SqlNullsOrder) : NoSemi n.render := by
  cases n
  · exact NoSemi.empty
  · exact NoSemi.lit
  · exact NoSemi.lit

inductive SqlColType where
  | text | int | bool | bytes | float | timestamptz | uuid | jsonb
  | array (elem : SqlColType)
  | vector (dim : Nat)
deriving Inhabited, DecidableEq

def SqlColType.render : SqlColType → String
  | .text => "TEXT" | .int => "BIGINT" | .bool => "BOOLEAN" | .bytes => "BYTEA"
  | .float => "DOUBLE PRECISION" | .timestamptz => "TIMESTAMPTZ" | .uuid => "UUID" | .jsonb => "JSONB"
  | .array e => e.render ++ "[]"
  | .vector n => "VECTOR(" ++ toString n ++ ")"

private theorem SqlColType.render_no_semicolon : ∀ t : SqlColType, NoSemi t.render
  | .text | .int | .bool | .bytes | .float | .timestamptz | .uuid | .jsonb => NoSemi.lit
  | .array e => (render_no_semicolon e).appL
  | .vector n => (NoSemi.lApp (nat_toString_no_semicolon n)).appL

inductive SqlExpr where
  | litTrue | litFalse | col (name : SqlIdent) | qualCol (tableOrAlias name : SqlIdent) | param (val : SqlVal)
  | binOp (op : SqlBinOp) (lhs rhs : SqlExpr)
  | not (e : SqlExpr) | isNull (e : SqlExpr) | isNotNull (e : SqlExpr) | strLen (e : SqlExpr)
  | lower (e : SqlExpr) | upper (e : SqlExpr)
  | like (lhs rhs : SqlExpr) | ilike (lhs rhs : SqlExpr) | startsWith (lhs rhs : SqlExpr) | contains (lhs rhs : SqlExpr)
  | inList (lhs : SqlExpr) (vals : List SqlVal)
  | fn1 (op : SqlFn1) (e : SqlExpr)
  | fn2 (op : SqlFn2) (lhs rhs : SqlExpr)
  | ftsMatch (lang : SqlIdent) (cols : List SqlIdent) (query : SqlExpr)
  | ftsRank (lang : SqlIdent) (cols : List SqlIdent) (query : SqlExpr)
  | existsSubquery (subTable alias : SqlIdent) (pred : SqlExpr)
  | groupAgg (op : SqlGroupAggOp) (col? : Option SqlIdent)
  | aggExpr (kind : SqlAggKind) (col? : Option SqlIdent)
  | aggFiltered (kind : SqlAggKind) (col? : Option SqlIdent) (filter : SqlExpr)
  | aggString (col : SqlIdent) (sep : SqlVal)
deriving Inhabited

/-- Exact SQL lowering for `some(col) == opt` / `some(col) != opt` against a runtime `Option` parameter. -/
@[inline] def sqlEqSome {α : Type} [ToSql α] (lhs : SqlExpr) (opt : Option α) (neg : Bool := false) : SqlExpr :=
  match opt with
  | none => if neg then .litTrue else .litFalse
  | some v => .binOp (if neg then .ne else .eq) lhs (.param (ToSql.toSql v))

/-- Replaces every runtime `SqlVal` payload with `.null`, preserving the exact AST skeleton. -/
def SqlExpr.eraseVals : SqlExpr → SqlExpr
  | .litTrue => .litTrue | .litFalse => .litFalse | .col name => .col name | .qualCol t c => .qualCol t c | .param _ => .param .null
  | .binOp op l r => .binOp op l.eraseVals r.eraseVals | .not e => .not e.eraseVals
  | .isNull e => .isNull e.eraseVals | .isNotNull e => .isNotNull e.eraseVals | .strLen e => .strLen e.eraseVals
  | .lower e => .lower e.eraseVals | .upper e => .upper e.eraseVals
  | .like l r => .like l.eraseVals r.eraseVals | .ilike l r => .ilike l.eraseVals r.eraseVals
  | .startsWith l r => .startsWith l.eraseVals r.eraseVals
  | .contains l r => .contains l.eraseVals r.eraseVals
  | .inList l vs => .inList l.eraseVals (vs.map fun _ => .null)
  | .fn1 op e => .fn1 op e.eraseVals
  | .fn2 op l r => .fn2 op l.eraseVals r.eraseVals
  | .ftsMatch lang cs q => .ftsMatch lang cs q.eraseVals | .ftsRank lang cs q => .ftsRank lang cs q.eraseVals
  | .existsSubquery st al p => .existsSubquery st al p.eraseVals
  | .groupAgg op c? => .groupAgg op c?
  | .aggExpr k c? => .aggExpr k c?
  | .aggFiltered k c? f => .aggFiltered k c? f.eraseVals
  | .aggString c _ => .aggString c .null

def SqlExpr.usesTrgm : SqlExpr → Bool
  | .fn2 .trgmSim _ _ => true
  | .binOp _ l r | .like l r | .ilike l r | .startsWith l r | .contains l r | .fn2 _ l r => l.usesTrgm || r.usesTrgm
  | .not e | .isNull e | .isNotNull e | .strLen e | .lower e | .upper e
  | .inList e _ | .fn1 _ e | .ftsMatch _ _ e | .ftsRank _ _ e | .existsSubquery _ _ e | .aggFiltered _ _ e => e.usesTrgm
  | _ => false

structure SqlOrderSpec where
  expr  : SqlExpr
  dir   : SqlOrderDir := .asc
  nulls : SqlNullsOrder := .default
deriving Inhabited

def SqlOrderSpec.eraseVals (o : SqlOrderSpec) : SqlOrderSpec :=
  { o with expr := o.expr.eraseVals }

abbrev SqlExpr.sameShape (e₁ e₂ : SqlExpr) : Prop := e₁.eraseVals = e₂.eraseVals
def placeholder (idx : Nat) : String := "$" ++ toString idx

theorem placeholder_no_semicolon (idx : Nat) : ∀ c ∈ (placeholder idx).toList, c ≠ ';' :=
  NoSemi.lApp (nat_toString_no_semicolon idx)

/-- Generic comma-separated SQL clause compiler threading bound parameters. -/
private def compileSepList {α : Type} (f : α → Array SqlVal → String × Array SqlVal) :
    List α → Array SqlVal → String × Array SqlVal
  | [], p => ("", p) | [x], p => f x p
  | x :: y :: rest, p => let (sx, p1) := f x p; let (tail, p2) := compileSepList f (y :: rest) p1; (sx ++ ", " ++ tail, p2)

private abbrev SameCompile (r₁ r₂ : String × Array SqlVal) : Prop := r₁.1 = r₂.1 ∧ r₁.2.size = r₂.2.size

private theorem compileSepList_eraseVals {α : Type} (f : α → Array SqlVal → String × Array SqlVal) (g : α → α)
    (hf : ∀ a p₁ p₂, p₁.size = p₂.size → SameCompile (f a p₁) (f (g a) p₂)) :
    ∀ (xs : List α) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileSepList f xs p₁) (compileSepList f (xs.map g) p₂)
  | [], _, _, h => ⟨rfl, h⟩ | [x], p₁, p₂, h => hf x p₁ p₂ h
  | x :: y :: rest, p₁, p₂, h =>
      let ⟨h1, h2⟩ := hf x p₁ p₂ h; let ⟨h3, h4⟩ := compileSepList_eraseVals f g hf (y :: rest) _ _ h2
      ⟨by simp [compileSepList, h1, h3], h4⟩

private theorem compileSepList_no_semicolon {α : Type} (f : α → Array SqlVal → String × Array SqlVal)
    (hf : ∀ a p, NoSemi (f a p).1) : ∀ (xs : List α) (p : Array SqlVal), NoSemi (compileSepList f xs p).1
  | [], _ => fun _ h => nomatch h | [x], p => hf x p
  | x :: y :: rest, p => (hf x p).appL.app (compileSepList_no_semicolon f hf (y :: rest) (f x p).2)

private def compileInParams : List SqlVal → Array SqlVal → String × Array SqlVal :=
  compileSepList (α := SqlVal) fun v p => (placeholder (p.size + 1), p.push v)
private theorem compileInParams_eraseVals :
    ∀ (vs : List SqlVal) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileInParams vs p₁) (compileInParams (vs.map fun _ => .null) p₂) :=
  compileSepList_eraseVals (α := SqlVal) _ (fun _ => .null) fun _ _ _ h => ⟨by simp [h], by simp [h]⟩
private theorem compileInParams_no_semicolon :
    ∀ (vs : List SqlVal) (p : Array SqlVal), NoSemi (compileInParams vs p).1 :=
  compileSepList_no_semicolon (α := SqlVal) _ fun _ p => placeholder_no_semicolon (p.size + 1)

private def zipValsWithTypes : List SqlVal → List SqlColType → List (SqlVal × Option SqlColType)
  | [], _ => [] | v :: vs, [] => (v, none) :: zipValsWithTypes vs []
  | v :: vs, t :: ts => (v, some t) :: zipValsWithTypes vs ts
private theorem zipValsWithTypes_map_null : ∀ (vs : List SqlVal) (ts : List SqlColType),
    zipValsWithTypes (vs.map fun _ => .null) ts = (zipValsWithTypes vs ts).map fun (_, ty?) => (.null, ty?)
  | [], _ => rfl
  | _ :: vs, [] => congrArg _ (zipValsWithTypes_map_null vs [])
  | _ :: vs, _ :: ts => congrArg _ (zipValsWithTypes_map_null vs ts)
private def compileSelectParams : List (SqlVal × Option SqlColType) → Array SqlVal → String × Array SqlVal :=
  compileSepList (α := SqlVal × Option SqlColType) fun (v, ty?) p =>
    let ph := placeholder (p.size + 1)
    (match ty? with | some ty => "CAST(" ++ ph ++ " AS " ++ ty.render ++ ")" | none => ph, p.push v)
private theorem compileSelectParams_eraseVals :
    ∀ (vs : List (SqlVal × Option SqlColType)) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileSelectParams vs p₁) (compileSelectParams (vs.map fun (_, ty?) => (.null, ty?)) p₂) :=
  compileSepList_eraseVals (α := SqlVal × Option SqlColType) _ (fun (_, ty?) => (.null, ty?)) fun (_, ty?) _ _ h =>
    ⟨by cases ty? <;> simp [h], by simp [h]⟩
private theorem compileSelectParams_no_semicolon :
    ∀ (vs : List (SqlVal × Option SqlColType)) (p : Array SqlVal), NoSemi (compileSelectParams vs p).1 :=
  compileSepList_no_semicolon (α := SqlVal × Option SqlColType) _ fun (_, ty?) p => by
    cases ty?
    · exact placeholder_no_semicolon (p.size + 1)
    · exact NoSemi.lApp (placeholder_no_semicolon (p.size + 1)) |>.appL |>.app (SqlColType.render_no_semicolon _) |>.appL

@[inline] private def wrap1 (pre suf : String) (r : String × Array SqlVal) : String × Array SqlVal := (pre ++ r.1 ++ suf, r.2)
@[inline] private def wrap2 (pre mid suf : String) (f g : Array SqlVal → String × Array SqlVal) (p : Array SqlVal) :
    String × Array SqlVal := let (s1, p1) := f p; let (s2, p2) := g p1; (pre ++ s1 ++ mid ++ s2 ++ suf, p2)

private theorem wrap1_eq {pre suf : String} {r₁ r₂ : String × Array SqlVal} (h : SameCompile r₁ r₂) :
    SameCompile (wrap1 pre suf r₁) (wrap1 pre suf r₂) := ⟨by simp [wrap1, h.1], h.2⟩
private theorem wrap2_eq {pre₁ pre₂ mid suf : String} {f₁ f₂ g₁ g₂ : Array SqlVal → String × Array SqlVal}
    {p₁ p₂ : Array SqlVal} (hpre : pre₁ = pre₂) (hf : SameCompile (f₁ p₁) (f₂ p₂))
    (hg : ∀ q₁ q₂, q₁.size = q₂.size → SameCompile (g₁ q₁) (g₂ q₂)) :
    SameCompile (wrap2 pre₁ mid suf f₁ g₁ p₁) (wrap2 pre₂ mid suf f₂ g₂ p₂) :=
  let ⟨h3, h4⟩ := hg _ _ hf.2; ⟨by simp [wrap2, hpre, hf.1, h3], h4⟩
private theorem wrap1_no_semi {pre suf : String} {r : String × Array SqlVal}
    (hp : NoSemi pre) (hr : NoSemi r.1) (hs : NoSemi suf) : NoSemi (wrap1 pre suf r).1 := (hp.app hr).app hs
private theorem wrap2_no_semi {pre mid suf : String} {f g : Array SqlVal → String × Array SqlVal} {p : Array SqlVal}
    (hp : NoSemi pre) (hf : NoSemi (f p).1) (hm : NoSemi mid) (hg : NoSemi (g (f p).2).1) (hs : NoSemi suf) :
    NoSemi (wrap2 pre mid suf f g p).1 := (((hp.app hf).app hm).app hg).app hs

private def renderFtsDoc (pfx : String) : List SqlIdent → String
  | [] => "''"
  | [c] => "COALESCE(" ++ pfx ++ c.quoteIdent ++ ", '')"
  | c :: d :: rest => "COALESCE(" ++ pfx ++ c.quoteIdent ++ ", '') || ' ' || " ++ renderFtsDoc pfx (d :: rest)

private theorem renderFtsDoc_no_semicolon (pfx : String) (hpfx : NoSemi pfx) : ∀ cs : List SqlIdent, NoSemi (renderFtsDoc pfx cs)
  | [] => by dsimp only [renderFtsDoc]; exact NoSemi.lit
  | [c] => ((NoSemi.lApp hpfx).app c.quoteIdent_no_semicolon).appL
  | c :: d :: rest => (((NoSemi.lApp hpfx).app c.quoteIdent_no_semicolon).appL).app (renderFtsDoc_no_semicolon pfx hpfx (d :: rest))

private theorem SqlIdent.raw_no_semicolon (id : SqlIdent) : NoSemi id.raw :=
  fun c hc => (isSafeSqlIdent_no_inject id c hc).2.2.1

def SqlExpr.compileQual (pfx : String) (e : SqlExpr) (params : Array SqlVal) : String × Array SqlVal :=
  match e with
  | .litTrue  => ("TRUE", params)
  | .litFalse => ("FALSE", params)
  | .col id   => (pfx ++ id.quoteIdent, params)
  | .qualCol t c => (t.quoteIdent ++ "." ++ c.quoteIdent, params)
  | .param v  => (placeholder (params.size + 1), params.push v)
  | .binOp op l r    => wrap2 "(" op.render ")" (l.compileQual pfx) (r.compileQual pfx) params
  | .not inner       => wrap1 "(NOT " ")" (inner.compileQual pfx params)
  | .isNull inner    => wrap1 "(" " IS NULL)" (inner.compileQual pfx params)
  | .isNotNull inner => wrap1 "(" " IS NOT NULL)" (inner.compileQual pfx params)
  | .strLen inner    => wrap1 "LENGTH(" ")" (inner.compileQual pfx params)
  | .lower inner     => wrap1 "LOWER(" ")" (inner.compileQual pfx params)
  | .upper inner     => wrap1 "UPPER(" ")" (inner.compileQual pfx params)
  | .like l r        => wrap2 "(" " LIKE " " ESCAPE '!')" (l.compileQual pfx) (r.compileQual pfx) params
  | .ilike l r       => wrap2 "(" " ILIKE " " ESCAPE '!')" (l.compileQual pfx) (r.compileQual pfx) params
  | .startsWith l r  => wrap2 "STARTS_WITH(" ", " ")" (l.compileQual pfx) (r.compileQual pfx) params
  | .contains l r    => wrap2 "(STRPOS(" ", " ") > 0)" (l.compileQual pfx) (r.compileQual pfx) params
  | .inList l vs     => match vs with
      | []     => ("FALSE", params)
      | _ :: _ => wrap2 "(" " IN (" "))" (l.compileQual pfx) (compileInParams vs) params
  | .fn1 op inner    => let (pre, suf) := op.parts; wrap1 pre suf (inner.compileQual pfx params)
  | .fn2 op l r      => let (pre, mid, suf) := op.parts; wrap2 pre mid suf (l.compileQual pfx) (r.compileQual pfx) params
  | .ftsMatch lang cs q =>
      wrap1 ("(to_tsvector('" ++ lang.raw ++ "', " ++ renderFtsDoc pfx cs ++ ") @@ websearch_to_tsquery('" ++ lang.raw ++ "', ") "))" (q.compileQual pfx params)
  | .ftsRank lang cs q =>
      wrap1 ("ts_rank(to_tsvector('" ++ lang.raw ++ "', " ++ renderFtsDoc pfx cs ++ "), websearch_to_tsquery('" ++ lang.raw ++ "', ") "))" (q.compileQual pfx params)
  | .existsSubquery st al pred =>
      wrap1 ("EXISTS (SELECT 1 FROM " ++ st.quoteIdent ++ " AS " ++ al.quoteIdent ++ " WHERE ") ")" (pred.compileQual "" params)
  | .groupAgg op c? => (op.render c?, params)
  | .aggExpr k c? => (k.renderBase c?, params)
  | .aggFiltered k c? f =>
      wrap1 (k.renderBase c? ++ " FILTER (WHERE ") ")" (f.compileQual pfx params)
  | .aggString c sep =>
      ("STRING_AGG(" ++ c.quoteIdent ++ ", " ++ placeholder (params.size + 1) ++ ")", params.push sep)

def SqlExpr.compile (e : SqlExpr) (params : Array SqlVal) : String × Array SqlVal := e.compileQual "" params

private theorem SqlExpr.compileQual_eraseVals (e : SqlExpr) :
    ∀ (pfx : String) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size → SameCompile (e.compileQual pfx p₁) (e.eraseVals.compileQual pfx p₂) := by
  induction e with
  | litTrue | litFalse | col _ | qualCol _ _ | groupAgg _ _ | aggExpr _ _ => intro _ _ _ hsz; exact ⟨rfl, hsz⟩
  | param _ | aggString _ _ => intro _ _ _ hsz; exact ⟨by simp [SqlExpr.eraseVals, SqlExpr.compileQual, hsz], by simp [SqlExpr.eraseVals, SqlExpr.compileQual, hsz]⟩
  | not _ ih | isNull _ ih | isNotNull _ ih | strLen _ ih | lower _ ih | upper _ ih | fn1 _ _ ih | ftsMatch _ _ _ ih | ftsRank _ _ _ ih | aggFiltered _ _ _ ih =>
      intro pfx p₁ p₂ hsz; exact wrap1_eq (ih pfx p₁ p₂ hsz)
  | binOp _ _ _ ihl ihr | like _ _ ihl ihr | ilike _ _ ihl ihr | startsWith _ _ ihl ihr | contains _ _ ihl ihr | fn2 _ _ _ ihl ihr =>
      intro pfx p₁ p₂ hsz; exact wrap2_eq rfl (ihl pfx p₁ p₂ hsz) (ihr pfx)
  | inList _ vs ihl =>
      intro pfx p₁ p₂ hsz; cases vs with
      | nil => exact ⟨rfl, hsz⟩
      | cons v vs' => exact wrap2_eq rfl (ihl pfx p₁ p₂ hsz) (compileInParams_eraseVals (v :: vs'))
  | existsSubquery _ _ _ ih => intro _ p₁ p₂ hsz; exact wrap1_eq (ih "" p₁ p₂ hsz)

theorem SqlExpr.compileQual_sameShape (pfx : String) {e₁ e₂ : SqlExpr} (hsh : e₁.sameShape e₂) :
    ∀ (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      (e₁.compileQual pfx p₁).1 = (e₂.compileQual pfx p₂).1 ∧
      (e₁.compileQual pfx p₁).2.size = (e₂.compileQual pfx p₂).2.size := by
  intro p₁ p₂ hsz
  have ⟨h1, h2⟩ := e₁.compileQual_eraseVals pfx p₁ p₂ hsz
  have ⟨h3, h4⟩ := e₂.compileQual_eraseVals pfx p₂ p₂ rfl
  rw [hsh] at h1 h2; exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

/-- Non-interference for `SqlExpr.compile`: changing runtime parameter values leaves the
    compiled SQL string AND parameter count bit-for-bit identical. -/
theorem SqlExpr.compile_sameShape {e₁ e₂ : SqlExpr} (hsh : e₁.sameShape e₂) :
    ∀ (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      (e₁.compile p₁).1 = (e₂.compile p₂).1 ∧ (e₁.compile p₁).2.size = (e₂.compile p₂).2.size :=
  SqlExpr.compileQual_sameShape "" hsh

private theorem SqlExpr.compileQual_no_semicolon_aux (e : SqlExpr) :
    ∀ (pfx : String), (∀ c ∈ pfx.toList, c ≠ ';') → ∀ (params : Array SqlVal), ∀ c ∈ (e.compileQual pfx params).1.toList, c ≠ ';' := by
  induction e with
  | litTrue | litFalse => intro _ _ _; dsimp only [SqlExpr.compileQual]; exact NoSemi.lit
  | col id => intro _ hpfx _; exact NoSemi.app hpfx id.quoteIdent_no_semicolon
  | qualCol t c => intro _ _ _; exact (NoSemi.appL t.quoteIdent_no_semicolon).app c.quoteIdent_no_semicolon
  | param _ => intro _ _ p; exact placeholder_no_semicolon (p.size + 1)
  | groupAgg op c? => intro _ _ _; exact op.render_no_semicolon c?
  | aggExpr k c? => intro _ _ _; exact k.renderBase_no_semicolon c?
  | aggFiltered k c? _ ih => intro pfx hpfx p; exact wrap1_no_semi (NoSemi.appL (k.renderBase_no_semicolon c?)) (ih pfx hpfx p) NoSemi.lit
  | aggString c _ => intro _ _ p; exact (NoSemi.lApp c.quoteIdent_no_semicolon |>.appL |>.app (placeholder_no_semicolon (p.size + 1))).appL
  | not _ ih | isNull _ ih | isNotNull _ ih | strLen _ ih | lower _ ih | upper _ ih =>
      intro pfx hpfx p; exact wrap1_no_semi NoSemi.lit (ih pfx hpfx p) NoSemi.lit
  | fn1 op _ ih =>
      intro pfx hpfx p; have ⟨h1, h2⟩ := op.parts_no_semicolon; exact wrap1_no_semi h1 (ih pfx hpfx p) h2
  | binOp op _ _ ihl ihr => intro pfx hpfx p; exact wrap2_no_semi NoSemi.lit (ihl pfx hpfx p) op.render_no_semicolon (ihr pfx hpfx _) NoSemi.lit
  | like _ _ ihl ihr | ilike _ _ ihl ihr | startsWith _ _ ihl ihr | contains _ _ ihl ihr =>
      intro pfx hpfx p; exact wrap2_no_semi NoSemi.lit (ihl pfx hpfx p) NoSemi.lit (ihr pfx hpfx _) NoSemi.lit
  | fn2 op _ _ ihl ihr =>
      intro pfx hpfx p; have ⟨h1, h2, h3⟩ := op.parts_no_semicolon; exact wrap2_no_semi h1 (ihl pfx hpfx p) h2 (ihr pfx hpfx _) h3
  | ftsMatch lang cs _ ih =>
      intro pfx hpfx p
      exact wrap1_no_semi
        (NoSemi.lApp lang.raw_no_semicolon |>.appL |>.app (renderFtsDoc_no_semicolon pfx hpfx cs) |>.appL |>.app lang.raw_no_semicolon |>.appL)
        (ih pfx hpfx p) NoSemi.lit
  | ftsRank lang cs _ ih =>
      intro pfx hpfx p
      exact wrap1_no_semi
        (NoSemi.lApp lang.raw_no_semicolon |>.appL |>.app (renderFtsDoc_no_semicolon pfx hpfx cs) |>.appL |>.app lang.raw_no_semicolon |>.appL)
        (ih pfx hpfx p) NoSemi.lit
  | inList _ vs ihl =>
      intro pfx hpfx p; cases vs with
      | nil => dsimp only [SqlExpr.compileQual]; exact NoSemi.lit
      | cons v vs' => exact wrap2_no_semi NoSemi.lit (ihl pfx hpfx p) NoSemi.lit (compileInParams_no_semicolon (v :: vs') _) NoSemi.lit
  | existsSubquery st al _ ih =>
      intro _ _ p; exact wrap1_no_semi (NoSemi.lApp st.quoteIdent_no_semicolon |>.appL |>.app al.quoteIdent_no_semicolon |>.appL) (ih "" NoSemi.empty p) NoSemi.lit

theorem SqlExpr.compileQual_no_semicolon (pfx : String) (hpfx : ∀ c ∈ pfx.toList, c ≠ ';') (e : SqlExpr) :
    ∀ (params : Array SqlVal), ∀ c ∈ (e.compileQual pfx params).1.toList, c ≠ ';' :=
  SqlExpr.compileQual_no_semicolon_aux e pfx hpfx

theorem SqlExpr.compile_no_semicolon (e : SqlExpr) :
    ∀ (params : Array SqlVal), ∀ c ∈ (e.compile params).1.toList, c ≠ ';' :=
  SqlExpr.compileQual_no_semicolon "" (fun _ h => nomatch h) e

inductive SqlGroupOrderBy where
  | col (name : SqlIdent) (dir : SqlOrderDir)
  | agg (dir : SqlOrderDir)
deriving Inhabited

private def renderSepStrings {α : Type} (f : α → String) : List α → String
  | [] => "" | [x] => f x | x :: y :: rest => f x ++ ", " ++ renderSepStrings f (y :: rest)
private theorem renderSepStrings_no_semicolon {α : Type} (f : α → String) (hf : ∀ x, NoSemi (f x)) :
    ∀ xs : List α, NoSemi (renderSepStrings f xs)
  | [] => NoSemi.empty | [x] => hf x
  | x :: y :: rest => (hf x).appL.app (renderSepStrings_no_semicolon f hf (y :: rest))

private def renderGroupOrderBy (aggSql : String) (obs : List SqlGroupOrderBy) : String :=
  if obs.isEmpty then ""
  else " ORDER BY " ++ renderSepStrings (fun | .col c d => c.quoteIdent ++ d.render | .agg d => aggSql ++ d.render) obs
private theorem renderGroupOrderBy_no_semicolon (aggSql : String) (hAgg : NoSemi aggSql) (obs : List SqlGroupOrderBy) :
    NoSemi (renderGroupOrderBy aggSql obs) := by
  unfold renderGroupOrderBy; split
  · exact NoSemi.empty
  · exact NoSemi.lApp (renderSepStrings_no_semicolon _ (fun | .col c d => NoSemi.app c.quoteIdent_no_semicolon d.render_no_semicolon | .agg d => hAgg.app d.render_no_semicolon) obs)

structure SqlAggSpec where
  kind    : SqlAggKind
  col?    : Option SqlIdent := none
  sep     : SqlVal := .text ","
  filter? : Option SqlExpr := none
deriving Inhabited

def SqlAggSpec.eraseVals (a : SqlAggSpec) : SqlAggSpec :=
  { a with sep := .null, filter? := a.filter?.map SqlExpr.eraseVals }

def SqlAggSpec.usesTrgm (a : SqlAggSpec) : Bool := a.filter?.any SqlExpr.usesTrgm

def SqlAggSpec.toSqlExpr (a : SqlAggSpec) : SqlExpr :=
  match a.kind, a.col? with
  | .stringAgg, some c => .aggString c a.sep
  | _, _ => match a.filter? with
      | none => .aggExpr a.kind a.col?
      | some f => .aggFiltered a.kind a.col? f

private theorem SqlAggSpec.toSqlExpr_eraseVals (a : SqlAggSpec) :
    a.eraseVals.toSqlExpr = a.toSqlExpr.eraseVals := by
  cases a with | mk k c? s f? =>
    cases k <;> cases c? <;> cases f? <;> rfl

structure SqlWinSpec where
  kind        : SqlWinKind
  col?        : Option SqlIdent := none
  offset?     : Option Nat := none
  partitionBy : List SqlIdent := []
  orderBy     : List SqlOrderSpec := []
deriving Inhabited

def SqlWinSpec.eraseVals (w : SqlWinSpec) : SqlWinSpec :=
  { w with orderBy := w.orderBy.map SqlOrderSpec.eraseVals }

def SqlWinSpec.usesTrgm (w : SqlWinSpec) : Bool := w.orderBy.any (·.expr.usesTrgm)

def SqlWinSpec.renderHead (w : SqlWinSpec) : String :=
  match w.kind, w.col? with
  | .rowNumber, _ => "ROW_NUMBER()" | .rank, _ => "RANK()" | .denseRank, _ => "DENSE_RANK()" | .count, _ => "COUNT(*)"
  | .sum, some c => "SUM(" ++ c.quoteIdent ++ ")" | .avg, some c => "AVG(" ++ c.quoteIdent ++ ")"
  | .min, some c => "MIN(" ++ c.quoteIdent ++ ")" | .max, some c => "MAX(" ++ c.quoteIdent ++ ")"
  | .lag, some c => "LAG(" ++ c.quoteIdent ++ ", " ++ toString (w.offset?.getD 1) ++ ")"
  | .lead, some c => "LEAD(" ++ c.quoteIdent ++ ", " ++ toString (w.offset?.getD 1) ++ ")"
  | _, none => "COUNT(*)"

private theorem SqlWinSpec.renderHead_no_semicolon (w : SqlWinSpec) : NoSemi w.renderHead := by
  cases w with | mk k c? off _ _ =>
    cases c? with
    | none => cases k <;> (dsimp only [SqlWinSpec.renderHead]; exact NoSemi.lit)
    | some c =>
        cases k with
        | rowNumber | rank | denseRank | count => dsimp only [SqlWinSpec.renderHead]; exact NoSemi.lit
        | sum | avg | min | max => dsimp only [SqlWinSpec.renderHead]; exact (NoSemi.lApp c.quoteIdent_no_semicolon).appL
        | lag | lead => dsimp only [SqlWinSpec.renderHead]; exact (((NoSemi.lApp c.quoteIdent_no_semicolon).appL).app (nat_toString_no_semicolon _)).appL

structure SqlSelectArm where
  table     : SqlIdent
  cols      : List SqlIdent
  whereExpr : SqlExpr
  distinct  : Bool := false
deriving Inhabited

def SqlSelectArm.eraseVals (a : SqlSelectArm) : SqlSelectArm := { a with whereExpr := a.whereExpr.eraseVals }
def SqlSelectArm.usesTrgm (a : SqlSelectArm) : Bool := a.whereExpr.usesTrgm

structure SqlCteDef where
  alias     : SqlIdent
  table     : SqlIdent
  cols      : List SqlIdent
  aggs      : List SqlAggSpec := []
  whereExpr : SqlExpr
  having?   : Option SqlExpr := none
  orderBy   : List SqlOrderSpec := []
  limit?    : Option Nat := none
  offset?   : Option Nat := none
  distinct  : Bool := false
deriving Inhabited

def SqlCteDef.eraseVals (d : SqlCteDef) : SqlCteDef :=
  { d with aggs := d.aggs.map SqlAggSpec.eraseVals, whereExpr := d.whereExpr.eraseVals,
           having? := d.having?.map SqlExpr.eraseVals, orderBy := d.orderBy.map SqlOrderSpec.eraseVals }
def SqlCteDef.usesTrgm (d : SqlCteDef) : Bool :=
  d.whereExpr.usesTrgm || d.aggs.any SqlAggSpec.usesTrgm || d.having?.any SqlExpr.usesTrgm || d.orderBy.any (·.expr.usesTrgm)

structure SqlJoinStep where
  kind         : SqlJoinKind := .inner
  leftAliasIdx : Nat := 0
  rightTable   : SqlIdent
  rightCols    : List SqlIdent
  leftJoinCol  : SqlIdent
  rightJoinCol : SqlIdent
  rightWhere   : SqlExpr
  onExpr?      : Option SqlExpr := none
deriving Inhabited

def SqlJoinStep.eraseVals (s : SqlJoinStep) : SqlJoinStep :=
  { s with rightWhere := s.rightWhere.eraseVals, onExpr? := s.onExpr?.map SqlExpr.eraseVals }

inductive SqlQuery where
  | select (table : SqlIdent) (cols : List SqlIdent) (whereExpr : SqlExpr)
           (orderBy : List (SqlIdent × SqlOrderDir) := []) (limit offset : Option Nat := none)
           (distinct : Bool := false) (forUpdate? : Option SqlLockMode := none)
           (orderExprs : List SqlOrderSpec := []) (scoreExpr? : Option SqlExpr := none)
  | selectAll (table : SqlIdent) (whereExpr : SqlExpr)
              (orderBy : List (SqlIdent × SqlOrderDir) := []) (limit offset : Option Nat := none)
  | selectSchema (schema table : SqlIdent) (cols : List SqlIdent) (whereExpr : SqlExpr)
                 (orderBy : List (SqlIdent × SqlOrderDir) := []) (limit offset : Option Nat := none)
  | count  (table : SqlIdent) (whereExpr : SqlExpr) (distinctCols : List SqlIdent := [])
  | countSchema (schema table : SqlIdent) (whereExpr : SqlExpr)
  | aggregate (op : SqlAggOp) (table col : SqlIdent) (whereExpr : SqlExpr)
  | groupAggregate (op : SqlGroupAggOp) (table : SqlIdent) (groupCols : List SqlIdent)
                   (aggCol? : Option SqlIdent) (whereExpr : SqlExpr)
                   (orderBy : List SqlGroupOrderBy := []) (limit offset : Option Nat := none)
                   (having? : Option SqlExpr := none)
  | multiAgg (table : SqlIdent) (groupCols : List SqlIdent) (aggs : List SqlAggSpec)
             (whereExpr : SqlExpr) (having? : Option SqlExpr := none)
             (orderBy : List SqlOrderSpec := []) (limit offset : Option Nat := none)
  | windowSelect (table : SqlIdent) (cols : List SqlIdent) (wins : List SqlWinSpec)
                 (whereExpr : SqlExpr) (qualify? : Option SqlExpr := none)
                 (orderExprs : List SqlOrderSpec := []) (limit offset : Option Nat := none)
  | setOp (first : SqlSelectArm) (rest : List (SqlSetOp × SqlSelectArm))
          (orderExprs : List SqlOrderSpec := []) (limit offset : Option Nat := none)
  | recurseSelect (table : SqlIdent) (cteCols outCols : List SqlIdent)
                  (seedWhere joinOn recWhere : SqlExpr) (maxDepth : Nat := 32)
                  (orderExprs : List SqlOrderSpec := []) (limit offset : Option Nat := none)
  | joinSelect (baseTable : SqlIdent) (baseCols : List SqlIdent) (baseWhere : SqlExpr)
               (joins : List SqlJoinStep)
               (orderBy : List (SqlIdent × SqlOrderDir) := []) (limit offset : Option Nat := none)
               (orderExprs : List SqlOrderSpec := []) (ctes : List SqlCteDef := [])
  | insert (table : SqlIdent) (cols : List (SqlIdent × SqlVal)) (returning : List SqlIdent)
           (guard? : Option SqlExpr := none) (colTypes : List SqlColType := [])
  | insertOrIgnore (table : SqlIdent) (cols : List (SqlIdent × SqlVal)) (conflictCols : List SqlIdent := [])
                   (returning : List SqlIdent := []) (guard? : Option SqlExpr := none) (colTypes : List SqlColType := [])
  | insertMany (table : SqlIdent) (colNames : List SqlIdent) (rows : List (List SqlVal))
               (conflictCols : List SqlIdent := []) (ignoreConflicts : Bool := false)
               (returning : List SqlIdent := []) (guard? : Option SqlExpr := none) (colTypes : List SqlColType := [])
  | upsert (table : SqlIdent) (cols : List (SqlIdent × SqlVal)) (conflictCols : List SqlIdent)
           (updateCols : List SqlIdent) (conflictWhere? : Option SqlExpr) (returning : List SqlIdent)
  | update (table : SqlIdent) (sets : List (SqlIdent × SqlExpr)) (whereExpr : SqlExpr) (returning : List SqlIdent)
  | delete (table : SqlIdent) (whereExpr : SqlExpr) (returning : List SqlIdent)
deriving Inhabited

@[reducible] def SqlQuery.isWrite : SqlQuery → Bool
  | .insert .. | .insertOrIgnore .. | .insertMany .. | .upsert .. | .update .. | .delete .. => true
  | _ => false

def SqlQuery.usesTrgm : SqlQuery → Bool
  | .select _ _ w _ _ _ _ _ oEs s? => w.usesTrgm || oEs.any (·.expr.usesTrgm) || s?.any SqlExpr.usesTrgm
  | .selectAll _ w _ _ _ | .selectSchema _ _ _ w _ _ _ | .count _ w _ | .countSchema _ _ w | .aggregate _ _ _ w | .delete _ w _ => w.usesTrgm
  | .groupAggregate _ _ _ _ w _ _ _ hav => w.usesTrgm || hav.any SqlExpr.usesTrgm
  | .multiAgg _ _ aggs w hav oEs _ _ => w.usesTrgm || aggs.any SqlAggSpec.usesTrgm || hav.any SqlExpr.usesTrgm || oEs.any (·.expr.usesTrgm)
  | .windowSelect _ _ ws w q? oEs _ _ => w.usesTrgm || ws.any SqlWinSpec.usesTrgm || q?.any SqlExpr.usesTrgm || oEs.any (·.expr.usesTrgm)
  | .setOp f rest oEs _ _ => f.usesTrgm || rest.any (·.2.usesTrgm) || oEs.any (·.expr.usesTrgm)
  | .recurseSelect _ _ _ sw jo rw _ oEs _ _ => sw.usesTrgm || jo.usesTrgm || rw.usesTrgm || oEs.any (·.expr.usesTrgm)
  | .joinSelect _ _ bw js _ _ _ oEs ctes =>
      bw.usesTrgm || js.any (fun s => s.rightWhere.usesTrgm || s.onExpr?.any SqlExpr.usesTrgm) ||
      oEs.any (·.expr.usesTrgm) || ctes.any SqlCteDef.usesTrgm
  | .insert _ _ _ g? _ | .insertOrIgnore _ _ _ _ g? _ | .insertMany _ _ _ _ _ _ g? _ => g?.any SqlExpr.usesTrgm
  | .upsert _ _ _ _ cw _ => cw.any SqlExpr.usesTrgm
  | .update _ sets w _ => w.usesTrgm || sets.any (·.2.usesTrgm)

def SqlIdent.joinQuotedPrefixed (pfx : String) : List SqlIdent → String
  | [] => "" | [c] => pfx ++ c.quoteIdent | c :: cs => pfx ++ c.quoteIdent ++ ", " ++ joinQuotedPrefixed pfx cs
abbrev SqlIdent.joinQuoted : List SqlIdent → String := SqlIdent.joinQuotedPrefixed ""

theorem SqlIdent.joinQuotedPrefixed_no_semicolon (pfx : String) (hpfx : ∀ c ∈ pfx.toList, c ≠ ';') :
    ∀ (cs : List SqlIdent), ∀ c ∈ (SqlIdent.joinQuotedPrefixed pfx cs).toList, c ≠ ';'
  | [] => NoSemi.empty
  | [x] => NoSemi.app hpfx x.quoteIdent_no_semicolon
  | x :: y :: rest => NoSemi.app hpfx x.quoteIdent_no_semicolon |>.appL |>.app (SqlIdent.joinQuotedPrefixed_no_semicolon pfx hpfx (y :: rest))

private def compileSets : List (SqlIdent × SqlExpr) → Array SqlVal → String × Array SqlVal :=
  compileSepList (α := SqlIdent × SqlExpr) fun (col, e) p => let (se, p1) := e.compile p; (col.quoteIdent ++ " = " ++ se, p1)
private theorem compileSets_eraseVals :
    ∀ (l : List (SqlIdent × SqlExpr)) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileSets l p₁) (compileSets (l.map fun (c, e) => (c, e.eraseVals)) p₂) :=
  compileSepList_eraseVals (α := SqlIdent × SqlExpr) _ (fun (c, e) => (c, e.eraseVals)) fun (_, e) p₁ p₂ hsz =>
    let ⟨h1, h2⟩ := e.compileQual_eraseVals "" p₁ p₂ hsz; ⟨by simp [SqlExpr.compile, h1], h2⟩
private theorem compileSets_no_semicolon :
    ∀ (l : List (SqlIdent × SqlExpr)) (p : Array SqlVal), NoSemi (compileSets l p).1 :=
  compileSepList_no_semicolon (α := SqlIdent × SqlExpr) _ fun (col, e) p =>
    (NoSemi.appL col.quoteIdent_no_semicolon).app (e.compile_no_semicolon p)

private def renderUpsertSets : List SqlIdent → String
  | [] => "" | [c] => c.quoteIdent ++ " = EXCLUDED." ++ c.quoteIdent
  | c :: cs => c.quoteIdent ++ " = EXCLUDED." ++ c.quoteIdent ++ ", " ++ renderUpsertSets cs
private theorem renderUpsertSets_no_semicolon : ∀ cs : List SqlIdent, NoSemi (renderUpsertSets cs)
  | [] => NoSemi.empty
  | [c] => (NoSemi.appL c.quoteIdent_no_semicolon).app c.quoteIdent_no_semicolon
  | c :: d :: rest => (NoSemi.appL c.quoteIdent_no_semicolon).app c.quoteIdent_no_semicolon |>.appL |>.app (renderUpsertSets_no_semicolon (d :: rest))

def SqlQuery.eraseVals : SqlQuery → SqlQuery
  | .select t c w o l off d fu oEs s? => .select t c w.eraseVals o l off d fu (oEs.map SqlOrderSpec.eraseVals) (s?.map SqlExpr.eraseVals)
  | .selectAll t w o l off => .selectAll t w.eraseVals o l off
  | .selectSchema sc t c w o l off => .selectSchema sc t c w.eraseVals o l off
  | .count t w dc => .count t w.eraseVals dc | .countSchema sc t w => .countSchema sc t w.eraseVals
  | .aggregate op t c w => .aggregate op t c w.eraseVals
  | .groupAggregate op t gc ac w o l off hav => .groupAggregate op t gc ac w.eraseVals o l off (hav.map SqlExpr.eraseVals)
  | .multiAgg t gc aggs w hav oEs l off =>
      .multiAgg t gc (aggs.map SqlAggSpec.eraseVals) w.eraseVals (hav.map SqlExpr.eraseVals) (oEs.map SqlOrderSpec.eraseVals) l off
  | .windowSelect t cs ws w q? oEs l off =>
      .windowSelect t cs (ws.map SqlWinSpec.eraseVals) w.eraseVals (q?.map SqlExpr.eraseVals) (oEs.map SqlOrderSpec.eraseVals) l off
  | .setOp f rest oEs l off =>
      .setOp f.eraseVals (rest.map fun (op, a) => (op, a.eraseVals)) (oEs.map SqlOrderSpec.eraseVals) l off
  | .recurseSelect t ccs ocs sw jo rw md oEs l off =>
      .recurseSelect t ccs ocs sw.eraseVals jo.eraseVals rw.eraseVals md (oEs.map SqlOrderSpec.eraseVals) l off
  | .joinSelect bt bc bw js o l off oEs ctes =>
      .joinSelect bt bc bw.eraseVals (js.map SqlJoinStep.eraseVals) o l off (oEs.map SqlOrderSpec.eraseVals) (ctes.map SqlCteDef.eraseVals)
  | .insert t cols ret g? tys => .insert t (cols.map fun (c, _) => (c, .null)) ret (g?.map SqlExpr.eraseVals) tys
  | .insertOrIgnore t cols cc ret g? tys => .insertOrIgnore t (cols.map fun (c, _) => (c, .null)) cc ret (g?.map SqlExpr.eraseVals) tys
  | .insertMany t cn rows cc ign ret g? tys => .insertMany t cn (rows.map fun r => r.map fun _ => .null) cc ign ret (g?.map SqlExpr.eraseVals) tys
  | .upsert t cols cc uc cw ret => .upsert t (cols.map fun (c, _) => (c, .null)) cc uc (cw.map SqlExpr.eraseVals) ret
  | .update t s w ret => .update t (s.map fun (c, e) => (c, e.eraseVals)) w.eraseVals ret
  | .delete t w ret => .delete t w.eraseVals ret
abbrev SqlQuery.sameShape (q₁ q₂ : SqlQuery) : Prop := q₁.eraseVals = q₂.eraseVals

def renderReturning (ret : List SqlIdent) : String :=
  if ret.isEmpty then "" else " RETURNING " ++ SqlIdent.joinQuoted ret
private theorem renderReturning_no_semicolon (ret : List SqlIdent) : NoSemi (renderReturning ret) := by
  unfold renderReturning; split
  · exact NoSemi.empty
  · exact NoSemi.lApp (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty ret)

private def renderLimitOffset (limit? offset? : Option Nat) : String :=
  match limit?, offset? with
  | none, none => "" | some n, none => " LIMIT " ++ toString n
  | some n, some off => " LIMIT " ++ toString n ++ " OFFSET " ++ toString off
  | none, some off => " OFFSET " ++ toString off
private theorem renderLimitOffset_no_semicolon (limit? offset? : Option Nat) :
    NoSemi (renderLimitOffset limit? offset?) := by
  cases limit? <;> cases offset?
  · exact NoSemi.empty
  · exact NoSemi.lApp (nat_toString_no_semicolon _)
  · exact NoSemi.lApp (nat_toString_no_semicolon _)
  · exact NoSemi.lApp (nat_toString_no_semicolon _) |>.appL |>.app (nat_toString_no_semicolon _)

private def renderOrderBy (pfx : String) (obs : List (SqlIdent × SqlOrderDir)) : String :=
  if obs.isEmpty then "" else " ORDER BY " ++ renderSepStrings (fun (col, dir) => pfx ++ col.quoteIdent ++ dir.render) obs
private theorem renderOrderBy_no_semicolon (pfx : String) (hpfx : NoSemi pfx) (obs : List (SqlIdent × SqlOrderDir)) :
    NoSemi (renderOrderBy pfx obs) := by
  unfold renderOrderBy; split
  · exact NoSemi.empty
  · exact NoSemi.lApp (renderSepStrings_no_semicolon _ (fun (col, dir) => (hpfx.app col.quoteIdent_no_semicolon).app dir.render_no_semicolon) obs)

private def compileOrderSpecList (pfx : String) : List SqlOrderSpec → Array SqlVal → String × Array SqlVal :=
  compileSepList (α := SqlOrderSpec) fun os p =>
    wrap1 "" (os.dir.render ++ os.nulls.render) (os.expr.compileQual pfx p)
private theorem compileOrderSpecList_eraseVals (pfx : String) :
    ∀ (obs : List SqlOrderSpec) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileOrderSpecList pfx obs p₁) (compileOrderSpecList pfx (obs.map SqlOrderSpec.eraseVals) p₂) :=
  compileSepList_eraseVals (α := SqlOrderSpec) _ SqlOrderSpec.eraseVals fun os p₁ p₂ hsz =>
    wrap1_eq (os.expr.compileQual_eraseVals pfx p₁ p₂ hsz)
private theorem compileOrderSpecList_no_semicolon (pfx : String) (hpfx : NoSemi pfx) :
    ∀ (obs : List SqlOrderSpec) (p : Array SqlVal), NoSemi (compileOrderSpecList pfx obs p).1 :=
  compileSepList_no_semicolon (α := SqlOrderSpec) _ fun os p =>
    wrap1_no_semi NoSemi.empty (os.expr.compileQual_no_semicolon pfx hpfx p) (os.dir.render_no_semicolon.app os.nulls.render_no_semicolon)

private def compileOrderClause (pfx : String) (obs : List (SqlIdent × SqlOrderDir)) (oEs : List SqlOrderSpec) (p : Array SqlVal) :
    String × Array SqlVal :=
  if oEs.isEmpty then (renderOrderBy pfx obs, p)
  else wrap1 " ORDER BY " "" (compileOrderSpecList pfx oEs p)
private theorem compileOrderClause_eraseVals (pfx : String) (obs : List (SqlIdent × SqlOrderDir)) (oEs : List SqlOrderSpec)
    (p₁ p₂ : Array SqlVal) (hsz : p₁.size = p₂.size) :
    SameCompile (compileOrderClause pfx obs oEs p₁) (compileOrderClause pfx obs (oEs.map SqlOrderSpec.eraseVals) p₂) := by
  unfold compileOrderClause; cases oEs with
  | nil => exact ⟨rfl, hsz⟩
  | cons x xs => exact wrap1_eq (compileOrderSpecList_eraseVals pfx (x :: xs) p₁ p₂ hsz)
private theorem compileOrderClause_no_semicolon (pfx : String) (hpfx : NoSemi pfx) (obs : List (SqlIdent × SqlOrderDir))
    (oEs : List SqlOrderSpec) (p : Array SqlVal) : NoSemi (compileOrderClause pfx obs oEs p).1 := by
  unfold compileOrderClause; split
  · exact renderOrderBy_no_semicolon pfx hpfx obs
  · exact wrap1_no_semi NoSemi.lit (compileOrderSpecList_no_semicolon pfx hpfx oEs p) NoSemi.empty

private def compileOptScore (score? : Option SqlExpr) (p : Array SqlVal) : String × Array SqlVal :=
  match score? with
  | none => ("", p)
  | some se => wrap1 ", " "" (se.compile p)
private theorem compileOptScore_eraseVals (score? : Option SqlExpr) (p₁ p₂ : Array SqlVal) (hsz : p₁.size = p₂.size) :
    SameCompile (compileOptScore score? p₁) (compileOptScore (score?.map SqlExpr.eraseVals) p₂) := by
  cases score? with
  | none => exact ⟨rfl, hsz⟩
  | some se => exact wrap1_eq (se.compileQual_eraseVals "" p₁ p₂ hsz)
private theorem compileOptScore_no_semicolon (score? : Option SqlExpr) (p : Array SqlVal) : NoSemi (compileOptScore score? p).1 := by
  cases score? with
  | none => exact NoSemi.empty
  | some se => exact wrap1_no_semi NoSemi.lit (se.compile_no_semicolon p) NoSemi.empty

private def renderLockMode : Option SqlLockMode → String | none => "" | some m => m.render
private theorem renderLockMode_no_semicolon : ∀ m : Option SqlLockMode, NoSemi (renderLockMode m)
  | none => NoSemi.empty | some m => m.render_no_semicolon

private def renderCountExpr : List SqlIdent → String
  | [] => "COUNT(*)"
  | [c] => "COUNT(DISTINCT " ++ c.quoteIdent ++ ")"
  | c :: c2 :: rest => "COUNT(DISTINCT (" ++ SqlIdent.joinQuoted (c :: c2 :: rest) ++ "))"
private theorem renderCountExpr_no_semicolon : ∀ cs : List SqlIdent, NoSemi (renderCountExpr cs)
  | [] => NoSemi.lit
  | [c] => (NoSemi.lApp c.quoteIdent_no_semicolon).appL
  | c :: c2 :: rest => (NoSemi.lApp (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty (c :: c2 :: rest))).appL

private def renderConflictTarget (conflictCols : List SqlIdent) : String :=
  if conflictCols.isEmpty then " ON CONFLICT " else " ON CONFLICT (" ++ SqlIdent.joinQuoted conflictCols ++ ") "
private theorem renderConflictTarget_no_semicolon (cc : List SqlIdent) : NoSemi (renderConflictTarget cc) := by
  unfold renderConflictTarget; split
  · exact NoSemi.lit
  · exact NoSemi.lApp (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty cc) |>.appL

private def joinAlias (idx : Nat) : String := "\"_j" ++ toString idx ++ "\""
private theorem joinAlias_no_semicolon (idx : Nat) : NoSemi (joinAlias idx) :=
  (NoSemi.lApp (nat_toString_no_semicolon idx)).appL

private def renderJoinSelectCols (idx : Nat) : List SqlJoinStep → String
  | [] => ""
  | s :: rest => ", " ++ SqlIdent.joinQuotedPrefixed (joinAlias idx ++ ".") s.rightCols ++ renderJoinSelectCols (idx + 1) rest
private theorem renderJoinSelectCols_no_semicolon (idx : Nat) : ∀ js : List SqlJoinStep, NoSemi (renderJoinSelectCols idx js)
  | [] => NoSemi.empty
  | s :: rest =>
      (NoSemi.lApp (SqlIdent.joinQuotedPrefixed_no_semicolon (joinAlias idx ++ ".") (NoSemi.appL (joinAlias_no_semicolon idx)) s.rightCols)).app
        (renderJoinSelectCols_no_semicolon (idx + 1) rest)

private def compileAggListAliased (aliased : Bool) (idx : Nat) : List SqlAggSpec → Array SqlVal → String × Array SqlVal
  | [], p => ("", p)
  | [a], p =>
      let suf := if aliased then " AS \"_a" ++ toString idx ++ "\"" else ""
      wrap1 "" suf (a.toSqlExpr.compile p)
  | a :: b :: rest, p =>
      let suf := if aliased then " AS \"_a" ++ toString idx ++ "\"" else ""
      wrap2 "" (suf ++ ", ") "" a.toSqlExpr.compile (compileAggListAliased aliased (idx + 1) (b :: rest)) p

private theorem compileAggListAliased_eraseVals (aliased : Bool) (idx : Nat) :
    ∀ (as : List SqlAggSpec) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileAggListAliased aliased idx as p₁) (compileAggListAliased aliased idx (as.map SqlAggSpec.eraseVals) p₂)
  | [], _, _, h => ⟨rfl, h⟩
  | [a], p₁, p₂, h => by
      dsimp only [List.map, compileAggListAliased]; rw [a.toSqlExpr_eraseVals]
      exact wrap1_eq (a.toSqlExpr.compileQual_eraseVals "" p₁ p₂ h)
  | a :: b :: rest, p₁, p₂, h => by
      dsimp only [List.map, compileAggListAliased]; rw [a.toSqlExpr_eraseVals]
      exact wrap2_eq rfl (a.toSqlExpr.compileQual_eraseVals "" p₁ p₂ h) (compileAggListAliased_eraseVals aliased (idx + 1) (b :: rest))

private theorem compileAggListAliased_no_semicolon (aliased : Bool) (idx : Nat) :
    ∀ (as : List SqlAggSpec) (p : Array SqlVal), NoSemi (compileAggListAliased aliased idx as p).1
  | [], _ => NoSemi.empty
  | [a], p =>
      have hSuf : NoSemi (if aliased then " AS \"_a" ++ toString idx ++ "\"" else "") := by
        cases aliased <;> first | exact NoSemi.empty | exact (NoSemi.lApp (nat_toString_no_semicolon idx)).appL
      wrap1_no_semi NoSemi.empty (a.toSqlExpr.compile_no_semicolon p) hSuf
  | a :: b :: rest, p =>
      have hSuf : NoSemi (if aliased then " AS \"_a" ++ toString idx ++ "\"" else "") := by
        cases aliased <;> first | exact NoSemi.empty | exact (NoSemi.lApp (nat_toString_no_semicolon idx)).appL
      wrap2_no_semi NoSemi.empty (a.toSqlExpr.compile_no_semicolon p) (hSuf.appL) (compileAggListAliased_no_semicolon aliased (idx + 1) (b :: rest) _) NoSemi.empty

private def compileMultiAggCore (tbl : SqlIdent) (gCols : List SqlIdent) (aggs : List SqlAggSpec) (w : SqlExpr)
    (hav? : Option SqlExpr) (oEs : List SqlOrderSpec) (lim off : Option Nat) (aliased : Bool) (p : Array SqlVal) : String × Array SqlVal :=
  let (aggSql, p1) := compileAggListAliased aliased 0 aggs p
  let selCols := if gCols.isEmpty then aggSql else if aggs.isEmpty then SqlIdent.joinQuoted gCols else SqlIdent.joinQuoted gCols ++ ", " ++ aggSql
  let (wSql, p2) := w.compile p1
  let grpSql := if gCols.isEmpty then "" else " GROUP BY " ++ SqlIdent.joinQuoted gCols
  let (havSql, p3) := match hav? with
    | none => ("", p2)
    | some h => wrap1 " HAVING " "" (h.compile p2)
  let (oSql, p4) := compileOrderClause "" [] oEs p3
  ("SELECT " ++ selCols ++ " FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ grpSql ++ havSql ++ oSql ++ renderLimitOffset lim off, p4)

private theorem compileMultiAggCore_eraseVals (tbl : SqlIdent) (gCols : List SqlIdent) (aggs : List SqlAggSpec) (w : SqlExpr)
    (hav? : Option SqlExpr) (oEs : List SqlOrderSpec) (lim off : Option Nat) (aliased : Bool)
    (p₁ p₂ : Array SqlVal) (hsz : p₁.size = p₂.size) :
    SameCompile (compileMultiAggCore tbl gCols aggs w hav? oEs lim off aliased p₁)
      (compileMultiAggCore tbl gCols (aggs.map SqlAggSpec.eraseVals) w.eraseVals (hav?.map SqlExpr.eraseVals) (oEs.map SqlOrderSpec.eraseVals) lim off aliased p₂) := by
  have ⟨hA, hszA⟩ := compileAggListAliased_eraseVals aliased 0 aggs p₁ p₂ hsz
  have ⟨hW, hszW⟩ := w.compileQual_eraseVals "" _ _ hszA
  have hEmpty : (aggs.map SqlAggSpec.eraseVals).isEmpty = aggs.isEmpty := by cases aggs <;> rfl
  cases hav? with
  | none =>
      have ⟨hO, hszO⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszW
      refine ⟨?_, hszO⟩
      dsimp only [compileMultiAggCore, SqlExpr.compile, Option.map]; rw [hA, hEmpty, hW, hO]
  | some h =>
      have ⟨hH, hszH⟩ := h.compileQual_eraseVals "" _ _ hszW
      have ⟨hO, hszO⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszH
      refine ⟨?_, hszO⟩
      dsimp only [compileMultiAggCore, SqlExpr.compile, Option.map, wrap1]; rw [hA, hEmpty, hW, hH, hO]

private theorem compileMultiAggCore_no_semicolon (tbl : SqlIdent) (gCols : List SqlIdent) (aggs : List SqlAggSpec) (w : SqlExpr)
    (hav? : Option SqlExpr) (oEs : List SqlOrderSpec) (lim off : Option Nat) (aliased : Bool) (p : Array SqlVal) :
    NoSemi (compileMultiAggCore tbl gCols aggs w hav? oEs lim off aliased p).1 := by
  have hJq := SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty gCols
  have hA := compileAggListAliased_no_semicolon aliased 0 aggs p
  have hSel : NoSemi (if gCols.isEmpty then (compileAggListAliased aliased 0 aggs p).1
      else if aggs.isEmpty then SqlIdent.joinQuoted gCols else SqlIdent.joinQuoted gCols ++ ", " ++ (compileAggListAliased aliased 0 aggs p).1) := by
    split
    · exact hA
    · split
      · exact hJq
      · exact (NoSemi.appL hJq).app hA
  have hGrp : NoSemi (if gCols.isEmpty then "" else " GROUP BY " ++ SqlIdent.joinQuoted gCols) := by
    split
    · exact NoSemi.empty
    · exact NoSemi.lApp hJq
  have hHav : NoSemi (match hav? with
      | none => ("", (w.compile (compileAggListAliased aliased 0 aggs p).2).2)
      | some h => wrap1 " HAVING " "" (h.compile (w.compile (compileAggListAliased aliased 0 aggs p).2).2)).1 := by
    cases hav? with
    | none => exact NoSemi.empty
    | some h => exact wrap1_no_semi NoSemi.lit (h.compile_no_semicolon _) NoSemi.empty
  exact NoSemi.lApp hSel |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon _)
    |>.app hGrp |>.app hHav |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] oEs _)
    |>.app (renderLimitOffset_no_semicolon lim off)

private def compileWinSpec (w : SqlWinSpec) (p : Array SqlVal) : String × Array SqlVal :=
  let partSql := if w.partitionBy.isEmpty then "" else "PARTITION BY " ++ SqlIdent.joinQuoted w.partitionBy
  let ordPfx := if w.orderBy.isEmpty then "" else if w.partitionBy.isEmpty then "ORDER BY " else " ORDER BY "
  wrap1 (w.renderHead ++ " OVER (" ++ partSql ++ ordPfx) ")" (compileOrderSpecList "" w.orderBy p)

private theorem compileWinSpec_eraseVals (w : SqlWinSpec) (p₁ p₂ : Array SqlVal) (hsz : p₁.size = p₂.size) :
    SameCompile (compileWinSpec w p₁) (compileWinSpec w.eraseVals p₂) := by
  have hOrd : (w.orderBy.map SqlOrderSpec.eraseVals).isEmpty = w.orderBy.isEmpty := by cases w.orderBy <;> rfl
  have ⟨h1, h2⟩ := compileOrderSpecList_eraseVals "" w.orderBy p₁ p₂ hsz
  refine ⟨?_, h2⟩
  dsimp only [compileWinSpec, SqlWinSpec.eraseVals, SqlWinSpec.renderHead, wrap1]; rw [hOrd, h1]

private theorem compileWinSpec_no_semicolon (w : SqlWinSpec) (p : Array SqlVal) : NoSemi (compileWinSpec w p).1 := by
  have hPart : NoSemi (if w.partitionBy.isEmpty then "" else "PARTITION BY " ++ SqlIdent.joinQuoted w.partitionBy) := by
    split
    · exact NoSemi.empty
    · exact NoSemi.lApp (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty w.partitionBy)
  have hOrdPfx : NoSemi (if w.orderBy.isEmpty then "" else if w.partitionBy.isEmpty then "ORDER BY " else " ORDER BY ") := by
    split
    · exact NoSemi.empty
    · split <;> exact NoSemi.lit
  exact wrap1_no_semi (w.renderHead_no_semicolon.appL.app hPart |>.app hOrdPfx) (compileOrderSpecList_no_semicolon "" NoSemi.empty w.orderBy p) NoSemi.lit

private def compileWinSpecs (idx : Nat) : List SqlWinSpec → Array SqlVal → String × Array SqlVal
  | [], p => ("", p)
  | [w], p => wrap1 "" (" AS \"_w" ++ toString idx ++ "\"") (compileWinSpec w p)
  | w :: w2 :: rest, p =>
      wrap2 "" (" AS \"_w" ++ toString idx ++ "\", ") "" (compileWinSpec w) (compileWinSpecs (idx + 1) (w2 :: rest)) p

private theorem compileWinSpecs_eraseVals (idx : Nat) :
    ∀ (ws : List SqlWinSpec) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileWinSpecs idx ws p₁) (compileWinSpecs idx (ws.map SqlWinSpec.eraseVals) p₂)
  | [], _, _, h => ⟨rfl, h⟩
  | [w], p₁, p₂, h => wrap1_eq (compileWinSpec_eraseVals w p₁ p₂ h)
  | w :: w2 :: rest, p₁, p₂, h => wrap2_eq rfl (compileWinSpec_eraseVals w p₁ p₂ h) (compileWinSpecs_eraseVals (idx + 1) (w2 :: rest))

private theorem compileWinSpecs_no_semicolon (idx : Nat) :
    ∀ (ws : List SqlWinSpec) (p : Array SqlVal), NoSemi (compileWinSpecs idx ws p).1
  | [], _ => NoSemi.empty
  | [w], p => wrap1_no_semi NoSemi.empty (compileWinSpec_no_semicolon w p) ((NoSemi.lApp (nat_toString_no_semicolon idx)).appL)
  | w :: w2 :: rest, p =>
      wrap2_no_semi NoSemi.empty (compileWinSpec_no_semicolon w p) ((NoSemi.lApp (nat_toString_no_semicolon idx)).appL)
        (compileWinSpecs_no_semicolon (idx + 1) (w2 :: rest) _) NoSemi.empty

private def renderWinAliases (idx : Nat) : Nat → String
  | 0 => ""
  | 1 => "\"_w" ++ toString idx ++ "\""
  | n + 2 => "\"_w" ++ toString idx ++ "\", " ++ renderWinAliases (idx + 1) (n + 1)

private theorem renderWinAliases_no_semicolon (idx : Nat) : ∀ n : Nat, NoSemi (renderWinAliases idx n)
  | 0 => NoSemi.empty
  | 1 => (NoSemi.lApp (nat_toString_no_semicolon idx)).appL
  | n + 2 => ((NoSemi.lApp (nat_toString_no_semicolon idx)).appL).app (renderWinAliases_no_semicolon (idx + 1) (n + 1))

private def compileSelectArm (a : SqlSelectArm) (p : Array SqlVal) : String × Array SqlVal :=
  let dist := if a.distinct then "DISTINCT " else ""
  wrap1 ("(SELECT " ++ dist ++ SqlIdent.joinQuoted a.cols ++ " FROM " ++ a.table.quoteIdent ++ " WHERE ") ")" (a.whereExpr.compile p)

private theorem compileSelectArm_eraseVals (a : SqlSelectArm) (p₁ p₂ : Array SqlVal) (hsz : p₁.size = p₂.size) :
    SameCompile (compileSelectArm a p₁) (compileSelectArm a.eraseVals p₂) :=
  wrap1_eq (a.whereExpr.compileQual_eraseVals "" p₁ p₂ hsz)

private theorem compileSelectArm_no_semicolon (a : SqlSelectArm) (p : Array SqlVal) : NoSemi (compileSelectArm a p).1 := by
  have hDist : NoSemi (if a.distinct then "DISTINCT " else "") := by cases a.distinct <;> first | exact NoSemi.empty | exact NoSemi.lit
  exact wrap1_no_semi (NoSemi.lApp hDist |>.app (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty a.cols) |>.appL |>.app a.table.quoteIdent_no_semicolon |>.appL)
    (a.whereExpr.compile_no_semicolon p) NoSemi.lit

private def compileSetOpRest : List (SqlSetOp × SqlSelectArm) → Array SqlVal → String × Array SqlVal
  | [], p => ("", p)
  | (op, a) :: rest, p => wrap2 op.render "" "" (compileSelectArm a) (compileSetOpRest rest) p

private theorem compileSetOpRest_eraseVals :
    ∀ (rs : List (SqlSetOp × SqlSelectArm)) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileSetOpRest rs p₁) (compileSetOpRest (rs.map fun (op, a) => (op, a.eraseVals)) p₂)
  | [], _, _, h => ⟨rfl, h⟩
  | (_, a) :: rest, p₁, p₂, h => wrap2_eq rfl (compileSelectArm_eraseVals a p₁ p₂ h) (compileSetOpRest_eraseVals rest)

private theorem compileSetOpRest_no_semicolon :
    ∀ (rs : List (SqlSetOp × SqlSelectArm)) (p : Array SqlVal), NoSemi (compileSetOpRest rs p).1
  | [], _ => NoSemi.empty
  | (op, a) :: rest, p => wrap2_no_semi op.render_no_semicolon (compileSelectArm_no_semicolon a p) NoSemi.empty (compileSetOpRest_no_semicolon rest _) NoSemi.empty

private def compileCteDef (d : SqlCteDef) (p : Array SqlVal) : String × Array SqlVal :=
  if d.aggs.isEmpty then
    let dist := if d.distinct then "DISTINCT " else ""
    let (wSql, p1) := d.whereExpr.compile p
    let (oSql, p2) := compileOrderClause "" [] d.orderBy p1
    (d.alias.quoteIdent ++ " AS (SELECT " ++ dist ++ SqlIdent.joinQuoted d.cols ++ " FROM " ++ d.table.quoteIdent ++
     " WHERE " ++ wSql ++ oSql ++ renderLimitOffset d.limit? d.offset? ++ ")", p2)
  else
    wrap1 (d.alias.quoteIdent ++ " AS (") ")" (compileMultiAggCore d.table d.cols d.aggs d.whereExpr d.having? d.orderBy d.limit? d.offset? true p)

private theorem compileCteDef_eraseVals (d : SqlCteDef) (p₁ p₂ : Array SqlVal) (hsz : p₁.size = p₂.size) :
    SameCompile (compileCteDef d p₁) (compileCteDef d.eraseVals p₂) := by
  cases d with | mk al tbl cols aggs w hav oEs lim off dist =>
    cases aggs with
    | nil =>
        have ⟨hW, hszW⟩ := w.compileQual_eraseVals "" p₁ p₂ hsz
        have ⟨hO, hszO⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszW
        refine ⟨?_, ?_⟩
        · simp only [compileCteDef, SqlCteDef.eraseVals, List.map, List.isEmpty, ↓reduceIte, SqlExpr.compile]; rw [hW, hO]
          rfl
        · simpa only [compileCteDef, SqlCteDef.eraseVals, List.map, List.isEmpty, ↓reduceIte, SqlExpr.compile] using hszO
    | cons a as =>
        simp only [compileCteDef, SqlCteDef.eraseVals, List.map, List.isEmpty, Bool.false_eq_true, ↓reduceIte]
        exact wrap1_eq (compileMultiAggCore_eraseVals tbl cols (a :: as) w hav oEs lim off true p₁ p₂ hsz)

private theorem compileCteDef_no_semicolon (d : SqlCteDef) (p : Array SqlVal) : NoSemi (compileCteDef d p).1 := by
  unfold compileCteDef; split
  · have hDist : NoSemi (if d.distinct then "DISTINCT " else "") := by cases d.distinct <;> first | exact NoSemi.empty | exact NoSemi.lit
    exact (NoSemi.appL d.alias.quoteIdent_no_semicolon) |>.app hDist |>.app (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty d.cols)
      |>.appL |>.app d.table.quoteIdent_no_semicolon |>.appL |>.app (d.whereExpr.compile_no_semicolon p)
      |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] d.orderBy _) |>.app (renderLimitOffset_no_semicolon d.limit? d.offset?) |>.appL
  · exact wrap1_no_semi (NoSemi.appL d.alias.quoteIdent_no_semicolon) (compileMultiAggCore_no_semicolon d.table d.cols d.aggs d.whereExpr d.having? d.orderBy d.limit? d.offset? true p) NoSemi.lit

private def compileCtePrefix (ctes : List SqlCteDef) (p : Array SqlVal) : String × Array SqlVal :=
  if ctes.isEmpty then ("", p) else wrap1 "WITH " " " (compileSepList compileCteDef ctes p)

private theorem compileCtePrefix_eraseVals (ctes : List SqlCteDef) (p₁ p₂ : Array SqlVal) (hsz : p₁.size = p₂.size) :
    SameCompile (compileCtePrefix ctes p₁) (compileCtePrefix (ctes.map SqlCteDef.eraseVals) p₂) := by
  unfold compileCtePrefix; cases ctes with
  | nil => exact ⟨rfl, hsz⟩
  | cons x xs => exact wrap1_eq (compileSepList_eraseVals compileCteDef SqlCteDef.eraseVals compileCteDef_eraseVals (x :: xs) p₁ p₂ hsz)

private theorem compileCtePrefix_no_semicolon (ctes : List SqlCteDef) (p : Array SqlVal) : NoSemi (compileCtePrefix ctes p).1 := by
  unfold compileCtePrefix; split
  · exact NoSemi.empty
  · exact wrap1_no_semi NoSemi.lit (compileSepList_no_semicolon compileCteDef compileCteDef_no_semicolon ctes p) NoSemi.lit

private def compileJoinStep (idx : Nat) (s : SqlJoinStep) (p : Array SqlVal) : String × Array SqlVal :=
  let rAl := joinAlias idx
  let lAl := joinAlias s.leftAliasIdx
  let defaultOn := lAl ++ "." ++ s.leftJoinCol.quoteIdent ++ " = " ++ rAl ++ "." ++ s.rightJoinCol.quoteIdent
  match s.kind, s.onExpr? with
  | .full, none =>
      let pre := " FULL OUTER JOIN (SELECT " ++ SqlIdent.joinQuoted s.rightCols ++ " FROM " ++ s.rightTable.quoteIdent ++ " WHERE "
      let suf := ") AS " ++ rAl ++ " ON (" ++ defaultOn ++ ")"
      wrap1 pre suf (s.rightWhere.compile p)
  | .full, some onE =>
      let pre := " FULL OUTER JOIN (SELECT " ++ SqlIdent.joinQuoted s.rightCols ++ " FROM " ++ s.rightTable.quoteIdent ++ " WHERE "
      let mid := ") AS " ++ rAl ++ " ON ("
      wrap2 pre mid ")" s.rightWhere.compile onE.compile p
  | _, none =>
      let pre := s.kind.render ++ s.rightTable.quoteIdent ++ " AS " ++ rAl ++ " ON (" ++ defaultOn ++ " AND "
      wrap1 pre ")" (s.rightWhere.compileQual (rAl ++ ".") p)
  | _, some onE =>
      let pre := s.kind.render ++ s.rightTable.quoteIdent ++ " AS " ++ rAl ++ " ON (("
      wrap2 pre ") AND " ")" onE.compile (s.rightWhere.compileQual (rAl ++ ".")) p

private theorem compileJoinStep_eraseVals (idx : Nat) (s : SqlJoinStep) (p₁ p₂ : Array SqlVal) (hsz : p₁.size = p₂.size) :
    SameCompile (compileJoinStep idx s p₁) (compileJoinStep idx s.eraseVals p₂) := by
  cases s with | mk k lIdx rt rcs lj rj rw on? =>
    cases k <;> cases on? with
    | none => exact wrap1_eq (rw.compileQual_eraseVals _ p₁ p₂ hsz)
    | some onE =>
        dsimp only [compileJoinStep, SqlJoinStep.eraseVals, SqlExpr.compile, Option.map]
        first
        | exact wrap2_eq rfl (onE.compileQual_eraseVals "" p₁ p₂ hsz) (rw.compileQual_eraseVals _)
        | exact wrap2_eq rfl (rw.compileQual_eraseVals "" p₁ p₂ hsz) (onE.compileQual_eraseVals "")

private theorem compileJoinStep_no_semicolon (idx : Nat) (s : SqlJoinStep) (p : Array SqlVal) : NoSemi (compileJoinStep idx s p).1 := by
  cases s with | mk k lIdx rt rcs lj rj rw on? =>
    have hRAl := joinAlias_no_semicolon idx
    have hLAl := joinAlias_no_semicolon lIdx
    have hDefOn : NoSemi (joinAlias lIdx ++ "." ++ lj.quoteIdent ++ " = " ++ joinAlias idx ++ "." ++ rj.quoteIdent) :=
      hLAl.appL |>.app lj.quoteIdent_no_semicolon |>.appL |>.app hRAl |>.appL |>.app rj.quoteIdent_no_semicolon
    have hFullPre : NoSemi (" FULL OUTER JOIN (SELECT " ++ SqlIdent.joinQuoted rcs ++ " FROM " ++ rt.quoteIdent ++ " WHERE ") :=
      NoSemi.lApp (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty rcs) |>.appL |>.app rt.quoteIdent_no_semicolon |>.appL
    cases k <;> cases on? with
    | none =>
        dsimp only [compileJoinStep]
        first
        | exact wrap1_no_semi hFullPre (rw.compile_no_semicolon p) ((NoSemi.lApp hRAl).appL |>.app hDefOn |>.appL)
        | exact wrap1_no_semi (NoSemi.lApp rt.quoteIdent_no_semicolon |>.appL |>.app hRAl |>.appL |>.app hDefOn |>.appL)
            (rw.compileQual_no_semicolon (joinAlias idx ++ ".") (NoSemi.appL hRAl) p) NoSemi.lit
    | some onE =>
        dsimp only [compileJoinStep]
        first
        | exact wrap2_no_semi hFullPre (rw.compile_no_semicolon p) ((NoSemi.lApp hRAl).appL) (onE.compile_no_semicolon _) NoSemi.lit
        | exact wrap2_no_semi (NoSemi.lApp rt.quoteIdent_no_semicolon |>.appL |>.app hRAl |>.appL)
            (onE.compile_no_semicolon p) NoSemi.lit (rw.compileQual_no_semicolon (joinAlias idx ++ ".") (NoSemi.appL hRAl) _) NoSemi.lit

private def compileJoinSteps (idx : Nat) : List SqlJoinStep → Array SqlVal → String × Array SqlVal
  | [], p => ("", p)
  | s :: rest, p => wrap2 "" "" "" (compileJoinStep idx s) (compileJoinSteps (idx + 1) rest) p

private theorem compileJoinSteps_eraseVals (idx : Nat) :
    ∀ (js : List SqlJoinStep) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileJoinSteps idx js p₁) (compileJoinSteps idx (js.map SqlJoinStep.eraseVals) p₂)
  | [], _, _, h => ⟨rfl, h⟩
  | s :: rest, p₁, p₂, h =>
      wrap2_eq rfl (compileJoinStep_eraseVals idx s p₁ p₂ h) (compileJoinSteps_eraseVals (idx + 1) rest)

private theorem compileJoinSteps_no_semicolon (idx : Nat) :
    ∀ (js : List SqlJoinStep) (p : Array SqlVal), NoSemi (compileJoinSteps idx js p).1
  | [], _ => NoSemi.empty
  | s :: rest, p =>
      wrap2_no_semi NoSemi.empty (compileJoinStep_no_semicolon idx s p) NoSemi.empty (compileJoinSteps_no_semicolon (idx + 1) rest _) NoSemi.empty

private def compileValuesRows : List (List SqlVal) → Array SqlVal → String × Array SqlVal :=
  compileSepList (α := List SqlVal) fun vs p => wrap1 "(" ")" (compileInParams vs p)
private theorem compileValuesRows_eraseVals :
    ∀ (rows : List (List SqlVal)) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileValuesRows rows p₁) (compileValuesRows (rows.map fun r => r.map fun _ => .null) p₂) :=
  compileSepList_eraseVals (α := List SqlVal) _ (fun r => r.map fun _ => .null) fun vs p₁ p₂ h =>
    wrap1_eq (compileInParams_eraseVals vs p₁ p₂ h)
private theorem compileValuesRows_no_semicolon :
    ∀ (rows : List (List SqlVal)) (p : Array SqlVal), NoSemi (compileValuesRows rows p).1 :=
  compileSepList_no_semicolon (α := List SqlVal) _ fun vs p =>
    wrap1_no_semi NoSemi.lit (compileInParams_no_semicolon vs p) NoSemi.lit

private def compileTypedValuesRows (colTypes : List SqlColType) : List (List SqlVal) → Array SqlVal → String × Array SqlVal :=
  compileSepList (α := List SqlVal) fun vs p => wrap1 "(" ")" (compileSelectParams (zipValsWithTypes vs colTypes) p)
private theorem compileTypedValuesRows_eraseVals (colTypes : List SqlColType) :
    ∀ (rows : List (List SqlVal)) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileTypedValuesRows colTypes rows p₁) (compileTypedValuesRows colTypes (rows.map fun r => r.map fun _ => .null) p₂) :=
  compileSepList_eraseVals (α := List SqlVal) _ (fun r => r.map fun _ => .null) fun vs p₁ p₂ h => by
    rw [zipValsWithTypes_map_null]; exact wrap1_eq (compileSelectParams_eraseVals (zipValsWithTypes vs colTypes) p₁ p₂ h)
private theorem compileTypedValuesRows_no_semicolon (colTypes : List SqlColType) :
    ∀ (rows : List (List SqlVal)) (p : Array SqlVal), NoSemi (compileTypedValuesRows colTypes rows p).1 :=
  compileSepList_no_semicolon (α := List SqlVal) _ fun vs p =>
    wrap1_no_semi NoSemi.lit (compileSelectParams_no_semicolon (zipValsWithTypes vs colTypes) p) NoSemi.lit

private def compileInsertHead (tbl : SqlIdent) (cols : List (SqlIdent × SqlVal))
    (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) : String × Array SqlVal :=
  let head := "INSERT INTO " ++ tbl.quoteIdent ++ " (" ++ SqlIdent.joinQuoted (cols.map Prod.fst) ++ ") "
  match guard? with
  | none => let (valsSql, params) := compileInParams (cols.map Prod.snd) #[]; (head ++ "VALUES (" ++ valsSql ++ ")", params)
  | some g =>
      let (valsSql, p1) := compileSelectParams (zipValsWithTypes (cols.map Prod.snd) colTypes) #[]
      let (gSql, p2) := g.compile p1
      (head ++ "SELECT " ++ valsSql ++ " WHERE " ++ gSql, p2)

private def compileInsertManyHead (tbl : SqlIdent) (colNames : List SqlIdent) (rows : List (List SqlVal))
    (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) : String × Array SqlVal :=
  let colsSql := SqlIdent.joinQuoted colNames
  let head := "INSERT INTO " ++ tbl.quoteIdent ++ " (" ++ colsSql ++ ") "
  match guard? with
  | none => let (valsSql, params) := compileValuesRows rows #[]; (head ++ "VALUES " ++ valsSql, params)
  | some g =>
      let (valsSql, p1) := compileTypedValuesRows colTypes rows #[]
      let (gSql, p2) := g.compileQual "\"_v\"." p1
      (head ++ "SELECT " ++ SqlIdent.joinQuotedPrefixed "\"_v\"." colNames ++ " FROM (VALUES " ++ valsSql ++ ") AS \"_v\"(" ++ colsSql ++ ") WHERE " ++ gSql, p2)

def SqlQuery.compile : SqlQuery → String × Array SqlVal
  | .select tbl cols whereExpr orderBy limit? offset? distinct forUpdate? orderExprs scoreExpr? =>
      if cols.isEmpty then
        let (wSql, params) := whereExpr.compile #[]
        ("SELECT 1 FROM " ++ tbl.quoteIdent ++ " WHERE (0 = 1 AND (" ++ wSql ++ "))", params)
      else
        let (scSql, p1) := compileOptScore scoreExpr? #[]
        let (wSql, p2) := whereExpr.compile p1
        let (oSql, p3) := compileOrderClause "" orderBy orderExprs p2
        ("SELECT " ++ (if distinct then "DISTINCT " else "") ++ SqlIdent.joinQuoted cols ++ scSql ++ " FROM " ++ tbl.quoteIdent ++
         " WHERE " ++ wSql ++ oSql ++ renderLimitOffset limit? offset? ++ renderLockMode forUpdate?, p3)
  | .selectAll tbl whereExpr orderBy limit? offset? =>
      let (wSql, params) := whereExpr.compile #[]
      ("SELECT * FROM " ++ tbl.quoteIdent ++
       " WHERE " ++ wSql ++ renderOrderBy "" orderBy ++ renderLimitOffset limit? offset?, params)
  | .selectSchema sc tbl cols whereExpr orderBy limit? offset? =>
      let (wSql, params) := whereExpr.compile #[]
      let sel := if cols.isEmpty then "*" else SqlIdent.joinQuoted cols
      ("SELECT " ++ sel ++ " FROM " ++ sc.quoteIdent ++ "." ++ tbl.quoteIdent ++
       " WHERE " ++ wSql ++ renderOrderBy "" orderBy ++ renderLimitOffset limit? offset?, params)
  | .count tbl whereExpr distinctCols =>
      let (wSql, params) := whereExpr.compile #[]
      ("SELECT " ++ renderCountExpr distinctCols ++ " FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql, params)
  | .countSchema sc tbl whereExpr =>
      let (wSql, params) := whereExpr.compile #[]
      ("SELECT COUNT(*) FROM " ++ sc.quoteIdent ++ "." ++ tbl.quoteIdent ++ " WHERE " ++ wSql, params)
  | .aggregate op tbl col whereExpr =>
      let (wSql, params) := whereExpr.compile #[]
      ("SELECT " ++ op.render ++ "(" ++ col.quoteIdent ++ ") FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql, params)
  | .groupAggregate op tbl gCols aggCol? whereExpr orderBy limit? offset? having? =>
      let aggSql := op.render aggCol?
      let selCols := if gCols.isEmpty then aggSql else SqlIdent.joinQuoted gCols ++ ", " ++ aggSql
      let (wSql, p1) := whereExpr.compile #[]
      let grpSql := if gCols.isEmpty then "" else " GROUP BY " ++ SqlIdent.joinQuoted gCols
      let (havSql, p2) := match having? with
        | none => ("", p1)
        | some h => let (hs, p2) := h.compile p1; (" HAVING " ++ hs, p2)
      ("SELECT " ++ selCols ++ " FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ grpSql ++ havSql ++
       renderGroupOrderBy aggSql orderBy ++ renderLimitOffset limit? offset?, p2)
  | .multiAgg tbl gCols aggs whereExpr having? orderBy limit? offset? =>
      compileMultiAggCore tbl gCols aggs whereExpr having? orderBy limit? offset? false #[]
  | .windowSelect tbl cols wins whereExpr qualify? orderExprs limit? offset? =>
      let (winSql, p1) := compileWinSpecs 0 wins #[]
      let innerSel := if cols.isEmpty then winSql else if wins.isEmpty then SqlIdent.joinQuoted cols else SqlIdent.joinQuoted cols ++ ", " ++ winSql
      let (wSql, p2) := whereExpr.compile p1
      match qualify? with
      | none =>
          let (oSql, p3) := compileOrderClause "" [] orderExprs p2
          ("SELECT " ++ innerSel ++ " FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ oSql ++ renderLimitOffset limit? offset?, p3)
      | some qE =>
          let wAls := renderWinAliases 0 wins.length
          let outerSel := if cols.isEmpty then wAls else if wins.isEmpty then SqlIdent.joinQuoted cols else SqlIdent.joinQuoted cols ++ ", " ++ wAls
          let (qSql, p3) := qE.compile p2
          let (oSql, p4) := compileOrderClause "" [] orderExprs p3
          ("WITH \"_w\" AS (SELECT " ++ innerSel ++ " FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++
           ") SELECT " ++ outerSel ++ " FROM \"_w\" WHERE " ++ qSql ++ oSql ++ renderLimitOffset limit? offset?, p4)
  | .setOp first rest orderExprs limit? offset? =>
      let (fSql, p1) := compileSelectArm first #[]
      let (rSql, p2) := compileSetOpRest rest p1
      let (oSql, p3) := compileOrderClause "" [] orderExprs p2
      (fSql ++ rSql ++ oSql ++ renderLimitOffset limit? offset?, p3)
  | .recurseSelect tbl cteCols outCols seedWhere joinOn recWhere maxDepth orderExprs limit? offset? =>
      let (swSql, p1) := seedWhere.compile #[]
      let (joSql, p2) := joinOn.compile p1
      let (rwSql, p3) := recWhere.compileQual "\"_next\"." p2
      let (oSql, p4) := compileOrderClause "" [] orderExprs p3
      ("WITH RECURSIVE \"_cte\" AS (SELECT " ++ SqlIdent.joinQuoted cteCols ++ ", 0 AS \"_depth\" FROM " ++ tbl.quoteIdent ++
       " WHERE " ++ swSql ++ " UNION SELECT " ++ SqlIdent.joinQuotedPrefixed "\"_next\"." cteCols ++
       ", \"_cte\".\"_depth\" + 1 FROM " ++ tbl.quoteIdent ++ " AS \"_next\" INNER JOIN \"_cte\" ON (" ++ joSql ++
       ") WHERE (" ++ rwSql ++ " AND \"_cte\".\"_depth\" < " ++ toString maxDepth ++
       ")) SELECT " ++ SqlIdent.joinQuoted outCols ++ " FROM (SELECT DISTINCT " ++ SqlIdent.joinQuoted cteCols ++ " FROM \"_cte\") AS \"_u\"" ++ oSql ++ renderLimitOffset limit? offset?, p4)
  | .joinSelect bt bCols bWhere joins orderBy limit? offset? orderExprs ctes =>
      let (cteSql, p0) := compileCtePrefix ctes #[]
      let selCols := SqlIdent.joinQuotedPrefixed "\"_j0\"." bCols ++ renderJoinSelectCols 1 joins
      if joins.any (·.kind == .full) then
        let (bwSql, p1) := bWhere.compile p0
        let (jSql, p2) := compileJoinSteps 1 joins p1
        let (oSql, p3) := compileOrderClause "\"_j0\"." orderBy orderExprs p2
        (cteSql ++ "SELECT " ++ selCols ++ " FROM (SELECT " ++ SqlIdent.joinQuoted bCols ++ " FROM " ++ bt.quoteIdent ++
         " WHERE " ++ bwSql ++ ") AS \"_j0\"" ++ jSql ++ oSql ++ renderLimitOffset limit? offset?, p3)
      else
        let (jSql, p1) := compileJoinSteps 1 joins p0
        let (bwSql, p2) := bWhere.compileQual "\"_j0\"." p1
        let (oSql, p3) := compileOrderClause "\"_j0\"." orderBy orderExprs p2
        (cteSql ++ "SELECT " ++ selCols ++ " FROM " ++ bt.quoteIdent ++ " AS \"_j0\"" ++ jSql ++
         " WHERE " ++ bwSql ++ oSql ++ renderLimitOffset limit? offset?, p3)
  | .insert tbl cols ret g? tys =>
      let (hd, params) := compileInsertHead tbl cols g? tys; (hd ++ renderReturning ret, params)
  | .insertOrIgnore tbl cols conflictCols ret g? tys =>
      let (hd, params) := compileInsertHead tbl cols g? tys
      (hd ++ renderConflictTarget conflictCols ++ "DO NOTHING" ++ renderReturning ret, params)
  | .insertMany tbl colNames rows conflictCols ignoreConflicts ret g? tys =>
      let (hd, params) := compileInsertManyHead tbl colNames rows g? tys
      let conf := if ignoreConflicts then renderConflictTarget conflictCols ++ "DO NOTHING" else ""
      (hd ++ conf ++ renderReturning ret, params)
  | .upsert tbl cols conflictCols updateCols conflictWhere? ret =>
      let (hd, p1) := compileInsertHead tbl cols
      let conflictClause := renderConflictTarget conflictCols ++
        if updateCols.isEmpty then "DO NOTHING" else "DO UPDATE SET " ++ renderUpsertSets updateCols
      let (whereSql, p2) := match conflictWhere? with
        | none => ("", p1)
        | some cw => let (ws, p2) := cw.compileQual (tbl.quoteIdent ++ ".") p1; (" WHERE " ++ ws, p2)
      (hd ++ conflictClause ++ whereSql ++ renderReturning ret, p2)
  | .update tbl sets whereExpr ret =>
      let (setSql, p1) := compileSets sets #[]
      let (wSql, p2) := whereExpr.compile p1
      ("UPDATE " ++ tbl.quoteIdent ++ " SET " ++ setSql ++ " WHERE " ++ wSql ++ renderReturning ret, p2)
  | .delete tbl whereExpr ret =>
      let (wSql, params) := whereExpr.compile #[]
      ("DELETE FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ renderReturning ret, params)

/-- Compile an `UPDATE` query into `(table, setClauseSql, whereClauseSql, params)` for keyset-batched backfills. -/
def SqlQuery.compileUpdateParts? : SqlQuery → Option (SqlIdent × String × String × Array SqlVal)
  | .update tbl sets whereExpr _ =>
      let (setSql, p1) := compileSets sets #[]
      let (wSql, p2) := whereExpr.compile p1
      some (tbl, setSql, wSql, p2)
  | _ => none

private theorem compileInsertHead_eraseVals (tbl : SqlIdent) (cols : List (SqlIdent × SqlVal))
    (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) :
    SameCompile (compileInsertHead tbl cols guard? colTypes)
      (compileInsertHead tbl (cols.map fun (c, _) => (c, .null)) (guard?.map SqlExpr.eraseVals) colTypes) := by
  cases guard? with
  | none =>
      have ⟨h1, h2⟩ := compileInParams_eraseVals (cols.map Prod.snd) #[] #[] rfl
      refine ⟨?_, ?_⟩ <;> simp only [compileInsertHead, Option.map, List.map_map, Function.comp_def, h1, h2]
  | some g =>
      have ⟨h1, h2⟩ := compileSelectParams_eraseVals (zipValsWithTypes (cols.map Prod.snd) colTypes) #[] #[] rfl
      have ⟨h3, h4⟩ := g.compileQual_eraseVals "" _ _ h2
      have hzip : zipValsWithTypes ((cols.map fun (c, _) => (c, SqlVal.null)).map Prod.snd) colTypes =
          (zipValsWithTypes (cols.map Prod.snd) colTypes).map fun (_, ty?) => (.null, ty?) := by
        rw [← zipValsWithTypes_map_null]; simp [List.map_map, Function.comp_def]
      have hfst : (cols.map fun (c, _) => (c, SqlVal.null)).map Prod.fst = cols.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      refine ⟨?_, ?_⟩
      · dsimp only [compileInsertHead, Option.map, SqlExpr.compile]; rw [hfst, hzip, h1, h3]
      · dsimp only [compileInsertHead, Option.map, SqlExpr.compile]; rw [hzip, h4]

private theorem compileInsertHead_no_semicolon (tbl : SqlIdent) (cols : List (SqlIdent × SqlVal))
    (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) :
    NoSemi (compileInsertHead tbl cols guard? colTypes).1 := by
  have hHead : NoSemi ("INSERT INTO " ++ tbl.quoteIdent ++ " (" ++ SqlIdent.joinQuoted (cols.map Prod.fst) ++ ") ") :=
    NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty (cols.map Prod.fst)) |>.appL
  cases guard? with
  | none => exact hHead.appL.app (compileInParams_no_semicolon _ _) |>.appL
  | some g => exact hHead.appL.app (compileSelectParams_no_semicolon _ _) |>.appL |>.app (g.compile_no_semicolon _)

private theorem compileInsertManyHead_eraseVals (tbl : SqlIdent) (colNames : List SqlIdent) (rows : List (List SqlVal))
    (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) :
    SameCompile (compileInsertManyHead tbl colNames rows guard? colTypes)
      (compileInsertManyHead tbl colNames (rows.map fun r => r.map fun _ => .null) (guard?.map SqlExpr.eraseVals) colTypes) := by
  cases guard? with
  | none =>
      have ⟨h1, h2⟩ := compileValuesRows_eraseVals rows #[] #[] rfl
      refine ⟨?_, ?_⟩ <;> simp only [compileInsertManyHead, Option.map, h1, h2]
  | some g =>
      have ⟨h1, h2⟩ := compileTypedValuesRows_eraseVals colTypes rows #[] #[] rfl
      have ⟨h3, h4⟩ := g.compileQual_eraseVals "\"_v\"." _ _ h2
      refine ⟨?_, ?_⟩ <;> simp only [compileInsertManyHead, Option.map, h1, h3, h4]

private theorem compileInsertManyHead_no_semicolon (tbl : SqlIdent) (colNames : List SqlIdent) (rows : List (List SqlVal))
    (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) :
    NoSemi (compileInsertManyHead tbl colNames rows guard? colTypes).1 := by
  have hCols := SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty colNames
  have hHead : NoSemi ("INSERT INTO " ++ tbl.quoteIdent ++ " (" ++ SqlIdent.joinQuoted colNames ++ ") ") :=
    NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app hCols |>.appL
  cases guard? with
  | none => exact hHead.appL.app (compileValuesRows_no_semicolon rows #[])
  | some g =>
      have hV : NoSemi "\"_v\"." := NoSemi.lit
      have hSel := SqlIdent.joinQuotedPrefixed_no_semicolon "\"_v\"." hV colNames
      exact hHead.appL |>.app hSel |>.appL |>.app (compileTypedValuesRows_no_semicolon colTypes rows #[]) |>.appL
        |>.app hCols |>.appL |>.app (g.compileQual_no_semicolon "\"_v\"." hV _)

private theorem renderJoinSelectCols_map_eraseVals (idx : Nat) :
    ∀ js : List SqlJoinStep, renderJoinSelectCols idx (js.map SqlJoinStep.eraseVals) = renderJoinSelectCols idx js
  | [] => rfl
  | s :: rest => congrArg (fun t => ", " ++ SqlIdent.joinQuotedPrefixed (joinAlias idx ++ ".") s.rightCols ++ t) (renderJoinSelectCols_map_eraseVals (idx + 1) rest)

private theorem SqlQuery.compile_eraseVals (q : SqlQuery) : q.compile.1 = q.eraseVals.compile.1 := by
  cases q with
  | select _ cols w ob _ _ _ _ oEs s? =>
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile]
      split
      · dsimp only; rw [(w.compileQual_eraseVals "" #[] #[] rfl).1]
      · have ⟨hS, hszS⟩ := compileOptScore_eraseVals s? #[] #[] rfl
        have ⟨hW, hszW⟩ := w.compileQual_eraseVals "" _ _ hszS
        have ⟨hO, _⟩ := compileOrderClause_eraseVals "" ob oEs _ _ hszW
        dsimp only; rw [hS, hW, hO]
  | selectAll _ w _ _ _ | selectSchema _ _ _ w _ _ _ | count _ w _ | countSchema _ _ w | aggregate _ _ _ w | delete _ w _ =>
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile]
      rw [(w.compileQual_eraseVals "" #[] #[] rfl).1]
  | groupAggregate _ _ _ _ w _ _ _ hav =>
      have ⟨hW, hszW⟩ := w.compileQual_eraseVals "" #[] #[] rfl
      cases hav with
      | none => dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile, Option.map]; rw [hW]
      | some h =>
          have ⟨hH, _⟩ := h.compileQual_eraseVals "" _ _ hszW
          dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile, Option.map]; rw [hW, hH]
  | multiAgg tbl gCols aggs w hav oEs lim off =>
      exact (compileMultiAggCore_eraseVals tbl gCols aggs w hav oEs lim off false #[] #[] rfl).1
  | windowSelect tbl cols ws w q? oEs lim off =>
      have ⟨hWin, hszWin⟩ := compileWinSpecs_eraseVals 0 ws #[] #[] rfl
      have ⟨hW, hszW⟩ := w.compileQual_eraseVals "" _ _ hszWin
      have hEmpty : (ws.map SqlWinSpec.eraseVals).isEmpty = ws.isEmpty := by cases ws <;> rfl
      have hLen : (ws.map SqlWinSpec.eraseVals).length = ws.length := List.length_map ..
      cases q? with
      | none =>
          have ⟨hO, _⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszW
          dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile, Option.map]; rw [hWin, hEmpty, hW, hO]
      | some qE =>
          have ⟨hQ, hszQ⟩ := qE.compileQual_eraseVals "" _ _ hszW
          have ⟨hO, _⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszQ
          dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile, Option.map]; rw [hWin, hEmpty, hLen, hW, hQ, hO]
  | setOp first rest oEs lim off =>
      have ⟨hF, hszF⟩ := compileSelectArm_eraseVals first #[] #[] rfl
      have ⟨hR, hszR⟩ := compileSetOpRest_eraseVals rest _ _ hszF
      have ⟨hO, _⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszR
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile]; rw [hF, hR, hO]
  | recurseSelect tbl ccs ocs sw jo rw md oEs lim off =>
      have ⟨hS, hszS⟩ := sw.compileQual_eraseVals "" #[] #[] rfl
      have ⟨hJ, hszJ⟩ := jo.compileQual_eraseVals "" _ _ hszS
      have ⟨hR, hszR⟩ := rw.compileQual_eraseVals "\"_next\"." _ _ hszJ
      have ⟨hO, _⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszR
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile]; rw [hS, hJ, hR, hO]
  | joinSelect bt bCols bw js ob lim off oEs ctes =>
      have ⟨hC, hszC⟩ := compileCtePrefix_eraseVals ctes #[] #[] rfl
      have hAny : (js.map SqlJoinStep.eraseVals).any (·.kind == .full) = js.any (·.kind == .full) := by
        induction js with | nil => rfl | cons s rest ih => simp [SqlJoinStep.eraseVals, ih]
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile]
      rw [hAny, renderJoinSelectCols_map_eraseVals]
      split
      · have ⟨hB, hszB⟩ := bw.compileQual_eraseVals "" _ _ hszC
        have ⟨hJ, hszJ⟩ := compileJoinSteps_eraseVals 1 js _ _ hszB
        have ⟨hO, _⟩ := compileOrderClause_eraseVals "\"_j0\"." ob oEs _ _ hszJ
        dsimp only; rw [hC, hB, hJ, hO]
      · have ⟨hJ, hszJ⟩ := compileJoinSteps_eraseVals 1 js _ _ hszC
        have ⟨hB, hszB⟩ := bw.compileQual_eraseVals "\"_j0\"." _ _ hszJ
        have ⟨hO, _⟩ := compileOrderClause_eraseVals "\"_j0\"." ob oEs _ _ hszB
        dsimp only; rw [hC, hJ, hB, hO]
  | insert tbl cols _ g? tys | insertOrIgnore tbl cols _ _ g? tys =>
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile]; rw [(compileInsertHead_eraseVals tbl cols g? tys).1]
  | insertMany tbl cn rows _ _ _ g? tys =>
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile]; rw [(compileInsertManyHead_eraseVals tbl cn rows g? tys).1]
  | upsert tbl cols _ _ cw _ =>
      have ⟨h, hsz⟩ := compileInsertHead_eraseVals tbl cols none []
      dsimp only [Option.map] at h hsz
      cases cw with
      | none => dsimp only [SqlQuery.eraseVals, SqlQuery.compile, Option.map]; rw [h]
      | some e =>
          have ⟨he, _⟩ := e.compileQual_eraseVals (tbl.quoteIdent ++ ".") _ _ hsz
          dsimp only [SqlQuery.eraseVals, SqlQuery.compile, Option.map]; rw [h, he]
  | update _ sets w _ =>
      have ⟨hS, hszS⟩ := compileSets_eraseVals sets #[] #[] rfl
      have ⟨hW, _⟩ := w.compileQual_eraseVals "" _ _ hszS
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile]; rw [hS, hW]

/-- **SQL Injection Closure (Non-Interference Theorem):**
    Any two typed `SqlQuery` values with the same AST skeleton (`sameShape`) compile to
    bit-for-bit identical SQL strings regardless of arbitrary runtime parameter payloads. -/
theorem SqlQuery.compile_sameShape {q₁ q₂ : SqlQuery} (hsh : q₁.sameShape q₂) :
    q₁.compile.1 = q₂.compile.1 := by rw [q₁.compile_eraseVals, hsh, ← q₂.compile_eraseVals]

theorem SqlQuery.compile_no_semicolon (q : SqlQuery) : ∀ c ∈ q.compile.1.toList, c ≠ ';' := by
  let jqp (pfx : String) (hp : NoSemi pfx) (cs : List SqlIdent) := SqlIdent.joinQuotedPrefixed_no_semicolon pfx hp cs
  let jq (cs : List SqlIdent) := jqp "" NoSemi.empty cs
  cases q with
  | select tbl cols w ob lim off dist fu oEs s? =>
      dsimp only [SqlQuery.compile]; split
      · exact NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[]) |>.appL
      · have hDist : NoSemi (if dist then "DISTINCT " else "") := by cases dist <;> first | exact NoSemi.empty | exact NoSemi.lit
        exact NoSemi.lApp hDist |>.app (jq cols) |>.app (compileOptScore_no_semicolon s? #[]) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL
          |>.app (w.compile_no_semicolon _) |>.app (compileOrderClause_no_semicolon "" NoSemi.empty ob oEs _)
          |>.app (renderLimitOffset_no_semicolon lim off) |>.app (renderLockMode_no_semicolon fu)
  | selectAll tbl w ob lim off =>
      exact NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[])
        |>.app (renderOrderBy_no_semicolon "" NoSemi.empty ob) |>.app (renderLimitOffset_no_semicolon lim off)
  | selectSchema sc tbl cols w ob lim off =>
      have hSel : NoSemi (if cols.isEmpty then "*" else SqlIdent.joinQuoted cols) := by
        split
        · exact NoSemi.lit
        · exact jq cols
      exact NoSemi.lApp hSel |>.appL |>.app sc.quoteIdent_no_semicolon |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL
        |>.app (w.compile_no_semicolon #[]) |>.app (renderOrderBy_no_semicolon "" NoSemi.empty ob) |>.app (renderLimitOffset_no_semicolon lim off)
  | count tbl w dc => exact NoSemi.lApp (renderCountExpr_no_semicolon dc) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[])
  | countSchema sc tbl w =>
      exact NoSemi.lApp sc.quoteIdent_no_semicolon |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[])
  | aggregate op tbl col w =>
      exact NoSemi.lApp op.render_no_semicolon |>.appL |>.app col.quoteIdent_no_semicolon |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[])
  | groupAggregate op tbl gCols aggCol? w ob lim off hav =>
      have hAgg := op.render_no_semicolon aggCol?
      have hSel : NoSemi (if gCols.isEmpty then op.render aggCol? else SqlIdent.joinQuoted gCols ++ ", " ++ op.render aggCol?) := by
        split
        · exact hAgg
        · exact (NoSemi.appL (s := ", ") (jq gCols)).app hAgg
      have hGrp : NoSemi (if gCols.isEmpty then "" else " GROUP BY " ++ SqlIdent.joinQuoted gCols) := by
        split
        · exact NoSemi.empty
        · exact NoSemi.lApp (jq gCols)
      have hHav : NoSemi (match hav with | none => ("", (w.compile #[]).2) | some h => let (hs, p2) := h.compile (w.compile #[]).2; (" HAVING " ++ hs, p2)).1 := by
        cases hav with
        | none => exact NoSemi.empty
        | some h => exact NoSemi.lApp (h.compile_no_semicolon _)
      exact NoSemi.lApp hSel |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[])
        |>.app hGrp |>.app hHav |>.app (renderGroupOrderBy_no_semicolon _ hAgg ob) |>.app (renderLimitOffset_no_semicolon lim off)
  | multiAgg tbl gCols aggs w hav oEs lim off =>
      exact compileMultiAggCore_no_semicolon tbl gCols aggs w hav oEs lim off false #[]
  | windowSelect tbl cols ws w q? oEs lim off =>
      have hWin := compileWinSpecs_no_semicolon 0 ws #[]
      have hInner : NoSemi (if cols.isEmpty then (compileWinSpecs 0 ws #[]).1
          else if ws.isEmpty then SqlIdent.joinQuoted cols else SqlIdent.joinQuoted cols ++ ", " ++ (compileWinSpecs 0 ws #[]).1) := by
        split
        · exact hWin
        · split
          · exact jq cols
          · exact (NoSemi.appL (jq cols)).app hWin
      cases q? with
      | none =>
          exact NoSemi.lApp hInner |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon _)
            |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
      | some qE =>
          have hWAls := renderWinAliases_no_semicolon 0 ws.length
          have hOuter : NoSemi (if cols.isEmpty then renderWinAliases 0 ws.length
              else if ws.isEmpty then SqlIdent.joinQuoted cols else SqlIdent.joinQuoted cols ++ ", " ++ renderWinAliases 0 ws.length) := by
            split
            · exact hWAls
            · split
              · exact jq cols
              · exact (NoSemi.appL (jq cols)).app hWAls
          exact NoSemi.lApp hInner |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon _)
            |>.appL |>.app hOuter |>.appL |>.app (qE.compile_no_semicolon _)
            |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
  | setOp first rest oEs lim off =>
      exact (compileSelectArm_no_semicolon first #[]).app (compileSetOpRest_no_semicolon rest _)
        |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
  | recurseSelect tbl ccs ocs sw jo rw md oEs lim off =>
      have hNext : NoSemi "\"_next\"." := NoSemi.lit
      exact NoSemi.lApp (jq ccs) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (sw.compile_no_semicolon #[])
        |>.appL |>.app (jqp "\"_next\"." hNext ccs) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL
        |>.app (jo.compile_no_semicolon _) |>.appL |>.app (rw.compileQual_no_semicolon "\"_next\"." hNext _) |>.appL
        |>.app (nat_toString_no_semicolon md) |>.appL |>.app (jq ocs) |>.appL |>.app (jq ccs) |>.appL
        |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
  | joinSelect bt bCols bw joins ob lim off oEs ctes =>
      have h0 : NoSemi "\"_j0\"." := NoSemi.lit
      have hC := compileCtePrefix_no_semicolon ctes #[]
      have hSel := NoSemi.app (jqp "\"_j0\"." h0 bCols) (renderJoinSelectCols_no_semicolon 1 joins)
      dsimp only [SqlQuery.compile]; split
      · exact hC.appL |>.app hSel |>.appL |>.app (jq bCols) |>.appL |>.app bt.quoteIdent_no_semicolon |>.appL
          |>.app (bw.compile_no_semicolon _) |>.appL |>.app (compileJoinSteps_no_semicolon 1 joins _)
          |>.app (compileOrderClause_no_semicolon "\"_j0\"." h0 ob oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
      · exact hC.appL |>.app hSel |>.appL |>.app bt.quoteIdent_no_semicolon |>.appL
          |>.app (compileJoinSteps_no_semicolon 1 joins _) |>.appL |>.app (bw.compileQual_no_semicolon "\"_j0\"." h0 _)
          |>.app (compileOrderClause_no_semicolon "\"_j0\"." h0 ob oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
  | insert tbl cols ret g? tys => exact (compileInsertHead_no_semicolon tbl cols g? tys).app (renderReturning_no_semicolon ret)
  | insertOrIgnore tbl cols cc ret g? tys =>
      exact (compileInsertHead_no_semicolon tbl cols g? tys).app (renderConflictTarget_no_semicolon cc) |>.appL |>.app (renderReturning_no_semicolon ret)
  | insertMany tbl cn rows cc ign ret g? tys =>
      have hConf : NoSemi (if ign then renderConflictTarget cc ++ "DO NOTHING" else "") := by
        cases ign
        · exact NoSemi.empty
        · exact (renderConflictTarget_no_semicolon cc).appL
      exact (compileInsertManyHead_no_semicolon tbl cn rows g? tys).app hConf |>.app (renderReturning_no_semicolon ret)
  | upsert tbl cols cc uc cw ret =>
      have hConf : NoSemi (renderConflictTarget cc ++ if uc.isEmpty then "DO NOTHING" else "DO UPDATE SET " ++ renderUpsertSets uc) := by
        refine (renderConflictTarget_no_semicolon cc).app ?_
        split
        · exact NoSemi.lit
        · exact NoSemi.lApp (renderUpsertSets_no_semicolon uc)
      have hCw : NoSemi (match cw with | none => ("", (compileInsertHead tbl cols).2) | some e => let (ws, p2) := e.compileQual (tbl.quoteIdent ++ ".") (compileInsertHead tbl cols).2; (" WHERE " ++ ws, p2)).1 := by
        cases cw with
        | none => exact NoSemi.empty
        | some e => exact NoSemi.lApp (e.compileQual_no_semicolon _ (NoSemi.appL tbl.quoteIdent_no_semicolon) _)
      exact (compileInsertHead_no_semicolon tbl cols).app hConf |>.app hCw |>.app (renderReturning_no_semicolon ret)
  | update tbl sets w ret =>
      exact NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app (compileSets_no_semicolon sets #[]) |>.appL |>.app (w.compile_no_semicolon _) |>.app (renderReturning_no_semicolon ret)
  | delete tbl w ret =>
      exact NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[]) |>.app (renderReturning_no_semicolon ret)

/-! ## Abstract Relational Policy & Invariant Soundness Model -/

section RelModel
variable {Row : Type}
def evalSelect (tbl : List Row) (wherePred : Row → Bool) : List Row := tbl.filter wherePred
def evalInsert (tbl : List Row) (newRow : Row) : List Row := newRow :: tbl
def evalInsertGuarded (tbl : List Row) (guard : Bool) (newRow : Row) : List Row := if guard then newRow :: tbl else tbl
def evalUpdate (tbl : List Row) (wherePred : Row → Bool) (setFn : Row → Row) : List Row := tbl.map fun r => if wherePred r then setFn r else r
def evalDelete (tbl : List Row) (wherePred : Row → Bool) : List Row := tbl.filter fun r => !wherePred r

theorem evalSelect_satisfies_policy (RowInv ReadPolicy : Row → Prop) (tbl : List Row) (wherePred : Row → Bool)
    (htbl : ∀ r ∈ tbl, RowInv r) (hpol : ∀ r, RowInv r → wherePred r = true → ReadPolicy r) :
    ∀ r ∈ evalSelect tbl wherePred, RowInv r ∧ ReadPolicy r := fun r hr =>
  let ⟨hm, hw⟩ := List.mem_filter.1 hr; ⟨htbl r hm, hpol r (htbl r hm) hw⟩

theorem evalInsert_preserves_inv (RowInv InsertPolicy : Row → Prop) (tbl : List Row) (newRow : Row)
    (htbl : ∀ r ∈ tbl, RowInv r) (hinv : RowInv newRow) (_hpol : InsertPolicy newRow) :
    ∀ r ∈ evalInsert tbl newRow, RowInv r := fun r hr => (List.mem_cons.1 hr).elim (· ▸ hinv) (htbl r)

theorem evalInsertGuarded_preserves_inv_and_policy (RowInv InsertPolicy : Row → Prop) (tbl : List Row)
    (guard : Bool) (newRow : Row) (htbl : ∀ r ∈ tbl, RowInv r) (hinv : RowInv newRow)
    (hpol : guard = true → InsertPolicy newRow) :
    (∀ r ∈ evalInsertGuarded tbl guard newRow, RowInv r) ∧ (guard = true → InsertPolicy newRow) :=
  ⟨fun r hr => by
    cases guard
    · exact htbl r hr
    · exact (List.mem_cons.1 hr).elim (· ▸ hinv) (htbl r), hpol⟩

theorem evalUpdate_preserves_inv_and_trans (RowInv UpdatePolicy : Row → Prop) (TransInv : Row → Row → Prop)
    (tbl : List Row) (wherePred : Row → Bool) (setFn : Row → Row) (htbl : ∀ r ∈ tbl, RowInv r)
    (hpolOld : ∀ r, RowInv r → wherePred r = true → UpdatePolicy r)
    (hpolNew : ∀ r, RowInv r → wherePred r = true → UpdatePolicy (setFn r))
    (hinv : ∀ r, RowInv r → wherePred r = true → RowInv (setFn r))
    (htrans : ∀ r, RowInv r → wherePred r = true → TransInv r (setFn r)) :
    (∀ r ∈ evalUpdate tbl wherePred setFn, RowInv r) ∧
    (∀ r ∈ tbl, wherePred r = true → UpdatePolicy r ∧ UpdatePolicy (setFn r) ∧ TransInv r (setFn r)) :=
  ⟨fun _ hr' => by rcases List.mem_map.1 hr' with ⟨r, hm, rfl⟩; cases hw : wherePred r <;> simp [htbl r hm]; exact hinv r (htbl r hm) hw,
   fun r hm hw => ⟨hpolOld r (htbl r hm) hw, hpolNew r (htbl r hm) hw, htrans r (htbl r hm) hw⟩⟩

theorem evalDelete_preserves_inv_and_policy (RowInv DeletePolicy : Row → Prop) (tbl : List Row) (wherePred : Row → Bool)
    (htbl : ∀ r ∈ tbl, RowInv r) (hpol : ∀ r, RowInv r → wherePred r = true → DeletePolicy r) :
    (∀ r ∈ evalDelete tbl wherePred, RowInv r) ∧ (∀ r ∈ tbl, wherePred r = true → DeletePolicy r) :=
  ⟨fun r hr => htbl r (List.mem_filter.1 hr).1, fun r hm hw => hpol r (htbl r hm) hw⟩
end RelModel

/-! ## Schema Metadata & SQL DDL / Postgres RLS Generator -/

/-- Specification for an `encrypted(...)` column (AES-256-GCM + Base64). -/
structure EncColSpec where
  keyEnv    : String
  fallback? : Option String := none
  aad       : ByteArray
  isBytes   : Bool := false
  prevKeys  : List (String × Option String) := []
deriving Inhabited

abbrev aeadOverhead : Nat := 28
abbrev aeadBase64Len (plainBytes : Nat) : Nat := 4 * ((plainBytes + aeadOverhead + 2) / 3)
theorem aeadBase64Len_mono {a b : Nat} (h : a ≤ b) : aeadBase64Len a ≤ aeadBase64Len b := by
  simp only [aeadBase64Len, aeadOverhead]; omega

inductive OnDeleteAction where | noAction | cascade | setNull | restrict deriving Inhabited, DecidableEq
def OnDeleteAction.render : OnDeleteAction → String
  | .noAction => "" | .cascade => " ON DELETE CASCADE" | .setNull => " ON DELETE SET NULL" | .restrict => " ON DELETE RESTRICT"

structure ColumnSchema where
  name         : SqlIdent
  colType      : SqlColType
  nullable     : Bool := false
  isPrimaryKey : Bool := false
  isUnique     : Bool := false
  isImmutable  : Bool := false
  references?  : Option (SqlIdent × SqlIdent) := none
  onDelete     : OnDeleteAction := .noAction
  checkSql?    : Option String := none
deriving Inhabited

inductive IndexMethod where
  | btree
  | gin
  | trgm
  | search (lang : String := "english")
  | hnsw (opClass : String := "vector_cosine_ops")
  | ivfflat (opClass : String := "vector_cosine_ops")
deriving Inhabited, DecidableEq

structure IndexSchema where
  exprs     : List String
  isUnique  : Bool := false
  method    : IndexMethod := .btree
  whereSql? : Option String := none
  pureCols  : List SqlIdent := []
deriving Inhabited, DecidableEq

def IndexSchema.ofCols (cols : List SqlIdent) (isUnique : Bool := false)
    (method : IndexMethod := .btree) (whereSql? : Option String := none) : IndexSchema :=
  { exprs := cols.map (·.quoteIdent), isUnique, method, whereSql?, pureCols := cols }

structure TableSchema where
  name              : SqlIdent
  columns           : List ColumnSchema
  primaryKey        : List SqlIdent := []
  indexes           : List IndexSchema := []
  checks            : List String := []
  rlsRead?          : Option String := none
  rlsInsert?        : Option String := none
  rlsUpdate?        : Option String := none
  rlsDelete?        : Option String := none
  rlsUpdateTrigger? : Option String := none
deriving Inhabited

private def optClause (opt : Option α) (f : α → String) : String := opt.map f |>.getD ""
private def joinSqlStmts (stmts : List String) : String := if stmts.isEmpty then "" else String.intercalate ";\n" stmts ++ ";\n"
private def ColumnSchema.renderCore (c : ColumnSchema) (mid : String) : String :=
  c.name.quoteIdent ++ " " ++ c.colType.render ++ (if c.nullable then "" else " NOT NULL") ++
    mid ++ optClause c.checkSql? (" CHECK (" ++ · ++ ")")

def ColumnSchema.renderDef (c : ColumnSchema) (skipPk : Bool := false) (skipFk : Bool := false) : String :=
  c.renderCore <| (if c.isPrimaryKey && !skipPk then " PRIMARY KEY" else "") ++
    (if c.isUnique && (!c.isPrimaryKey || skipPk) then " UNIQUE" else "") ++
    (if skipFk then "" else optClause c.references? fun (rt, rc) => " REFERENCES " ++ rt.quoteIdent ++ "(" ++ rc.quoteIdent ++ ")" ++ c.onDelete.render)
def TableSchema.chkName (t : TableSchema) (i : Nat) : String := fitPgIdent ("qed_chk_" ++ t.name.raw ++ "_" ++ toString i)
def TableSchema.rlsPolicyName (t : TableSchema) (opTag : String) : String := fitPgIdent ("qed_" ++ opTag ++ "_" ++ t.name.raw)
def TableSchema.rlsUpdFnName (t : TableSchema) : String := fitPgIdent ("qed_rls_upd_" ++ t.name.raw)
def TableSchema.rlsUpdTrgName (t : TableSchema) : String := fitPgIdent ("qed_rls_upd_" ++ t.name.raw ++ "_trg")
def TableSchema.renderCreateTableWith (t : TableSchema) (deferFks : Bool := false) : String :=
  let hasTablePk := !t.primaryKey.isEmpty
  let pkDefs := if hasTablePk then ["PRIMARY KEY (" ++ SqlIdent.joinQuoted t.primaryKey ++ ")"] else []
  let chkDefs := t.checks.zipIdx.map fun (chk, i) => "CONSTRAINT " ++ quotePgIdent (t.chkName i) ++ " CHECK (" ++ chk ++ ")"
  let defs := t.columns.map (·.renderDef hasTablePk deferFks) ++ pkDefs ++ chkDefs
  "CREATE TABLE IF NOT EXISTS " ++ t.name.quoteIdent ++ " (" ++ String.intercalate ", " defs ++ ")"
def TableSchema.renderCreateTable (t : TableSchema) : String := t.renderCreateTableWith false
def TableSchema.idxName (t : TableSchema) (i : Nat) : String := fitPgIdent ("idx_" ++ t.name.raw ++ "_" ++ toString i)
private def IndexMethod.renderUsing : IndexMethod → String
  | .btree => ""
  | .gin | .trgm | .search _ => " USING GIN"
  | .hnsw _ => " USING hnsw"
  | .ivfflat _ => " USING ivfflat"
private def isSingleParenExpr (s : String) : Bool :=
  let cs := s.toList
  let rec go : List Char → Nat → Bool → Bool
    | [], depth, seen => seen && depth == 0
    | c :: rest, depth, seen =>
        if c == '(' then go rest (depth + 1) true
        else if c == ')' then
          if depth == 0 then false
          else if depth == 1 then rest.isEmpty
          else go rest (depth - 1) seen
        else if seen && depth == 0 then false
        else go rest depth seen
  go cs 0 false
private def wrapIdxExpr (e : String) : String :=
  let s := e.trimAscii.toString
  if s.startsWith "\"" && s.endsWith "\"" && ((s.drop 1).dropEnd 1).all isSqlIdentBodyChar then s
  else if isSingleParenExpr s then s
  else "(" ++ s ++ ")"
def renderCreateIndex (tbl : SqlIdent) (idxName : String) (idx : IndexSchema) (concurrently : Bool := false) : String :=
  let uniq := if idx.isUnique then "UNIQUE " else ""
  let conc := if concurrently then "CONCURRENTLY " else ""
  let items := match idx.method with
    | .search lang =>
        let joined := String.intercalate " || ' ' || " (idx.exprs.map fun e => "COALESCE(" ++ e ++ ", '')")
        "to_tsvector('" ++ escapeSqlLit lang ++ "', " ++ joined ++ ")"
    | .trgm =>
        String.intercalate ", " (idx.exprs.map fun e => wrapIdxExpr e ++ " gin_trgm_ops")
    | .hnsw opClass | .ivfflat opClass =>
        String.intercalate ", " (idx.exprs.map fun e => wrapIdxExpr e ++ " " ++ opClass)
    | .btree | .gin =>
        String.intercalate ", " (idx.exprs.map wrapIdxExpr)
  "CREATE " ++ uniq ++ "INDEX " ++ conc ++ "IF NOT EXISTS " ++ quotePgIdent idxName ++ " ON " ++ tbl.quoteIdent ++
    idx.method.renderUsing ++ " (" ++ items ++ ")" ++ optClause idx.whereSql? (" WHERE (" ++ · ++ ")")
def TableSchema.renderIndexes (t : TableSchema) : List String :=
  t.indexes.zipIdx.map fun (idx, i) => renderCreateIndex t.name (t.idxName i) idx
def TableSchema.renderDdlStatements (t : TableSchema) : List String :=
  t.renderCreateTable :: t.renderIndexes
def TableSchema.renderPostgresChecks (t : TableSchema) : List String :=
  t.checks.zipIdx.map fun (chk, i) =>
    let cn := t.chkName i
    let body := s!"BEGIN IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conname = '{escapeSqlLit cn}' AND conrelid = '{escapeSqlLit t.name.quoteIdent}'::regclass) THEN ALTER TABLE {t.name.quoteIdent} ADD CONSTRAINT {quotePgIdent cn} CHECK ({chk}) NOT VALID; END IF; END"
    let tag := mkDollarTag "qed_chk" body
    s!"DO {tag} {body} {tag}"
def TableSchema.renderPostgresRlsSync (t : TableSchema) (extraDropPolicies : List String := []) : List String :=
  let hasAny := t.rlsRead?.isSome || t.rlsInsert?.isSome || t.rlsUpdate?.isSome || t.rlsDelete?.isSome || t.rlsUpdateTrigger?.isSome
  let mkPol (opTag sqlOp clause : String) (expr? : Option String) : List String :=
    let pName := t.rlsPolicyName opTag
    match expr? with
    | none => [s!"DROP POLICY IF EXISTS {quotePgIdent pName} ON {t.name.quoteIdent}"]
    | some e =>
        let body := if clause == "USING_CHECK" then s!"USING ({e}) WITH CHECK ({e})" else s!"{clause} ({e})"
        [s!"DROP POLICY IF EXISTS {quotePgIdent pName} ON {t.name.quoteIdent}",
         s!"CREATE POLICY {quotePgIdent pName} ON {t.name.quoteIdent} FOR {sqlOp} {body}"]
  let extraDrops := extraDropPolicies.map fun pn => s!"DROP POLICY IF EXISTS {quotePgIdent pn} ON {t.name.quoteIdent}"
  let pols :=
    extraDrops ++
    mkPol "read" "SELECT" "USING" t.rlsRead? ++
    mkPol "insert" "INSERT" "WITH CHECK" t.rlsInsert? ++
    mkPol "update" "UPDATE" "USING_CHECK" t.rlsUpdate? ++
    mkPol "delete" "DELETE" "USING" t.rlsDelete?
  let fnName := t.rlsUpdFnName
  let trgName := t.rlsUpdTrgName
  let trgStmts := match t.rlsUpdateTrigger? with
    | some pred =>
        let fnBody := s!"BEGIN IF ({pred}) IS NOT TRUE THEN RAISE EXCEPTION 'row-level update policy violation on table \"{escapeSqlLit t.name.raw}\"' USING ERRCODE = '42501'; END IF; RETURN NEW; END;"
        let tag := mkDollarTag "qed_rls_upd" fnBody
        [s!"CREATE OR REPLACE FUNCTION {quotePgIdent fnName}() RETURNS TRIGGER LANGUAGE plpgsql AS {tag} {fnBody} {tag}",
         s!"DROP TRIGGER IF EXISTS {quotePgIdent trgName} ON {t.name.quoteIdent}",
         s!"CREATE TRIGGER {quotePgIdent trgName} BEFORE UPDATE ON {t.name.quoteIdent} FOR EACH ROW EXECUTE FUNCTION {quotePgIdent fnName}()"]
    | none =>
        [s!"DROP TRIGGER IF EXISTS {quotePgIdent trgName} ON {t.name.quoteIdent}",
         s!"DROP FUNCTION IF EXISTS {quotePgIdent fnName}()"]
  if hasAny then
    ("ALTER TABLE " ++ t.name.quoteIdent ++ " ENABLE ROW LEVEL SECURITY") ::
    ("ALTER TABLE " ++ t.name.quoteIdent ++ " FORCE ROW LEVEL SECURITY") :: (pols ++ trgStmts)
  else
    pols ++ trgStmts ++
    ["ALTER TABLE " ++ t.name.quoteIdent ++ " NO FORCE ROW LEVEL SECURITY",
     "ALTER TABLE " ++ t.name.quoteIdent ++ " DISABLE ROW LEVEL SECURITY"]
def TableSchema.renderPostgresRls (t : TableSchema) : List String :=
  if t.rlsRead?.isSome || t.rlsInsert?.isSome || t.rlsUpdate?.isSome || t.rlsDelete?.isSome || t.rlsUpdateTrigger?.isSome then
    t.renderPostgresRlsSync []
  else []
def renderDatabaseExtensionsDdl (exts : List String) : String :=
  joinSqlStmts (exts.filterMap fun e => if isSafeExtName e then some ("CREATE EXTENSION IF NOT EXISTS " ++ quotePgIdent e) else none)
def renderDatabaseDdl (tables : List TableSchema) : String := joinSqlStmts (tables.flatMap (·.renderDdlStatements))
def renderDatabaseCheckDdl (tables : List TableSchema) : String := joinSqlStmts (tables.flatMap (·.renderPostgresChecks))
def renderDatabaseRlsDdl (tables : List TableSchema) : String := joinSqlStmts (tables.flatMap (·.renderPostgresRls))

/-! ## Pure Verified Schema Diffing & Safe Additive Migrations (`MigrationStep`) -/

inductive MigrationStep where
  | createTable (table : TableSchema)
  | addColumn   (table : SqlIdent) (col : ColumnSchema) (defaultSql? : Option String := none)
  | createIndex (table : SqlIdent) (idxName : String) (index : IndexSchema)
deriving Inhabited

private def ColumnSchema.isUnconstrained (c : ColumnSchema) : Bool := !c.isPrimaryKey && !c.isUnique && c.references?.isNone
def ColumnSchema.isAdditiveSafe (c : ColumnSchema) : Bool :=
  c.isUnconstrained && (c.nullable ||
    (match c.colType with | .vector _ => false | _ => true) &&
    (match c.checkSql? with | none => true | some chk => chk == "\"" ++ c.name.raw ++ "\" >= 0"))
def ColumnSchema.safeDefaultSql (c : ColumnSchema) : Option String :=
  if c.nullable || !c.isAdditiveSafe then none
  else match c.colType with
    | .text => some "''" | .int => some "0" | .bool => some "FALSE" | .bytes => some "'\\x'"
    | .float => some "0" | .timestamptz => some "'1970-01-01T00:00:00Z'"
    | .uuid => some "'00000000-0000-0000-0000-000000000000'" | .jsonb => some "'{}'::jsonb"
    | .array e => some ("'{}'::" ++ e.render ++ "[]") | .vector _ => none
def TableSchema.indexNames (t : TableSchema) : List String := t.indexes.zipIdx.map fun (_, i) => t.idxName i

def diffTableSchema (existingCols existingIdxNames : List String) (desired : TableSchema) (tableExists : Bool) : List MigrationStep :=
  if !tableExists then
    .createTable desired :: desired.indexes.zipIdx.map fun (idx, i) => .createIndex desired.name (desired.idxName i) idx
  else
    desired.columns.filterMap (fun col => if existingCols.contains col.name.raw then none else some (.addColumn desired.name col none)) ++
    desired.indexes.zipIdx.filterMap fun (idx, i) =>
      let idxName := desired.idxName i; if existingIdxNames.contains idxName then none else some (.createIndex desired.name idxName idx)

def diffTableSchemas (oldTables newTables : List TableSchema) : List MigrationStep :=
  newTables.flatMap fun newT => match oldTables.find? (·.name.raw == newT.name.raw) with
    | none => diffTableSchema [] [] newT false
    | some oldT => diffTableSchema (oldT.columns.map (·.name.raw)) oldT.indexNames newT true

def MigrationStep.render : MigrationStep → String
  | .createTable t => t.renderCreateTable
  | .addColumn tbl col explicitDef? =>
      "ALTER TABLE " ++ tbl.quoteIdent ++ " ADD COLUMN IF NOT EXISTS " ++
        col.renderCore (optClause (explicitDef?.orElse fun _ => col.safeDefaultSql) (" DEFAULT " ++ ·))
  | .createIndex tbl idxName idx => renderCreateIndex tbl idxName idx
def renderMigrationDdl (steps : List MigrationStep) : String := joinSqlStmts (steps.map (·.render))

def verifyMigrationSafe : List MigrationStep → Except String Unit
  | [] => .ok ()
  | .addColumn tbl col def? :: rest =>
      if col.isAdditiveSafe || (def?.isSome && col.isUnconstrained && col.checkSql?.isNone) then verifyMigrationSafe rest
      else .error s!"unsafe additive migration on `{tbl.raw}.{col.name.raw}`: new non-nullable or constrained column could violate existing row invariants"
  | _ :: rest => verifyMigrationSafe rest

theorem verifyMigrationSafe_nullable_addColumn (tbl : SqlIdent) (col : ColumnSchema)
    (hNull : col.nullable = true) (hNoPk : col.isPrimaryKey = false) (hNoUniq : col.isUnique = false) (hNoFk : col.references? = none) :
    verifyMigrationSafe [.addColumn tbl col none] = .ok () := by
  simp [verifyMigrationSafe, ColumnSchema.isAdditiveSafe, ColumnSchema.isUnconstrained, hNull, hNoPk, hNoUniq, hNoFk]

private theorem filterMap_contains_map_self {α β γ : Type} [BEq β] [LawfulBEq β] (xs : List α) (key : α → β) (g : α → γ) :
    xs.filterMap (fun x => if (xs.map key).contains (key x) then none else some (g x)) = [] :=
  List.filterMap_eq_nil_iff.2 fun x hx => by rw [ite_eq_left (List.contains_iff_mem.2 (List.mem_map.2 ⟨x, hx, rfl⟩))]

theorem diffTableSchema_self_empty (t : TableSchema) :
    diffTableSchema (t.columns.map (·.name.raw)) t.indexNames t true = [] := by
  unfold diffTableSchema TableSchema.indexNames; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [filterMap_contains_map_self t.columns (·.name.raw), filterMap_contains_map_self t.indexes.zipIdx (fun p => t.idxName p.2)]
  rfl

/-! ## PostgreSQL Endpoint Config & Execution Result -/

inductive DbEndpoint where
  | urlEnv          (envVar : String)
  | postgresEnv     (urlEnvVar : String)
  | postgresUrl     (url : String) (ssrfGuard : Bool := true)
  | localPostgres   (dbName : String)
  | managedPostgres (dbName : String) (env : Qed.Cloud.DeployEnv)
deriving Inhabited, DecidableEq

structure DbConfig where
  name              : String
  endpoint          : DbEndpoint
  devFallback?      : Option DbEndpoint := none
  envEndpoints?     : Option (Qed.Cloud.EnvMap DbEndpoint) := none
  isManaged         : Bool := false
  tables            : List TableSchema := []
  backfills         : List SqlQuery := []
  isDynamicExternal : Bool := false
  extensions        : List String := []
deriving Inhabited

def DbConfig.endpointForEnv (cfg : DbConfig) (env : Qed.Cloud.DeployEnv) : DbEndpoint :=
  match cfg.envEndpoints? with
  | some em => em.get env
  | none    => match env with | .dev => cfg.devFallback?.getD cfg.endpoint | _ => cfg.endpoint

/-- Compile-time table metadata exposed for `database` `invariant` checks. -/
structure TableMetaInfo where
  name            : String
  metaColNames    : List String
  policies        : List String
  hasReadPolicy   : Bool
  hasInsertPolicy : Bool
  hasUpdatePolicy : Bool
  hasDeletePolicy : Bool
  hasWritePolicy  : Bool
deriving Inhabited, Repr

/-- Construct a `DbConfig` targeting a dynamic runtime PostgreSQL URL (SSRF-guarded by default). -/
@[inline] def DbConfig.forPostgresUrl (url : String) (ssrfGuard : Bool := true) (name : String := "dynamic_pg") : DbConfig :=
  { name, endpoint := .postgresUrl url ssrfGuard, isDynamicExternal := true }

abbrev DbRow := Array SqlVal
structure DbResult where
  rows     : Array DbRow := #[]
  affected : Nat := 0
deriving Inhabited

/-- Branded transaction handle carrying a live transaction ID for a specific `database`. -/
structure DbTx (dbTag : String) where
  id : UInt64
deriving Inhabited

end Qed.Server.Db
