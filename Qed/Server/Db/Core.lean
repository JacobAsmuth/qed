module
prelude
public import Qed.Prelude
public import Qed.Field
public import Qed.Json.Lawful
public import Qed.Proto.Lawful
public import Qed.Date
public import Qed.Cloud.Env
import Init.Data.BitVec.Lemmas
import Init.Data.String.Lemmas
import Init.Data.UInt.Lemmas

@[expose] public section

namespace Qed.Server.Db

/-! ## Typed SQL Values & Wire Codecs (`SqlVal`, `ToSql`, `FromSql`) -/

inductive SqlVal where
  | null | int (v : Int) | text (v : String) | bool (v : Bool) | bytes (v : ByteArray) | float (bits : UInt64)
deriving Inhabited, DecidableEq

@[inline] def SqlVal.ofFloat (f : Float) : SqlVal := .float f.toBits
@[inline] def SqlVal.toFloat (bits : UInt64) : Float := Float.ofBits bits

def sqlValToProtoFields : SqlVal → List (Nat × Proto.WireVal)
  | .null => [(1, .varint 0)] | .int v => [(2, ToProto.toProtoVal v)] | .text v => [(3, ToProto.toProtoVal v)]
  | .bool v => [(4, ToProto.toProtoVal v)] | .bytes v => [(5, ToProto.toProtoVal v)] | .float b => [(6, ToProto.toProtoVal b)]

def sqlValFromProtoFields (fs : List (Nat × Proto.WireVal)) : Except String SqlVal :=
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
  | .bytes bs => .obj [("bytes", toJson bs)] | .float b => toJson (Float.ofBits b)⟩
instance : FromJson SqlVal := ⟨fun
  | .null => .ok .null | .str s => .ok (.text s) | .bool b => .ok (.bool b)
  | j@(.num n) => match n.toInt? with | some i => .ok (.int i) | none => (fromJson (α := Float) j).map SqlVal.ofFloat
  | j@(.obj _) => (j.field "bytes" >>= fromJson).map .bytes | _ => .error "expected SQL JSON value"⟩

class ToSql (α : Type) where toSql : α → SqlVal
class FromSql (α : Type) where fromSql : SqlVal → Except String α

def fromSqlErr {α : Type} (ty : String) : SqlVal → Except String α
  | .null => .error s!"expected {ty}, got NULL" | .bytes _ => .error s!"expected {ty}, got BLOB" | _ => .error s!"expected {ty}"

@[inline] instance : ToSql String := ⟨.text⟩
@[inline] instance : FromSql String := ⟨fun
  | .text s => .ok s | .int i => .ok (toString i) | .bool b => .ok (if b then "true" else "false") | v => fromSqlErr "TEXT" v⟩
@[inline] instance : ToSql Int := ⟨.int⟩
@[inline] instance : FromSql Int := ⟨fun
  | .int i => .ok i | .bool b => .ok (if b then 1 else 0)
  | .text s => (Qed.Str.parseInt? s).elim (.error s!"invalid INT: {s}") .ok | v => fromSqlErr "INT" v⟩
@[inline] instance : ToSql Nat := ⟨fun n => .int (Int.ofNat n)⟩
@[inline] instance : FromSql Nat := ⟨fun
  | .int (.ofNat n) => .ok n
  | .int i => .error s!"expected non-negative Nat, got {i}"
  | .bool b => .ok (if b then 1 else 0)
  | .text s => match Qed.Str.parseInt? s with
      | some (.ofNat n) => .ok n | some i => .error s!"expected non-negative Nat, got {i}" | none => .error s!"invalid INT: {s}"
  | v => fromSqlErr "INT" v⟩
@[inline] instance : ToSql Bool := ⟨.bool⟩
@[inline] instance : FromSql Bool := ⟨fun
  | .bool b => .ok b | .int i => .ok (i != 0)
  | .text s => if s == "true" || s == "t" || s == "1" then .ok true
      else if s == "false" || s == "f" || s == "0" then .ok false else .error s!"invalid BOOL: {s}"
  | v => fromSqlErr "BOOL" v⟩
def decodeSqlHex (s : String) : Except String ByteArray :=
  Proto.decodeHex (if s.startsWith "\\x" then Qed.Str.sliceBytes s 2 s.utf8ByteSize else s)

@[inline] instance : ToSql ByteArray := ⟨.bytes⟩
@[inline] instance : FromSql ByteArray := ⟨fun | .bytes bs => .ok bs | .text s => decodeSqlHex s | v => fromSqlErr "BLOB" v⟩
@[inline] instance [ToSql α] : ToSql (Option α) := ⟨fun | none => .null | some a => ToSql.toSql a⟩
@[inline] instance [FromSql α] : FromSql (Option α) := ⟨fun | .null => .ok none | v => (FromSql.fromSql (α := α) v).map some⟩
@[inline] def fromSqlText {α : Type} (err : String → String) (p : String → Option α) (v : SqlVal) : Except String α :=
  (FromSql.fromSql (α := String) v).bind fun s => (p s).elim (.error (err s)) .ok
instance {α : Type} [Qed.StringEnum α] : ToSql α := ⟨fun x => .text (Qed.StringEnum.toWire x)⟩
instance {α : Type} [Qed.StringEnum α] : FromSql α := ⟨fun v => (FromSql.fromSql (α := String) v).bind Qed.StringEnum.ofWire⟩
instance : ToSql Qed.Date := ⟨fun d => .text (toString d)⟩
instance : FromSql Qed.Date := ⟨fromSqlText (s!"invalid Date '{·}' (expected YYYY-MM-DD)") Qed.Date.parse?⟩
@[inline] instance : ToSql Float := ⟨SqlVal.ofFloat⟩
@[inline] instance : FromSql Float := ⟨fun
  | .float b => .ok (Float.ofBits b) | .int i => .ok (if i < 0 then -(Float.ofNat i.natAbs) else Float.ofNat i.toNat)
  | .text s => (Qed.Str.parseFloat? s).elim (.error s!"invalid FLOAT: {s}") .ok | v => fromSqlErr "FLOAT" v⟩
instance : ToSql Qed.Duration := ⟨fun d => .int (Int.ofNat d.ms)⟩
instance : FromSql Qed.Duration := ⟨fun v => (FromSql.fromSql (α := Nat) v).map Qed.Duration.mk⟩
instance : ToSql Qed.Timestamp := ⟨fun t => .text t.toIsoString⟩
instance : FromSql Qed.Timestamp := ⟨fromSqlText (s!"invalid Timestamp '{·}'") Qed.Timestamp.parse?⟩
instance : ToSql Qed.Uuid := ⟨fun u => .text u.raw⟩
instance : FromSql Qed.Uuid := ⟨fromSqlText (s!"invalid Uuid '{·}'") Qed.Uuid.parse?⟩
instance : ToSql Qed.Json := ⟨fun j => .text (Qed.Json.render j)⟩
instance : FromSql Qed.Json := ⟨fun v => (FromSql.fromSql (α := String) v).bind Qed.Json.parse⟩
instance {n : Nat} : ToSql (Qed.Vector n) := ⟨fun v => .text v.toString⟩
instance {n : Nat} : FromSql (Qed.Vector n) := ⟨fromSqlText (s!"invalid Vector({n}) '{·}'") (Qed.Vector.parse? (n := n))⟩

def escapeAsciiChars (s : String) (escChar : Char) (p : UInt8 → Bool) : String :=
  String.ofList ((Qed.Str.toChars s).flatMap fun c =>
    if c.toNat ≤ 127 && p (UInt8.ofNat c.toNat) then [escChar, c] else [c])

@[inline, specialize] def escapeAsciiLoop (s : String) (escChar : Char) (p : UInt8 → Bool) (pos : Nat) (acc : String) : String :=
  let hit := scanByteUntil s p pos
  let acc1 := if pos < hit then acc ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨hit⟩ else acc
  if h : hit < s.utf8ByteSize then
    escapeAsciiLoop s escChar p (hit + 1) ((acc1.push escChar).push (Char.ofNat (s.getUTF8Byte ⟨hit⟩ h).toNat))
  else acc1
termination_by s.utf8ByteSize - pos
decreasing_by have := scanByteUntil_ge s p pos; omega

@[inline, specialize] def escapeAsciiWithFast (s : String) (escChar : Char) (p : UInt8 → Bool) : String :=
  let hit := scanByteUntil s p 0
  if hit < s.utf8ByteSize then escapeAsciiLoop s escChar p 0 "" else s

private theorem flatMap_escape_of_false (escChar : Char) (q : Char → Bool) :
    ∀ ms : List Char, (∀ c ∈ ms, q c = false) → (ms.flatMap fun c => if q c = true then [escChar, c] else [c]) = ms
  | [], _ => rfl
  | x :: xs, hm => by simp only [List.flatMap_cons, hm x (.head _), Bool.false_eq_true, ↓reduceIte, List.singleton_append, flatMap_escape_of_false escChar q xs fun y hy => hm y (.tail _ hy)]

private theorem escapeAsciiLoop_eq (s : String) (escChar : Char) (p : UInt8 → Bool)
    (hpHi : ∀ b : UInt8, b.toNat ≥ 128 → p b = false) :
    ∀ (cs : List Char) (pos : Nat) (accCs : List Char), SplitAt s pos cs →
      escapeAsciiLoop s escChar p pos (String.ofList accCs) =
        String.ofList (accCs ++ cs.flatMap fun c => if c.toNat ≤ 127 && p (UInt8.ofNat c.toNat) then [escChar, c] else [c]) := by
  intro cs pos accCs hs
  let q (c : Char) : Bool := decide (c.toNat ≤ 127) && p (UInt8.ofNat c.toNat)
  have hlo : ∀ c : Char, c.toNat ≤ 127 → p (UInt8.ofNat c.toNat) = q c := fun c hc => by simp [q, hc]
  have hqhi : ∀ c : Char, c.toNat > 127 → q c = false := fun c hc => by simp [q, show ¬ c.toNat ≤ 127 by omega]
  have ⟨mid, rest, hcsEq, hmid, hscan, hsRest, hextr, hend⟩ := scanByteUntil_spec s p q hpHi hlo hqhi cs pos hs
  unfold escapeAsciiLoop; dsimp only; rw [hscan]
  have hacc1 : (if pos < pos + utf8Len mid then String.ofList accCs ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨pos + utf8Len mid⟩ else String.ofList accCs) =
      String.ofList (accCs ++ mid) := by
    split
    · rw [hextr, String.ofList_append]
    · rename_i hge
      have hmidNil : mid = [] := by cases mid with | nil => rfl | cons c _ => have := Char.utf8Size_pos c; simp [utf8Len_cons] at hge; omega
      subst hmidNil; simp
  rw [hacc1]
  rcases hend with ⟨rfl, hendEq⟩ | ⟨c, tl, hlt, rfl, hcle, hqc, hb⟩
  · rw [dite_eq_right (by omega), hcsEq, List.append_nil, flatMap_escape_of_false escChar q mid hmid]
  · rw [dite_eq_left hlt]
    have hch : Char.ofNat (s.getUTF8Byte ⟨pos + utf8Len mid⟩ hlt).toNat = c := by
      rw [show s.getUTF8Byte ⟨pos + utf8Len mid⟩ hlt = UInt8.ofNat c.toNat from hb, char_ofNat_u8_toNat hcle]
    rw [hch, Qed.Str.str_push_ofList_char, Qed.Str.str_push_ofList_char]
    have ⟨_, hsNext⟩ := splitAt_step_char hsRest
    rw [char_utf8Size_of_le_127 hcle] at hsNext
    have htlLen : tl.length < cs.length := by rw [hcsEq, List.length_append, List.length_cons]; omega
    rw [escapeAsciiLoop_eq s escChar p hpHi tl (pos + utf8Len mid + 1) ((accCs ++ mid) ++ [escChar] ++ [c]) hsNext]
    rw [hcsEq, List.flatMap_append, List.flatMap_cons, flatMap_escape_of_false escChar q mid hmid]
    simp [q, hqc, List.append_assoc]
termination_by cs => cs.length

private theorem escapeAsciiWithFast_eq_chars (s : String) (escChar : Char) (p : UInt8 → Bool)
    (hpHi : ∀ b : UInt8, b.toNat ≥ 128 → p b = false) :
    escapeAsciiWithFast s escChar p = escapeAsciiChars s escChar p := by
  let q (c : Char) : Bool := decide (c.toNat ≤ 127) && p (UInt8.ofNat c.toNat)
  have hlo : ∀ c : Char, c.toNat ≤ 127 → p (UInt8.ofNat c.toNat) = q c := fun c hc => by simp [q, hc]
  have hqhi : ∀ c : Char, c.toNat > 127 → q c = false := fun c hc => by simp [q, show ¬ c.toNat ≤ 127 by omega]
  unfold escapeAsciiWithFast escapeAsciiChars; dsimp only; rw [Qed.Str.toChars_eq_toList]
  split
  · simpa [show String.ofList [] = "" from rfl] using escapeAsciiLoop_eq s escChar p hpHi s.toList 0 [] (splitAt_zero s)
  · rename_i hge
    have ⟨mid, rest, hcsEq, hmid, hscan, _, _, hend⟩ := scanByteUntil_spec s p q hpHi hlo hqhi s.toList 0 (splitAt_zero s)
    rw [hscan] at hge
    rcases hend with ⟨rfl, _⟩ | ⟨_, _, hlt, _⟩
    · rw [List.append_nil] at hcsEq; rw [hcsEq, flatMap_escape_of_false escChar q mid hmid, ← hcsEq, String.ofList_toList]
    · exact absurd hlt hge

def escapePgArrayStr (s : String) : String := escapeAsciiChars s '\\' (fun b => b == 92 || b == 34)
def escapePgArrayStrFast (s : String) : String := escapeAsciiWithFast s '\\' (fun b => b == 92 || b == 34)
@[csimp] theorem escapePgArrayStr_eq_fast : @escapePgArrayStr = @escapePgArrayStrFast := by
  funext s; exact (escapeAsciiWithFast_eq_chars s '\\' (fun b => b == 92 || b == 34) fun b hb => by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨fun h => by subst h; exact absurd hb (by decide), fun h => by subst h; exact absurd hb (by decide)⟩).symm

def encodePgArray (vals : List SqlVal) : String :=
  "{" ++ Qed.Str.intercalate "," (vals.map fun
    | .null => "NULL" | .int i => toString i | .bool b => if b then "t" else "f"
    | .float b => toString (Float.ofBits b) | .bytes bs => "\"\\\\x" ++ Proto.encodeHex bs ++ "\""
    | .text s => "\"" ++ escapePgArrayStr s ++ "\"") ++ "}"

def parsePgArrQuoted : Nat → List Char → List Char → Except String (String × List Char)
  | 0, _, _ => .error "pg array literal: out of fuel" | _, [], _ => .error "pg array literal: unterminated quoted element"
  | _ + 1, '"' :: rest, acc => .ok (String.ofList acc.reverse, rest)
  | fuel + 1, '\\' :: c :: rest, acc => parsePgArrQuoted fuel rest (c :: acc)
  | _, ['\\'], _ => .error "pg array literal: trailing escape"
  | fuel + 1, c :: rest, acc => parsePgArrQuoted fuel rest (c :: acc)

def parsePgArrUnquoted : List Char → List Char → String × List Char
  | [], acc => (String.ofList acc.reverse, [])
  | c :: rest, acc => if c == ',' || c == '}' then (String.ofList acc.reverse, c :: rest) else parsePgArrUnquoted rest (c :: acc)

def parsePgArrElems : Nat → List Char → List (Option String) → Except String (List (Option String))
  | 0, _, _ => .error "pg array literal: out of fuel" | _, [], _ => .error "pg array literal: expected '}'"
  | fuel + 1, cs, acc =>
      let res : Except String (Option String × List Char) := match cs with
        | '"' :: rest => (parsePgArrQuoted (fuel + 1) rest []).map fun (s, r) => (some s, r)
        | _ => let (raw, r) := parsePgArrUnquoted cs []; .ok (if Qed.Str.toUpper raw == "NULL" then none else some raw, r)
      res.bind fun (elem?, rest) => match rest with
        | ['}'] => .ok (elem? :: acc).reverse | ',' :: more => parsePgArrElems fuel more (elem? :: acc)
        | _ => .error "pg array literal: expected ',' or '}'"

def parsePgArray (s : String) : Except String (List (Option String)) :=
  match Qed.Str.toChars s with
  | ['{', '}'] => .ok [] | '{' :: rest => parsePgArrElems (rest.length + 2) rest []
  | _ => .error s!"invalid PostgreSQL array literal '{s}'"

instance [ToSql α] : ToSql (Array α) := ⟨fun xs => .text (encodePgArray (xs.toList.map ToSql.toSql))⟩
instance [FromSql α] : FromSql (Array α) := ⟨fun v => do
  let elems ← parsePgArray (← FromSql.fromSql (α := String) v)
  return (← elems.mapM fun | none => FromSql.fromSql (α := α) .null | some raw => FromSql.fromSql (α := α) (.text raw)).toArray⟩

instance {α : Type} {p : α → Prop} [ToSql α] : ToSql (Qed.Field p) := ⟨fun f => ToSql.toSql f.val⟩
instance {α : Type} {p : α → Prop} [FromSql α] [DecidablePred p] : FromSql (Qed.Field p) :=
  ⟨fun v => (FromSql.fromSql (α := α) v).bind (Qed.Field.parse p "database column value violated field constraint")⟩
@[inline] def toSqlLike {Row α : Type} [ToSql α] (_proj : Row → α) (v : α) : SqlVal := ToSql.toSql v

class ToSqlList (α : Type) where toSqlList : α → List SqlVal
instance [ToSql α] : ToSqlList (List α) := ⟨List.map ToSql.toSql⟩
instance [ToSql α] : ToSqlList (Array α) := ⟨fun xs => xs.toList.map ToSql.toSql⟩

def escapeLikePattern (s : String) : String := escapeAsciiChars s '!' fun b => b == 33 || b == 37 || b == 95
def escapeLikePatternFast (s : String) : String := escapeAsciiWithFast s '!' fun b => b == 33 || b == 37 || b == 95
@[csimp] theorem escapeLikePattern_eq_fast : @escapeLikePattern = @escapeLikePatternFast := by
  funext s; exact (escapeAsciiWithFast_eq_chars s '!' (fun b => b == 33 || b == 37 || b == 95) fun b hb => by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨fun h => by subst h; exact absurd hb (by decide), fun h => by subst h; exact absurd hb (by decide)⟩, fun h => by subst h; exact absurd hb (by decide)⟩).symm
def endsWithLikeVal (s : String) : SqlVal := .text ("%" ++ escapeLikePattern s)

/-! ## Validated SQL Identifiers (`SqlIdent` & Injection Closure) -/

@[inline] def isSqlIdentHeadChar (c : Char) : Bool := let n := c.toNat; (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 95
@[inline] def isSqlIdentBodyChar (c : Char) : Bool := let n := c.toNat; (48 ≤ n && n ≤ 57) || isSqlIdentHeadChar c
def isSafeSqlIdent (s : String) : Bool :=
  match Qed.Str.toChars s with | [] => false | c :: cs => isSqlIdentHeadChar c && cs.all isSqlIdentBodyChar && decide (cs.length < 63)

def isSafeExtName (s : String) : Bool :=
  match Qed.Str.toChars s with | [] => false | c :: cs => isSqlIdentHeadChar c && cs.all (fun ch => isSqlIdentBodyChar ch || ch == '-') && decide (cs.length < 63)

def quotePgIdent (s : String) : String := "\"" ++ s.replace "\"" "\"\"" ++ "\""
def escapeSqlLit (s : String) : String := s.replace "'" "''"

def mkDollarTag (pfx body : String) : String :=
  let rec go (idx : Nat) : Nat → String
    | 0 => s!"${pfx}_{idx}$"
    | fuel + 1 => let tag := if idx == 0 then s!"${pfx}$" else s!"${pfx}_{idx}$"; if !body.contains tag then tag else go (idx + 1) fuel
  go 0 1000

def takeUtf8Bytes : List Char → Nat → List Char
  | [], _ => [] | c :: cs, rem => let w := c.utf8Size; if w ≤ rem then c :: takeUtf8Bytes cs (rem - w) else []

def fnv1aHexN (digits : Nat) (bytes : ByteArray) : String :=
  let h : UInt64 := bytes.data.foldl (init := 14695981039346656037) fun acc b => (acc ^^^ b.toUInt64) * 1099511628211
  let hex : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  String.ofList <| (List.range digits).map fun i => hex[((h >>> UInt64.ofNat ((digits - 1 - i) * 4)) &&& 0xF).toNat]!

def fnv1aHex8 (bytes : ByteArray) : String := fnv1aHexN 8 bytes
def fitPgIdent (s : String) : String := if Qed.Str.charLen s ≤ 63 && s.utf8ByteSize ≤ 63 then s else String.ofList (takeUtf8Bytes (Qed.Str.toChars s) 54) ++ "_" ++ fnv1aHex8 s.toUTF8

structure SqlIdent where (raw : String) (valid : isSafeSqlIdent raw = true) deriving DecidableEq
instance : Inhabited SqlIdent := ⟨⟨"id", rfl⟩⟩
instance : Repr SqlIdent := ⟨fun id _ => repr id.raw⟩

def SqlIdent.ofString? (s : String) : Option SqlIdent := if h : isSafeSqlIdent s = true then some ⟨s, h⟩ else none
@[simp] theorem SqlIdent.ofString?_isSome (s : String) : (SqlIdent.ofString? s).isSome = isSafeSqlIdent s := by unfold SqlIdent.ofString?; split <;> simp_all
@[simp] theorem SqlIdent.ofString?_isSome_iff (s : String) : (SqlIdent.ofString? s).isSome = true ↔ isSafeSqlIdent s = true := by rw [SqlIdent.ofString?_isSome]
theorem SqlIdent.ofString?_raw {s : String} {id : SqlIdent} (h : SqlIdent.ofString? s = some id) : id.raw = s := by
  unfold SqlIdent.ofString? at h; split at h <;> cases h; rfl
@[simp] theorem SqlIdent.ofString?_eq_some_iff (s : String) (id : SqlIdent) : SqlIdent.ofString? s = some id ↔ id.raw = s :=
  ⟨SqlIdent.ofString?_raw, fun heq => by subst heq; unfold SqlIdent.ofString?; simp [id.valid]⟩
@[simp] theorem SqlIdent.ofString?_raw_self (id : SqlIdent) : SqlIdent.ofString? id.raw = some id := (SqlIdent.ofString?_eq_some_iff id.raw id).2 rfl

def parseSqlIdentWire (pfx s : String) : Except String SqlIdent :=
  (SqlIdent.ofString? s).elim (.error s!"{pfx}invalid SQL identifier `{s}`") .ok
theorem parseSqlIdentWire_raw (pfx : String) (id : SqlIdent) : parseSqlIdentWire pfx id.raw = .ok id := by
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
  rw [Qed.Str.toChars_eq_toList] at h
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

abbrev NoSemi (s : String) : Prop := ∀ c ∈ s.toList, c ≠ ';'
private theorem h59Lt128 : (59 : UInt8).toNat < 128 := by decide
private theorem NoSemi.empty : NoSemi "" := fun _ h => nomatch h
private theorem NoSemi.app {a b : String} (ha : NoSemi a) (hb : NoSemi b) : NoSemi (a ++ b) := fun c hc =>
  (List.mem_append.1 (String.toList_append ▸ hc)).elim (ha c) (hb c)
private theorem NoSemi.lit {s : String} (h : s.toByteArray.data.toList.all (· != (59 : UInt8)) = true := by rfl) : NoSemi s :=
  noAsciiChar_of_bytes 59 h59Lt128 s h
private theorem NoSemi.appL {a s : String} (ha : NoSemi a) (h : s.toByteArray.data.toList.all (· != (59 : UInt8)) = true := by rfl) : NoSemi (a ++ s) :=
  ha.app (NoSemi.lit h)
private theorem NoSemi.lApp {s b : String} (hb : NoSemi b) (h : s.toByteArray.data.toList.all (· != (59 : UInt8)) = true := by rfl) : NoSemi (s ++ b) :=
  (NoSemi.lit h).app hb
private theorem NoSemi.ite {c : Bool} {a b : String} (ha : NoSemi a) (hb : NoSemi b) : NoSemi (if c then a else b) := by cases c <;> assumption
private theorem NoSemi.joinOpt {c1 c2 : Bool} {a b : String} (ha : NoSemi a) (hb : NoSemi b) :
    NoSemi (if c1 then b else if c2 then a else a ++ ", " ++ b) := NoSemi.ite hb (NoSemi.ite ha (ha.appL.app hb))

def SqlIdent.quoteIdent (id : SqlIdent) : String := "\"" ++ id.raw ++ "\""
theorem SqlIdent.quoteIdent_no_semicolon (id : SqlIdent) : ∀ c ∈ id.quoteIdent.toList, c ≠ ';' :=
  (NoSemi.lApp fun c hc => (isSafeSqlIdent_no_inject id c hc).2.2.1).appL
private theorem SqlIdent.raw_no_semicolon (id : SqlIdent) : NoSemi id.raw := fun c hc => (isSafeSqlIdent_no_inject id c hc).2.2.1

/-! ## Typed Parameterized PostgreSQL AST (`SqlExpr`, `SqlQuery`) -/

inductive SqlBinOp      where | eq | ne | lt | le | gt | ge | and | or | add | sub | mul deriving Inhabited
inductive SqlOrderDir   where | asc | desc deriving Inhabited, BEq
inductive SqlAggOp      where | sum | min | max deriving Inhabited
inductive SqlGroupAggOp where | count | sum | min | max deriving Inhabited
inductive SqlLockMode   where | update | skipLocked | nowait deriving Inhabited
inductive SqlJoinKind   where | inner | left | full deriving Inhabited, BEq
inductive SqlSetOp      where | union | unionAll | intersect | except deriving Inhabited
inductive SqlAggKind    where | count | sum | min | max | avg | arrayAgg | stringAgg deriving Inhabited
inductive SqlWinKind    where | rowNumber | rank | denseRank | lag | lead | sum | count | avg | min | max deriving Inhabited

def SqlBinOp.render : SqlBinOp → String
  | .eq  => " = "  | .ne  => " <> " | .lt  => " < "  | .le  => " <= "
  | .gt  => " > "  | .ge  => " >= " | .and => " AND " | .or  => " OR "
  | .add => " + "  | .sub => " - "  | .mul => " * "
def SqlOrderDir.render : SqlOrderDir → String | .asc => " ASC" | .desc => " DESC"
def SqlAggOp.render : SqlAggOp → String | .sum => "SUM" | .min => "MIN" | .max => "MAX"
def SqlGroupAggOp.render : SqlGroupAggOp → Option SqlIdent → String
  | .sum, some c => "SUM(" ++ c.quoteIdent ++ ")" | .min, some c => "MIN(" ++ c.quoteIdent ++ ")"
  | .max, some c => "MAX(" ++ c.quoteIdent ++ ")" | _, _ => "COUNT(*)"
def SqlLockMode.render : SqlLockMode → String | .update => " FOR UPDATE" | .skipLocked => " FOR UPDATE SKIP LOCKED" | .nowait => " FOR UPDATE NOWAIT"
def SqlJoinKind.render : SqlJoinKind → String | .inner => " INNER JOIN " | .left => " LEFT JOIN " | .full => " FULL OUTER JOIN "
def SqlSetOp.render : SqlSetOp → String | .union => " UNION " | .unionAll => " UNION ALL " | .intersect => " INTERSECT " | .except => " EXCEPT "
def SqlAggKind.renderBase : SqlAggKind → Option SqlIdent → String
  | .count, some c => "COUNT(" ++ c.quoteIdent ++ ")" | .sum, some c => "SUM(" ++ c.quoteIdent ++ ")"
  | .min, some c => "MIN(" ++ c.quoteIdent ++ ")" | .max, some c => "MAX(" ++ c.quoteIdent ++ ")"
  | .avg, some c => "AVG(" ++ c.quoteIdent ++ ")" | .arrayAgg, some c => "ARRAY_AGG(" ++ c.quoteIdent ++ ")"
  | .stringAgg, some c => "STRING_AGG(" ++ c.quoteIdent ++ ", ',')" | _, _ => "COUNT(*)"
theorem SqlBinOp.render_no_semicolon (op : SqlBinOp) : ∀ c ∈ op.render.toList, c ≠ ';' := by cases op <;> exact NoSemi.lit
private theorem SqlOrderDir.render_no_semicolon (d : SqlOrderDir) : NoSemi d.render := by cases d <;> exact NoSemi.lit
theorem SqlAggOp.render_no_semicolon (op : SqlAggOp) : ∀ c ∈ op.render.toList, c ≠ ';' := by cases op <;> exact NoSemi.lit
private theorem SqlGroupAggOp.render_no_semicolon (op : SqlGroupAggOp) (col? : Option SqlIdent) : NoSemi (op.render col?) := by
  cases op <;> cases col? <;> dsimp [SqlGroupAggOp.render]
  all_goals first | exact NoSemi.lit | exact (NoSemi.lApp (SqlIdent.quoteIdent_no_semicolon _)).appL
private theorem SqlLockMode.render_no_semicolon (m : SqlLockMode) : NoSemi m.render := by cases m <;> exact NoSemi.lit
private theorem SqlJoinKind.render_no_semicolon (k : SqlJoinKind) : NoSemi k.render := by cases k <;> exact NoSemi.lit
private theorem SqlSetOp.render_no_semicolon (op : SqlSetOp) : NoSemi op.render := by cases op <;> exact NoSemi.lit
private theorem SqlAggKind.renderBase_no_semicolon (k : SqlAggKind) (c? : Option SqlIdent) : NoSemi (k.renderBase c?) := by
  cases k <;> cases c? <;> dsimp [SqlAggKind.renderBase]
  all_goals first | exact NoSemi.lit | exact (NoSemi.lApp (SqlIdent.quoteIdent_no_semicolon _)).appL

abbrev nat_toString_digits := Qed.Str.nat_toString_digits

private theorem nat_toString_no_semicolon (n : Nat) : NoSemi (Qed.Str.natToString n) := by
  rw [Qed.Str.natToString_eq_repr]
  exact fun c hc heq => absurd (heq ▸ nat_toString_digits n c hc) (by decide)

inductive SqlFn1 where | neg | arrLen deriving Inhabited
def SqlFn1.parts : SqlFn1 → String × String
  | .neg => ("(-(", "))")
  | .arrLen => ("COALESCE(CARDINALITY(", "), 0)")
private theorem SqlFn1.parts_no_semicolon (op : SqlFn1) : NoSemi op.parts.1 ∧ NoSemi op.parts.2 := by
  cases op <;> exact ⟨NoSemi.lit, NoSemi.lit⟩

inductive SqlFn2 where
  | coalesce | regex | iregex | jsonbGetText | jsonbHasKey | jsonbContains
  | arrElemIn | arrContains | arrOverlaps | trgmSim | vecCosine | vecL2 | vecIp
deriving Inhabited

def SqlFn2.parts : SqlFn2 → String × String × String
  | .coalesce => ("COALESCE(", ", ", ")") | .regex => ("(", " ~ ", ")") | .iregex => ("(", " ~* ", ")")
  | .jsonbGetText => ("(", " ->> ", ")") | .jsonbHasKey => ("jsonb_exists(", ", ", ")")
  | .jsonbContains => ("(", " @> CAST(", " AS JSONB))") | .arrElemIn => ("(", " = ANY(", "))")
  | .arrContains => ("(", " @> ", ")") | .arrOverlaps => ("(", " && ", ")")
  | .trgmSim => ("similarity(", ", ", ")") | .vecCosine => ("(", " <=> CAST(", " AS vector))")
  | .vecL2 => ("(", " <-> CAST(", " AS vector))") | .vecIp => ("(", " <#> CAST(", " AS vector))")

private theorem SqlFn2.parts_no_semicolon (op : SqlFn2) : NoSemi op.parts.1 ∧ NoSemi op.parts.2.1 ∧ NoSemi op.parts.2.2 := by
  cases op <;> exact ⟨NoSemi.lit, NoSemi.lit, NoSemi.lit⟩

inductive SqlNullsOrder where | default | first | last deriving Inhabited
def SqlNullsOrder.render : SqlNullsOrder → String | .default => "" | .first => " NULLS FIRST" | .last => " NULLS LAST"
private theorem SqlNullsOrder.render_no_semicolon (n : SqlNullsOrder) : NoSemi n.render := by
  cases n <;> exact NoSemi.lit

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
  | .vector n => (NoSemi.lApp (fun c hc heq => absurd (heq ▸ nat_toString_digits n c hc) (by decide))).appL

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
  | rlsFnCall0 (fnName : SqlIdent) (fallback : SqlExpr)
  | rlsFnCall (fnName : SqlIdent) (args : SqlExpr) (fallback : SqlExpr)
  | rlsArgPair (head tail : SqlExpr)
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
  | .rlsFnCall0 fn fb => .rlsFnCall0 fn fb.eraseVals
  | .rlsFnCall fn a fb => .rlsFnCall fn a.eraseVals fb.eraseVals
  | .rlsArgPair l r => .rlsArgPair l.eraseVals r.eraseVals
  | .groupAgg op c? => .groupAgg op c?
  | .aggExpr k c? => .aggExpr k c?
  | .aggFiltered k c? f => .aggFiltered k c? f.eraseVals
  | .aggString c _ => .aggString c .null

def SqlExpr.usesTrgm : SqlExpr → Bool
  | .fn2 .trgmSim _ _ => true
  | .binOp _ l r | .like l r | .ilike l r | .startsWith l r | .contains l r | .fn2 _ l r | .rlsFnCall _ l r | .rlsArgPair l r => l.usesTrgm || r.usesTrgm
  | .not e | .isNull e | .isNotNull e | .strLen e | .lower e | .upper e
  | .inList e _ | .fn1 _ e | .ftsMatch _ _ e | .ftsRank _ _ e | .existsSubquery _ _ e | .rlsFnCall0 _ e | .aggFiltered _ _ e => e.usesTrgm
  | _ => false

structure SqlOrderSpec where (expr : SqlExpr) (dir : SqlOrderDir := .asc) (nulls : SqlNullsOrder := .default) deriving Inhabited
def SqlOrderSpec.eraseVals (o : SqlOrderSpec) : SqlOrderSpec := { o with expr := o.expr.eraseVals }

abbrev SqlExpr.sameShape (e₁ e₂ : SqlExpr) : Prop := e₁.eraseVals = e₂.eraseVals
def placeholder : Nat → String
  | 1 => "$1" | 2 => "$2" | 3 => "$3" | 4 => "$4" | 5 => "$5" | 6 => "$6" | 7 => "$7" | 8 => "$8" | idx => "$" ++ Qed.Str.natToString idx

theorem placeholder_no_semicolon : ∀ idx : Nat, ∀ c ∈ (placeholder idx).toList, c ≠ ';'
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => NoSemi.lit
  | 0 | _ + 9 => NoSemi.lApp (nat_toString_no_semicolon _)

abbrev SqlComp := Array SqlVal → String × Array SqlVal
abbrev SameCompile (r₁ r₂ : String × Array SqlVal) : Prop := r₁.1 = r₂.1 ∧ r₁.2.size = r₂.2.size

@[inline] def wrap1 (pre suf : String) (r : String × Array SqlVal) : String × Array SqlVal := (pre ++ r.1 ++ suf, r.2)
@[inline] def wrap2 (pre mid suf : String) (f g : SqlComp) (p : Array SqlVal) : String × Array SqlVal :=
  let (s1, p1) := f p; let (s2, p2) := g p1; (pre ++ s1 ++ mid ++ s2 ++ suf, p2)
private theorem wrap1_eq {pre suf : String} {r₁ r₂ : String × Array SqlVal} (h : SameCompile r₁ r₂) :
    SameCompile (wrap1 pre suf r₁) (wrap1 pre suf r₂) := ⟨by simp [wrap1, h.1], h.2⟩
private theorem wrap2_eq {pre₁ pre₂ mid suf : String} {f₁ f₂ g₁ g₂ : SqlComp} {p₁ p₂ : Array SqlVal}
    (hpre : pre₁ = pre₂) (hf : SameCompile (f₁ p₁) (f₂ p₂)) (hg : ∀ q₁ q₂, q₁.size = q₂.size → SameCompile (g₁ q₁) (g₂ q₂)) :
    SameCompile (wrap2 pre₁ mid suf f₁ g₁ p₁) (wrap2 pre₂ mid suf f₂ g₂ p₂) :=
  let ⟨h3, h4⟩ := hg _ _ hf.2; ⟨by simp [wrap2, hpre, hf.1, h3], h4⟩
private theorem wrap1_no_semi {pre suf : String} {r : String × Array SqlVal} (hp : NoSemi pre) (hr : NoSemi r.1) (hs : NoSemi suf) :
    NoSemi (wrap1 pre suf r).1 := (hp.app hr).app hs
private theorem wrap2_no_semi {pre mid suf : String} {f g : SqlComp} {p : Array SqlVal}
    (hp : NoSemi pre) (hf : NoSemi (f p).1) (hm : NoSemi mid) (hg : NoSemi (g (f p).2).1) (hs : NoSemi suf) :
    NoSemi (wrap2 pre mid suf f g p).1 := (((hp.app hf).app hm).app hg).app hs

/-- Unified separator-joining SQL compiler threading bound parameters (replaces sep/indexed/concat variants). -/
def compileJoinWith {α : Type} (sep : String) (f : Nat → α → SqlComp) (idx : Nat) : List α → SqlComp
  | [], p => ("", p) | [x], p => f idx x p
  | x :: y :: rest, p => wrap2 "" sep "" (f idx x) (compileJoinWith sep f (idx + 1) (y :: rest)) p

private theorem compileJoinWith_eraseVals {α : Type} (sep : String) (f : Nat → α → SqlComp) (g : α → α)
    (hf : ∀ i a p₁ p₂, p₁.size = p₂.size → SameCompile (f i a p₁) (f i (g a) p₂)) (idx : Nat) :
    ∀ (xs : List α) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileJoinWith sep f idx xs p₁) (compileJoinWith sep f idx (xs.map g) p₂)
  | [], _, _, h => ⟨rfl, h⟩ | [x], p₁, p₂, h => hf idx x p₁ p₂ h
  | x :: y :: rest, p₁, p₂, h => wrap2_eq rfl (hf idx x p₁ p₂ h) (compileJoinWith_eraseVals sep f g hf (idx + 1) (y :: rest))

private theorem compileJoinWith_no_semicolon {α : Type} (sep : String) (hsep : NoSemi sep) (f : Nat → α → SqlComp)
    (hf : ∀ i a p, NoSemi (f i a p).1) (idx : Nat) : ∀ (xs : List α) (p : Array SqlVal), NoSemi (compileJoinWith sep f idx xs p).1
  | [], _ => NoSemi.empty | [x], p => hf idx x p
  | x :: y :: rest, p => wrap2_no_semi NoSemi.empty (hf idx x p) hsep (compileJoinWith_no_semicolon sep hsep f hf (idx + 1) (y :: rest) _) NoSemi.empty

abbrev compileSepList {α : Type} (f : α → SqlComp) : List α → SqlComp := compileJoinWith ", " (fun _ => f) 0
abbrev compileInParamItem (_ : Nat) (v : SqlVal) (p : Array SqlVal) : String × Array SqlVal := (placeholder (p.size + 1), p.push v)
abbrev compileInParams : List SqlVal → SqlComp := compileJoinWith ", " compileInParamItem 0

def zipValsWithTypes : List SqlVal → List SqlColType → List (SqlVal × Option SqlColType)
  | [], _ => [] | v :: vs, [] => (v, none) :: zipValsWithTypes vs []
  | v :: vs, t :: ts => (v, some t) :: zipValsWithTypes vs ts
private theorem zipValsWithTypes_map_null : ∀ (vs : List SqlVal) (ts : List SqlColType),
    zipValsWithTypes (vs.map fun _ => .null) ts = (zipValsWithTypes vs ts).map fun (_, ty?) => (.null, ty?)
  | [], _ => rfl | _ :: vs, [] => congrArg _ (zipValsWithTypes_map_null vs []) | _ :: vs, _ :: ts => congrArg _ (zipValsWithTypes_map_null vs ts)
abbrev compileSelectParamItem (_ : Nat) (x : SqlVal × Option SqlColType) (p : Array SqlVal) : String × Array SqlVal :=
  let ph := placeholder (p.size + 1)
  (match x.2 with | some ty => "CAST(" ++ ph ++ " AS " ++ ty.render ++ ")" | none => ph, p.push x.1)
abbrev compileSelectParams : List (SqlVal × Option SqlColType) → SqlComp := compileJoinWith ", " compileSelectParamItem 0

def renderFtsDoc (pfx : String) : List SqlIdent → String
  | [] => "''" | [c] => "COALESCE(" ++ pfx ++ c.quoteIdent ++ ", '')"
  | c :: d :: rest => "COALESCE(" ++ pfx ++ c.quoteIdent ++ ", '') || ' ' || " ++ renderFtsDoc pfx (d :: rest)
private theorem renderFtsDoc_no_semicolon (pfx : String) (hpfx : NoSemi pfx) : ∀ cs : List SqlIdent, NoSemi (renderFtsDoc pfx cs)
  | [] => NoSemi.lit | [c] => ((NoSemi.lApp hpfx).app c.quoteIdent_no_semicolon).appL
  | c :: d :: rest => (((NoSemi.lApp hpfx).app c.quoteIdent_no_semicolon).appL).app (renderFtsDoc_no_semicolon pfx hpfx (d :: rest))

def SqlExpr.compileQual (pfx : String) (e : SqlExpr) (params : Array SqlVal) : String × Array SqlVal :=
  match e with
  | .litTrue  => ("TRUE", params) | .litFalse => ("FALSE", params)
  | .col id   => (if pfx.isEmpty then id.quoteIdent else pfx ++ id.quoteIdent, params)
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
  | .rlsFnCall0 fn _ => ("\"public\"." ++ fn.quoteIdent ++ "()", params)
  | .rlsFnCall fn args _ => wrap1 ("\"public\"." ++ fn.quoteIdent ++ "(") ")" (args.compileQual pfx params)
  | .rlsArgPair l r => wrap2 "" ", " "" (l.compileQual pfx) (r.compileQual pfx) params
  | .groupAgg op c? => (op.render c?, params) | .aggExpr k c? => (k.renderBase c?, params)
  | .aggFiltered k c? f => wrap1 (k.renderBase c? ++ " FILTER (WHERE ") ")" (f.compileQual pfx params)
  | .aggString c sep => ("STRING_AGG(" ++ c.quoteIdent ++ ", " ++ placeholder (params.size + 1) ++ ")", params.push sep)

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
      | cons v vs' => exact wrap2_eq rfl (ihl pfx p₁ p₂ hsz) (compileJoinWith_eraseVals ", " compileInParamItem (fun _ => .null) (fun _ _ _ _ h => ⟨by simp [h], by simp [h]⟩) 0 (v :: vs'))
  | existsSubquery _ _ _ ih => intro _ p₁ p₂ hsz; exact wrap1_eq (ih "" p₁ p₂ hsz)
  | rlsFnCall0 _ _ _ => intro _ _ _ hsz; exact ⟨rfl, hsz⟩
  | rlsFnCall _ _ _ iha _ => intro pfx p₁ p₂ hsz; exact wrap1_eq (iha pfx p₁ p₂ hsz)
  | rlsArgPair _ _ ihl ihr => intro pfx p₁ p₂ hsz; exact wrap2_eq rfl (ihl pfx p₁ p₂ hsz) (ihr pfx)

theorem SqlExpr.compileQual_sameShape (pfx : String) {e₁ e₂ : SqlExpr} (hsh : e₁.sameShape e₂) :
    ∀ (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      (e₁.compileQual pfx p₁).1 = (e₂.compileQual pfx p₂).1 ∧ (e₁.compileQual pfx p₁).2.size = (e₂.compileQual pfx p₂).2.size := by
  intro p₁ p₂ hsz; have ⟨h1, h2⟩ := e₁.compileQual_eraseVals pfx p₁ p₂ hsz; have ⟨h3, h4⟩ := e₂.compileQual_eraseVals pfx p₂ p₂ rfl
  rw [hsh] at h1 h2; exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

/-- Non-interference for `SqlExpr.compile`: changing runtime parameter values leaves the
    compiled SQL string AND parameter count bit-for-bit identical. -/
theorem SqlExpr.compile_sameShape {e₁ e₂ : SqlExpr} (hsh : e₁.sameShape e₂) :
    ∀ (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      (e₁.compile p₁).1 = (e₂.compile p₂).1 ∧ (e₁.compile p₁).2.size = (e₂.compile p₂).2.size :=
  SqlExpr.compileQual_sameShape "" hsh

private theorem SqlExpr.compileQual_no_semicolon_aux (e : SqlExpr) :
    ∀ (pfx : String), NoSemi pfx → ∀ (params : Array SqlVal), NoSemi (e.compileQual pfx params).1 := by
  induction e with
  | litTrue | litFalse => intro _ _ _; dsimp only [SqlExpr.compileQual]; exact NoSemi.lit
  | col id => intro _ hpfx _; exact NoSemi.ite id.quoteIdent_no_semicolon (NoSemi.app hpfx id.quoteIdent_no_semicolon)
  | qualCol t c => intro _ _ _; exact (NoSemi.appL t.quoteIdent_no_semicolon).app c.quoteIdent_no_semicolon
  | param _ => intro _ _ p; exact placeholder_no_semicolon (p.size + 1)
  | groupAgg op c? => intro _ _ _; exact op.render_no_semicolon c?
  | aggExpr k c? => intro _ _ _; exact k.renderBase_no_semicolon c?
  | aggFiltered k c? _ ih => intro pfx hpfx p; exact wrap1_no_semi (NoSemi.appL (k.renderBase_no_semicolon c?)) (ih pfx hpfx p) NoSemi.lit
  | aggString c _ => intro _ _ p; exact (NoSemi.lApp c.quoteIdent_no_semicolon |>.appL |>.app (placeholder_no_semicolon (p.size + 1))).appL
  | not _ ih | isNull _ ih | isNotNull _ ih | strLen _ ih | lower _ ih | upper _ ih =>
      intro pfx hpfx p; exact wrap1_no_semi NoSemi.lit (ih pfx hpfx p) NoSemi.lit
  | fn1 op _ ih => intro pfx hpfx p; have ⟨h1, h2⟩ := op.parts_no_semicolon; exact wrap1_no_semi h1 (ih pfx hpfx p) h2
  | binOp op _ _ ihl ihr => intro pfx hpfx p; exact wrap2_no_semi NoSemi.lit (ihl pfx hpfx p) op.render_no_semicolon (ihr pfx hpfx _) NoSemi.lit
  | like _ _ ihl ihr | ilike _ _ ihl ihr | startsWith _ _ ihl ihr | contains _ _ ihl ihr =>
      intro pfx hpfx p; exact wrap2_no_semi NoSemi.lit (ihl pfx hpfx p) NoSemi.lit (ihr pfx hpfx _) NoSemi.lit
  | fn2 op _ _ ihl ihr => intro pfx hpfx p; have ⟨h1, h2, h3⟩ := op.parts_no_semicolon; exact wrap2_no_semi h1 (ihl pfx hpfx p) h2 (ihr pfx hpfx _) h3
  | ftsMatch lang cs _ ih | ftsRank lang cs _ ih =>
      intro pfx hpfx p
      exact wrap1_no_semi (NoSemi.lApp lang.raw_no_semicolon |>.appL |>.app (renderFtsDoc_no_semicolon pfx hpfx cs) |>.appL |>.app lang.raw_no_semicolon |>.appL) (ih pfx hpfx p) NoSemi.lit
  | inList _ vs ihl =>
      intro pfx hpfx p; cases vs with
      | nil => dsimp only [SqlExpr.compileQual]; exact NoSemi.lit
      | cons v vs' => exact wrap2_no_semi NoSemi.lit (ihl pfx hpfx p) NoSemi.lit (compileJoinWith_no_semicolon ", " NoSemi.lit compileInParamItem (fun _ _ q => placeholder_no_semicolon (q.size + 1)) 0 (v :: vs') _) NoSemi.lit
  | existsSubquery st al _ ih =>
      intro _ _ p; exact wrap1_no_semi (NoSemi.lApp st.quoteIdent_no_semicolon |>.appL |>.app al.quoteIdent_no_semicolon |>.appL) (ih "" NoSemi.empty p) NoSemi.lit
  | rlsFnCall0 fn _ _ => intro _ _ _; exact (NoSemi.lApp fn.quoteIdent_no_semicolon).appL
  | rlsFnCall fn _ _ iha _ => intro pfx hpfx p; exact wrap1_no_semi ((NoSemi.lApp fn.quoteIdent_no_semicolon).appL) (iha pfx hpfx p) NoSemi.lit
  | rlsArgPair _ _ ihl ihr => intro pfx hpfx p; exact wrap2_no_semi NoSemi.empty (ihl pfx hpfx p) NoSemi.lit (ihr pfx hpfx _) NoSemi.empty

theorem SqlExpr.compileQual_no_semicolon (pfx : String) (hpfx : ∀ c ∈ pfx.toList, c ≠ ';') (e : SqlExpr) :
    ∀ (params : Array SqlVal), ∀ c ∈ (e.compileQual pfx params).1.toList, c ≠ ';' := SqlExpr.compileQual_no_semicolon_aux e pfx hpfx
theorem SqlExpr.compile_no_semicolon (e : SqlExpr) :
    ∀ (params : Array SqlVal), ∀ c ∈ (e.compile params).1.toList, c ≠ ';' := SqlExpr.compileQual_no_semicolon "" NoSemi.empty e

inductive SqlGroupOrderBy where | col (name : SqlIdent) (dir : SqlOrderDir) | agg (dir : SqlOrderDir) deriving Inhabited

def renderSepStrings {α : Type} (f : α → String) : List α → String
  | [] => "" | [x] => f x | x :: y :: rest => f x ++ ", " ++ renderSepStrings f (y :: rest)
private theorem renderSepStrings_no_semicolon {α : Type} (f : α → String) (hf : ∀ x, NoSemi (f x)) :
    ∀ xs : List α, NoSemi (renderSepStrings f xs)
  | [] => NoSemi.empty | [x] => hf x
  | x :: y :: rest => (hf x).appL.app (renderSepStrings_no_semicolon f hf (y :: rest))

def renderGroupOrderBy (aggSql : String) (obs : List SqlGroupOrderBy) : String :=
  if obs.isEmpty then "" else " ORDER BY " ++ renderSepStrings (fun | .col c d => c.quoteIdent ++ d.render | .agg d => aggSql ++ d.render) obs
private theorem renderGroupOrderBy_no_semicolon (aggSql : String) (hAgg : NoSemi aggSql) (obs : List SqlGroupOrderBy) :
    NoSemi (renderGroupOrderBy aggSql obs) :=
  NoSemi.ite NoSemi.empty (NoSemi.lApp (renderSepStrings_no_semicolon _ (fun | .col c d => NoSemi.app c.quoteIdent_no_semicolon d.render_no_semicolon | .agg d => hAgg.app d.render_no_semicolon) obs))

structure SqlAggSpec where (kind : SqlAggKind) (col? : Option SqlIdent := none) (sep : SqlVal := .text ",") (filter? : Option SqlExpr := none) deriving Inhabited
def SqlAggSpec.eraseVals (a : SqlAggSpec) : SqlAggSpec := { a with sep := .null, filter? := a.filter?.map SqlExpr.eraseVals }
def SqlAggSpec.usesTrgm (a : SqlAggSpec) : Bool := a.filter?.any SqlExpr.usesTrgm
def SqlAggSpec.toSqlExpr (a : SqlAggSpec) : SqlExpr :=
  match a.kind, a.col? with | .stringAgg, some c => .aggString c a.sep | _, _ => match a.filter? with | none => .aggExpr a.kind a.col? | some f => .aggFiltered a.kind a.col? f
private theorem SqlAggSpec.toSqlExpr_eraseVals (a : SqlAggSpec) : a.eraseVals.toSqlExpr = a.toSqlExpr.eraseVals := by
  cases a with | mk k c? s f? => cases k <;> cases c? <;> cases f? <;> rfl

structure SqlWinSpec where (kind : SqlWinKind) (col? : Option SqlIdent := none) (offset? : Option Nat := none) (partitionBy : List SqlIdent := []) (orderBy : List SqlOrderSpec := []) deriving Inhabited
def SqlWinSpec.eraseVals (w : SqlWinSpec) : SqlWinSpec := { w with orderBy := w.orderBy.map SqlOrderSpec.eraseVals }
def SqlWinSpec.usesTrgm (w : SqlWinSpec) : Bool := w.orderBy.any (·.expr.usesTrgm)
def SqlWinSpec.renderHead (w : SqlWinSpec) : String :=
  match w.kind, w.col? with
  | .rowNumber, _ => "ROW_NUMBER()" | .rank, _ => "RANK()" | .denseRank, _ => "DENSE_RANK()" | .count, _ => "COUNT(*)"
  | .sum, some c => "SUM(" ++ c.quoteIdent ++ ")" | .avg, some c => "AVG(" ++ c.quoteIdent ++ ")"
  | .min, some c => "MIN(" ++ c.quoteIdent ++ ")" | .max, some c => "MAX(" ++ c.quoteIdent ++ ")"
  | .lag, some c => "LAG(" ++ c.quoteIdent ++ ", " ++ Qed.Str.natToString (w.offset?.getD 1) ++ ")"
  | .lead, some c => "LEAD(" ++ c.quoteIdent ++ ", " ++ Qed.Str.natToString (w.offset?.getD 1) ++ ")"
  | _, none => "COUNT(*)"
private theorem SqlWinSpec.renderHead_no_semicolon (w : SqlWinSpec) : NoSemi w.renderHead := by
  cases w with | mk k c? off _ _ =>
    cases c? with
    | none => cases k <;> (dsimp only [SqlWinSpec.renderHead]; exact NoSemi.lit)
    | some c => cases k with
        | rowNumber | rank | denseRank | count => dsimp only [SqlWinSpec.renderHead]; exact NoSemi.lit
        | sum | avg | min | max => dsimp only [SqlWinSpec.renderHead]; exact (NoSemi.lApp c.quoteIdent_no_semicolon).appL
        | lag | lead => dsimp only [SqlWinSpec.renderHead]; exact (((NoSemi.lApp c.quoteIdent_no_semicolon).appL).app (nat_toString_no_semicolon _)).appL

structure SqlSelectArm where (table : SqlIdent) (cols : List SqlIdent) (whereExpr : SqlExpr) (distinct : Bool := false) deriving Inhabited
def SqlSelectArm.eraseVals (a : SqlSelectArm) : SqlSelectArm := { a with whereExpr := a.whereExpr.eraseVals }
def SqlSelectArm.usesTrgm (a : SqlSelectArm) : Bool := a.whereExpr.usesTrgm

structure SqlCteDef where
  (alias table : SqlIdent) (cols : List SqlIdent) (aggs : List SqlAggSpec := []) (whereExpr : SqlExpr)
  (having? : Option SqlExpr := none) (orderBy : List SqlOrderSpec := []) (limit? offset? : Option Nat := none) (distinct : Bool := false)
deriving Inhabited
def SqlCteDef.eraseVals (d : SqlCteDef) : SqlCteDef :=
  { d with aggs := d.aggs.map SqlAggSpec.eraseVals, whereExpr := d.whereExpr.eraseVals, having? := d.having?.map SqlExpr.eraseVals, orderBy := d.orderBy.map SqlOrderSpec.eraseVals }
def SqlCteDef.usesTrgm (d : SqlCteDef) : Bool :=
  d.whereExpr.usesTrgm || d.aggs.any SqlAggSpec.usesTrgm || d.having?.any SqlExpr.usesTrgm || d.orderBy.any (·.expr.usesTrgm)

structure SqlJoinStep where
  (kind : SqlJoinKind := .inner) (leftAliasIdx : Nat := 0) (rightTable : SqlIdent) (rightCols : List SqlIdent)
  (leftJoinCol rightJoinCol : SqlIdent) (rightWhere : SqlExpr) (onExpr? : Option SqlExpr := none)
deriving Inhabited
def SqlJoinStep.eraseVals (s : SqlJoinStep) : SqlJoinStep :=
  { s with rightWhere := s.rightWhere.eraseVals, onExpr? := s.onExpr?.map SqlExpr.eraseVals }

inductive SqlQuery where
  | select (table : SqlIdent) (cols : List SqlIdent) (whereExpr : SqlExpr) (orderBy : List (SqlIdent × SqlOrderDir) := [])
      (limit offset : Option Nat := none) (distinct : Bool := false) (forUpdate? : Option SqlLockMode := none) (orderExprs : List SqlOrderSpec := []) (scoreExpr? : Option SqlExpr := none)
  | selectAll (table : SqlIdent) (whereExpr : SqlExpr) (orderBy : List (SqlIdent × SqlOrderDir) := []) (limit offset : Option Nat := none)
  | selectSchema (schema table : SqlIdent) (cols : List SqlIdent) (whereExpr : SqlExpr) (orderBy : List (SqlIdent × SqlOrderDir) := []) (limit offset : Option Nat := none)
  | count (table : SqlIdent) (whereExpr : SqlExpr) (distinctCols : List SqlIdent := [])
  | countSchema (schema table : SqlIdent) (whereExpr : SqlExpr)
  | aggregate (op : SqlAggOp) (table col : SqlIdent) (whereExpr : SqlExpr)
  | groupAggregate (op : SqlGroupAggOp) (table : SqlIdent) (groupCols : List SqlIdent) (aggCol? : Option SqlIdent) (whereExpr : SqlExpr)
      (orderBy : List SqlGroupOrderBy := []) (limit offset : Option Nat := none) (having? : Option SqlExpr := none)
  | multiAgg (table : SqlIdent) (groupCols : List SqlIdent) (aggs : List SqlAggSpec) (whereExpr : SqlExpr)
      (having? : Option SqlExpr := none) (orderBy : List SqlOrderSpec := []) (limit offset : Option Nat := none)
  | windowSelect (table : SqlIdent) (cols : List SqlIdent) (wins : List SqlWinSpec) (whereExpr : SqlExpr)
      (qualify? : Option SqlExpr := none) (orderExprs : List SqlOrderSpec := []) (limit offset : Option Nat := none)
  | setOp (first : SqlSelectArm) (rest : List (SqlSetOp × SqlSelectArm)) (orderExprs : List SqlOrderSpec := []) (limit offset : Option Nat := none)
  | recurseSelect (table : SqlIdent) (cteCols outCols : List SqlIdent) (seedWhere joinOn recWhere : SqlExpr)
      (maxDepth : Nat := 32) (orderExprs : List SqlOrderSpec := []) (limit offset : Option Nat := none)
  | joinSelect (baseTable : SqlIdent) (baseCols : List SqlIdent) (baseWhere : SqlExpr) (joins : List SqlJoinStep)
      (orderBy : List (SqlIdent × SqlOrderDir) := []) (limit offset : Option Nat := none) (orderExprs : List SqlOrderSpec := []) (ctes : List SqlCteDef := [])
  | insert (table : SqlIdent) (cols : List (SqlIdent × SqlVal)) (returning : List SqlIdent) (guard? : Option SqlExpr := none) (colTypes : List SqlColType := [])
  | insertOrIgnore (table : SqlIdent) (cols : List (SqlIdent × SqlVal)) (conflictCols returning : List SqlIdent := []) (guard? : Option SqlExpr := none) (colTypes : List SqlColType := [])
  | insertMany (table : SqlIdent) (colNames : List SqlIdent) (rows : List (List SqlVal)) (conflictCols : List SqlIdent := [])
      (ignoreConflicts : Bool := false) (returning : List SqlIdent := []) (guard? : Option SqlExpr := none) (colTypes : List SqlColType := [])
  | upsert (table : SqlIdent) (cols : List (SqlIdent × SqlVal)) (conflictCols updateCols : List SqlIdent) (conflictWhere? : Option SqlExpr) (returning : List SqlIdent)
  | update (table : SqlIdent) (sets : List (SqlIdent × SqlExpr)) (whereExpr : SqlExpr) (returning : List SqlIdent)
  | delete (table : SqlIdent) (whereExpr : SqlExpr) (returning : List SqlIdent)
deriving Inhabited

def SqlQuery.isWrite : SqlQuery → Bool
  | .select .. => false
  | .selectAll .. => false
  | .selectSchema .. => false
  | .count .. => false
  | .countSchema .. => false
  | .aggregate .. => false
  | .groupAggregate .. => false
  | .multiAgg .. => false
  | .windowSelect .. => false
  | .setOp .. => false
  | .recurseSelect .. => false
  | .joinSelect .. => false
  | .insert .. => true
  | .insertOrIgnore .. => true
  | .insertMany .. => true
  | .upsert .. => true
  | .update .. => true
  | .delete .. => true

@[simp] theorem SqlQuery.isWrite_select (t c w o l off d fu oE s) : (SqlQuery.select t c w o l off d fu oE s).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_selectAll (t w o l off) : (SqlQuery.selectAll t w o l off).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_selectSchema (sc t c w o l off) : (SqlQuery.selectSchema sc t c w o l off).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_count (t w dc) : (SqlQuery.count t w dc).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_countSchema (sc t w) : (SqlQuery.countSchema sc t w).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_aggregate (op t c w) : (SqlQuery.aggregate op t c w).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_groupAggregate (op t gc ac w o l off hav) : (SqlQuery.groupAggregate op t gc ac w o l off hav).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_multiAgg (t gc aggs w hav oE l off) : (SqlQuery.multiAgg t gc aggs w hav oE l off).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_windowSelect (t cs ws w q oE l off) : (SqlQuery.windowSelect t cs ws w q oE l off).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_setOp (f r oE l off) : (SqlQuery.setOp f r oE l off).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_recurseSelect (t cc oc sw jo rw md oE l off) : (SqlQuery.recurseSelect t cc oc sw jo rw md oE l off).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_joinSelect (bt bc bw js o l off oE ctes) : (SqlQuery.joinSelect bt bc bw js o l off oE ctes).isWrite = false := rfl
@[simp] theorem SqlQuery.isWrite_insert (t cols ret g tys) : (SqlQuery.insert t cols ret g tys).isWrite = true := rfl
@[simp] theorem SqlQuery.isWrite_insertOrIgnore (t cols cc ret g tys) : (SqlQuery.insertOrIgnore t cols cc ret g tys).isWrite = true := rfl
@[simp] theorem SqlQuery.isWrite_insertMany (t cn rows cc ign ret g tys) : (SqlQuery.insertMany t cn rows cc ign ret g tys).isWrite = true := rfl
@[simp] theorem SqlQuery.isWrite_upsert (t cols cc uc cw ret) : (SqlQuery.upsert t cols cc uc cw ret).isWrite = true := rfl
@[simp] theorem SqlQuery.isWrite_update (t s w ret) : (SqlQuery.update t s w ret).isWrite = true := rfl
@[simp] theorem SqlQuery.isWrite_delete (t w ret) : (SqlQuery.delete t w ret).isWrite = true := rfl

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

def SqlIdent.joinQuotedPrefixed (pfx : String) (cs : List SqlIdent) : String :=
  if pfx.isEmpty then renderSepStrings SqlIdent.quoteIdent cs else renderSepStrings (fun c => pfx ++ c.quoteIdent) cs
abbrev SqlIdent.joinQuoted : List SqlIdent → String := SqlIdent.joinQuotedPrefixed ""

theorem SqlIdent.joinQuotedPrefixed_no_semicolon (pfx : String) (hpfx : ∀ c ∈ pfx.toList, c ≠ ';') (cs : List SqlIdent) :
    ∀ c ∈ (SqlIdent.joinQuotedPrefixed pfx cs).toList, c ≠ ';' :=
  NoSemi.ite (renderSepStrings_no_semicolon _ SqlIdent.quoteIdent_no_semicolon cs)
    (renderSepStrings_no_semicolon _ (fun x => NoSemi.app hpfx x.quoteIdent_no_semicolon) cs)

abbrev compileSets : List (SqlIdent × SqlExpr) → SqlComp :=
  compileSepList fun (col, e) p => wrap1 (col.quoteIdent ++ " = ") "" (e.compile p)
def renderUpsertSets (cs : List SqlIdent) : String :=
  renderSepStrings (fun c => c.quoteIdent ++ " = EXCLUDED." ++ c.quoteIdent) cs

def SqlQuery.eraseVals : SqlQuery → SqlQuery
  | .select t c w o l off d fu oEs s? => .select t c w.eraseVals o l off d fu (oEs.map SqlOrderSpec.eraseVals) (s?.map SqlExpr.eraseVals)
  | .selectAll t w o l off => .selectAll t w.eraseVals o l off
  | .selectSchema sc t c w o l off => .selectSchema sc t c w.eraseVals o l off
  | .count t w dc => .count t w.eraseVals dc | .countSchema sc t w => .countSchema sc t w.eraseVals
  | .aggregate op t c w => .aggregate op t c w.eraseVals
  | .groupAggregate op t gc ac w o l off hav => .groupAggregate op t gc ac w.eraseVals o l off (hav.map SqlExpr.eraseVals)
  | .multiAgg t gc aggs w hav oEs l off => .multiAgg t gc (aggs.map SqlAggSpec.eraseVals) w.eraseVals (hav.map SqlExpr.eraseVals) (oEs.map SqlOrderSpec.eraseVals) l off
  | .windowSelect t cs ws w q? oEs l off => .windowSelect t cs (ws.map SqlWinSpec.eraseVals) w.eraseVals (q?.map SqlExpr.eraseVals) (oEs.map SqlOrderSpec.eraseVals) l off
  | .setOp f rest oEs l off => .setOp f.eraseVals (rest.map fun (op, a) => (op, a.eraseVals)) (oEs.map SqlOrderSpec.eraseVals) l off
  | .recurseSelect t ccs ocs sw jo rw md oEs l off => .recurseSelect t ccs ocs sw.eraseVals jo.eraseVals rw.eraseVals md (oEs.map SqlOrderSpec.eraseVals) l off
  | .joinSelect bt bc bw js o l off oEs ctes => .joinSelect bt bc bw.eraseVals (js.map SqlJoinStep.eraseVals) o l off (oEs.map SqlOrderSpec.eraseVals) (ctes.map SqlCteDef.eraseVals)
  | .insert t cols ret g? tys => .insert t (cols.map fun (c, _) => (c, .null)) ret (g?.map SqlExpr.eraseVals) tys
  | .insertOrIgnore t cols cc ret g? tys => .insertOrIgnore t (cols.map fun (c, _) => (c, .null)) cc ret (g?.map SqlExpr.eraseVals) tys
  | .insertMany t cn rows cc ign ret g? tys => .insertMany t cn (rows.map fun r => r.map fun _ => .null) cc ign ret (g?.map SqlExpr.eraseVals) tys
  | .upsert t cols cc uc cw ret => .upsert t (cols.map fun (c, _) => (c, .null)) cc uc (cw.map SqlExpr.eraseVals) ret
  | .update t s w ret => .update t (s.map fun (c, e) => (c, e.eraseVals)) w.eraseVals ret
  | .delete t w ret => .delete t w.eraseVals ret
abbrev SqlQuery.sameShape (q₁ q₂ : SqlQuery) : Prop := q₁.eraseVals = q₂.eraseVals

def compileOptExpr (pre pfx : String) (e? : Option SqlExpr) (p : Array SqlVal) : String × Array SqlVal :=
  match e? with | none => ("", p) | some e => wrap1 pre "" (e.compileQual pfx p)
private theorem compileOptExpr_eraseVals (pre pfx : String) (e? : Option SqlExpr) (p₁ p₂ : Array SqlVal) (hsz : p₁.size = p₂.size) :
    SameCompile (compileOptExpr pre pfx e? p₁) (compileOptExpr pre pfx (e?.map SqlExpr.eraseVals) p₂) := by
  cases e? with | none => exact ⟨rfl, hsz⟩ | some e => exact wrap1_eq (e.compileQual_eraseVals pfx p₁ p₂ hsz)
private theorem compileOptExpr_no_semicolon (pre pfx : String) (hpre : NoSemi pre) (hpfx : NoSemi pfx) (e? : Option SqlExpr) (p : Array SqlVal) :
    NoSemi (compileOptExpr pre pfx e? p).1 := by
  cases e? with | none => exact NoSemi.empty | some e => exact wrap1_no_semi hpre (e.compileQual_no_semicolon pfx hpfx p) NoSemi.empty

def renderReturning (ret : List SqlIdent) : String := if ret.isEmpty then "" else " RETURNING " ++ SqlIdent.joinQuoted ret
private theorem renderReturning_no_semicolon (ret : List SqlIdent) : NoSemi (renderReturning ret) :=
  NoSemi.ite NoSemi.empty (NoSemi.lApp (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty ret))

def renderLimitOffset (limit? offset? : Option Nat) : String :=
  (match limit? with | none => "" | some n => " LIMIT " ++ Qed.Str.natToString n) ++ (match offset? with | none => "" | some off => " OFFSET " ++ Qed.Str.natToString off)
private theorem renderLimitOffset_no_semicolon (limit? offset? : Option Nat) : NoSemi (renderLimitOffset limit? offset?) :=
  NoSemi.app (by cases limit? with | none => exact NoSemi.empty | some n => exact NoSemi.lApp (nat_toString_no_semicolon n))
    (by cases offset? with | none => exact NoSemi.empty | some off => exact NoSemi.lApp (nat_toString_no_semicolon off))

def renderOrderBy (pfx : String) (obs : List (SqlIdent × SqlOrderDir)) : String :=
  if obs.isEmpty then "" else " ORDER BY " ++ renderSepStrings (fun (col, dir) => (if pfx.isEmpty then col.quoteIdent else pfx ++ col.quoteIdent) ++ dir.render) obs
private theorem renderOrderBy_no_semicolon (pfx : String) (hpfx : NoSemi pfx) (obs : List (SqlIdent × SqlOrderDir)) : NoSemi (renderOrderBy pfx obs) :=
  NoSemi.ite NoSemi.empty (NoSemi.lApp (renderSepStrings_no_semicolon _ (fun (col, dir) =>
    (NoSemi.ite col.quoteIdent_no_semicolon (hpfx.app col.quoteIdent_no_semicolon)).app dir.render_no_semicolon) obs))

abbrev compileOrderSpecItem (pfx : String) (_ : Nat) (os : SqlOrderSpec) (p : Array SqlVal) : String × Array SqlVal :=
  wrap1 "" (os.dir.render ++ os.nulls.render) (os.expr.compileQual pfx p)
abbrev compileOrderSpecList (pfx : String) : List SqlOrderSpec → SqlComp :=
  compileJoinWith ", " (compileOrderSpecItem pfx) 0
def compileOrderClause (pfx : String) (obs : List (SqlIdent × SqlOrderDir)) (oEs : List SqlOrderSpec) (p : Array SqlVal) : String × Array SqlVal :=
  if oEs.isEmpty then (renderOrderBy pfx obs, p) else wrap1 " ORDER BY " "" (compileOrderSpecList pfx oEs p)
private theorem compileOrderClause_eraseVals (pfx : String) (obs : List (SqlIdent × SqlOrderDir)) (oEs : List SqlOrderSpec)
    (p₁ p₂ : Array SqlVal) (hsz : p₁.size = p₂.size) :
    SameCompile (compileOrderClause pfx obs oEs p₁) (compileOrderClause pfx obs (oEs.map SqlOrderSpec.eraseVals) p₂) := by
  unfold compileOrderClause; cases oEs with
  | nil => exact ⟨rfl, hsz⟩
  | cons x xs => exact wrap1_eq (compileJoinWith_eraseVals ", " (compileOrderSpecItem pfx) SqlOrderSpec.eraseVals (fun _ os _ _ h => wrap1_eq (os.expr.compileQual_eraseVals pfx _ _ h)) 0 (x :: xs) p₁ p₂ hsz)
private theorem compileOrderClause_no_semicolon (pfx : String) (hpfx : NoSemi pfx) (obs : List (SqlIdent × SqlOrderDir))
    (oEs : List SqlOrderSpec) (p : Array SqlVal) : NoSemi (compileOrderClause pfx obs oEs p).1 := by
  unfold compileOrderClause; split
  · exact renderOrderBy_no_semicolon pfx hpfx obs
  · exact wrap1_no_semi NoSemi.lit (compileJoinWith_no_semicolon ", " NoSemi.lit (compileOrderSpecItem pfx) (fun _ os q => wrap1_no_semi NoSemi.empty (os.expr.compileQual_no_semicolon pfx hpfx q) (os.dir.render_no_semicolon.app os.nulls.render_no_semicolon)) 0 oEs p) NoSemi.empty

def renderLockMode : Option SqlLockMode → String | none => "" | some m => m.render
private theorem renderLockMode_no_semicolon : ∀ m : Option SqlLockMode, NoSemi (renderLockMode m) | none => NoSemi.empty | some m => m.render_no_semicolon
def renderCountExpr : List SqlIdent → String
  | [] => "COUNT(*)" | [c] => "COUNT(DISTINCT " ++ c.quoteIdent ++ ")" | c :: c2 :: rest => "COUNT(DISTINCT (" ++ SqlIdent.joinQuoted (c :: c2 :: rest) ++ "))"
private theorem renderCountExpr_no_semicolon : ∀ cs : List SqlIdent, NoSemi (renderCountExpr cs)
  | [] => NoSemi.lit | [c] => (NoSemi.lApp c.quoteIdent_no_semicolon).appL
  | c :: c2 :: rest => (NoSemi.lApp (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty (c :: c2 :: rest))).appL
def renderConflictTarget (conflictCols : List SqlIdent) : String :=
  if conflictCols.isEmpty then " ON CONFLICT " else " ON CONFLICT (" ++ SqlIdent.joinQuoted conflictCols ++ ") "
private theorem renderConflictTarget_no_semicolon (cc : List SqlIdent) : NoSemi (renderConflictTarget cc) :=
  NoSemi.ite NoSemi.lit (NoSemi.lApp (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty cc) |>.appL)
def joinAlias (idx : Nat) : String := "\"_j" ++ Qed.Str.natToString idx ++ "\""
private theorem joinAlias_no_semicolon (idx : Nat) : NoSemi (joinAlias idx) := (NoSemi.lApp (nat_toString_no_semicolon idx)).appL

def renderJoinSelectCols (idx : Nat) : List SqlJoinStep → String
  | [] => "" | s :: rest => ", " ++ SqlIdent.joinQuotedPrefixed (joinAlias idx ++ ".") s.rightCols ++ renderJoinSelectCols (idx + 1) rest
private theorem renderJoinSelectCols_no_semicolon (idx : Nat) : ∀ js : List SqlJoinStep, NoSemi (renderJoinSelectCols idx js)
  | [] => NoSemi.empty
  | s :: rest => (NoSemi.lApp (SqlIdent.joinQuotedPrefixed_no_semicolon (joinAlias idx ++ ".") (NoSemi.appL (joinAlias_no_semicolon idx)) s.rightCols)).app (renderJoinSelectCols_no_semicolon (idx + 1) rest)

abbrev compileAggItem (aliased : Bool) (i : Nat) (a : SqlAggSpec) (p : Array SqlVal) : String × Array SqlVal :=
  wrap1 "" (if aliased then " AS \"_a" ++ Qed.Str.natToString i ++ "\"" else "") (a.toSqlExpr.compile p)
abbrev compileAggListAliased (aliased : Bool) : List SqlAggSpec → SqlComp :=
  compileJoinWith ", " (compileAggItem aliased) 0

def compileMultiAggCore (tbl : SqlIdent) (gCols : List SqlIdent) (aggs : List SqlAggSpec) (w : SqlExpr)
    (hav? : Option SqlExpr) (oEs : List SqlOrderSpec) (lim off : Option Nat) (aliased : Bool) (p : Array SqlVal) : String × Array SqlVal :=
  let (aggSql, p1) := compileAggListAliased aliased aggs p
  let selCols := if gCols.isEmpty then aggSql else if aggs.isEmpty then SqlIdent.joinQuoted gCols else SqlIdent.joinQuoted gCols ++ ", " ++ aggSql
  let (wSql, p2) := w.compile p1
  let grpSql := if gCols.isEmpty then "" else " GROUP BY " ++ SqlIdent.joinQuoted gCols
  let (havSql, p3) := compileOptExpr " HAVING " "" hav? p2
  let (oSql, p4) := compileOrderClause "" [] oEs p3
  ("SELECT " ++ selCols ++ " FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ grpSql ++ havSql ++ oSql ++ renderLimitOffset lim off, p4)

private theorem compileMultiAggCore_eraseVals (tbl : SqlIdent) (gCols : List SqlIdent) (aggs : List SqlAggSpec) (w : SqlExpr)
    (hav? : Option SqlExpr) (oEs : List SqlOrderSpec) (lim off : Option Nat) (aliased : Bool) (p₁ p₂ : Array SqlVal) (hsz : p₁.size = p₂.size) :
    SameCompile (compileMultiAggCore tbl gCols aggs w hav? oEs lim off aliased p₁)
      (compileMultiAggCore tbl gCols (aggs.map SqlAggSpec.eraseVals) w.eraseVals (hav?.map SqlExpr.eraseVals) (oEs.map SqlOrderSpec.eraseVals) lim off aliased p₂) := by
  have ⟨hA, hszA⟩ := compileJoinWith_eraseVals ", " (compileAggItem aliased) SqlAggSpec.eraseVals
    (fun _ a _ _ h => by dsimp only [compileAggItem, SqlExpr.compile]; rw [a.toSqlExpr_eraseVals]; exact wrap1_eq (a.toSqlExpr.compileQual_eraseVals "" _ _ h)) 0 aggs p₁ p₂ hsz
  have ⟨hW, hszW⟩ := w.compileQual_eraseVals "" _ _ hszA
  have ⟨hH, hszH⟩ := compileOptExpr_eraseVals " HAVING " "" hav? _ _ hszW
  have ⟨hO, hszO⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszH
  have hEmpty : (aggs.map SqlAggSpec.eraseVals).isEmpty = aggs.isEmpty := by cases aggs <;> rfl
  refine ⟨?_, hszO⟩; dsimp only [compileMultiAggCore, SqlExpr.compile]; rw [hA, hEmpty, hW, hH, hO]

private theorem compileMultiAggCore_no_semicolon (tbl : SqlIdent) (gCols : List SqlIdent) (aggs : List SqlAggSpec) (w : SqlExpr)
    (hav? : Option SqlExpr) (oEs : List SqlOrderSpec) (lim off : Option Nat) (aliased : Bool) (p : Array SqlVal) :
    NoSemi (compileMultiAggCore tbl gCols aggs w hav? oEs lim off aliased p).1 :=
  let hJq := SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty gCols
  let hAggs := compileJoinWith_no_semicolon ", " NoSemi.lit (compileAggItem aliased) (fun i a q => wrap1_no_semi NoSemi.empty (a.toSqlExpr.compile_no_semicolon q) (NoSemi.ite (NoSemi.lApp (nat_toString_no_semicolon i) |>.appL) NoSemi.empty)) 0 aggs p
  NoSemi.lApp (NoSemi.joinOpt hJq hAggs) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon _)
    |>.app (NoSemi.ite NoSemi.empty (NoSemi.lApp hJq)) |>.app (compileOptExpr_no_semicolon " HAVING " "" NoSemi.lit NoSemi.empty hav? _)
    |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] oEs _) |>.app (renderLimitOffset_no_semicolon lim off)

def compileWinSpec (w : SqlWinSpec) (p : Array SqlVal) : String × Array SqlVal :=
  let partSql := if w.partitionBy.isEmpty then "" else "PARTITION BY " ++ SqlIdent.joinQuoted w.partitionBy
  let ordPfx := if w.orderBy.isEmpty then "" else if w.partitionBy.isEmpty then "ORDER BY " else " ORDER BY "
  wrap1 (w.renderHead ++ " OVER (" ++ partSql ++ ordPfx) ")" (compileOrderSpecList "" w.orderBy p)
abbrev compileWinSpecItem (i : Nat) (w : SqlWinSpec) (p : Array SqlVal) : String × Array SqlVal :=
  wrap1 "" (" AS \"_w" ++ Qed.Str.natToString i ++ "\"") (compileWinSpec w p)
abbrev compileWinSpecs : List SqlWinSpec → SqlComp := compileJoinWith ", " compileWinSpecItem 0
def renderWinAliases (n : Nat) : String := renderSepStrings (fun i => "\"_w" ++ Qed.Str.natToString i ++ "\"") (List.range n)

def compileSelectArm (a : SqlSelectArm) (p : Array SqlVal) : String × Array SqlVal :=
  wrap1 ("(SELECT " ++ (if a.distinct then "DISTINCT " else "") ++ SqlIdent.joinQuoted a.cols ++ " FROM " ++ a.table.quoteIdent ++ " WHERE ") ")" (a.whereExpr.compile p)
abbrev compileSetOpItem (_ : Nat) (x : SqlSetOp × SqlSelectArm) (p : Array SqlVal) : String × Array SqlVal :=
  wrap1 x.1.render "" (compileSelectArm x.2 p)
abbrev compileSetOpRest : List (SqlSetOp × SqlSelectArm) → SqlComp := compileJoinWith "" compileSetOpItem 0

def compileCteDef (d : SqlCteDef) (p : Array SqlVal) : String × Array SqlVal :=
  if d.aggs.isEmpty then
    let (wSql, p1) := d.whereExpr.compile p; let (oSql, p2) := compileOrderClause "" [] d.orderBy p1
    (d.alias.quoteIdent ++ " AS (SELECT " ++ (if d.distinct then "DISTINCT " else "") ++ SqlIdent.joinQuoted d.cols ++ " FROM " ++ d.table.quoteIdent ++
     " WHERE " ++ wSql ++ oSql ++ renderLimitOffset d.limit? d.offset? ++ ")", p2)
  else wrap1 (d.alias.quoteIdent ++ " AS (") ")" (compileMultiAggCore d.table d.cols d.aggs d.whereExpr d.having? d.orderBy d.limit? d.offset? true p)
def compileCtePrefix (ctes : List SqlCteDef) (p : Array SqlVal) : String × Array SqlVal :=
  if ctes.isEmpty then ("", p) else wrap1 "WITH " " " (compileSepList compileCteDef ctes p)

def compileJoinStep (idx : Nat) (s : SqlJoinStep) (p : Array SqlVal) : String × Array SqlVal :=
  let rAl := joinAlias idx; let lAl := joinAlias s.leftAliasIdx
  let defaultOn := lAl ++ "." ++ s.leftJoinCol.quoteIdent ++ " = " ++ rAl ++ "." ++ s.rightJoinCol.quoteIdent
  match s.kind, s.onExpr? with
  | .full, none => wrap1 (" FULL OUTER JOIN (SELECT " ++ SqlIdent.joinQuoted s.rightCols ++ " FROM " ++ s.rightTable.quoteIdent ++ " WHERE ") (") AS " ++ rAl ++ " ON (" ++ defaultOn ++ ")") (s.rightWhere.compile p)
  | .full, some onE => wrap2 (" FULL OUTER JOIN (SELECT " ++ SqlIdent.joinQuoted s.rightCols ++ " FROM " ++ s.rightTable.quoteIdent ++ " WHERE ") (") AS " ++ rAl ++ " ON (") ")" s.rightWhere.compile onE.compile p
  | _, none => wrap1 (s.kind.render ++ s.rightTable.quoteIdent ++ " AS " ++ rAl ++ " ON (" ++ defaultOn ++ " AND ") ")" (s.rightWhere.compileQual (rAl ++ ".") p)
  | _, some onE => wrap2 (s.kind.render ++ s.rightTable.quoteIdent ++ " AS " ++ rAl ++ " ON ((") ") AND " ")" onE.compile (s.rightWhere.compileQual (rAl ++ ".")) p
abbrev compileJoinSteps (idx : Nat) : List SqlJoinStep → SqlComp := compileJoinWith "" compileJoinStep idx

abbrev compileValuesRowItem (_ : Nat) (vs : List SqlVal) (p : Array SqlVal) : String × Array SqlVal := wrap1 "(" ")" (compileInParams vs p)
abbrev compileTypedValuesRowItem (colTypes : List SqlColType) (_ : Nat) (vs : List SqlVal) (p : Array SqlVal) : String × Array SqlVal :=
  wrap1 "(" ")" (compileSelectParams (zipValsWithTypes vs colTypes) p)
abbrev compileValuesRows : List (List SqlVal) → SqlComp := compileJoinWith ", " compileValuesRowItem 0
abbrev compileTypedValuesRows (colTypes : List SqlColType) : List (List SqlVal) → SqlComp := compileJoinWith ", " (compileTypedValuesRowItem colTypes) 0

def compileInsertHead (tbl : SqlIdent) (cols : List (SqlIdent × SqlVal)) (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) : String × Array SqlVal :=
  let head := "INSERT INTO " ++ tbl.quoteIdent ++ " (" ++ SqlIdent.joinQuoted (cols.map Prod.fst) ++ ") "
  match guard? with
  | none => let (valsSql, params) := compileInParams (cols.map Prod.snd) #[]; (head ++ "VALUES (" ++ valsSql ++ ")", params)
  | some g => let (valsSql, p1) := compileSelectParams (zipValsWithTypes (cols.map Prod.snd) colTypes) #[]; let (gSql, p2) := g.compile p1; (head ++ "SELECT " ++ valsSql ++ " WHERE " ++ gSql, p2)

def compileInsertManyHead (tbl : SqlIdent) (colNames : List SqlIdent) (rows : List (List SqlVal)) (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) : String × Array SqlVal :=
  let colsSql := SqlIdent.joinQuoted colNames; let head := "INSERT INTO " ++ tbl.quoteIdent ++ " (" ++ colsSql ++ ") "
  match guard? with
  | none => let (valsSql, params) := compileValuesRows rows #[]; (head ++ "VALUES " ++ valsSql, params)
  | some g =>
      let (valsSql, p1) := compileTypedValuesRows colTypes rows #[]; let (gSql, p2) := g.compileQual "\"_v\"." p1
      (head ++ "SELECT " ++ SqlIdent.joinQuotedPrefixed "\"_v\"." colNames ++ " FROM (VALUES " ++ valsSql ++ ") AS \"_v\"(" ++ colsSql ++ ") WHERE " ++ gSql, p2)

def SqlQuery.compile : SqlQuery → String × Array SqlVal
  | .select tbl cols whereExpr orderBy limit? offset? distinct forUpdate? orderExprs scoreExpr? =>
      if cols.isEmpty then let (wSql, params) := whereExpr.compile #[]; ("SELECT 1 FROM " ++ tbl.quoteIdent ++ " WHERE (0 = 1 AND (" ++ wSql ++ "))", params)
      else let (scSql, p1) := compileOptExpr ", " "" scoreExpr? #[]; let (wSql, p2) := whereExpr.compile p1; let (oSql, p3) := compileOrderClause "" orderBy orderExprs p2
        ("SELECT " ++ (if distinct then "DISTINCT " else "") ++ SqlIdent.joinQuoted cols ++ scSql ++ " FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ oSql ++ renderLimitOffset limit? offset? ++ renderLockMode forUpdate?, p3)
  | .selectAll tbl whereExpr orderBy limit? offset? =>
      let (wSql, params) := whereExpr.compile #[]; ("SELECT * FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ renderOrderBy "" orderBy ++ renderLimitOffset limit? offset?, params)
  | .selectSchema sc tbl cols whereExpr orderBy limit? offset? =>
      let (wSql, params) := whereExpr.compile #[]; ("SELECT " ++ (if cols.isEmpty then "*" else SqlIdent.joinQuoted cols) ++ " FROM " ++ sc.quoteIdent ++ "." ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ renderOrderBy "" orderBy ++ renderLimitOffset limit? offset?, params)
  | .count tbl whereExpr distinctCols => let (wSql, params) := whereExpr.compile #[]; ("SELECT " ++ renderCountExpr distinctCols ++ " FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql, params)
  | .countSchema sc tbl whereExpr => let (wSql, params) := whereExpr.compile #[]; ("SELECT COUNT(*) FROM " ++ sc.quoteIdent ++ "." ++ tbl.quoteIdent ++ " WHERE " ++ wSql, params)
  | .aggregate op tbl col whereExpr => let (wSql, params) := whereExpr.compile #[]; ("SELECT " ++ op.render ++ "(" ++ col.quoteIdent ++ ") FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql, params)
  | .groupAggregate op tbl gCols aggCol? whereExpr orderBy limit? offset? having? =>
      let aggSql := op.render aggCol?; let selCols := if gCols.isEmpty then aggSql else SqlIdent.joinQuoted gCols ++ ", " ++ aggSql
      let (wSql, p1) := whereExpr.compile #[]; let grpSql := if gCols.isEmpty then "" else " GROUP BY " ++ SqlIdent.joinQuoted gCols; let (havSql, p2) := compileOptExpr " HAVING " "" having? p1
      ("SELECT " ++ selCols ++ " FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ grpSql ++ havSql ++ renderGroupOrderBy aggSql orderBy ++ renderLimitOffset limit? offset?, p2)
  | .multiAgg tbl gCols aggs whereExpr having? orderBy limit? offset? => compileMultiAggCore tbl gCols aggs whereExpr having? orderBy limit? offset? false #[]
  | .windowSelect tbl cols wins whereExpr qualify? orderExprs limit? offset? =>
      let (winSql, p1) := compileWinSpecs wins #[]; let innerSel := if cols.isEmpty then winSql else if wins.isEmpty then SqlIdent.joinQuoted cols else SqlIdent.joinQuoted cols ++ ", " ++ winSql; let (wSql, p2) := whereExpr.compile p1
      match qualify? with
      | none => let (oSql, p3) := compileOrderClause "" [] orderExprs p2; ("SELECT " ++ innerSel ++ " FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ oSql ++ renderLimitOffset limit? offset?, p3)
      | some qE =>
          let wAls := renderWinAliases wins.length; let outerSel := if cols.isEmpty then wAls else if wins.isEmpty then SqlIdent.joinQuoted cols else SqlIdent.joinQuoted cols ++ ", " ++ wAls
          let (qSql, p3) := qE.compile p2; let (oSql, p4) := compileOrderClause "" [] orderExprs p3
          ("WITH \"_w\" AS (SELECT " ++ innerSel ++ " FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ ") SELECT " ++ outerSel ++ " FROM \"_w\" WHERE " ++ qSql ++ oSql ++ renderLimitOffset limit? offset?, p4)
  | .setOp first rest orderExprs limit? offset? =>
      let (fSql, p1) := compileSelectArm first #[]; let (rSql, p2) := compileSetOpRest rest p1; let (oSql, p3) := compileOrderClause "" [] orderExprs p2; (fSql ++ rSql ++ oSql ++ renderLimitOffset limit? offset?, p3)
  | .recurseSelect tbl cteCols outCols seedWhere joinOn recWhere maxDepth orderExprs limit? offset? =>
      let (swSql, p1) := seedWhere.compile #[]; let (joSql, p2) := joinOn.compile p1; let (rwSql, p3) := recWhere.compileQual "\"_next\"." p2; let (oSql, p4) := compileOrderClause "" [] orderExprs p3
      ("WITH RECURSIVE \"_cte\" AS (SELECT " ++ SqlIdent.joinQuoted cteCols ++ ", 0 AS \"_depth\" FROM " ++ tbl.quoteIdent ++ " WHERE " ++ swSql ++ " UNION SELECT " ++ SqlIdent.joinQuotedPrefixed "\"_next\"." cteCols ++
       ", \"_cte\".\"_depth\" + 1 FROM " ++ tbl.quoteIdent ++ " AS \"_next\" INNER JOIN \"_cte\" ON (" ++ joSql ++ ") WHERE (" ++ rwSql ++ " AND \"_cte\".\"_depth\" < " ++ Qed.Str.natToString maxDepth ++
       ")) SELECT " ++ SqlIdent.joinQuoted outCols ++ " FROM (SELECT DISTINCT " ++ SqlIdent.joinQuoted cteCols ++ " FROM \"_cte\") AS \"_u\"" ++ oSql ++ renderLimitOffset limit? offset?, p4)
  | .joinSelect bt bCols bWhere joins orderBy limit? offset? orderExprs ctes =>
      let (cteSql, p0) := compileCtePrefix ctes #[]; let selCols := SqlIdent.joinQuotedPrefixed "\"_j0\"." bCols ++ renderJoinSelectCols 1 joins
      if joins.any (·.kind == .full) then
        let (bwSql, p1) := bWhere.compile p0; let (jSql, p2) := compileJoinSteps 1 joins p1; let (oSql, p3) := compileOrderClause "\"_j0\"." orderBy orderExprs p2
        (cteSql ++ "SELECT " ++ selCols ++ " FROM (SELECT " ++ SqlIdent.joinQuoted bCols ++ " FROM " ++ bt.quoteIdent ++ " WHERE " ++ bwSql ++ ") AS \"_j0\"" ++ jSql ++ oSql ++ renderLimitOffset limit? offset?, p3)
      else
        let (jSql, p1) := compileJoinSteps 1 joins p0; let (bwSql, p2) := bWhere.compileQual "\"_j0\"." p1; let (oSql, p3) := compileOrderClause "\"_j0\"." orderBy orderExprs p2
        (cteSql ++ "SELECT " ++ selCols ++ " FROM " ++ bt.quoteIdent ++ " AS \"_j0\"" ++ jSql ++ " WHERE " ++ bwSql ++ oSql ++ renderLimitOffset limit? offset?, p3)
  | .insert tbl cols ret g? tys => let (hd, params) := compileInsertHead tbl cols g? tys; (hd ++ renderReturning ret, params)
  | .insertOrIgnore tbl cols conflictCols ret g? tys => let (hd, params) := compileInsertHead tbl cols g? tys; (hd ++ renderConflictTarget conflictCols ++ "DO NOTHING" ++ renderReturning ret, params)
  | .insertMany tbl colNames rows conflictCols ignoreConflicts ret g? tys =>
      let (hd, params) := compileInsertManyHead tbl colNames rows g? tys; (hd ++ (if ignoreConflicts then renderConflictTarget conflictCols ++ "DO NOTHING" else "") ++ renderReturning ret, params)
  | .upsert tbl cols conflictCols updateCols conflictWhere? ret =>
      let (hd, p1) := compileInsertHead tbl cols; let conflictClause := renderConflictTarget conflictCols ++ if updateCols.isEmpty then "DO NOTHING" else "DO UPDATE SET " ++ renderUpsertSets updateCols
      let (whereSql, p2) := compileOptExpr " WHERE " (tbl.quoteIdent ++ ".") conflictWhere? p1; (hd ++ conflictClause ++ whereSql ++ renderReturning ret, p2)
  | .update tbl sets whereExpr ret => let (setSql, p1) := compileSets sets #[]; let (wSql, p2) := whereExpr.compile p1; ("UPDATE " ++ tbl.quoteIdent ++ " SET " ++ setSql ++ " WHERE " ++ wSql ++ renderReturning ret, p2)
  | .delete tbl whereExpr ret => let (wSql, params) := whereExpr.compile #[]; ("DELETE FROM " ++ tbl.quoteIdent ++ " WHERE " ++ wSql ++ renderReturning ret, params)

/-- Compile an `UPDATE` query into `(table, setClauseSql, whereClauseSql, params)` for keyset-batched backfills. -/
def SqlQuery.compileUpdateParts? : SqlQuery → Option (SqlIdent × String × String × Array SqlVal)
  | .update tbl sets whereExpr _ =>
      let (setSql, p1) := compileSets sets #[]; let (wSql, p2) := whereExpr.compile p1; some (tbl, setSql, wSql, p2)
  | _ => none

private theorem compileInParams_eraseVals (vs : List SqlVal) (p₁ p₂ : Array SqlVal) (h : p₁.size = p₂.size) :
    SameCompile (compileInParams vs p₁) (compileInParams (vs.map fun _ => .null) p₂) :=
  compileJoinWith_eraseVals ", " compileInParamItem (fun _ => .null) (fun _ _ _ _ h => ⟨by simp [h], by simp [h]⟩) 0 vs p₁ p₂ h
private theorem compileInParams_no_semi (vs : List SqlVal) (p : Array SqlVal) : NoSemi (compileInParams vs p).1 :=
  compileJoinWith_no_semicolon ", " NoSemi.lit compileInParamItem (fun _ _ q => placeholder_no_semicolon (q.size + 1)) 0 vs p
private theorem compileSelectParams_eraseVals (vs : List (SqlVal × Option SqlColType)) (p₁ p₂ : Array SqlVal) (h : p₁.size = p₂.size) :
    SameCompile (compileSelectParams vs p₁) (compileSelectParams (vs.map fun (_, ty?) => (.null, ty?)) p₂) :=
  compileJoinWith_eraseVals ", " compileSelectParamItem (fun (_, ty?) => (.null, ty?)) (fun _ (_, ty?) _ _ h => ⟨by cases ty? <;> simp [h], by simp [h]⟩) 0 vs p₁ p₂ h
private theorem compileSelectParams_no_semi (vs : List (SqlVal × Option SqlColType)) (p : Array SqlVal) : NoSemi (compileSelectParams vs p).1 :=
  compileJoinWith_no_semicolon ", " NoSemi.lit compileSelectParamItem (fun _ (_, ty?) q => by
    cases ty? with | none => exact placeholder_no_semicolon (q.size + 1) | some t => exact NoSemi.lApp (placeholder_no_semicolon (q.size + 1)) |>.appL |>.app t.render_no_semicolon |>.appL) 0 vs p

private theorem compileInsertHead_eraseVals (tbl : SqlIdent) (cols : List (SqlIdent × SqlVal)) (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) :
    SameCompile (compileInsertHead tbl cols guard? colTypes)
      (compileInsertHead tbl (cols.map fun (c, _) => (c, .null)) (guard?.map SqlExpr.eraseVals) colTypes) := by
  cases guard? with
  | none => have ⟨h1, h2⟩ := compileInParams_eraseVals (cols.map Prod.snd) #[] #[] rfl; refine ⟨?_, ?_⟩ <;> simp only [compileInsertHead, Option.map, List.map_map, Function.comp_def, h1, h2]
  | some g =>
      have ⟨h1, h2⟩ := compileSelectParams_eraseVals (zipValsWithTypes (cols.map Prod.snd) colTypes) #[] #[] rfl
      have ⟨h3, h4⟩ := g.compileQual_eraseVals "" _ _ h2
      have hzip : zipValsWithTypes ((cols.map fun (c, _) => (c, SqlVal.null)).map Prod.snd) colTypes = (zipValsWithTypes (cols.map Prod.snd) colTypes).map fun (_, ty?) => (.null, ty?) := by
        rw [← zipValsWithTypes_map_null]; simp [List.map_map, Function.comp_def]
      have hfst : (cols.map fun (c, _) => (c, SqlVal.null)).map Prod.fst = cols.map Prod.fst := by simp [List.map_map, Function.comp_def]
      exact ⟨by dsimp only [compileInsertHead, Option.map, SqlExpr.compile]; rw [hfst, hzip, h1, h3], by dsimp only [compileInsertHead, Option.map, SqlExpr.compile]; rw [hzip, h4]⟩

private theorem compileInsertHead_no_semicolon (tbl : SqlIdent) (cols : List (SqlIdent × SqlVal)) (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) :
    NoSemi (compileInsertHead tbl cols guard? colTypes).1 := by
  have hHead : NoSemi ("INSERT INTO " ++ tbl.quoteIdent ++ " (" ++ SqlIdent.joinQuoted (cols.map Prod.fst) ++ ") ") :=
    NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app (SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty (cols.map Prod.fst)) |>.appL
  cases guard? with
  | none => exact hHead.appL.app (compileInParams_no_semi _ _) |>.appL
  | some g => exact hHead.appL.app (compileSelectParams_no_semi _ _) |>.appL |>.app (g.compile_no_semicolon _)

private theorem compileInsertManyHead_eraseVals (tbl : SqlIdent) (colNames : List SqlIdent) (rows : List (List SqlVal))
    (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) :
    SameCompile (compileInsertManyHead tbl colNames rows guard? colTypes)
      (compileInsertManyHead tbl colNames (rows.map fun r => r.map fun _ => .null) (guard?.map SqlExpr.eraseVals) colTypes) := by
  cases guard? with
  | none =>
      have ⟨h1, h2⟩ := compileJoinWith_eraseVals ", " compileValuesRowItem (fun r : List SqlVal => r.map fun _ => .null) (fun _ vs _ _ h => wrap1_eq (compileInParams_eraseVals vs _ _ h)) 0 rows #[] #[] rfl
      refine ⟨?_, ?_⟩ <;> simp only [compileInsertManyHead, Option.map, h1, h2]
  | some g =>
      have ⟨h1, h2⟩ := compileJoinWith_eraseVals ", " (compileTypedValuesRowItem colTypes) (fun r : List SqlVal => r.map fun _ => .null) (fun _ vs _ _ h => by dsimp only [compileTypedValuesRowItem]; rw [zipValsWithTypes_map_null]; exact wrap1_eq (compileSelectParams_eraseVals _ _ _ h)) 0 rows #[] #[] rfl
      have ⟨h3, h4⟩ := g.compileQual_eraseVals "\"_v\"." _ _ h2
      refine ⟨?_, ?_⟩ <;> simp only [compileInsertManyHead, Option.map, h1, h3, h4]

private theorem compileInsertManyHead_no_semicolon (tbl : SqlIdent) (colNames : List SqlIdent) (rows : List (List SqlVal))
    (guard? : Option SqlExpr := none) (colTypes : List SqlColType := []) : NoSemi (compileInsertManyHead tbl colNames rows guard? colTypes).1 := by
  have hCols := SqlIdent.joinQuotedPrefixed_no_semicolon "" NoSemi.empty colNames
  have hHead : NoSemi ("INSERT INTO " ++ tbl.quoteIdent ++ " (" ++ SqlIdent.joinQuoted colNames ++ ") ") := NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app hCols |>.appL
  cases guard? with
  | none => exact hHead.appL.app (compileJoinWith_no_semicolon ", " NoSemi.lit compileValuesRowItem (fun _ vs q => wrap1_no_semi NoSemi.lit (compileInParams_no_semi vs q) NoSemi.lit) 0 rows #[])
  | some g =>
      have hV : NoSemi "\"_v\"." := NoSemi.lit
      exact hHead.appL |>.app (SqlIdent.joinQuotedPrefixed_no_semicolon "\"_v\"." hV colNames) |>.appL
        |>.app (compileJoinWith_no_semicolon ", " NoSemi.lit (compileTypedValuesRowItem colTypes) (fun _ vs q => wrap1_no_semi NoSemi.lit (compileSelectParams_no_semi _ q) NoSemi.lit) 0 rows #[]) |>.appL
        |>.app hCols |>.appL |>.app (g.compileQual_no_semicolon "\"_v\"." hV _)

private theorem renderJoinSelectCols_map_eraseVals (idx : Nat) :
    ∀ js : List SqlJoinStep, renderJoinSelectCols idx (js.map SqlJoinStep.eraseVals) = renderJoinSelectCols idx js
  | [] => rfl | s :: rest => congrArg (fun t => ", " ++ SqlIdent.joinQuotedPrefixed (joinAlias idx ++ ".") s.rightCols ++ t) (renderJoinSelectCols_map_eraseVals (idx + 1) rest)

private theorem SqlQuery.compile_eraseVals (q : SqlQuery) : q.compile.1 = q.eraseVals.compile.1 := by
  cases q with
  | select _ cols w ob _ _ _ _ oEs s? =>
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile]; split
      · dsimp only; rw [(w.compileQual_eraseVals "" #[] #[] rfl).1]
      · have ⟨hS, hszS⟩ := compileOptExpr_eraseVals ", " "" s? #[] #[] rfl
        have ⟨hW, hszW⟩ := w.compileQual_eraseVals "" _ _ hszS
        have ⟨hO, _⟩ := compileOrderClause_eraseVals "" ob oEs _ _ hszW; dsimp only; rw [hS, hW, hO]
  | selectAll _ w _ _ _ | selectSchema _ _ _ w _ _ _ | count _ w _ | countSchema _ _ w | aggregate _ _ _ w | delete _ w _ =>
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile]; rw [(w.compileQual_eraseVals "" #[] #[] rfl).1]
  | groupAggregate _ _ _ _ w _ _ _ hav =>
      have ⟨hW, hszW⟩ := w.compileQual_eraseVals "" #[] #[] rfl; have ⟨hH, _⟩ := compileOptExpr_eraseVals " HAVING " "" hav _ _ hszW
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile]; rw [hW, hH]
  | multiAgg tbl gCols aggs w hav oEs lim off => exact (compileMultiAggCore_eraseVals tbl gCols aggs w hav oEs lim off false #[] #[] rfl).1
  | windowSelect tbl cols ws w q? oEs lim off =>
      have ⟨hWin, hszWin⟩ := compileJoinWith_eraseVals ", " compileWinSpecItem SqlWinSpec.eraseVals (fun _ ww p₁ p₂ hsz => by
        have hOrd : (ww.orderBy.map SqlOrderSpec.eraseVals).isEmpty = ww.orderBy.isEmpty := by cases ww.orderBy <;> rfl
        have ⟨h1, h2⟩ := compileJoinWith_eraseVals ", " (compileOrderSpecItem "") SqlOrderSpec.eraseVals (fun _ os _ _ h => wrap1_eq (os.expr.compileQual_eraseVals "" _ _ h)) 0 ww.orderBy p₁ p₂ hsz
        exact ⟨by dsimp only [compileWinSpecItem, compileWinSpec, SqlWinSpec.eraseVals, SqlWinSpec.renderHead, wrap1]; rw [hOrd, h1], h2⟩) 0 ws #[] #[] rfl
      have ⟨hW, hszW⟩ := w.compileQual_eraseVals "" _ _ hszWin
      have hEmpty : (ws.map SqlWinSpec.eraseVals).isEmpty = ws.isEmpty := by cases ws <;> rfl
      cases q? with
      | none => have ⟨hO, _⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszW; dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile, Option.map]; rw [hWin, hEmpty, hW, hO]
      | some qE =>
          have ⟨hQ, hszQ⟩ := qE.compileQual_eraseVals "" _ _ hszW; have ⟨hO, _⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszQ
          dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile, Option.map]; rw [hWin, hEmpty, List.length_map, hW, hQ, hO]
  | setOp first rest oEs lim off =>
      have hF : SameCompile (compileSelectArm first #[]) (compileSelectArm first.eraseVals #[]) :=
        wrap1_eq (first.whereExpr.compileQual_eraseVals "" #[] #[] rfl)
      have hR := compileJoinWith_eraseVals "" compileSetOpItem (fun x => (x.1, x.2.eraseVals)) (fun _ x _ _ h => wrap1_eq (wrap1_eq (x.2.whereExpr.compileQual_eraseVals "" _ _ h))) 0 rest _ _ hF.2
      have hO := compileOrderClause_eraseVals "" [] oEs _ _ hR.2; dsimp only [SqlQuery.eraseVals, SqlQuery.compile]; rw [hF.1, hR.1, hO.1]
  | recurseSelect tbl ccs ocs sw jo rw md oEs lim off =>
      have ⟨hS, hszS⟩ := sw.compileQual_eraseVals "" #[] #[] rfl; have ⟨hJ, hszJ⟩ := jo.compileQual_eraseVals "" _ _ hszS
      have ⟨hR, hszR⟩ := rw.compileQual_eraseVals "\"_next\"." _ _ hszJ; have ⟨hO, _⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszR
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile]; rw [hS, hJ, hR, hO]
  | joinSelect bt bCols bw js ob lim off oEs ctes =>
      have hCte : ∀ (d : SqlCteDef) p₁ p₂, p₁.size = p₂.size → SameCompile (compileCteDef d p₁) (compileCteDef d.eraseVals p₂) := fun d p₁ p₂ hsz => by
        cases d with | mk al tbl cols aggs w hav oEs lim off dist =>
          cases aggs with
          | nil =>
              have ⟨hW, hszW⟩ := w.compileQual_eraseVals "" p₁ p₂ hsz; have ⟨hO, hszO⟩ := compileOrderClause_eraseVals "" [] oEs _ _ hszW
              exact ⟨by simp only [compileCteDef, SqlCteDef.eraseVals, List.map, List.isEmpty, ↓reduceIte, SqlExpr.compile]; rw [hW, hO]; rfl,
                     by simpa only [compileCteDef, SqlCteDef.eraseVals, List.map, List.isEmpty, ↓reduceIte, SqlExpr.compile] using hszO⟩
          | cons a as => simp only [compileCteDef, SqlCteDef.eraseVals, List.map, List.isEmpty, Bool.false_eq_true, ↓reduceIte]; exact wrap1_eq (compileMultiAggCore_eraseVals tbl cols (a :: as) w hav oEs lim off true p₁ p₂ hsz)
      have ⟨hC, hszC⟩ : SameCompile (compileCtePrefix ctes #[]) (compileCtePrefix (ctes.map SqlCteDef.eraseVals) #[]) := by
        unfold compileCtePrefix; cases ctes with | nil => exact ⟨rfl, rfl⟩ | cons x xs => exact wrap1_eq (compileJoinWith_eraseVals ", " _ SqlCteDef.eraseVals (fun _ => hCte) 0 (x :: xs) #[] #[] rfl)
      have hStep : ∀ (i : Nat) (s : SqlJoinStep) p₁ p₂, p₁.size = p₂.size → SameCompile (compileJoinStep i s p₁) (compileJoinStep i s.eraseVals p₂) := fun i s p₁ p₂ hsz => by
        cases s with | mk k _ _ _ _ _ rw on? =>
          cases k <;> cases on? with
          | none => exact wrap1_eq (rw.compileQual_eraseVals _ p₁ p₂ hsz)
          | some onE =>
              dsimp only [compileJoinStep, SqlJoinStep.eraseVals, SqlExpr.compile, Option.map]
              first | exact wrap2_eq rfl (onE.compileQual_eraseVals "" p₁ p₂ hsz) (rw.compileQual_eraseVals _)
                    | exact wrap2_eq rfl (rw.compileQual_eraseVals "" p₁ p₂ hsz) (onE.compileQual_eraseVals "")
      have hAny : (js.map SqlJoinStep.eraseVals).any (·.kind == .full) = js.any (·.kind == .full) := by induction js with | nil => rfl | cons s rest ih => simp [SqlJoinStep.eraseVals, ih]
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile, compileJoinSteps, SqlExpr.compile]; rw [hAny, renderJoinSelectCols_map_eraseVals]; split
      · have ⟨hB, hszB⟩ := bw.compileQual_eraseVals "" _ _ hszC; have ⟨hJ, hszJ⟩ := compileJoinWith_eraseVals "" compileJoinStep SqlJoinStep.eraseVals hStep 1 js _ _ hszB
        have ⟨hO, _⟩ := compileOrderClause_eraseVals "\"_j0\"." ob oEs _ _ hszJ; dsimp only; rw [hC, hB, hJ, hO]
      · have ⟨hJ, hszJ⟩ := compileJoinWith_eraseVals "" compileJoinStep SqlJoinStep.eraseVals hStep 1 js _ _ hszC; have ⟨hB, hszB⟩ := bw.compileQual_eraseVals "\"_j0\"." _ _ hszJ
        have ⟨hO, _⟩ := compileOrderClause_eraseVals "\"_j0\"." ob oEs _ _ hszB; dsimp only; rw [hC, hJ, hB, hO]
  | insert tbl cols _ g? tys | insertOrIgnore tbl cols _ _ g? tys => dsimp only [SqlQuery.eraseVals, SqlQuery.compile]; rw [(compileInsertHead_eraseVals tbl cols g? tys).1]
  | insertMany tbl cn rows _ _ _ g? tys => dsimp only [SqlQuery.eraseVals, SqlQuery.compile]; rw [(compileInsertManyHead_eraseVals tbl cn rows g? tys).1]
  | upsert tbl cols _ _ cw _ =>
      have ⟨h, hsz⟩ := compileInsertHead_eraseVals tbl cols none []; dsimp only [Option.map] at h hsz
      have ⟨he, _⟩ := compileOptExpr_eraseVals " WHERE " (tbl.quoteIdent ++ ".") cw _ _ hsz
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile]; rw [h, he]
  | update _ sets w _ =>
      have ⟨hS, hszS⟩ := compileJoinWith_eraseVals ", " (fun _ (x : SqlIdent × SqlExpr) p => wrap1 (x.1.quoteIdent ++ " = ") "" (x.2.compileQual "" p))
        (fun x => (x.1, x.2.eraseVals)) (fun _ x _ _ h => wrap1_eq (x.2.compileQual_eraseVals "" _ _ h)) 0 sets #[] #[] rfl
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
  let hArm (a : SqlSelectArm) (p : Array SqlVal) : NoSemi (compileSelectArm a p).1 :=
    wrap1_no_semi (NoSemi.lApp (s := "(SELECT ") (NoSemi.ite (NoSemi.lit (s := "DISTINCT ")) NoSemi.empty) |>.app (jq a.cols) |>.appL (s := " FROM ") |>.app a.table.quoteIdent_no_semicolon |>.appL (s := " WHERE ")) (a.whereExpr.compile_no_semicolon p) NoSemi.lit
  cases q with
  | select tbl cols w ob lim off dist fu oEs s? =>
      dsimp only [SqlQuery.compile]; split
      · exact NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[]) |>.appL
      · exact NoSemi.lApp (NoSemi.ite NoSemi.lit NoSemi.empty) |>.app (jq cols) |>.app (compileOptExpr_no_semicolon ", " "" NoSemi.lit NoSemi.empty s? #[])
          |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon _)
          |>.app (compileOrderClause_no_semicolon "" NoSemi.empty ob oEs _) |>.app (renderLimitOffset_no_semicolon lim off) |>.app (renderLockMode_no_semicolon fu)
  | selectAll tbl w ob lim off =>
      exact NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[]) |>.app (renderOrderBy_no_semicolon "" NoSemi.empty ob) |>.app (renderLimitOffset_no_semicolon lim off)
  | selectSchema sc tbl cols w ob lim off =>
      exact NoSemi.lApp (NoSemi.ite NoSemi.lit (jq cols)) |>.appL |>.app sc.quoteIdent_no_semicolon |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL
        |>.app (w.compile_no_semicolon #[]) |>.app (renderOrderBy_no_semicolon "" NoSemi.empty ob) |>.app (renderLimitOffset_no_semicolon lim off)
  | count tbl w dc => exact NoSemi.lApp (renderCountExpr_no_semicolon dc) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[])
  | countSchema sc tbl w => exact NoSemi.lApp sc.quoteIdent_no_semicolon |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[])
  | aggregate op tbl col w => exact NoSemi.lApp op.render_no_semicolon |>.appL |>.app col.quoteIdent_no_semicolon |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[])
  | groupAggregate op tbl gCols aggCol? w ob lim off hav =>
      have hAgg := op.render_no_semicolon aggCol?
      exact NoSemi.lApp (NoSemi.ite hAgg ((NoSemi.appL (jq gCols)).app hAgg)) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[])
        |>.app (NoSemi.ite NoSemi.empty (NoSemi.lApp (jq gCols))) |>.app (compileOptExpr_no_semicolon " HAVING " "" NoSemi.lit NoSemi.empty hav _)
        |>.app (renderGroupOrderBy_no_semicolon _ hAgg ob) |>.app (renderLimitOffset_no_semicolon lim off)
  | multiAgg tbl gCols aggs w hav oEs lim off => exact compileMultiAggCore_no_semicolon tbl gCols aggs w hav oEs lim off false #[]
  | windowSelect tbl cols ws w q? oEs lim off =>
      have hWs : NoSemi (compileWinSpecs ws #[]).1 :=
        compileJoinWith_no_semicolon ", " NoSemi.lit compileWinSpecItem (fun i ww q =>
          wrap1_no_semi NoSemi.empty (wrap1_no_semi (ww.renderHead_no_semicolon.appL.app (NoSemi.ite NoSemi.empty (NoSemi.lApp (jq ww.partitionBy))) |>.app (NoSemi.ite NoSemi.empty (NoSemi.ite NoSemi.lit NoSemi.lit)))
            (compileJoinWith_no_semicolon ", " NoSemi.lit (compileOrderSpecItem "") (fun _ os q' => wrap1_no_semi NoSemi.empty (os.expr.compileQual_no_semicolon "" NoSemi.empty q') (os.dir.render_no_semicolon.app os.nulls.render_no_semicolon)) 0 ww.orderBy q) NoSemi.lit)
            ((NoSemi.lApp (nat_toString_no_semicolon i)).appL)) 0 ws #[]
      cases q? with
      | none => exact NoSemi.lApp (NoSemi.joinOpt (jq cols) hWs) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon _) |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
      | some qE =>
          have hAl : NoSemi (renderWinAliases ws.length) := renderSepStrings_no_semicolon _ (fun i => (NoSemi.lApp (nat_toString_no_semicolon i)).appL) _
          exact NoSemi.lApp (NoSemi.joinOpt (jq cols) hWs) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon _)
            |>.appL |>.app (NoSemi.joinOpt (jq cols) hAl) |>.appL |>.app (qE.compile_no_semicolon _)
            |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
  | setOp first rest oEs lim off =>
      have hRest := compileJoinWith_no_semicolon "" NoSemi.empty compileSetOpItem (fun _ (op, a) q => wrap1_no_semi op.render_no_semicolon (hArm a q) NoSemi.empty) 0 rest (compileSelectArm first #[]).2
      exact (hArm first #[]).app hRest |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
  | recurseSelect tbl ccs ocs sw jo rw md oEs lim off =>
      have hNext : NoSemi "\"_next\"." := NoSemi.lit
      exact NoSemi.lApp (jq ccs) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (sw.compile_no_semicolon #[])
        |>.appL |>.app (jqp "\"_next\"." hNext ccs) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL
        |>.app (jo.compile_no_semicolon _) |>.appL |>.app (rw.compileQual_no_semicolon "\"_next\"." hNext _) |>.appL
        |>.app (nat_toString_no_semicolon md) |>.appL |>.app (jq ocs) |>.appL |>.app (jq ccs) |>.appL
        |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
  | joinSelect bt bCols bw joins ob lim off oEs ctes =>
      have h0 : NoSemi "\"_j0\"." := NoSemi.lit
      have hCte : ∀ (d : SqlCteDef) p, NoSemi (compileCteDef d p).1 := fun d p => by
        unfold compileCteDef; split
        · exact (NoSemi.appL d.alias.quoteIdent_no_semicolon) |>.app (NoSemi.ite NoSemi.lit NoSemi.empty) |>.app (jq d.cols)
            |>.appL |>.app d.table.quoteIdent_no_semicolon |>.appL |>.app (d.whereExpr.compile_no_semicolon p)
            |>.app (compileOrderClause_no_semicolon "" NoSemi.empty [] d.orderBy _) |>.app (renderLimitOffset_no_semicolon d.limit? d.offset?) |>.appL
        · exact wrap1_no_semi (NoSemi.appL d.alias.quoteIdent_no_semicolon) (compileMultiAggCore_no_semicolon d.table d.cols d.aggs d.whereExpr d.having? d.orderBy d.limit? d.offset? true p) NoSemi.lit
      have hC : NoSemi (compileCtePrefix ctes #[]).1 := by
        unfold compileCtePrefix; split
        · exact NoSemi.empty
        · exact wrap1_no_semi NoSemi.lit (compileJoinWith_no_semicolon ", " NoSemi.lit (fun _ => compileCteDef) (fun _ => hCte) 0 ctes #[]) NoSemi.lit
      have hStep : ∀ (idx : Nat) (s : SqlJoinStep) p, NoSemi (compileJoinStep idx s p).1 := fun idx s p => by
        cases s with | mk k lIdx rt rcs lj rj rw on? =>
          have hRAl := joinAlias_no_semicolon idx; have hLAl := joinAlias_no_semicolon lIdx
          have hDefOn : NoSemi (joinAlias lIdx ++ "." ++ lj.quoteIdent ++ " = " ++ joinAlias idx ++ "." ++ rj.quoteIdent) :=
            hLAl.appL |>.app lj.quoteIdent_no_semicolon |>.appL |>.app hRAl |>.appL |>.app rj.quoteIdent_no_semicolon
          have hFullPre : NoSemi (" FULL OUTER JOIN (SELECT " ++ SqlIdent.joinQuoted rcs ++ " FROM " ++ rt.quoteIdent ++ " WHERE ") :=
            NoSemi.lApp (jq rcs) |>.appL |>.app rt.quoteIdent_no_semicolon |>.appL
          have hK := k.render_no_semicolon
          cases k with
          | full => cases on? with
              | none => exact wrap1_no_semi hFullPre (rw.compile_no_semicolon p) ((NoSemi.lApp hRAl).appL |>.app hDefOn |>.appL)
              | some onE => exact wrap2_no_semi hFullPre (rw.compile_no_semicolon p) ((NoSemi.lApp hRAl).appL) (onE.compile_no_semicolon _) NoSemi.lit
          | inner | left => cases on? with
              | none => exact wrap1_no_semi (hK.app rt.quoteIdent_no_semicolon |>.appL |>.app hRAl |>.appL |>.app hDefOn |>.appL) (rw.compileQual_no_semicolon (joinAlias idx ++ ".") (NoSemi.appL hRAl) p) NoSemi.lit
              | some onE => exact wrap2_no_semi (hK.app rt.quoteIdent_no_semicolon |>.appL |>.app hRAl |>.appL) (onE.compile_no_semicolon p) NoSemi.lit (rw.compileQual_no_semicolon (joinAlias idx ++ ".") (NoSemi.appL hRAl) _) NoSemi.lit
      have hJs := fun p => compileJoinWith_no_semicolon "" NoSemi.empty compileJoinStep hStep 1 joins p
      have hSel := NoSemi.app (jqp "\"_j0\"." h0 bCols) (renderJoinSelectCols_no_semicolon 1 joins)
      dsimp only [SqlQuery.compile]; split
      · exact hC.appL |>.app hSel |>.appL |>.app (jq bCols) |>.appL |>.app bt.quoteIdent_no_semicolon |>.appL |>.app (bw.compile_no_semicolon _) |>.appL |>.app (hJs _) |>.app (compileOrderClause_no_semicolon "\"_j0\"." h0 ob oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
      · exact hC.appL |>.app hSel |>.appL |>.app bt.quoteIdent_no_semicolon |>.appL |>.app (hJs _) |>.appL |>.app (bw.compileQual_no_semicolon "\"_j0\"." h0 _) |>.app (compileOrderClause_no_semicolon "\"_j0\"." h0 ob oEs _) |>.app (renderLimitOffset_no_semicolon lim off)
  | insert tbl cols ret g? tys => exact (compileInsertHead_no_semicolon tbl cols g? tys).app (renderReturning_no_semicolon ret)
  | insertOrIgnore tbl cols cc ret g? tys => exact (compileInsertHead_no_semicolon tbl cols g? tys).app (renderConflictTarget_no_semicolon cc) |>.appL |>.app (renderReturning_no_semicolon ret)
  | insertMany tbl cn rows cc ign ret g? tys => exact (compileInsertManyHead_no_semicolon tbl cn rows g? tys).app (NoSemi.ite ((renderConflictTarget_no_semicolon cc).appL) NoSemi.empty) |>.app (renderReturning_no_semicolon ret)
  | upsert tbl cols cc uc cw ret =>
      exact (compileInsertHead_no_semicolon tbl cols).app ((renderConflictTarget_no_semicolon cc).app (NoSemi.ite NoSemi.lit (NoSemi.lApp (renderSepStrings_no_semicolon _ (fun c => (NoSemi.appL c.quoteIdent_no_semicolon).app c.quoteIdent_no_semicolon) uc))))
        |>.app (compileOptExpr_no_semicolon " WHERE " (tbl.quoteIdent ++ ".") NoSemi.lit (NoSemi.appL tbl.quoteIdent_no_semicolon) cw _) |>.app (renderReturning_no_semicolon ret)
  | update tbl sets w ret =>
      have hSets : NoSemi (compileSets sets #[]).1 := compileJoinWith_no_semicolon ", " NoSemi.lit _ (fun _ (col, e) q => wrap1_no_semi (NoSemi.appL col.quoteIdent_no_semicolon) (e.compile_no_semicolon q) NoSemi.empty) 0 sets #[]
      exact NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app hSets |>.appL |>.app (w.compile_no_semicolon _) |>.app (renderReturning_no_semicolon ret)
  | delete tbl w ret => exact NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[]) |>.app (renderReturning_no_semicolon ret)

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

structure EncColSpec where
  (keyEnv : String) (fallback? : Option String := none) (aad : ByteArray) (isBytes : Bool := false) (prevKeys : List (String × Option String) := [])
deriving Inhabited

abbrev aeadOverhead : Nat := 28
abbrev aeadBase64Len (plainBytes : Nat) : Nat := 4 * ((plainBytes + aeadOverhead + 2) / 3)
theorem aeadBase64Len_mono {a b : Nat} (h : a ≤ b) : aeadBase64Len a ≤ aeadBase64Len b := by simp only [aeadBase64Len, aeadOverhead]; omega

inductive OnDeleteAction where | noAction | cascade | setNull | restrict deriving Inhabited, DecidableEq
def OnDeleteAction.render : OnDeleteAction → String
  | .noAction => "" | .cascade => " ON DELETE CASCADE" | .setNull => " ON DELETE SET NULL" | .restrict => " ON DELETE RESTRICT"

structure ColumnSchema where
  (name : SqlIdent) (colType : SqlColType) (nullable isPrimaryKey isUnique isImmutable : Bool := false)
  (references? : Option (SqlIdent × SqlIdent) := none) (onDelete : OnDeleteAction := .noAction) (checkSql? : Option String := none)
deriving Inhabited

inductive IndexMethod where
  | btree | gin | trgm | search (lang : String := "english") | hnsw (opClass : String := "vector_cosine_ops") | ivfflat (opClass : String := "vector_cosine_ops")
deriving Inhabited, DecidableEq

structure IndexSchema where
  (exprs : List String) (isUnique : Bool := false) (method : IndexMethod := .btree) (whereSql? : Option String := none) (pureCols : List SqlIdent := [])
deriving Inhabited, DecidableEq
def IndexSchema.ofCols (cols : List SqlIdent) (isUnique : Bool := false) (method : IndexMethod := .btree) (whereSql? : Option String := none) : IndexSchema :=
  { exprs := cols.map (·.quoteIdent), isUnique, method, whereSql?, pureCols := cols }

inductive RlsNarrowKind where | readMeta | colRead (byCols : List (SqlIdent × SqlColType) := []) | count deriving Inhabited, DecidableEq
structure RlsNarrowSchema where
  (kind : RlsNarrowKind) (sqlName : SqlIdent) (cols : List (SqlIdent × SqlColType) := []) (whereSql : String)
deriving Inhabited, DecidableEq

structure TableSchema where
  (name : SqlIdent) (columns : List ColumnSchema) (primaryKey : List SqlIdent := []) (indexes : List IndexSchema := [])
  (checks : List String := []) (rlsRead? rlsInsert? rlsUpdate? rlsDelete? rlsUpdateTrigger? : Option String := none)
  (rlsNarrows : List RlsNarrowSchema := [])
deriving Inhabited

def optClause (opt : Option α) (f : α → String) : String := opt.map f |>.getD ""
def joinSqlStmts (stmts : List String) : String := if stmts.isEmpty then "" else Qed.Str.intercalate ";\n" stmts ++ ";\n"
def ColumnSchema.renderCore (c : ColumnSchema) (mid : String) : String :=
  c.name.quoteIdent ++ " " ++ c.colType.render ++ (if c.nullable then "" else " NOT NULL") ++ mid ++ optClause c.checkSql? (" CHECK (" ++ · ++ ")")
def ColumnSchema.renderDef (c : ColumnSchema) (skipPk : Bool := false) (skipFk : Bool := false) : String :=
  c.renderCore <| (if c.isPrimaryKey && !skipPk then " PRIMARY KEY" else "") ++ (if c.isUnique && (!c.isPrimaryKey || skipPk) then " UNIQUE" else "") ++
    (if skipFk then "" else optClause c.references? fun (rt, rc) => " REFERENCES " ++ rt.quoteIdent ++ "(" ++ rc.quoteIdent ++ ")" ++ c.onDelete.render)
def TableSchema.chkName (t : TableSchema) (i : Nat) : String := fitPgIdent ("qed_chk_" ++ t.name.raw ++ "_" ++ Qed.Str.natToString i)
def TableSchema.rlsPolicyName (t : TableSchema) (opTag : String) : String := fitPgIdent ("qed_" ++ opTag ++ "_" ++ t.name.raw)
def TableSchema.rlsUpdFnName (t : TableSchema) : String := fitPgIdent ("qed_rls_upd_" ++ t.name.raw)
def TableSchema.rlsUpdTrgName (t : TableSchema) : String := fitPgIdent ("qed_rls_upd_" ++ t.name.raw ++ "_trg")
def TableSchema.renderCreateTableWith (t : TableSchema) (deferFks : Bool := false) : String :=
  let hasTablePk := !t.primaryKey.isEmpty
  let pkDefs := if hasTablePk then ["PRIMARY KEY (" ++ SqlIdent.joinQuoted t.primaryKey ++ ")"] else []
  let chkDefs := t.checks.zipIdx.map fun (chk, i) => "CONSTRAINT " ++ quotePgIdent (t.chkName i) ++ " CHECK (" ++ chk ++ ")"
  "CREATE TABLE IF NOT EXISTS " ++ t.name.quoteIdent ++ " (" ++ Qed.Str.intercalate ", " (t.columns.map (·.renderDef hasTablePk deferFks) ++ pkDefs ++ chkDefs) ++ ")"
def TableSchema.renderCreateTable (t : TableSchema) : String := t.renderCreateTableWith false
def TableSchema.idxName (t : TableSchema) (i : Nat) : String := fitPgIdent ("idx_" ++ t.name.raw ++ "_" ++ Qed.Str.natToString i)
def IndexMethod.renderUsing : IndexMethod → String | .btree => "" | .gin | .trgm | .search _ => " USING GIN" | .hnsw _ => " USING hnsw" | .ivfflat _ => " USING ivfflat"
def isSingleParenExpr (s : String) : Bool :=
  let rec go : List Char → Nat → Bool → Bool
    | [], depth, seen => seen && depth == 0
    | '(' :: rest, depth, _ => go rest (depth + 1) true
    | ')' :: rest, depth, seen => if depth == 0 then false else if depth == 1 then rest.isEmpty else go rest (depth - 1) seen
    | _ :: rest, depth, seen => if seen && depth == 0 then false else go rest depth seen
  go (Qed.Str.toChars s) 0 false
def wrapIdxExpr (e : String) : String :=
  let s := e.trimAscii.toString
  if (s.startsWith "\"" && s.endsWith "\"" && ((s.drop 1).dropEnd 1).all isSqlIdentBodyChar) || isSingleParenExpr s then s else "(" ++ s ++ ")"
def renderCreateIndex (tbl : SqlIdent) (idxName : String) (idx : IndexSchema) (concurrently : Bool := false) : String :=
  let items := match idx.method with
    | .search lang => "to_tsvector('" ++ escapeSqlLit lang ++ "', " ++ Qed.Str.intercalate " || ' ' || " (idx.exprs.map fun e => "COALESCE(" ++ e ++ ", '')") ++ ")"
    | .trgm => Qed.Str.intercalate ", " (idx.exprs.map fun e => wrapIdxExpr e ++ " gin_trgm_ops")
    | .hnsw opClass | .ivfflat opClass => Qed.Str.intercalate ", " (idx.exprs.map fun e => wrapIdxExpr e ++ " " ++ opClass)
    | .btree | .gin => Qed.Str.intercalate ", " (idx.exprs.map wrapIdxExpr)
  "CREATE " ++ (if idx.isUnique then "UNIQUE " else "") ++ "INDEX " ++ (if concurrently then "CONCURRENTLY " else "") ++
    "IF NOT EXISTS " ++ quotePgIdent idxName ++ " ON " ++ tbl.quoteIdent ++ idx.method.renderUsing ++ " (" ++ items ++ ")" ++ optClause idx.whereSql? (" WHERE (" ++ · ++ ")")
def TableSchema.renderIndexes (t : TableSchema) : List String := t.indexes.zipIdx.map fun (idx, i) => renderCreateIndex t.name (t.idxName i) idx
def TableSchema.renderDdlStatements (t : TableSchema) : List String := t.renderCreateTable :: t.renderIndexes
def wrapDoIfNoConstraint (pfx quotedTbl conName stmt : String) : String :=
  let body := s!"BEGIN IF NOT EXISTS (SELECT 1 FROM pg_catalog.pg_constraint WHERE conname = '{escapeSqlLit conName}' AND conrelid = '{escapeSqlLit quotedTbl}'::regclass) THEN {stmt}; END IF; END"
  let tag := mkDollarTag pfx body; s!"DO {tag} {body} {tag}"
def TableSchema.renderPostgresChecks (t : TableSchema) : List String :=
  t.checks.zipIdx.map fun (chk, i) =>
    let cn := t.chkName i
    wrapDoIfNoConstraint "qed_chk" t.name.quoteIdent cn s!"ALTER TABLE {t.name.quoteIdent} ADD CONSTRAINT {quotePgIdent cn} CHECK ({chk}) NOT VALID"
/-- Locked-down PostgreSQL `SECURITY DEFINER` helper compiled from a cross-table `database fn` in two-role mode. -/
structure RlsFnSchema where
  (name sqlName : String) (paramTypes : List SqlColType := []) (bodySql : String)
deriving Inhabited, DecidableEq

def RlsFnSchema.paramSig (f : RlsFnSchema) : String := Qed.Str.intercalate ", " (f.paramTypes.map SqlColType.render)

def RlsFnSchema.renderCreateSql (f : RlsFnSchema) (grantToRole? : Option String := none) : List String :=
  let fnId := "\"public\"." ++ quotePgIdent f.sqlName; let sig := f.paramSig
  let body := s!"SELECT COALESCE(({f.bodySql}), FALSE)"
  let tag := mkDollarTag "qed_fn" body
  let createStmt := s!"CREATE OR REPLACE FUNCTION {fnId}({sig}) RETURNS BOOLEAN LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, public, pg_temp AS {tag} {body} {tag}"
  let revokeStmt := s!"REVOKE ALL ON FUNCTION {fnId}({sig}) FROM PUBLIC"
  let grantStmts := match grantToRole? with
    | some role => if isSafeSqlIdent role then [s!"GRANT EXECUTE ON FUNCTION {fnId}({sig}) TO {quotePgIdent role}"] else []
    | none => []
  createStmt :: revokeStmt :: grantStmts

def RlsFnSchema.renderDropSql (f : RlsFnSchema) : String :=
  s!"DROP FUNCTION IF EXISTS \"public\".{quotePgIdent f.sqlName}({f.paramSig})"

theorem rlsFnSchema_renderCreateSql_locked_down (f : RlsFnSchema) (grantToRole? : Option String) :
    let body := s!"SELECT COALESCE(({f.bodySql}), FALSE)"; let tag := mkDollarTag "qed_fn" body
    ∃ rest, f.renderCreateSql grantToRole? =
      s!"CREATE OR REPLACE FUNCTION \"public\".{quotePgIdent f.sqlName}({f.paramSig}) RETURNS BOOLEAN LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, public, pg_temp AS {tag} {body} {tag}" ::
      s!"REVOKE ALL ON FUNCTION \"public\".{quotePgIdent f.sqlName}({f.paramSig}) FROM PUBLIC" :: rest := ⟨_, rfl⟩

def RlsNarrowSchema.isView : RlsNarrowSchema → Bool | ⟨.readMeta, _, _, _⟩ | ⟨.colRead [], _, _, _⟩ => true | _ => false
def RlsNarrowSchema.paramSig : RlsNarrowSchema → String
  | ⟨.colRead bs, _, _, _⟩ => Qed.Str.intercalate ", " (bs.map fun (_, t) => t.render)
  | ⟨.count, _, _, _⟩ => "JSONB" | ⟨.readMeta, _, _, _⟩ => ""
def RlsNarrowSchema.renderDropSql (n : RlsNarrowSchema) : String :=
  let nm := "\"public\"." ++ n.sqlName.quoteIdent
  if n.isView then s!"DROP VIEW IF EXISTS {nm}" else s!"DROP FUNCTION IF EXISTS {nm}({n.paramSig})"
def RlsNarrowSchema.renderCreateSql (tbl : SqlIdent) (n : RlsNarrowSchema) (grantToRole? : Option String := none) : List String :=
  let nm := "\"public\"." ++ n.sqlName.quoteIdent; let qtbl := "\"public\"." ++ tbl.quoteIdent
  let grant (obj priv : String) := match grantToRole? with | some r => if isSafeSqlIdent r then [s!"GRANT {priv} ON {obj} TO {quotePgIdent r}"] else [] | none => []
  match n.kind with
  | .readMeta | .colRead [] =>
      let colsSql := SqlIdent.joinQuotedPrefixed (qtbl ++ ".") (n.cols.map Prod.fst)
      s!"DROP VIEW IF EXISTS {nm}" :: s!"CREATE VIEW {nm} WITH (security_barrier = true) AS SELECT {colsSql} FROM {qtbl} WHERE ({n.whereSql})" ::
      s!"REVOKE ALL ON TABLE {nm} FROM PUBLIC" :: grant s!"TABLE {nm}" "SELECT"
  | .colRead (b :: bs) =>
      let sig := n.paramSig; let retCols := Qed.Str.intercalate ", " (n.cols.map fun (c, t) => c.quoteIdent ++ " " ++ t.render)
      let selCols := SqlIdent.joinQuotedPrefixed (qtbl ++ ".") (n.cols.map Prod.fst)
      let byConds := Qed.Str.intercalate " AND " ((b :: bs).zipIdx.map fun ((c, _), i) => s!"{qtbl}.{c.quoteIdent} = ${i + 1}")
      let body := s!"SELECT {selCols} FROM {qtbl} WHERE ({n.whereSql}) AND {byConds} LIMIT 1"; let tag := mkDollarTag "qed_by" body
      s!"DROP FUNCTION IF EXISTS {nm}({sig})" :: s!"CREATE FUNCTION {nm}({sig}) RETURNS TABLE ({retCols}) LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, public, pg_temp AS {tag} {body} {tag}" ::
      s!"REVOKE ALL ON FUNCTION {nm}({sig}) FROM PUBLIC" :: grant s!"FUNCTION {nm}({sig})" "EXECUTE"
  | .count =>
      let flts := n.cols.filterMap fun (c, t) => match t with
        | .text | .int | .bool | .float | .timestamptz | .uuid => some s!" AND (NOT ($1 ? '{escapeSqlLit c.raw}') OR {qtbl}.{c.quoteIdent} = ($1 ->> '{escapeSqlLit c.raw}')::{t.render})"
        | .jsonb => some s!" AND (NOT ($1 ? '{escapeSqlLit c.raw}') OR {qtbl}.{c.quoteIdent} = ($1 -> '{escapeSqlLit c.raw}'))"
        | _ => none
      let emptyObj := "'{}'::jsonb"; let body := s!"SELECT COUNT(*)::bigint FROM {qtbl} WHERE ({n.whereSql})" ++ Qed.Str.intercalate "" flts; let tag := mkDollarTag "qed_cnt" body
      s!"DROP FUNCTION IF EXISTS {nm}(JSONB)" :: s!"CREATE FUNCTION {nm}(JSONB DEFAULT {emptyObj}) RETURNS BIGINT LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, public, pg_temp AS {tag} {body} {tag}" ::
      s!"REVOKE ALL ON FUNCTION {nm}(JSONB) FROM PUBLIC" :: grant s!"FUNCTION {nm}(JSONB)" "EXECUTE"

def TableSchema.hasAnyRls (t : TableSchema) : Bool := t.rlsRead?.isSome || t.rlsInsert?.isSome || t.rlsUpdate?.isSome || t.rlsDelete?.isSome || t.rlsUpdateTrigger?.isSome || !t.rlsNarrows.isEmpty
def TableSchema.renderPostgresRlsSync (t : TableSchema) (extraDropPolicies : List String := []) (forceRls : Bool := true) (grantToRole? : Option String := none) : List String :=
  let tbl := t.name.quoteIdent; let dropPol (pn : String) : String := s!"DROP POLICY IF EXISTS {quotePgIdent pn} ON {tbl}"
  let pols := extraDropPolicies.map dropPol ++
    [("read", "SELECT", "USING", t.rlsRead?), ("insert", "INSERT", "WITH CHECK", t.rlsInsert?),
     ("update", "UPDATE", "USING_CHECK", t.rlsUpdate?), ("delete", "DELETE", "USING", t.rlsDelete?)].flatMap fun (tag, op, cl, e?) =>
      let pn := t.rlsPolicyName tag
      match e? with | none => [dropPol pn] | some e => [dropPol pn, s!"CREATE POLICY {quotePgIdent pn} ON {tbl} FOR {op} " ++
          if cl == "USING_CHECK" then s!"USING ({e}) WITH CHECK ({e})" else s!"{cl} ({e})"]
  let fn := "\"public\"." ++ quotePgIdent t.rlsUpdFnName; let trg := quotePgIdent t.rlsUpdTrgName
  let trgStmts := match t.rlsUpdateTrigger? with
    | some pred =>
        let fnBody := s!"BEGIN IF ({pred}) IS NOT TRUE THEN RAISE EXCEPTION 'row-level update policy violation on table \"{escapeSqlLit t.name.raw}\"' USING ERRCODE = '42501'; END IF; RETURN NEW; END;"
        let tag := mkDollarTag "qed_rls_upd" fnBody
        [s!"CREATE OR REPLACE FUNCTION {fn}() RETURNS TRIGGER LANGUAGE plpgsql SET search_path = pg_catalog, public, pg_temp AS {tag} {fnBody} {tag}", s!"DROP TRIGGER IF EXISTS {trg} ON \"public\".{tbl}", s!"CREATE TRIGGER {trg} BEFORE UPDATE ON \"public\".{tbl} FOR EACH ROW EXECUTE FUNCTION {fn}()"]
    | none => [s!"DROP TRIGGER IF EXISTS {trg} ON \"public\".{tbl}", s!"DROP FUNCTION IF EXISTS {fn}()"]
  let narrowStmts := t.rlsNarrows.flatMap (·.renderCreateSql t.name grantToRole?)
  if t.hasAnyRls then
    let forceStmt := if forceRls then s!"ALTER TABLE {tbl} FORCE ROW LEVEL SECURITY" else s!"ALTER TABLE {tbl} NO FORCE ROW LEVEL SECURITY"
    (s!"ALTER TABLE {tbl} ENABLE ROW LEVEL SECURITY") :: forceStmt :: (pols ++ trgStmts ++ narrowStmts)
  else pols ++ trgStmts ++ narrowStmts ++ [s!"ALTER TABLE {tbl} NO FORCE ROW LEVEL SECURITY", s!"ALTER TABLE {tbl} DISABLE ROW LEVEL SECURITY"]
def TableSchema.renderPostgresRls (t : TableSchema) (forceRls : Bool := true) (grantToRole? : Option String := none) : List String := if t.hasAnyRls then t.renderPostgresRlsSync [] forceRls grantToRole? else []
def renderDatabaseExtensionsDdl (exts : List String) : String := joinSqlStmts (exts.filterMap fun e => if isSafeExtName e then some ("CREATE EXTENSION IF NOT EXISTS " ++ quotePgIdent e) else none)
def renderDatabaseDdl (tables : List TableSchema) : String := joinSqlStmts (tables.flatMap (·.renderDdlStatements))
def renderDatabaseCheckDdl (tables : List TableSchema) : String := joinSqlStmts (tables.flatMap (·.renderPostgresChecks))
def renderDatabaseRlsDdl (tables : List TableSchema) (rlsFns : List RlsFnSchema := []) (forceRls : Bool := true) (grantToRole? : Option String := none) : String :=
  let fnStmts := rlsFns.flatMap (·.renderCreateSql grantToRole?)
  let tblStmts := tables.flatMap (·.renderPostgresRls forceRls grantToRole?)
  let grantTbls := match grantToRole? with
    | some role => if isSafeSqlIdent role then tables.map fun t => s!"GRANT SELECT, INSERT, UPDATE, DELETE ON TABLE {t.name.quoteIdent} TO {quotePgIdent role}" else []
    | none => []
  joinSqlStmts (fnStmts ++ tblStmts ++ grantTbls)

/-! ## Pure Verified Schema Diffing & Safe Additive Migrations (`MigrationStep`) -/

inductive MigrationStep where
  | createTable (table : TableSchema) | addColumn (table : SqlIdent) (col : ColumnSchema) (defaultSql? : Option String := none) | createIndex (table : SqlIdent) (idxName : String) (index : IndexSchema)
deriving Inhabited

def ColumnSchema.isUnconstrained (c : ColumnSchema) : Bool := !c.isPrimaryKey && !c.isUnique && c.references?.isNone
def ColumnSchema.isAdditiveSafe (c : ColumnSchema) : Bool :=
  c.isUnconstrained && (c.nullable || (match c.colType with | .vector _ => false | _ => true) && (match c.checkSql? with | none => true | some chk => chk == "\"" ++ c.name.raw ++ "\" >= 0"))
def ColumnSchema.safeDefaultSql (c : ColumnSchema) : Option String :=
  if c.nullable || !c.isAdditiveSafe then none else match c.colType with
    | .text => some "''" | .int | .float => some "0" | .bool => some "FALSE" | .bytes => some "'\\x'"
    | .timestamptz => some "'1970-01-01T00:00:00Z'" | .uuid => some "'00000000-0000-0000-0000-000000000000'" | .jsonb => some "'{}'::jsonb"
    | .array e => some ("'{}'::" ++ e.render ++ "[]") | .vector _ => none
def TableSchema.indexNames (t : TableSchema) : List String := t.indexes.zipIdx.map fun (_, i) => t.idxName i

def diffTableSchema (existingCols existingIdxNames : List String) (desired : TableSchema) (tableExists : Bool) : List MigrationStep :=
  if !tableExists then .createTable desired :: desired.indexes.zipIdx.map fun (idx, i) => .createIndex desired.name (desired.idxName i) idx
  else desired.columns.filterMap (fun col => if existingCols.contains col.name.raw then none else some (.addColumn desired.name col none)) ++
    desired.indexes.zipIdx.filterMap fun (idx, i) => let idxName := desired.idxName i; if existingIdxNames.contains idxName then none else some (.createIndex desired.name idxName idx)

def diffTableSchemas (oldTables newTables : List TableSchema) : List MigrationStep :=
  newTables.flatMap fun newT => match oldTables.find? (·.name.raw == newT.name.raw) with
    | none => diffTableSchema [] [] newT false | some oldT => diffTableSchema (oldT.columns.map (·.name.raw)) oldT.indexNames newT true

def MigrationStep.render : MigrationStep → String
  | .createTable t => t.renderCreateTable | .createIndex tbl idxName idx => renderCreateIndex tbl idxName idx
  | .addColumn tbl col explicitDef? => "ALTER TABLE " ++ tbl.quoteIdent ++ " ADD COLUMN IF NOT EXISTS " ++ col.renderCore (optClause (explicitDef?.orElse fun _ => col.safeDefaultSql) (" DEFAULT " ++ ·))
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

theorem diffTableSchema_self_empty (t : TableSchema) : diffTableSchema (t.columns.map (·.name.raw)) t.indexNames t true = [] := by
  unfold diffTableSchema TableSchema.indexNames; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [filterMap_contains_map_self t.columns (·.name.raw), filterMap_contains_map_self t.indexes.zipIdx (fun p => t.idxName p.2)]; rfl

/-! ## PostgreSQL Endpoint Config & Execution Result -/

inductive DbEndpoint where
  | urlEnv (envVar : String) | postgresEnv (urlEnvVar : String) | postgresUrl (url : String) (ssrfGuard : Bool := true)
  | localPostgres (dbName : String) | managedPostgres (dbName : String) (env : Qed.Cloud.DeployEnv)
deriving Inhabited, DecidableEq

structure DbConfig where
  (name : String) (endpoint : DbEndpoint) (devFallback? : Option DbEndpoint := none) (envEndpoints? : Option (Qed.Cloud.EnvMap DbEndpoint) := none)
  (isManaged : Bool := false) (tables : List TableSchema := []) (backfills : List SqlQuery := []) (isDynamicExternal : Bool := false) (extensions : List String := [])
  (migrationEndpoint? : Option DbEndpoint := none) (migrationEnvEndpoints? : Option (Qed.Cloud.EnvMap DbEndpoint) := none)
  (rlsFns : List RlsFnSchema := [])
deriving Inhabited

def DbConfig.endpointForEnv (cfg : DbConfig) (env : Qed.Cloud.DeployEnv) : DbEndpoint :=
  match cfg.envEndpoints? with | some em => em.get env | none => match env with | .dev => cfg.devFallback?.getD cfg.endpoint | _ => cfg.endpoint

def DbConfig.usesTwoRoleRls (cfg : DbConfig) : Bool :=
  cfg.migrationEndpoint?.isSome || cfg.migrationEnvEndpoints?.isSome

def DbConfig.migrationEndpointForEnv (cfg : DbConfig) (env : Qed.Cloud.DeployEnv) : Option DbEndpoint :=
  match cfg.migrationEnvEndpoints? with
  | some em => some (em.get env)
  | none => cfg.migrationEndpoint?.map fun mep =>
      if env == .dev then
        match cfg.endpointForEnv .dev with
        | .localPostgres nm => .localPostgres nm
        | _ => mep
      else mep

theorem tableSchema_renderPostgresRls_singleRole_forces (t : TableSchema) (hRls : t.hasAnyRls = true) :
    ∃ rest, t.renderPostgresRls true =
      s!"ALTER TABLE {t.name.quoteIdent} ENABLE ROW LEVEL SECURITY" ::
      s!"ALTER TABLE {t.name.quoteIdent} FORCE ROW LEVEL SECURITY" :: rest := by
  unfold TableSchema.renderPostgresRls TableSchema.renderPostgresRlsSync
  simp only [hRls, ↓reduceIte]
  exact ⟨_, rfl⟩

structure TableMetaInfo where
  (name : String) (metaColNames policies : List String) (hasReadPolicy hasInsertPolicy hasUpdatePolicy hasDeletePolicy hasWritePolicy : Bool)
deriving Inhabited

@[inline] def DbConfig.forPostgresUrl (url : String) (ssrfGuard : Bool := true) (name : String := "dynamic_pg") : DbConfig :=
  { name, endpoint := .postgresUrl url ssrfGuard, isDynamicExternal := true }

abbrev DbRow := Array SqlVal
structure DbResult where (rows : Array DbRow := #[]) (affected : Nat := 0) deriving Inhabited
structure DbTx (dbTag : String) where (id : UInt64) deriving Inhabited

end Qed.Server.Db

end
