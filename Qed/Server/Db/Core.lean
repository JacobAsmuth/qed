import Qed.Field
import Qed.Json.Lawful
import Qed.Proto.Lawful
import Qed.Date
import Qed.Cloud.Env

namespace Qed.Server.Db

/-! ## Typed SQL Values & Wire Codecs (`SqlVal`, `ToSql`, `FromSql`) -/

inductive SqlVal where
  | null | int (v : Int) | text (v : String) | bool (v : Bool) | bytes (v : ByteArray)
deriving Inhabited, DecidableEq

private def sqlValToProtoFields : SqlVal → List (Nat × Proto.WireVal)
  | .null    => [(1, .varint 0)]
  | .int v   => [(2, ToProto.toProtoVal v)]
  | .text v  => [(3, ToProto.toProtoVal v)]
  | .bool v  => [(4, ToProto.toProtoVal v)]
  | .bytes v => [(5, ToProto.toProtoVal v)]

private def sqlValFromProtoFields (fs : List (Nat × Proto.WireVal)) : Except String SqlVal :=
  match Proto.lookupField 1 fs, Proto.lookupField 2 fs, Proto.lookupField 3 fs, Proto.lookupField 4 fs, Proto.lookupField 5 fs with
  | some _, _, _, _, _ => .ok .null
  | none, some w, _, _, _ => (FromProto.fromProtoVal (α := Int) w).map .int
  | none, none, some w, _, _ => (FromProto.fromProtoVal (α := String) w).map .text
  | none, none, none, some w, _ => (FromProto.fromProtoVal (α := Bool) w).map .bool
  | none, none, none, none, some w => (FromProto.fromProtoVal (α := ByteArray) w).map .bytes
  | none, none, none, none, none => .error "protobuf: missing SqlVal branch"

instance : ToProto SqlVal := .ofFields sqlValToProtoFields
instance : FromProto SqlVal := .ofFields sqlValFromProtoFields
instance : LawfulProto SqlVal := .ofFields sqlValToProtoFields sqlValFromProtoFields
  (by intro v _ h; cases v <;> (rw [List.mem_singleton.1 h]; exact Nat.zero_lt_succ _))
  (by intro v; cases v <;> simp [sqlValToProtoFields, sqlValFromProtoFields, Proto.lookupField, Except.map])

instance : ToJson SqlVal := ⟨fun
  | .null => .null | .int i => toJson i | .text s => .str s | .bool b => .bool b
  | .bytes bs => .obj [("bytes", toJson bs)]⟩
instance : FromJson SqlVal := ⟨fun
  | .null => .ok .null | j@(.num _) => (fromJson (α := Int) j).map .int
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
  Proto.decodeHex (if s.startsWith "\\x" then String.ofList (s.toList.drop 2) else s)

instance : ToSql ByteArray := ⟨.bytes⟩
instance : FromSql ByteArray := ⟨fun
  | .bytes bs => .ok bs | .text s => decodeSqlHex s | v => fromSqlErr "BLOB" v⟩
instance [ToSql α] : ToSql (Option α) := ⟨fun | none => .null | some a => ToSql.toSql a⟩
instance [FromSql α] : FromSql (Option α) := ⟨fun | .null => .ok none | v => (FromSql.fromSql (α := α) v).map some⟩
instance {α : Type} [Qed.StringEnum α] : ToSql α := ⟨fun x => .text (Qed.StringEnum.toWire x)⟩
instance {α : Type} [Qed.StringEnum α] : FromSql α := ⟨fun v => (FromSql.fromSql (α := String) v).bind Qed.StringEnum.ofWire⟩
instance : ToSql Qed.Date := ⟨fun d => .text (toString d)⟩
instance : FromSql Qed.Date := ⟨fun v => (FromSql.fromSql (α := String) v).bind fun s => (Qed.Date.parse? s).elim (.error s!"invalid Date '{s}' (expected YYYY-MM-DD)") .ok⟩
instance {α : Type} {p : α → Prop} [ToSql α] : ToSql (Qed.Field p) := ⟨fun f => ToSql.toSql f.val⟩
instance {α : Type} {p : α → Prop} [FromSql α] [DecidablePred p] : FromSql (Qed.Field p) :=
  ⟨fun v => (FromSql.fromSql (α := α) v).bind (Qed.Field.parse p "database column value violated field constraint")⟩
@[inline] def toSqlLike {Row α : Type} [ToSql α] (_proj : Row → α) (v : α) : SqlVal := ToSql.toSql v

class ToSqlList (α : Type) where toSqlList : α → List SqlVal
instance [ToSql α] : ToSqlList (List α) := ⟨List.map ToSql.toSql⟩
instance [ToSql α] : ToSqlList (Array α) := ⟨fun xs => xs.toList.map ToSql.toSql⟩

def escapeLikePattern (s : String) : String :=
  String.ofList (s.toList.flatMap fun c => if c == '!' || c == '%' || c == '_' then ['!', c] else [c])
def endsWithLikeVal (s : String) : SqlVal := .text ("%" ++ escapeLikePattern s)

/-! ## Validated SQL Identifiers (`SqlIdent` & Injection Closure) -/

@[inline] def isSqlIdentHeadChar (c : Char) : Bool := let n := c.toNat; (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 95
@[inline] def isSqlIdentBodyChar (c : Char) : Bool := let n := c.toNat; (48 ≤ n && n ≤ 57) || isSqlIdentHeadChar c
def isSafeSqlIdent (s : String) : Bool :=
  match s.toList with | [] => false | c :: cs => isSqlIdentHeadChar c && cs.all isSqlIdentBodyChar && decide (cs.length < 63)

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
inductive SqlJoinKind   where | inner | left deriving Inhabited, DecidableEq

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
def SqlJoinKind.render : SqlJoinKind → String | .inner => " INNER JOIN " | .left => " LEFT JOIN "
theorem SqlBinOp.render_no_semicolon (op : SqlBinOp) : ∀ c ∈ op.render.toList, c ≠ ';' := by cases op <;> exact NoSemi.lit
private theorem SqlOrderDir.render_no_semicolon (d : SqlOrderDir) : NoSemi d.render := by cases d <;> exact NoSemi.lit
theorem SqlAggOp.render_no_semicolon (op : SqlAggOp) : ∀ c ∈ op.render.toList, c ≠ ';' := by cases op <;> exact NoSemi.lit
private theorem SqlGroupAggOp.render_no_semicolon (op : SqlGroupAggOp) (col? : Option SqlIdent) : NoSemi (op.render col?) := by
  cases op <;> cases col? with
  | none => exact NoSemi.lit
  | some c => dsimp only [SqlGroupAggOp.render]; first | exact NoSemi.lit | exact (NoSemi.lApp c.quoteIdent_no_semicolon).appL
private theorem SqlLockMode.render_no_semicolon (m : SqlLockMode) : NoSemi m.render := by cases m <;> exact NoSemi.lit
private theorem SqlJoinKind.render_no_semicolon (k : SqlJoinKind) : NoSemi k.render := by cases k <;> exact NoSemi.lit

inductive SqlColType where | text | int | bool | bytes deriving Inhabited, DecidableEq
def SqlColType.render : SqlColType → String
  | .text => "TEXT" | .int => "BIGINT" | .bool => "BOOLEAN" | .bytes => "BYTEA"
private theorem SqlColType.render_no_semicolon (t : SqlColType) : NoSemi t.render := by
  cases t <;> exact NoSemi.lit

inductive SqlExpr where
  | litTrue | litFalse | col (name : SqlIdent) | qualCol (tableOrAlias name : SqlIdent) | param (val : SqlVal)
  | binOp (op : SqlBinOp) (lhs rhs : SqlExpr)
  | not (e : SqlExpr) | isNull (e : SqlExpr) | isNotNull (e : SqlExpr) | strLen (e : SqlExpr)
  | lower (e : SqlExpr) | upper (e : SqlExpr)
  | like (lhs rhs : SqlExpr) | ilike (lhs rhs : SqlExpr) | startsWith (lhs rhs : SqlExpr) | contains (lhs rhs : SqlExpr)
  | inList (lhs : SqlExpr) (vals : List SqlVal)
  | existsSubquery (subTable alias : SqlIdent) (pred : SqlExpr)
  | groupAgg (op : SqlGroupAggOp) (col? : Option SqlIdent)
deriving Inhabited, DecidableEq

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
  | .contains l r => .contains l.eraseVals r.eraseVals | .inList l vs => .inList l.eraseVals (vs.map fun _ => .null)
  | .existsSubquery st al p => .existsSubquery st al p.eraseVals
  | .groupAgg op c? => .groupAgg op c?

abbrev SqlExpr.sameShape (e₁ e₂ : SqlExpr) : Prop := e₁.eraseVals = e₂.eraseVals
def placeholder (idx : Nat) : String := "$" ++ toString idx

abbrev nat_toString_digits := Qed.Str.nat_toString_digits

private theorem nat_toString_no_semicolon (n : Nat) : NoSemi (toString n) :=
  fun c hc heq => absurd (heq ▸ nat_toString_digits n c hc) (by decide)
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
  | .existsSubquery st al pred =>
      wrap1 ("EXISTS (SELECT 1 FROM " ++ st.quoteIdent ++ " AS " ++ al.quoteIdent ++ " WHERE ") ")" (pred.compileQual "" params)
  | .groupAgg op c? => (op.render c?, params)

def SqlExpr.compile (e : SqlExpr) (params : Array SqlVal) : String × Array SqlVal := e.compileQual "" params

private theorem SqlExpr.compileQual_eraseVals (e : SqlExpr) :
    ∀ (pfx : String) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size → SameCompile (e.compileQual pfx p₁) (e.eraseVals.compileQual pfx p₂) := by
  induction e with
  | litTrue | litFalse | col _ | qualCol _ _ | groupAgg _ _ => intro _ _ _ hsz; exact ⟨rfl, hsz⟩
  | param _ => intro _ _ _ hsz; exact ⟨by simp [SqlExpr.eraseVals, SqlExpr.compileQual, hsz], by simp [SqlExpr.eraseVals, SqlExpr.compileQual, hsz]⟩
  | not _ ih | isNull _ ih | isNotNull _ ih | strLen _ ih | lower _ ih | upper _ ih => intro pfx p₁ p₂ hsz; exact wrap1_eq (ih pfx p₁ p₂ hsz)
  | binOp _ _ _ ihl ihr | like _ _ ihl ihr | ilike _ _ ihl ihr | startsWith _ _ ihl ihr | contains _ _ ihl ihr => intro pfx p₁ p₂ hsz; exact wrap2_eq rfl (ihl pfx p₁ p₂ hsz) (ihr pfx)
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
  | not _ ih | isNull _ ih | isNotNull _ ih | strLen _ ih | lower _ ih | upper _ ih =>
      intro pfx hpfx p; exact wrap1_no_semi NoSemi.lit (ih pfx hpfx p) NoSemi.lit
  | binOp op _ _ ihl ihr => intro pfx hpfx p; exact wrap2_no_semi NoSemi.lit (ihl pfx hpfx p) op.render_no_semicolon (ihr pfx hpfx _) NoSemi.lit
  | like _ _ ihl ihr | ilike _ _ ihl ihr | startsWith _ _ ihl ihr | contains _ _ ihl ihr =>
      intro pfx hpfx p; exact wrap2_no_semi NoSemi.lit (ihl pfx hpfx p) NoSemi.lit (ihr pfx hpfx _) NoSemi.lit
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
deriving Inhabited, DecidableEq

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

structure SqlJoinStep where
  kind         : SqlJoinKind := .inner
  leftAliasIdx : Nat := 0
  rightTable   : SqlIdent
  rightCols    : List SqlIdent
  leftJoinCol  : SqlIdent
  rightJoinCol : SqlIdent
  rightWhere   : SqlExpr
deriving Inhabited, DecidableEq

def SqlJoinStep.eraseVals (s : SqlJoinStep) : SqlJoinStep :=
  { s with rightWhere := s.rightWhere.eraseVals }

inductive SqlQuery where
  | select (table : SqlIdent) (cols : List SqlIdent) (whereExpr : SqlExpr)
           (orderBy : List (SqlIdent × SqlOrderDir) := []) (limit offset : Option Nat := none)
           (distinct : Bool := false) (forUpdate? : Option SqlLockMode := none)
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
  | joinSelect (baseTable : SqlIdent) (baseCols : List SqlIdent) (baseWhere : SqlExpr)
               (joins : List SqlJoinStep)
               (orderBy : List (SqlIdent × SqlOrderDir) := []) (limit offset : Option Nat := none)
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
deriving Inhabited, DecidableEq

@[reducible] def SqlQuery.isWrite : SqlQuery → Bool
  | .insert .. | .insertOrIgnore .. | .insertMany .. | .upsert .. | .update .. | .delete .. => true
  | _ => false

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
  | .select t c w o l off d fu => .select t c w.eraseVals o l off d fu
  | .selectAll t w o l off => .selectAll t w.eraseVals o l off
  | .selectSchema sc t c w o l off => .selectSchema sc t c w.eraseVals o l off
  | .count t w dc => .count t w.eraseVals dc | .countSchema sc t w => .countSchema sc t w.eraseVals
  | .aggregate op t c w => .aggregate op t c w.eraseVals
  | .groupAggregate op t gc ac w o l off hav => .groupAggregate op t gc ac w.eraseVals o l off (hav.map SqlExpr.eraseVals)
  | .joinSelect bt bc bw js o l off => .joinSelect bt bc bw.eraseVals (js.map SqlJoinStep.eraseVals) o l off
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

private def compileJoinSteps (idx : Nat) : List SqlJoinStep → Array SqlVal → String × Array SqlVal
  | [], p => ("", p)
  | s :: rest, p =>
      let rAl := joinAlias idx
      let lAl := joinAlias s.leftAliasIdx
      let pre := s.kind.render ++ s.rightTable.quoteIdent ++ " AS " ++ rAl ++
        " ON (" ++ lAl ++ "." ++ s.leftJoinCol.quoteIdent ++ " = " ++ rAl ++ "." ++ s.rightJoinCol.quoteIdent ++ " AND "
      wrap2 pre ")" "" (s.rightWhere.compileQual (rAl ++ ".")) (compileJoinSteps (idx + 1) rest) p

private theorem compileJoinSteps_eraseVals (idx : Nat) :
    ∀ (js : List SqlJoinStep) (p₁ p₂ : Array SqlVal), p₁.size = p₂.size →
      SameCompile (compileJoinSteps idx js p₁) (compileJoinSteps idx (js.map SqlJoinStep.eraseVals) p₂)
  | [], _, _, h => ⟨rfl, h⟩
  | s :: rest, p₁, p₂, h =>
      wrap2_eq rfl (s.rightWhere.compileQual_eraseVals (joinAlias idx ++ ".") p₁ p₂ h) (compileJoinSteps_eraseVals (idx + 1) rest)

private theorem compileJoinSteps_no_semicolon (idx : Nat) :
    ∀ (js : List SqlJoinStep) (p : Array SqlVal), NoSemi (compileJoinSteps idx js p).1
  | [], _ => NoSemi.empty
  | s :: rest, p =>
      have hRAl := joinAlias_no_semicolon idx
      have hLAl := joinAlias_no_semicolon s.leftAliasIdx
      have hPre := s.kind.render_no_semicolon |>.app s.rightTable.quoteIdent_no_semicolon |>.appL |>.app hRAl
        |>.appL |>.app hLAl |>.appL |>.app s.leftJoinCol.quoteIdent_no_semicolon |>.appL |>.app hRAl |>.appL
        |>.app s.rightJoinCol.quoteIdent_no_semicolon |>.appL
      wrap2_no_semi hPre (s.rightWhere.compileQual_no_semicolon (joinAlias idx ++ ".") (NoSemi.appL hRAl) p)
        NoSemi.lit (compileJoinSteps_no_semicolon (idx + 1) rest _) NoSemi.empty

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
  | .select tbl cols whereExpr orderBy limit? offset? distinct forUpdate? =>
      let (wSql, params) := whereExpr.compile #[]
      if cols.isEmpty then
        ("SELECT 1 FROM " ++ tbl.quoteIdent ++ " WHERE (0 = 1 AND (" ++ wSql ++ "))", params)
      else
        ("SELECT " ++ (if distinct then "DISTINCT " else "") ++ SqlIdent.joinQuoted cols ++ " FROM " ++ tbl.quoteIdent ++
         " WHERE " ++ wSql ++ renderOrderBy "" orderBy ++ renderLimitOffset limit? offset? ++ renderLockMode forUpdate?, params)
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
  | .joinSelect bt bCols bWhere joins orderBy limit? offset? =>
      let (bwSql, p1) := bWhere.compileQual "\"_j0\"." #[]
      let (jSql, p2) := compileJoinSteps 1 joins p1
      let selCols := SqlIdent.joinQuotedPrefixed "\"_j0\"." bCols ++ renderJoinSelectCols 1 joins
      ("SELECT " ++ selCols ++ " FROM " ++ bt.quoteIdent ++ " AS \"_j0\"" ++ jSql ++
       " WHERE " ++ bwSql ++ renderOrderBy "\"_j0\"." orderBy ++ renderLimitOffset limit? offset?, p2)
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
  | select _ cols w _ _ _ _ _ =>
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile, SqlExpr.compile]
      split <;> (dsimp only; rw [(w.compileQual_eraseVals "" #[] #[] rfl).1])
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
  | joinSelect _ _ bw js _ _ _ =>
      have ⟨hB, hszB⟩ := bw.compileQual_eraseVals "\"_j0\"." #[] #[] rfl
      have ⟨hJ, _⟩ := compileJoinSteps_eraseVals 1 js _ _ hszB
      dsimp only [SqlQuery.eraseVals, SqlQuery.compile]; rw [hB, hJ, renderJoinSelectCols_map_eraseVals]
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
  | select tbl cols w ob lim off dist fu =>
      dsimp only [SqlQuery.compile]; split
      · exact NoSemi.lApp tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[]) |>.appL
      · have hDist : NoSemi (if dist then "DISTINCT " else "") := by cases dist <;> first | exact NoSemi.empty | exact NoSemi.lit
        exact NoSemi.lApp hDist |>.app (jq cols) |>.appL |>.app tbl.quoteIdent_no_semicolon |>.appL |>.app (w.compile_no_semicolon #[])
          |>.app (renderOrderBy_no_semicolon "" NoSemi.empty ob) |>.app (renderLimitOffset_no_semicolon lim off) |>.app (renderLockMode_no_semicolon fu)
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
  | joinSelect bt bCols bw joins ob lim off =>
      have h0 : NoSemi "\"_j0\"." := NoSemi.lit
      have hSel := NoSemi.app (jqp "\"_j0\"." h0 bCols) (renderJoinSelectCols_no_semicolon 1 joins)
      exact NoSemi.lApp hSel |>.appL |>.app bt.quoteIdent_no_semicolon |>.appL
        |>.app (compileJoinSteps_no_semicolon 1 joins _) |>.appL |>.app (bw.compileQual_no_semicolon "\"_j0\"." h0 #[])
        |>.app (renderOrderBy_no_semicolon "\"_j0\"." h0 ob) |>.app (renderLimitOffset_no_semicolon lim off)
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

structure TableSchema where
  name              : SqlIdent
  columns           : List ColumnSchema
  indexes           : List (List SqlIdent) := []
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

def ColumnSchema.renderDef (c : ColumnSchema) : String :=
  c.renderCore <| (if c.isPrimaryKey then " PRIMARY KEY" else "") ++
    (if c.isUnique && !c.isPrimaryKey then " UNIQUE" else "") ++
    optClause c.references? fun (rt, rc) => " REFERENCES " ++ rt.quoteIdent ++ "(" ++ rc.quoteIdent ++ ")" ++ c.onDelete.render
def TableSchema.chkName (t : TableSchema) (i : Nat) : String := "qed_chk_" ++ t.name.raw ++ "_" ++ toString i
def TableSchema.renderCreateTable (t : TableSchema) : String :=
  let chkDefs := t.checks.zipIdx.map fun (chk, i) => "CONSTRAINT \"" ++ t.chkName i ++ "\" CHECK (" ++ chk ++ ")"
  let defs := t.columns.map (·.renderDef) ++ chkDefs
  "CREATE TABLE IF NOT EXISTS " ++ t.name.quoteIdent ++ " (" ++ String.intercalate ", " defs ++ ")"
def TableSchema.idxName (t : TableSchema) (i : Nat) : String := "idx_" ++ t.name.raw ++ "_" ++ toString i
private def renderCreateIndex (tbl : SqlIdent) (idxName : String) (cols : List SqlIdent) : String :=
  "CREATE INDEX IF NOT EXISTS \"" ++ idxName ++ "\" ON " ++ tbl.quoteIdent ++ " (" ++ SqlIdent.joinQuoted cols ++ ")"
def TableSchema.renderIndexes (t : TableSchema) : List String :=
  t.indexes.zipIdx.map fun (cols, i) => renderCreateIndex t.name (t.idxName i) cols
def TableSchema.renderDdlStatements (t : TableSchema) : List String :=
  t.renderCreateTable :: t.renderIndexes
def TableSchema.renderPostgresChecks (t : TableSchema) : List String :=
  t.checks.zipIdx.map fun (chk, i) =>
    let cn := t.chkName i
    s!"DO $qed_chk$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conname = '{cn}' AND conrelid = '{t.name.quoteIdent}'::regclass) THEN ALTER TABLE {t.name.quoteIdent} ADD CONSTRAINT \"{cn}\" CHECK ({chk}) NOT VALID; END IF; END $qed_chk$"
def TableSchema.renderPostgresRls (t : TableSchema) : List String :=
  let mkPol (opTag sqlOp clause : String) (expr? : Option String) : List String :=
    match expr? with
    | none => []
    | some e =>
        let pName := s!"qed_{opTag}_{t.name.raw}"
        let body := if clause == "USING_CHECK" then s!"USING ({e}) WITH CHECK ({e})" else s!"{clause} ({e})"
        [s!"DROP POLICY IF EXISTS \"{pName}\" ON {t.name.quoteIdent}",
         s!"CREATE POLICY \"{pName}\" ON {t.name.quoteIdent} FOR {sqlOp} {body}"]
  let pols :=
    mkPol "read" "SELECT" "USING" t.rlsRead? ++
    mkPol "insert" "INSERT" "WITH CHECK" t.rlsInsert? ++
    mkPol "update" "UPDATE" "USING_CHECK" t.rlsUpdate? ++
    mkPol "delete" "DELETE" "USING" t.rlsDelete?
  let fnName := s!"qed_rls_upd_{t.name.raw}"
  let trgName := s!"{fnName}_trg"
  let trgStmts := match t.rlsUpdateTrigger? with
    | some pred =>
        [s!"CREATE OR REPLACE FUNCTION \"{fnName}\"() RETURNS TRIGGER LANGUAGE plpgsql AS $qed_rls_upd$ BEGIN IF ({pred}) IS NOT TRUE THEN RAISE EXCEPTION 'row-level update policy violation on table \"{t.name.raw}\"' USING ERRCODE = '42501'; END IF; RETURN NEW; END; $qed_rls_upd$",
         s!"DROP TRIGGER IF EXISTS \"{trgName}\" ON {t.name.quoteIdent}",
         s!"CREATE TRIGGER \"{trgName}\" BEFORE UPDATE ON {t.name.quoteIdent} FOR EACH ROW EXECUTE FUNCTION \"{fnName}\"()"]
    | none =>
        if pols.isEmpty then [] else [s!"DROP TRIGGER IF EXISTS \"{trgName}\" ON {t.name.quoteIdent}"]
  if pols.isEmpty && trgStmts.isEmpty then []
  else ("ALTER TABLE " ++ t.name.quoteIdent ++ " ENABLE ROW LEVEL SECURITY") ::
       ("ALTER TABLE " ++ t.name.quoteIdent ++ " FORCE ROW LEVEL SECURITY") :: (pols ++ trgStmts)
def renderDatabaseDdl (tables : List TableSchema) : String := joinSqlStmts (tables.flatMap (·.renderDdlStatements))
def renderDatabaseCheckDdl (tables : List TableSchema) : String := joinSqlStmts (tables.flatMap (·.renderPostgresChecks))
def renderDatabaseRlsDdl (tables : List TableSchema) : String := joinSqlStmts (tables.flatMap (·.renderPostgresRls))

/-! ## Pure Verified Schema Diffing & Safe Additive Migrations (`MigrationStep`) -/

inductive MigrationStep where
  | createTable (table : TableSchema)
  | addColumn   (table : SqlIdent) (col : ColumnSchema) (defaultSql? : Option String := none)
  | createIndex (table : SqlIdent) (idxName : String) (cols : List SqlIdent)
deriving Inhabited

private def ColumnSchema.isUnconstrained (c : ColumnSchema) : Bool := !c.isPrimaryKey && !c.isUnique && c.references?.isNone
def ColumnSchema.isAdditiveSafe (c : ColumnSchema) : Bool :=
  c.isUnconstrained && (c.nullable || match c.checkSql? with | none => true | some chk => chk == "\"" ++ c.name.raw ++ "\" >= 0")
def ColumnSchema.safeDefaultSql (c : ColumnSchema) : Option String :=
  if c.nullable || !c.isAdditiveSafe then none
  else some <| match c.colType with | .text => "''" | .int => "0" | .bool => "FALSE" | .bytes => "'\\x'"
def TableSchema.indexNames (t : TableSchema) : List String := t.indexes.zipIdx.map fun (_, i) => t.idxName i

def diffTableSchema (existingCols existingIdxNames : List String) (desired : TableSchema) (tableExists : Bool) : List MigrationStep :=
  if !tableExists then
    .createTable desired :: desired.indexes.zipIdx.map fun (cols, i) => .createIndex desired.name (desired.idxName i) cols
  else
    desired.columns.filterMap (fun col => if existingCols.contains col.name.raw then none else some (.addColumn desired.name col none)) ++
    desired.indexes.zipIdx.filterMap fun (cols, i) =>
      let idxName := desired.idxName i; if existingIdxNames.contains idxName then none else some (.createIndex desired.name idxName cols)

def diffTableSchemas (oldTables newTables : List TableSchema) : List MigrationStep :=
  newTables.flatMap fun newT => match oldTables.find? (·.name.raw == newT.name.raw) with
    | none => diffTableSchema [] [] newT false
    | some oldT => diffTableSchema (oldT.columns.map (·.name.raw)) oldT.indexNames newT true

def MigrationStep.render : MigrationStep → String
  | .createTable t => t.renderCreateTable
  | .addColumn tbl col explicitDef? =>
      "ALTER TABLE " ++ tbl.quoteIdent ++ " ADD COLUMN IF NOT EXISTS " ++
        col.renderCore (optClause (explicitDef?.orElse fun _ => col.safeDefaultSql) (" DEFAULT " ++ ·))
  | .createIndex tbl idxName cols => renderCreateIndex tbl idxName cols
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
deriving Inhabited, DecidableEq, Repr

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
