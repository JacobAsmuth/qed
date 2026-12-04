module
prelude
public import Qed.Prelude
public import Qed.Collection
public import Qed.Html
public import Qed.Router.Basic
public import Qed.Json.Lawful
public import Qed.Proto.Lawful
import Init.Data.String.Lemmas

@[expose] public section

namespace Qed

@[inline] def decidableEqOfLawfulBEq {α : Type} [BEq α] [LawfulBEq α] : DecidableEq α :=
  fun a b => if h : a == b then isTrue (eq_of_beq h) else isFalse fun heq => h (heq ▸ beq_self_eq_true a)

structure Field {α : Type} (p : α → Prop) where
  val : α
  ok  : p val

@[ext] theorem Field.ext {α : Type} {p : α → Prop} {a b : Field p} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

section FieldInstances
variable {α : Type} {p : α → Prop}
@[reducible] instance : CoeOut (Field p) α := ⟨Field.val⟩
@[reducible, inline] instance : Qed.Lang.QedVal (Field p) α := ⟨Field.val⟩
@[simp] theorem QedVal.val_field (f : Field p) : Qed.Lang.QedVal.val f = f.val := rfl
@[reducible] instance {msg : Type} [Coe α (Html msg)] : CoeHTCT (Field p) (Html msg) := ⟨fun f => (f.val : Html msg)⟩
@[reducible] instance : CoeHTCT (Option (Field p)) (Option α) := ⟨Option.map Field.val⟩
instance [ToString α] : ToString (Field p) := ⟨fun f => toString f.val⟩
@[simp] theorem toString_field [ToString α] (f : Field p) : toString f = toString f.val := rfl
instance [BEq α] : BEq (Field p) := ⟨fun a b => a.val == b.val⟩
instance [Repr α] : Repr (Field p) := ⟨fun f n => reprPrec f.val n⟩
instance [BEq α] [LawfulBEq α] : LawfulBEq (Field p) where
  eq_of_beq {a b} h := by cases a; cases b; cases eq_of_beq (α := α) h; rfl
  rfl {a} := beq_self_eq_true a.val
instance [DecidableEq α] : DecidableEq (Field p) := fun ⟨a, _⟩ ⟨b, _⟩ =>
  if h : a = b then isTrue (by cases h; rfl) else isFalse fun heq => h (congrArg Field.val heq)
@[inline] def Field.parse? {α : Type} (p : α → Prop) [DecidablePred p] (a : α) : Option (Field p) :=
  if h : p a then some ⟨a, h⟩ else none
@[inline] def Field.parse {α : Type} (p : α → Prop) [DecidablePred p] (err : String) (a : α) : Except String (Field p) :=
  if h : p a then .ok ⟨a, h⟩ else .error err
@[simp] theorem Field.parse?_val {α : Type} {p : α → Prop} [DecidablePred p] (x : Field p) : Field.parse? p x.val = some x :=
  dite_eq_left x.ok
@[simp] theorem Field.parse_val {α : Type} {p : α → Prop} [DecidablePred p] (err : String) (x : Field p) : Field.parse p err x.val = .ok x :=
  dite_eq_left x.ok
instance [ToJson α] : ToJson (Field p) := .ofEquiv Field.val
instance [DecidablePred p] [FromJson α] : FromJson (Field p) := .ofRetract (Field.parse p "failed field refinement")
instance [DecidablePred p] [LawfulJson α] : LawfulJson (Field p) := .ofRetract Field.val (Field.parse p "failed field refinement") (Field.parse_val _)
instance [ToJson α] [NonNullJson α] : NonNullJson (Field p) := ⟨fun f => NonNullJson.toJson_ne_null f.val⟩
instance [ToProto α] : ToProto (Field p) := .ofEquiv Field.val
instance [DecidablePred p] [FromProto α] : FromProto (Field p) := .ofRetract (Field.parse p "protobuf: failed field refinement")
instance [DecidablePred p] [LawfulProto α] : LawfulProto (Field p) := .ofRetract Field.val (Field.parse p "protobuf: failed field refinement") (Field.parse_val _)
@[simp] theorem Proto.encode_field [ToProto α] (f : Field p) : Proto.encode f = Proto.encode f.val := rfl
instance [ToHref α] : ToHref (Field p) := ⟨fun f => ToHref.toUrl f.val⟩
instance [LawfulKey α] : LawfulKey (Field p) where
  toKey f := LawfulKey.toKey f.val
  injective a b h := by cases a; cases b; cases LawfulKey.injective _ _ h; rfl
instance [RouteParam α] [DecidablePred p] : RouteParam (Field p) where
  toSeg f := RouteParam.toSeg f.val
  fromSeg s := (RouteParam.fromSeg s).bind (Field.parse? p)
  round_trip f := by simp [RouteParam.round_trip]
end FieldInstances

def Field.map {α β : Type} {p : α → Prop} {q : β → Prop} (f : α → β)
    (hf : ∀ a, p a → q (f a)) (x : Field p) : Field q :=
  ⟨f x.val, hf x.val x.ok⟩

abbrev Field.length {p : String → Prop} (f : Field p) : Nat := f.val.length
abbrev Field.utf8ByteSize {p : String → Prop} (f : Field p) : Nat := f.val.utf8ByteSize
abbrev Field.toUTF8 {p : String → Prop} (f : Field p) : ByteArray := f.val.toUTF8
abbrev Field.size {p : ByteArray → Prop} (f : Field p) : Nat := f.val.size

@[simp] theorem toUTF8_size (s : String) : s.toUTF8.size = s.utf8ByteSize := Nat.add_zero _
@[simp] theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, String.toUTF8, s.isValidUTF8]

/-- Value paired with an erased proof of a server `ensures` postcondition `p val`.
    Encodes identically on the Protobuf wire to `α` (`Proto.encode e = Proto.encode e.val`),
    while `FromProto` re-verifies `p` on untrusted bytes so `LawfulProto` holds zero-trust. -/
abbrev Ensured (α : Type) (p : α → Prop) := Field (α := α) p

@[match_pattern] abbrev Ensured.mk {α : Type} {p : α → Prop} (val : α) (ok : p val) : Ensured α p :=
  Field.mk val ok

@[simp] theorem QedVal.val_ensured {α : Type} {p : α → Prop} (e : Ensured α p) :
    Qed.Lang.QedVal.val e = Field.val e := rfl

abbrev Ensured.val {α : Type} {p : α → Prop} (e : Ensured α p) : α := Field.val e
abbrev Ensured.ok {α : Type} {p : α → Prop} (e : Ensured α p) : p (Field.val e) := Field.ok e

@[simp] theorem Proto.encode_ensured {α : Type} {p : α → Prop} [ToProto α] (e : Ensured α p) :
    Proto.encode e = Proto.encode e.val := rfl

end Qed

end
