module
prelude
public import Qed.Prelude
public import Qed.Html
public import Qed.Router.Basic

@[expose] public section

namespace Qed

def text [ToString α] (a : α) : Html msg := .text (toString a)
def lazy {α msg : Type} [LawfulKey α] (f : α → Html msg) (a : α) : Html msg := f a
def el (tag : String) (attrs : List (Attr msg) := []) (children : List (Html msg) := []) : Html msg :=
  .element tag attrs children
def link {α} [ToHref α] (target : α) (attrs : List (Attr msg) := []) (children : List (Html msg) := []) : Html msg :=
  el "a" (Attr.attr "href" (ToHref.toHref target) :: Attr.attr "data-qed-link" "" :: attrs) children
def linkTo {α} [Router α] (route : α) (attrs : List (Attr msg) := []) (children : List (Html msg) := []) : Html msg :=
  link route attrs children

def cls (name : String) : Attr msg := .cls name

def optAttrMap {msg α : Type} [ToString α] (k : String) : Option α → Attr msg
  | some v => .attr k (toString v)
  | none => .empty

class ToAttrVal (α : Type) where
  toAttr {msg : Type} (key : String) (v : α) : Attr msg
  valid_toAttr : ∀ {msg : Type} (k : String) (v : α), isSafeAttrName k = true → isUrlAttrName k = false → (toAttr (msg := msg) k v).valid = true
  isLocalCell_toAttr : ∀ {msg : Type} (k : String) (v : α), (toAttr (msg := msg) k v).isLocalCell = false

@[reducible] instance (priority := high) instToAttrValString : ToAttrVal String where
  toAttr k v := .attr k v
  valid_toAttr k _ hs hu := by simp [Attr.valid, Attr.validKeyValue, hs, hu]
  isLocalCell_toAttr _ _ := rfl

@[reducible] instance (priority := low) instToAttrValToString {α : Type} [ToString α] : ToAttrVal α where
  toAttr k v := .attr k (toString v)
  valid_toAttr k _ hs hu := by simp [Attr.valid, Attr.validKeyValue, hs, hu]
  isLocalCell_toAttr _ _ := rfl

@[reducible] instance (priority := high) instToAttrValOption {α : Type} [ToString α] : ToAttrVal (Option α) where
  toAttr := optAttrMap
  valid_toAttr k v hs hu := by cases v <;> simp [optAttrMap, Attr.empty, Attr.valid, Attr.validKeyValue, hs, hu]
  isLocalCell_toAttr k v := by cases v <;> rfl

@[simp] theorem toAttr_string {msg : Type} (k v : String) : (ToAttrVal.toAttr k v : Attr msg) = .attr k v := rfl
@[simp] theorem toAttr_toString {msg α : Type} [ToString α] (k : String) (v : α) :
    (@ToAttrVal.toAttr α instToAttrValToString msg k v) = .attr k (toString v) := rfl
@[simp] theorem toAttr_option {msg α : Type} [ToString α] (k : String) (v : Option α) :
    (ToAttrVal.toAttr k v : Attr msg) = optAttrMap k v := rfl

def attr {msg α : Type} [ToAttrVal α] (key : String) (value : α) : Attr msg := ToAttrVal.toAttr key value
@[simp] theorem Attr.isLocalCell_qedAttr {msg α : Type} [ToAttrVal α] (k : String) (v : α) : (Qed.attr k v : Attr msg).isLocalCell = false := ToAttrVal.isLocalCell_toAttr k v
@[simp] theorem Attr.isLocalCell_optAttrMap {msg α : Type} [ToString α] (k : String) (v : Option α) : (optAttrMap k v : Attr msg).isLocalCell = false := by cases v <;> rfl
theorem Attr.valid_optAttrMap {msg α : Type} [ToString α] (k : String) (v : Option α) (h : isSafeAttrName k = true ∧ isUrlAttrName k = false) :
    (optAttrMap k v : Attr msg).valid = true := by cases v <;> simp [optAttrMap, Attr.empty, Attr.valid, Attr.validKeyValue, h.1, h.2]
@[simp] theorem attrValue_optAttrMap_ne {msg α : Type} [ToString α] (key k : String) (v : Option α) (r : List (Attr msg)) (h : (k == key) = false) :
    attrValue key (optAttrMap k v :: r) = attrValue key r := by cases v <;> simp [optAttrMap, Attr.empty, attrValue, h]
@[simp] theorem attrsValidAriaRoles_optAttrMap_ne {msg α : Type} [ToString α] (k : String) (v : Option α) (r : List (Attr msg)) (h : (k == "role") = false) :
    attrsValidAriaRoles (optAttrMap k v :: r) = attrsValidAriaRoles r := by cases v <;> simp [optAttrMap, Attr.empty, attrsValidAriaRoles, bne, h]

def role (name : String) : Attr msg := .attr "role" name
def testId (name : String) : Attr msg := .attr "data-testid" name
def on (event : String) (m : msg) : Attr msg := .on event m
def onValue (event : String) (handler : String → msg) : Attr msg := .onValue event handler
def onCheck (handler : Bool → msg) : Attr msg := .onValue "change" (fun s => handler (s == "true"))
def key {α} [ToString α] (k : α) : Attr msg := .key (toString k)
def value {α} [ToString α] (v : α) : Attr msg := .attr "value" (toString v)

def onClick {msg : Type} (m : msg) : Attr msg := .on "click" m
def onSubmit {msg : Type} (m : msg) : Attr msg := .on "submit" m
def onBlur {msg : Type} (m : msg) : Attr msg := .on "blur" m
def onFocus {msg : Type} (m : msg) : Attr msg := .on "focus" m
def onDoubleClick {msg : Type} (m : msg) : Attr msg := .on "dblclick" m
def onMouseDown {msg : Type} (m : msg) : Attr msg := .on "mousedown" m
def onMouseUp {msg : Type} (m : msg) : Attr msg := .on "mouseup" m
def onMouseOver {msg : Type} (m : msg) : Attr msg := .on "mouseover" m
def onMouseOut {msg : Type} (m : msg) : Attr msg := .on "mouseout" m
def onMouseEnter {msg : Type} (m : msg) : Attr msg := .on "mouseenter" m
def onMouseLeave {msg : Type} (m : msg) : Attr msg := .on "mouseleave" m
def onPointerOver {msg : Type} (m : msg) : Attr msg := .on "pointerover" m
def onPointerOut {msg : Type} (m : msg) : Attr msg := .on "pointerout" m
def onPointerEnter {msg : Type} (m : msg) : Attr msg := .on "pointerenter" m
def onPointerLeave {msg : Type} (m : msg) : Attr msg := .on "pointerleave" m
def onEscape {msg : Type} (m : msg) : Attr msg := .on "escape" m
def onClose {msg : Type} (m : msg) : Attr msg := .on "close" m
def onCancel {msg : Type} (m : msg) : Attr msg := .on "cancel" m
def onToggle {msg : Type} (m : msg) : Attr msg := .on "toggle" m

def onInput {msg : Type} (handler : String → msg) : Attr msg := .onValue "input" handler
def onChange {msg : Type} (handler : String → msg) : Attr msg := .onValue "input" handler
def onKeyDown {msg : Type} (handler : String → msg) : Attr msg := .onValue "keydown" handler
def onKeyUp {msg : Type} (handler : String → msg) : Attr msg := .onValue "keyup" handler

def placeholder {msg : Type} (v : String) : Attr msg := .attr "placeholder" v
def name {msg : Type} (v : String) : Attr msg := .attr "name" v
def alt {msg : Type} (v : String) : Attr msg := .attr "alt" v
def title {msg : Type} (v : String) : Attr msg := .attr "title" v
def style {msg : Type} (v : String) : Attr msg := .attr "style" v
def type' {msg : Type} (v : String) : Attr msg := .attr "type" v

def disabled {msg : Type} (present : Bool) : Attr msg := .flag "disabled" present
def required {msg : Type} (present : Bool) : Attr msg := .flag "required" present
def checked {msg : Type} (present : Bool) : Attr msg := .flag "checked" present
def readOnly {msg : Type} (present : Bool) : Attr msg := .flag "readonly" present

theorem ToHref.valid_attr {msg α : Type} [ToHref α] (k : String) (target : α)
    (hk : isSafeAttrName k = true) : (Attr.attr k (ToHref.toHref target) : Attr msg).valid = true := by
  simp [Attr.valid, Attr.validKeyValue, hk, ToHref.isSafeUrl_toHref]

def href {msg α : Type} [ToHref α] (v : α) : Attr msg := .attr "href" (ToHref.toHref v)
@[simp] theorem Attr.valid_href {msg α : Type} [ToHref α] (v : α) : (href v : Attr msg).valid = true := ToHref.valid_attr "href" v rfl
def src {msg α : Type} [ToHref α] (v : α) : Attr msg := .attr "src" (ToHref.toHref v)
@[simp] theorem Attr.valid_src {msg α : Type} [ToHref α] (v : α) : (src v : Attr msg).valid = true := ToHref.valid_attr "src" v rfl
def action {msg α : Type} [ToHref α] (v : α) : Attr msg := .attr "action" (ToHref.toHref v)
@[simp] theorem Attr.valid_action {msg α : Type} [ToHref α] (v : α) : (action v : Attr msg).valid = true := ToHref.valid_attr "action" v rfl

namespace Lang

structure QedAndProp (P : Prop) (Q : P → Prop) : Prop where mk :: (fst : P) (snd : Q fst)
instance {P : Prop} {Q : P → Prop} [Decidable P] [∀ h, Decidable (Q h)] : Decidable (QedAndProp P Q) :=
  if hp : P then if hq : Q hp then isTrue ⟨hp, hq⟩ else isFalse fun ⟨_, hq'⟩ => hq hq' else isFalse fun ⟨hp', _⟩ => hp hp'
@[simp] theorem not_qedAndProp {P : Prop} {Q : P → Prop} : (¬ QedAndProp P Q) ↔ ∀ h : P, ¬ Q h :=
  ⟨fun h hp hq => h ⟨hp, hq⟩, fun h ⟨hp, hq⟩ => h hp hq⟩

inductive QedOrProp (P : Prop) (Q : ¬ P → Prop) : Prop where | inl (h : P) | inr (hnp : ¬ P) (hq : Q hnp)
instance {P : Prop} {Q : ¬ P → Prop} [Decidable P] [∀ h, Decidable (Q h)] : Decidable (QedOrProp P Q) :=
  if hp : P then isTrue (.inl hp) else if hq : Q hp then isTrue (.inr hp hq) else isFalse fun | .inl h => hp h | .inr _ h => hq h
@[simp] theorem not_qedOrProp {P : Prop} {Q : ¬ P → Prop} : (¬ QedOrProp P Q) ↔ ¬ P ∧ ∀ h : ¬ P, ¬ Q h :=
  ⟨fun h => ⟨fun hp => h (.inl hp), fun hnp hq => h (.inr hnp hq)⟩, fun ⟨hnp, hnq⟩ => fun | .inl hp => hnp hp | .inr hnp' hq => hnq hnp' hq⟩

end Lang

end Qed

end
