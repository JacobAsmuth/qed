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
def attr {α} [ToString α] (key : String) (value : α) : Attr msg := .attr key (toString value)
def role (name : String) : Attr msg := .attr "data-role" name
abbrev ariaRole (name : String) : Attr msg := attr "role" name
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
def onEscape {msg : Type} (m : msg) : Attr msg := .on "escape" m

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
