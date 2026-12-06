module
prelude
public import Qed.Prelude
public import Qed.Notation
public import Qed.Field
public import Qed.Date

@[expose] public section

namespace Qed

structure Codec (α : Type) where mk ::
  (parse : String → Option α) (render : {msg : Type} → (raw : String) → (set : String → msg) → Html msg)
  (valid : α → Prop) (dec : DecidablePred valid) (inForm wrapLabel : Bool := true)
  (render_valid : ∀ {msg : Type} (inForm : Bool) (raw : String) (set : String → msg), Html.validIn ⟨.normal, false, false, inForm⟩ (render raw set) = true)

@[reducible] def Codec.Val {α : Type} (_ : Codec α) : Type := α
class DefaultCodec (α : Type) where codec : Codec α

namespace Codec

def refine (c : Codec α) (p : α → Prop) [DecidablePred p] : Codec α := { c with valid := p, dec := inferInstance }
def hidden (c : Codec α) : Codec α := { c with inForm := false }
def run (c : Codec α) (raw : String) : Option (Field c.valid) :=
  haveI := c.dec; match c.parse raw with | some a => if h : c.valid a then some ⟨a, h⟩ else none | none => none
theorem run_field_of_parse {α : Type} (c : Codec α) (raw : String) (f : Field c.valid) (h : c.parse raw = some f.val) : c.run raw = some f := by
  rcases f with ⟨v, hok⟩; simp [run, h, hok]
def validateField {α} (c : Codec α) (label : String) : Except String α → Except String (Field c.valid)
  | .error e => .error e | .ok a => haveI := c.dec; if h : c.valid a then .ok ⟨a, h⟩ else .error s!"{label}: failed validation"
private theorem validateField_ok {α} (c : Codec α) (label : String) (f : Field c.valid) (e : Except String α) (h : e = .ok f.val) : c.validateField label e = .ok f := by
  rcases f with ⟨val, hok⟩; subst h; simp [validateField, hok]
def fromJsonField {α} (c : Codec α) [FromJsonField α] (j : Json) (key : String) : Except String (Field c.valid) := c.validateField key (FromJsonField.fromField j key)
@[simp] theorem fromJsonField_of_field {α : Type} (c : Codec α) [ToJson α] [FromJsonField α] [LawfulFromJsonField α]
    (j : Json) (k : String) (f : Field c.valid) (h : j.field k = .ok (toJson f.val)) : c.fromJsonField j k = .ok f :=
  c.validateField_ok k f _ (LawfulJson.fromField_of_field j k f.val h)
def fromProtoField {α} (c : Codec α) [FromProtoField α] (k : Nat) (fs : List (Nat × Proto.WireVal)) : Except String (Field c.valid) :=
  c.validateField s!"field {k}" (FromProtoField.decodeProtoField k fs)
theorem fromProtoField_of_field {α : Type} (c : Codec α) [FromProtoField α] (k : Nat) (fs : List (Nat × Proto.WireVal)) (f : Field c.valid)
    (h : FromProtoField.decodeProtoField k fs = .ok f.val) : c.fromProtoField k fs = .ok f := c.validateField_ok s!"field {k}" f _ h

theorem av_kv {msg : Type} (k v : String) (hs : isSafeAttrName k = true := by rfl) (hu : isUrlAttrName k = false := by rfl) :
    Attr.valid (msg := msg) (.attr k v) = true := by simp only [Attr.valid, Attr.validKeyValue, hs, hu, Bool.not_false, Bool.true_or, Bool.and_self]
theorem av_cons {msg : Type} {a : Attr msg} {as : List (Attr msg)} (ha : a.valid = true) (has : Attr.validList as = true := by rfl) :
    Attr.validList (a :: as) = true := Attr.validList_cons_intro a as ha has

theorem validIn_el {msg : Type} {ctx next : HtmlCtx} {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)}
    (hstep : stepHtmlCtx ctx tag = some next) (hvoid : isVoidTag tag = false ∨ kids = [])
    (hv : Attr.validList attrs = true) (hl : Attr.hasLocalCell attrs = false := by rfl)
    (hk : Html.validListIn next kids = true := by rfl) : Html.validIn ctx (el tag attrs kids) = true := by
  rcases hvoid with hnv | rfl
  · simp only [el, Html.validIn, hstep, hnv, hv, hl, hk, Bool.not_false, Bool.true_or, Bool.and_self]
  · simp only [el, Html.validIn, hstep, hv, hl, hk, List.isEmpty_nil, Bool.not_false, Bool.or_true, Bool.and_self]

theorem step_inForm {tag : String} {m : TagMode} {p inter : Bool} (inForm : Bool) (hnf : (tag == "form") = false := by rfl)
    (h : stepHtmlCtx ⟨.normal, false, false, false⟩ tag = some ⟨m, p, inter, false⟩) :
    stepHtmlCtx ⟨.normal, false, false, inForm⟩ tag = some ⟨m, p, inter, inForm⟩ := by
  cases inForm with | false => exact h | true =>
    have hite : ∀ {c : Prop} [Decidable c] {a b : Option HtmlCtx},
        (if c then a else b).map ({ · with inForm := true }) = if c then a.map ({ · with inForm := true }) else b.map ({ · with inForm := true }) := by intros; split <;> rfl
    have heq : (stepHtmlCtx ⟨.normal, false, false, false⟩ tag).map ({ · with inForm := true }) = stepHtmlCtx ⟨.normal, false, false, true⟩ tag := by
      unfold stepHtmlCtx; simp only [hnf, Bool.and_false, Bool.or_false, Bool.false_and, Bool.false_or, hite, Option.map_none, Option.map_some]
    rw [← heq, h]; rfl

theorem validIn_nf {msg : Type} (inForm : Bool) {tag : String} {m : TagMode} {p inter : Bool} {attrs : List (Attr msg)} {kids : List (Html msg)}
    (hstep : stepHtmlCtx ⟨.normal, false, false, false⟩ tag = some ⟨m, p, inter, false⟩) (hv : Attr.validList attrs = true := by rfl)
    (hk : Html.validListIn ⟨m, p, inter, inForm⟩ kids = true := by rfl) (hvoid : isVoidTag tag = false := by rfl)
    (hnf : (tag == "form") = false := by rfl) (hl : Attr.hasLocalCell attrs = false := by rfl) : Html.validIn ⟨.normal, false, false, inForm⟩ (el tag attrs kids) = true :=
  validIn_el (step_inForm inForm hnf hstep) (.inl hvoid) hv hl hk

abbrev mkSimpleCodec {α : Type} (parse : String → Option α) (render : {msg : Type} → String → (String → msg) → Html msg)
    (render_valid : ∀ {msg : Type} (inForm : Bool) (raw : String) (set : String → msg), Html.validIn ⟨.normal, false, false, inForm⟩ (render raw set) = true)
    (inForm : Bool := true) (wrapLabel : Bool := true) : Codec α :=
  { parse, render, valid := fun _ => True, dec := fun _ => inferInstance, inForm, wrapLabel, render_valid }

theorem step_input (inForm : Bool) : stepHtmlCtx ⟨.normal, false, false, inForm⟩ "input" = some ⟨.normal, false, false, inForm⟩ := step_inForm inForm rfl rfl

abbrev mkInputCodec {α : Type} (parse : String → Option α) (attrs : {msg : Type} → String → (String → msg) → List (Attr msg))
    (hv : ∀ {msg : Type} (raw : String) (set : String → msg), Attr.validList (attrs raw set) = true)
    (hl : ∀ {msg : Type} (raw : String) (set : String → msg), Attr.hasLocalCell (attrs raw set) = false := by intros; rfl) : Codec α :=
  mkSimpleCodec parse (fun raw set => el "input" (attrs raw set)) (fun inForm raw set => validIn_el (step_input inForm) (.inr rfl) (hv raw set) (hl raw set))

def text     : Codec String := mkInputCodec some (fun raw set => [value raw, onInput set]) (fun _ _ => av_cons (av_kv "value" _) (av_cons rfl))
def textarea : Codec String := mkSimpleCodec some (fun raw set => el "textarea" [value raw, onInput set]) (fun inForm _ _ => validIn_nf inForm rfl (av_cons (av_kv "value" _) (av_cons rfl)))
@[simp] theorem run_refine_text (p : String → Prop) [DecidablePred p] (f : Field (refine text p).valid) : (refine text p).run f.val = some f := run_field_of_parse _ _ f rfl
@[simp] theorem run_refine_textarea (p : String → Prop) [DecidablePred p] (f : Field (refine textarea p).valid) : (refine textarea p).run f.val = some f := run_field_of_parse _ _ f rfl
def nat      : Codec Nat    := mkInputCodec Qed.Str.parseNat? (fun raw set => [type' "number", attr "min" "0", value raw, onInput set]) (fun _ _ => av_cons (av_kv "type" _) (av_cons (av_kv "min" _) (av_cons (av_kv "value" _) (av_cons rfl))))
def int      : Codec Int    := mkInputCodec Qed.Str.parseInt? (fun raw set => [type' "number", value raw, onInput set]) (fun _ _ => av_cons (av_kv "type" _) (av_cons (av_kv "value" _) (av_cons rfl)))
def checkbox : Codec Bool   := mkInputCodec (fun s => some (s == "true")) (fun raw set => [type' "checkbox", checked (raw == "true"), onCheck (fun b => set (toString b))]) (fun _ _ => av_cons (av_kv "type" _) (av_cons rfl (av_cons rfl)))
def date      : Codec Date      := mkInputCodec Date.parse? (fun raw set => [type' "date", value raw, onInput set]) (fun _ _ => av_cons (av_kv "type" _) (av_cons (av_kv "value" _) (av_cons rfl)))
def timestamp : Codec Timestamp := mkInputCodec Timestamp.parse? (fun raw set => [type' "datetime-local", value raw, onInput set]) (fun _ _ => av_cons (av_kv "type" _) (av_cons (av_kv "value" _) (av_cons rfl)))

def select (options : List (String × String)) : Codec String :=
  mkSimpleCodec (fun s => if options.any (·.1 == s) then some s else none)
    (fun raw set => el "select" [value raw, onChange set] (options.map fun (v, lbl) => el "option" [value v] [lbl]))
    (fun inForm _ _ => validIn_nf inForm rfl (av_cons (av_kv "value" _) (av_cons rfl))
      (Html.validListIn_map_intro _ _ _ fun _ => validIn_el (next := ⟨.option, false, true, inForm⟩) rfl (.inl rfl) (av_cons (av_kv "value" _))))

def radios (group : String) (options : List (String × String)) : Codec String :=
  mkSimpleCodec (fun s => if options.any (·.1 == s) then some s else none)
    (fun raw set => el "div" [cls "qed-radios", role "radiogroup"] (options.map fun (v, lbl) => el "label" [] [el "input" [type' "radio", Qed.name group, value v, checked (raw == v), onChange set], lbl]))
    (fun inForm _ _ => validIn_nf (m := .normal) (p := false) (inter := false) inForm rfl (hv := av_cons rfl (av_cons (av_kv "role" _))) (hk := Html.validListIn_map_intro _ _ _ fun _ =>
      validIn_nf (m := .normal) (p := false) (inter := false) inForm rfl (hk := by
        simp only [Html.validListIn, Bool.and_true, Bool.and_eq_true]
        exact ⟨validIn_el (step_input inForm) (.inr rfl) (av_cons (av_kv "type" _) (av_cons (av_kv "name" _) (av_cons (av_kv "value" _) (av_cons rfl (av_cons rfl))))), rfl⟩))) (wrapLabel := false)

@[simp] theorem render_valid_simp {α msg : Type} (c : Codec α) (inForm : Bool) (raw : String) (set : String → msg) :
    Html.validIn ⟨.normal, false, false, inForm⟩ (c.render raw set) = true := c.render_valid inForm raw set

def appendRootAttrs {msg : Type} (extra : List (Attr msg)) : Html msg → Html msg
  | .element tag attrs kids => .element tag (attrs ++ extra) kids
  | other => other

private theorem appendRootAttrs_validIn {msg : Type} (ctx : HtmlCtx) (extra : List (Attr msg))
    (ha : Attr.validList extra = true) (hl : Attr.hasLocalCell extra = false) :
    ∀ (h : Html msg), Html.validIn ctx h = true → Html.validIn ctx (appendRootAttrs extra h) = true
  | .text _, hv => hv
  | .element _ _ _, hv => by
      simp only [appendRootAttrs, Html.validIn, Attr.validList_append, Attr.hasLocalCell_append, ha, hl, Bool.and_true, Bool.or_false] at hv ⊢
      exact hv

def withAriaInvalid {msg : Type} (bad : Bool) : Html msg → Html msg :=
  appendRootAttrs [attr "aria-invalid" (if bad then "true" else "false")]

theorem withAriaInvalid_validIn {msg : Type} (ctx : HtmlCtx) (bad : Bool) :
    ∀ (h : Html msg), Html.validIn ctx h = true → Html.validIn ctx (withAriaInvalid bad h) = true :=
  appendRootAttrs_validIn ctx [attr "aria-invalid" (if bad then "true" else "false")] (av_cons (av_kv "aria-invalid" _)) rfl

def fieldTouched (touched : Option String) (field : String) : Bool :=
  match touched with | none => false | some s => s == "*" || Str.contains s ("," ++ field ++ ",")

def touchField (touched : Option String) (field : String) : Option String :=
  if fieldTouched touched field then touched else some ((touched.getD ",") ++ field ++ ",")

def formFieldRow {msg : Type} (inForm wrapLabel bad : Bool) (fid fname label err : String) (onBlurMsg : msg) (ctrl : Html msg) : List (Html msg) :=
  if inForm then
    let errId := fid ++ "-err"
    let baseExtra := if bad then [attr "aria-invalid" "true", attr "aria-describedby" errId, onBlur onBlurMsg]
      else [attr "aria-invalid" "false", onBlur onBlurMsg]
    let ctrl' := appendRootAttrs (if wrapLabel then attr "id" fid :: name fname :: baseExtra else baseExtra) ctrl
    let errTail := if bad then [el "span" [cls "qed-error", attr "id" errId] [err]] else []
    let rowAttrs := [cls "qed-field", attr "data-invalid" (if bad then "true" else "false")]
    if wrapLabel then
      let lbl := el "label" [cls "qed-label", attr "for" fid] [label]
      let isChk := match ctrl with | .element "input" attrs _ => attrValue "type" attrs == some "checkbox" | _ => false
      [el "div" rowAttrs ((if isChk then [ctrl', lbl] else [lbl, ctrl']) ++ errTail)]
    else
      [el "fieldset" rowAttrs ([el "legend" [cls "qed-label"] [label], ctrl'] ++ errTail)]
  else []

@[simp] theorem formFieldRow_validListIn {msg : Type} (ctxInForm inForm wrapLabel bad : Bool)
    (fid fname label err : String) (onBlurMsg : msg) (ctrl : Html msg) (hctrl : Html.validIn ⟨.normal, false, false, ctxInForm⟩ ctrl = true) :
    Html.validListIn ⟨.normal, false, false, ctxInForm⟩ (formFieldRow inForm wrapLabel bad fid fname label err onBlurMsg ctrl) = true := by
  cases inForm with | false => rfl | true =>
    have hRowAttrs : Attr.validList (msg := msg) [cls "qed-field", attr "data-invalid" (if bad then "true" else "false")] = true := av_cons rfl (av_cons (av_kv "data-invalid" _))
    have hTail : Html.validListIn (msg := msg) ⟨.normal, false, false, ctxInForm⟩ (if bad then [el "span" [cls "qed-error", attr "id" (fid ++ "-err")] [err]] else []) = true := by
      cases bad with | false => rfl | true => simp only [ite_true, Html.validListIn, Bool.and_true]; exact validIn_nf ctxInForm rfl (hv := av_cons rfl (av_cons (av_kv "id" _)))
    have hBadV : Attr.validList (msg := msg) (if bad then [attr "aria-invalid" "true", attr "aria-describedby" (fid ++ "-err"), onBlur onBlurMsg] else [attr "aria-invalid" "false", onBlur onBlurMsg]) = true := by
      cases bad with
      | false => exact av_cons (av_kv "aria-invalid" _) (av_cons rfl)
      | true => exact av_cons (av_kv "aria-invalid" _) (av_cons (av_kv "aria-describedby" _) (av_cons rfl))
    have hBadL : Attr.hasLocalCell (msg := msg) (if bad then [attr "aria-invalid" "true", attr "aria-describedby" (fid ++ "-err"), onBlur onBlurMsg] else [attr "aria-invalid" "false", onBlur onBlurMsg]) = false := by cases bad <;> rfl
    cases wrapLabel with
    | true =>
      have hCtrl' := appendRootAttrs_validIn ⟨.normal, false, false, ctxInForm⟩
        (attr "id" fid :: name fname :: (if bad then [attr "aria-invalid" "true", attr "aria-describedby" (fid ++ "-err"), onBlur onBlurMsg] else [attr "aria-invalid" "false", onBlur onBlurMsg]))
        (av_cons (av_kv "id" fid) (av_cons (av_kv "name" fname) hBadV)) hBadL ctrl hctrl
      have hLbl : Html.validIn (msg := msg) ⟨.normal, false, false, ctxInForm⟩ (el "label" [cls "qed-label", attr "for" fid] [label]) = true :=
        validIn_nf ctxInForm rfl (hv := av_cons rfl (av_cons (av_kv "for" _)))
      simp only [formFieldRow, ite_true, Html.validListIn, Bool.and_true]
      exact validIn_nf (m := .normal) (p := false) (inter := false) ctxInForm rfl (hv := hRowAttrs) (hk := by
        rw [Html.validListIn_append, hTail]
        simp only [Bool.and_true, Html.validListIn_ite, Html.validListIn, hLbl, hCtrl', Bool.and_self, ite_self])
    | false =>
      have hCtrl' := appendRootAttrs_validIn ⟨.normal, false, false, ctxInForm⟩ _ hBadV hBadL ctrl hctrl
      have hLeg : Html.validIn (msg := msg) ⟨.normal, false, false, ctxInForm⟩ (el "legend" [cls "qed-label"] [label]) = true := validIn_nf ctxInForm rfl
      simp only [formFieldRow, Bool.false_eq_true, ↓reduceIte, Html.validListIn, Bool.and_true]
      exact validIn_nf (m := .normal) (p := false) (inter := false) ctxInForm rfl (hv := hRowAttrs) (hk := by
        rw [Html.validListIn_append, hTail]
        simp only [Bool.and_true, Html.validListIn, hLeg, hCtrl', Bool.and_self])

def formElem {msg : Type} (onSub : msg) (kids : List (Html msg)) : Html msg :=
  el "form" [cls "qed-form", attr "data-qed-form" "true", .flag "novalidate" true, onSubmit onSub] kids
theorem formElem_validIn {msg : Type} (onSub : msg) (kids : List (Html msg)) (hk : Html.validListIn ⟨.normal, false, false, true⟩ kids = true) :
    Html.validIn ⟨.normal, false, false, false⟩ (formElem onSub kids) = true :=
  validIn_el rfl (.inl rfl) (av_cons rfl (av_cons (av_kv "data-qed-form" _) (av_cons rfl (av_cons rfl)))) rfl hk
def renderFieldRow {α msg : Type} (c : Codec α) (raw : String) (parsedIsNone : Bool) (touched : Option String) (fid fname : String) (set : String → msg) (onBlurMsg : msg) : List (Html msg) :=
  formFieldRow c.inForm c.wrapLabel (fieldTouched touched fname && parsedIsNone) fid fname fname ("Please enter a valid " ++ fname) onBlurMsg (c.render raw set)
theorem renderFieldRowCons_validIn {α msg : Type} {ctxInForm : Bool} {c : Codec α} {raw : String} {parsedIsNone : Bool}
    {touched : Option String} {fid fname : String} {set : String → msg} {onBlurMsg : msg} {rest : List (Html msg)}
    (hrest : Html.validListIn ⟨.normal, false, false, ctxInForm⟩ rest = true) :
    Html.validListIn ⟨.normal, false, false, ctxInForm⟩ (c.renderFieldRow raw parsedIsNone touched fid fname set onBlurMsg ++ rest) = true := by
  rw [renderFieldRow, Html.validListIn_append, formFieldRow_validListIn ctxInForm _ _ _ _ _ _ _ _ _ (c.render_valid ctxInForm raw set), hrest]; rfl
def formInvErr {msg : Type} (showErr : Bool) : List (Html msg) :=
  if showErr then [el "div" [cls "qed-error", role "alert"] ["Please check the form values and try again."]] else []
theorem formInvErrCons_validIn {msg : Type} {ctxInForm : Bool} {showErr : Bool} {rest : List (Html msg)}
    (hrest : Html.validListIn ⟨.normal, false, false, ctxInForm⟩ rest = true) :
    Html.validListIn ⟨.normal, false, false, ctxInForm⟩ (formInvErr showErr ++ rest) = true := by
  cases showErr with | false => exact hrest | true => simp only [formInvErr, ite_true, List.cons_append, List.nil_append, Html.validListIn, hrest, Bool.and_true]; exact validIn_nf ctxInForm rfl (hv := av_cons rfl (av_cons (av_kv "role" _)))
def submitBtn {msg : Type} : Html msg := el "button" [cls "qed-submit", type' "submit"] "Submit"
theorem submitBtn_validIn {msg : Type} (inForm : Bool) : Html.validListIn ⟨.normal, false, false, inForm⟩ [submitBtn (msg := msg)] = true := by
  simp only [submitBtn, Html.validListIn, Bool.and_true]
  exact validIn_el (step_inForm inForm (tag := "button") rfl rfl) (.inl rfl) (av_cons rfl (av_cons (av_kv "type" _)))
def ofField {α : Type} (c : Codec α) (p : α → Prop) [DecidablePred p] : Codec (Field p) :=
  { c with parse := fun s => (c.parse s).bind (Field.parse? p), valid := fun _ => True, dec := fun _ => inferInstance }

end Codec

@[reducible] instance : DefaultCodec String := ⟨Codec.text⟩
@[inline] instance : Qed.Lang.QedMem Json Json := ⟨fun sub j => Qed.Json.contains j sub⟩
@[simp] theorem QedMem.mem_json (sub j : Json) : Qed.Lang.QedMem.mem sub j = Qed.Json.contains j sub := rfl
@[reducible] instance : DefaultCodec Nat    := ⟨Codec.nat⟩
@[reducible] instance : DefaultCodec Int    := ⟨Codec.int⟩
@[reducible] instance : DefaultCodec Bool   := ⟨Codec.checkbox⟩
@[reducible] instance : DefaultCodec Date      := ⟨Codec.date⟩
@[reducible] instance : DefaultCodec Timestamp := ⟨Codec.timestamp⟩
@[reducible] instance {α : Type} {p : α → Prop} [DefaultCodec α] [DecidablePred p] : DefaultCodec (Field p) := ⟨Codec.ofField DefaultCodec.codec p⟩
@[reducible] instance (priority := low) {α : Type} [ToJson α] [FromJson α] : DefaultCodec α :=
  ⟨{ parse := fun _ => none, render := fun _ _ => el "span" [] [], valid := fun _ => True,
     dec := fun _ => inferInstance, inForm := false, wrapLabel := true,
     render_valid := fun inForm _ _ => Codec.validIn_nf inForm rfl }⟩

/-! ## Pure Codec Bundles (`UnitEnumCodec`, `StructBeqCodec`) -/

structure UnitEnumCodec (α : Type) where
  (typeName : String) (toStr : α → String) (ofStr : String → Except String α) (rtStr : ∀ x : α, ofStr (toStr x) = .ok x)
  (toTag : α → Nat) (ofTag : Nat → Except String α) (rtTag : ∀ x : α, ofTag (toTag x) = .ok x)

namespace UnitEnumCodec
variable {α : Type} (c : UnitEnumCodec α)
@[reducible] def instToString : ToString α := ⟨c.toStr⟩
@[reducible] def instStringEnum : StringEnum α := ⟨c.toStr, c.ofStr⟩
@[reducible] def instRouteParam : RouteParam α := ⟨c.toStr, fun s => (c.ofStr s).toOption, fun x => by simp only [c.rtStr, Except.toOption]⟩
@[reducible] def instLawfulKey : LawfulKey α := @LawfulKey.ofRouteParam α c.instRouteParam
def toJson (x : α) : Json := .str (c.toStr x)
def fromJson : Json → Except String α | .str s => c.ofStr s | _ => .error s!"expected {c.typeName} string"
def encode (x : α) : String := Json.render (c.toJson x)
def decode (s : String) (maxDepth : Nat := 64) : Except String α := (Json.parse s maxDepth).bind c.fromJson
@[reducible] def instToJson : ToJson α := ⟨c.toJson⟩
@[reducible] def instFromJson : FromJson α := ⟨c.fromJson⟩
theorem instNonNullJson : @NonNullJson α c.instToJson := @NonNullJson.mk α c.instToJson (fun _ => nofun)
@[reducible] def instLawfulJson : LawfulJson α := @LawfulJson.mk α c.instToJson c.instFromJson 0 (fun _ => Nat.le_refl 0) c.rtStr
@[reducible] def instToProto : ToProto α := { toProtoVal := fun x => .varint (c.toTag x) }
@[reducible] def instFromProto : FromProto α := { fromProtoVal := fun | .varint n => c.ofTag n | _ => .error s!"protobuf: expected varint for {c.typeName}" }
@[reducible] def instLawfulProto : LawfulProto α := @LawfulProto.ofScalar α c.instToProto c.instFromProto c.rtTag (fun _ => rfl) (fun _ => rfl)
def encodeBytes (x : α) : Bytes := @Proto.encode α c.instToProto x
def decodeBytes (b : Bytes) : Except String α := @Proto.decode α c.instFromProto b
end UnitEnumCodec

structure StructBeqCodec (α : Type) where (beq : α → α → Bool) (eq_of_beq : ∀ {a b : α}, beq a b = true → a = b) (beq_rfl : ∀ {a : α}, beq a a = true)

namespace StructBeqCodec
variable {α : Type} (c : StructBeqCodec α)
@[reducible] def instBEq : BEq α := ⟨c.beq⟩
theorem instLawfulBEq : @LawfulBEq α c.instBEq := @LawfulBEq.mk α c.instBEq (@ReflBEq.mk α c.instBEq fun {a} => c.beq_rfl (a := a)) (fun h => c.eq_of_beq h)
@[reducible] def instDecidableEq : DecidableEq α := @decidableEqOfLawfulBEq α c.instBEq c.instLawfulBEq
end StructBeqCodec

theorem structMaxLeMax {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) : Nat.max a b ≤ Nat.max c d :=
  Nat.max_le.2 ⟨Nat.le_trans h1 (Nat.le_max_left c d), Nat.le_trans h2 (Nat.le_max_right c d)⟩
theorem exceptBind_eq {ε α β : Type} {a : Except ε α} {v : α} {k : α → Except ε β} {r : Except ε β} (ha : a = .ok v) (hk : k v = r) : (a >>= k) = r := by
  subst ha; exact hk
def ProtoPrefix (k : Nat) (fs tail : List (Nat × Qed.Proto.WireVal)) : Prop :=
  ∃ pre, fs = pre ++ tail ∧ Qed.Proto.AllTagsLe k pre
theorem protoPrefix_zero (fs : List (Nat × Qed.Proto.WireVal)) : ProtoPrefix 0 fs fs :=
  ⟨[], rfl, fun _ h => nomatch h⟩
theorem protoPrefix_step {α β : Type} [Qed.LawfulProtoField α] {k : Nat} (v : α)
    {fs tail : List (Nat × Qed.Proto.WireVal)} {cont : α → Except String β} {res : Except String β}
    (hpre : ProtoPrefix k fs (Qed.ToProtoField.encodeProtoField (k + 1) v ++ tail))
    (hgt : Qed.Proto.AllTagsGt (k + 1) tail)
    (hk : ProtoPrefix (k + 1) fs tail → cont v = res) :
    (Qed.FromProtoField.decodeProtoField (k + 1) fs >>= cont) = res := by
  rcases hpre with ⟨pre, heq, hle⟩
  exact exceptBind_eq (Qed.Proto.decodeProtoField_mid v heq hle hgt)
    (hk ⟨pre ++ Qed.ToProtoField.encodeProtoField (k + 1) v, Qed.Proto.split_step (k + 1) v heq, Qed.Proto.allTagsLe_append_step hle v⟩)
theorem protoPrefix_step_map {α γ β : Type} [Qed.LawfulProtoField α] {k : Nat} (v : α) (w : γ)
    {dec : Except String γ} {fs tail : List (Nat × Qed.Proto.WireVal)} {cont : γ → Except String β} {res : Except String β}
    (hpre : ProtoPrefix k fs (Qed.ToProtoField.encodeProtoField (k + 1) v ++ tail))
    (hgt : Qed.Proto.AllTagsGt (k + 1) tail)
    (hmap : Qed.FromProtoField.decodeProtoField (k + 1) fs = .ok v → dec = .ok w)
    (hk : ProtoPrefix (k + 1) fs tail → cont w = res) :
    (dec >>= cont) = res := by
  rcases hpre with ⟨pre, heq, hle⟩
  exact exceptBind_eq (hmap (Qed.Proto.decodeProtoField_mid v heq hle hgt))
    (hk ⟨pre ++ Qed.ToProtoField.encodeProtoField (k + 1) v, Qed.Proto.split_step (k + 1) v heq, Qed.Proto.allTagsLe_append_step hle v⟩)
theorem optionBind_pure_isSome_iff {α β : Type} (o : Option α) (f : α → β) : (o >>= fun a => pure (f a)).isSome = true ↔ o.isSome = true := by cases o <;> rfl
theorem optionBind_isSome_iff {α β : Type} (o : Option α) (f : α → Option β) {Q : Prop} (hf : ∀ a, (f a).isSome = true ↔ Q) :
    (o >>= f).isSome = true ↔ (o.isSome = true ∧ Q) := by cases o with | none => simp [bind, Option.bind] | some a => simpa [bind, Option.bind] using hf a

end Qed

end
