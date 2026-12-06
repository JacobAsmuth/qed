module
prelude
public import Qed.Prelude
public import Qed.View.Core
import Init.Data.String.Lemmas

@[expose] public section

namespace Qed

@[simp] theorem ite_bool_eq_true (c : Prop) [Decidable c] {α : Sort _} (a b : α) :
    (if (if c then true else false) = true then a else b) = (if c then a else b) := by
  by_cases hc : c <;> simp [hc]

namespace ValidLemmas

theorem not_isVoidTag_or (tag : String) (b : Bool) (h : isVoidTag tag = false) : (!isVoidTag tag || b) = true := by rw [h]; rfl
theorem attr_nonUrl {msg : Type} (k v : String) (h : isSafeAttrName k = true ∧ isUrlAttrName k = false) : (Attr.attr k v : Attr msg).valid = true := by simp [Attr.valid, Attr.validKeyValue, h.1, h.2]
theorem signalAttr_nonUrl {msg : Type} (n k v : String) (h : isSafeAttrName k = true ∧ isUrlAttrName k = false) : (Attr.signalAttr n k v : Attr msg).valid = true := by simp [Attr.valid, Attr.validKeyValue, h.1, h.2]
theorem flag_safe {msg : Type} (k : String) (p : Bool) (h : isSafeAttrName k = true) : (Attr.flag k p : Attr msg).valid = true := h
theorem on_safe {msg : Type} (e : String) (m : msg) (h : isSafeAttrName e = true) : (Attr.on e m).valid = true := h
theorem signalOn_safe {msg : Type} (n e : String) (m : msg) (h : isSafeAttrName e = true) : (Attr.signalOn n e m).valid = true := h
theorem onValue_safe {msg : Type} (e : String) (f : String → msg) (h : isSafeAttrName e = true) : (Attr.onValue e f).valid = true := h
theorem valid_attr_nonUrl {msg α : Type} [ToAttrVal α] (k : String) (v : α) (h : isSafeAttrName k = true ∧ isUrlAttrName k = false) : (Qed.attr k v : Attr msg).valid = true := ToAttrVal.valid_toAttr k v h.1 h.2
theorem valid_toStyleAttr_string {msg : Type} (s : String) : (Qed.toStyleAttr (msg := msg) s).valid = true := by
  unfold Qed.toStyleAttr ToStyleAttr.toStyleAttr instToStyleAttrString; dsimp only; split <;> first | rfl | exact attr_nonUrl "style" s ⟨isSafeAttrName_of_bytes "style" rfl, rfl⟩
theorem valid_toStyleAttr_optStyle {msg : Type} (o : Option Style) : (Qed.toStyleAttr (msg := msg) o).valid = true := by cases o <;> rfl
theorem valid_toStyleAttr_optString {msg : Type} (o : Option String) : (Qed.toStyleAttr (msg := msg) o).valid = true := by
  cases o with | none => rfl | some s => exact valid_toStyleAttr_string s
theorem isLocalCell_toStyleAttr_string {msg : Type} (s : String) : (Qed.toStyleAttr (msg := msg) s).isLocalCell = false := by
  unfold Qed.toStyleAttr ToStyleAttr.toStyleAttr instToStyleAttrString; dsimp only; split <;> rfl
theorem isLocalCell_toStyleAttr_optStyle {msg : Type} (o : Option Style) : (Qed.toStyleAttr (msg := msg) o).isLocalCell = false := by cases o <;> rfl
theorem isLocalCell_toStyleAttr_optString {msg : Type} (o : Option String) : (Qed.toStyleAttr (msg := msg) o).isLocalCell = false := by
  cases o with | none => rfl | some s => exact isLocalCell_toStyleAttr_string s

private theorem dite_eq_intro {α β : Type} (f : α → β) (v : β) (c : Prop) [Decidable c]
    (a : c → α) (b : ¬c → α) (ha : ∀ h, f (a h) = v) (hb : ∀ h, f (b h) = v) : f (dite c a b) = v := by by_cases h : c <;> simp [h, ha, hb]
theorem attr_valid_dite_intro {msg : Type} (c : Prop) [Decidable c] (a : c → Attr msg) (b : ¬c → Attr msg)
    (ha : ∀ h, (a h).valid = true) (hb : ∀ h, (b h).valid = true) : (dite c a b).valid = true := dite_eq_intro Attr.valid true c a b ha hb
theorem attr_isLocalCell_dite_eq_false {msg : Type} (c : Prop) [Decidable c] (a : c → Attr msg) (b : ¬c → Attr msg)
    (ha : ∀ h, (a h).isLocalCell = false) (hb : ∀ h, (b h).isLocalCell = false) : (dite c a b).isLocalCell = false := dite_eq_intro Attr.isLocalCell false c a b ha hb
theorem validListIn_dite_intro {msg : Type} (ctx : HtmlCtx) (c : Prop) [Decidable c] (a : c → List (Html msg)) (b : ¬c → List (Html msg))
    (ha : ∀ h, Html.validListIn ctx (a h) = true) (hb : ∀ h, Html.validListIn ctx (b h) = true) : Html.validListIn ctx (dite c a b) = true := dite_eq_intro (Html.validListIn ctx) true c a b ha hb

private theorem mk_nv (t : String) (h : isVoidTagFast t = false) : isVoidTag t = false := congrFun isVoidTag_eq_fast t ▸ h
private theorem bool_guard_false : ∀ {x req bad : Bool}, (x && !req) = false → (!req || !bad) = true → (x && bad) = false
  | false, _, _, _, _ | true, _, false, _, _ => rfl | true, true, true, _, h | true, false, true, h, _ => nomatch h
private theorem eq_false_of_sz_ne {t s : String} (h : (t.utf8ByteSize == s.utf8ByteSize) = false) : (t == s) = false := beq_eq_false_iff_ne.2 fun heq => by subst heq; simp at h
def tagEqSz (n : Nat) (s t : String) : Bool := t.utf8ByteSize == n && t == s
private theorem tagEqSz_eq (n : Nat) (s : String) (hn : s.utf8ByteSize = n) (t : String) : tagEqSz n s t = (t == s) := by
  unfold tagEqSz; cases hsz : (t.utf8ByteSize == n)
  · rw [Bool.false_and, eq_false_of_sz_ne (hn ▸ hsz)]
  · rfl

def normalStepTagOk (t : String) (m2 : TagMode) (reqNoCloseP reqNonInter wantHead wantInter : Bool) : Bool :=
  isSafeTagBytes t && !isForbiddenTag t && !isContextOnlyTag t &&
  !(tagEqSz 3 "svg" t || isStyleTag t || tagEqSz 2 "dl" t || tagEqSz 4 "form" t) &&
  (!reqNoCloseP || !closesPTag t) && (!reqNonInter || !(isInteractiveTag t || tagEqSz 5 "label" t)) &&
  if m2 == .normal then
    !(tagEqSz 8 "textarea" t || tagEqSz 6 "select" t || tagEqSz 2 "ul" t || tagEqSz 2 "ol" t || tagEqSz 5 "table" t) &&
    ((tagEqSz 1 "p" t || isHeadingTag t) == wantHead) &&
    ((tagEqSz 1 "a" t || tagEqSz 6 "button" t || tagEqSz 7 "summary" t) == wantInter)
  else
    !wantHead &&
    (if tagEqSz 8 "textarea" t then m2 == .textarea && wantInter
     else if tagEqSz 6 "select" t then m2 == .select && wantInter
     else if tagEqSz 2 "ul" t || tagEqSz 2 "ol" t then m2 == .ulOl && !wantInter
     else if tagEqSz 5 "table" t then m2 == .table && !wantInter else false)

private theorem mk_normalStep (t : String) (m2 : TagMode) (reqNoCloseP reqNonInter wantHead wantInter : Bool)
    (h : normalStepTagOk t m2 reqNoCloseP reqNonInter wantHead wantInter = true)
    (p i f p' i' : Bool) (hp : (p && !reqNoCloseP) = false) (hi : (i && !reqNonInter) = false)
    (hp' : (p || wantHead) = p') (hi' : (i || wantInter) = i') :
    stepHtmlCtx { mode := .normal, inP := p, interactive := i, inForm := f } t = some { mode := m2, inP := p', interactive := i', inForm := f } := by
  simp only [normalStepTagOk, tagEqSz_eq 3 "svg" rfl, tagEqSz_eq 2 "dl" rfl, tagEqSz_eq 4 "form" rfl,
    tagEqSz_eq 5 "label" rfl, tagEqSz_eq 8 "textarea" rfl, tagEqSz_eq 6 "select" rfl, tagEqSz_eq 2 "ul" rfl, tagEqSz_eq 2 "ol" rfl,
    tagEqSz_eq 5 "table" rfl, tagEqSz_eq 1 "p" rfl, tagEqSz_eq 1 "a" rfl, tagEqSz_eq 6 "button" rfl,
    tagEqSz_eq 7 "summary" rfl, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hsB, hfb⟩, hc⟩, hsp⟩, hcp⟩, hni⟩, hm⟩
  have hs := isSafeTagName_of_bytes t hsB
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hfb hc hsp; rcases hsp with ⟨⟨⟨hsvg, hsty⟩, hdl⟩, hfrm⟩
  have hp0 : (p && closesPTag t) = false := bool_guard_false hp hcp
  have hi0 : (i && (isInteractiveTag t || t == "label")) = false := bool_guard_false hi hni
  simp only [stepHtmlCtx, hs, hfb, hc, hp0, hfrm, Bool.or_false, hi0, hsvg, hsty, hdl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split at hm
  · rename_i hmN; cases beq_iff_eq.1 hmN
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_iff_eq] at hm
    rcases hm with ⟨⟨⟨⟨⟨⟨hta, hsel⟩, hul⟩, hol⟩, htbl⟩, hhd⟩, hint⟩
    have hP : (p || t == "p" || isHeadingTag t) = p' := by rw [Bool.or_assoc, hhd, hp']
    have hI : (i || t == "a" || t == "button" || t == "summary") = i' := by simp only [Bool.or_assoc] at hint ⊢; rw [hint, hi']
    simp only [hta, hsel, hul, hol, htbl, hP, hI, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm; rcases hm with ⟨rfl, hstep⟩; simp only [Bool.or_false] at hp'; subst hp'
    repeat (split at hstep <;> first
      | (simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hstep; rcases hstep with ⟨rfl, rfl⟩
         simp only [*, Bool.or_true, Bool.or_false, ↓reduceIte] at hi' ⊢; subst hi'; rfl)
      | simp only [*, ↓reduceIte])
    cases hstep

private theorem mk_modeStep (m1 m2 : TagMode) (tag : String) (resetP : Bool)
    (hsB : isSafeTagBytes tag = true) (hf : isForbiddenTag tag = false)
    (hstep : (match m1 with
      | .ulOl => if tag == "li" then some (TagMode.normal, true) else none
      | .table => if tag == "caption" then some (TagMode.normal, true) else if tag == "colgroup" then some (TagMode.colgroup, true)
                  else if tag == "thead" || tag == "tbody" || tag == "tfoot" then some (TagMode.tableSection, true) else none
      | .tableSection => if tag == "tr" then some (TagMode.tableRow, true) else none
      | .tableRow => if tag == "td" || tag == "th" then some (TagMode.normal, true) else none
      | .select => if tag == "option" then some (TagMode.option, false) else none | _ => none) = some (m2, resetP)) (p i f : Bool) :
    stepHtmlCtx { mode := m1, inP := p, interactive := i, inForm := f } tag = some { mode := m2, inP := if resetP then false else p, interactive := i, inForm := f } := by
  have hs := isSafeTagName_of_bytes tag hsB
  cases m1 with
  | ulOl | tableSection | tableRow | select | table =>
      simp only [stepHtmlCtx, hs, hf, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      repeat (split at hstep <;> first | (simp only [*, ↓reduceIte]; cases hstep; rfl) | simp only [*])
      cases hstep
  | _ => cases hstep

local syntax "qedGenSnu " ("(" ident "," str ")")* : command
local syntax "qedGenSa " ("(" ident "," str ")")* : command
local syntax "qedGenNv " ("(" ident "," str ")")* : command
local syntax "qedGenStepP " term:max term:max ("(" ident "," str ")")* : command
local syntax "qedGenStepPI " ("(" ident "," str ")")* : command
local syntax "qedGenStepI " term:max term:max ("(" ident "," str ")")* : command
local syntax "qedGenStepM " ident str term:max term:max term:max : command

local macro_rules
  | `(qedGenSnu) => `(section end)
  | `(qedGenSnu ($id:ident, $s:str) $[($ids:ident, $ss:str)]*) =>
      `(theorem $id : isSafeAttrName $s = true ∧ isUrlAttrName $s = false := ⟨isSafeAttrName_of_bytes $s rfl, rfl⟩
        qedGenSnu $[($ids, $ss)]*)
  | `(qedGenSa) => `(section end)
  | `(qedGenSa ($id:ident, $s:str) $[($ids:ident, $ss:str)]*) =>
      `(theorem $id : isSafeAttrName $s = true := isSafeAttrName_of_bytes $s rfl
        qedGenSa $[($ids, $ss)]*)
  | `(qedGenNv) => `(section end)
  | `(qedGenNv ($id:ident, $s:str) $[($ids:ident, $ss:str)]*) =>
      `(theorem $id : isVoidTag $s = false := mk_nv $s rfl
        qedGenNv $[($ids, $ss)]*)
  | `(qedGenStepP $_ $_) => `(section end)
  | `(qedGenStepP $m2 $wh ($id:ident, $s:str) $[($ids:ident, $ss:str)]*) =>
      `(theorem $id (i f : Bool) : stepHtmlCtx { mode := .normal, inP := false, interactive := i, inForm := f } $s =
            some { mode := $m2, inP := $wh, interactive := i, inForm := f } :=
          mk_normalStep $s $m2 false true $wh false rfl false i f $wh i rfl (Bool.and_false i) rfl (Bool.or_false i)
        qedGenStepP $m2 $wh $[($ids, $ss)]*)
  | `(qedGenStepPI) => `(section end)
  | `(qedGenStepPI ($id:ident, $s:str) $[($ids:ident, $ss:str)]*) =>
      `(theorem $id (p i f : Bool) : stepHtmlCtx { mode := .normal, inP := p, interactive := i, inForm := f } $s =
            some { mode := .normal, inP := p, interactive := i, inForm := f } :=
          mk_normalStep $s .normal true true false false rfl p i f p i (Bool.and_false p) (Bool.and_false i) (Bool.or_false p) (Bool.or_false i)
        qedGenStepPI $[($ids, $ss)]*)
  | `(qedGenStepI $_ $_) => `(section end)
  | `(qedGenStepI $m2 $wi ($id:ident, $s:str) $[($ids:ident, $ss:str)]*) =>
      `(theorem $id (p f : Bool) : stepHtmlCtx { mode := .normal, inP := p, interactive := false, inForm := f } $s =
            some { mode := $m2, inP := p, interactive := $wi, inForm := f } :=
          mk_normalStep $s $m2 true false false $wi rfl p false f p $wi (Bool.and_false p) rfl (Bool.or_false p) rfl
        qedGenStepI $m2 $wi $[($ids, $ss)]*)
  | `(qedGenStepM $id:ident $s:str $m1 $m2 $rst) =>
      `(theorem $id (p i f : Bool) : stepHtmlCtx { mode := $m1, inP := p, interactive := i, inForm := f } $s =
            some { mode := $m2, inP := if $rst then false else p, interactive := i, inForm := f } :=
          mk_modeStep $m1 $m2 $s $rst rfl rfl rfl p i f)

qedGenSnu (snu_dataTestid, "data-testid") (snu_dataQedLink, "data-qed-link") (snu_dataInvalid, "data-invalid")
  (snu_value, "value") (snu_placeholder, "placeholder") (snu_name, "name") (snu_alt, "alt") (snu_title, "title")
  (snu_style, "style") (snu_type, "type") (snu_class, "class") (snu_id, "id") (snu_for, "for") (snu_role, "role")
  (snu_ariaLabel, "aria-label") (snu_ariaLabelledby, "aria-labelledby") (snu_ariaInvalid, "aria-invalid")
  (snu_ariaLive, "aria-live") (snu_ariaBusy, "aria-busy") (snu_ariaChecked, "aria-checked")
  (snu_ariaHidden, "aria-hidden") (snu_ariaDescribedby, "aria-describedby") (snu_ariaModal, "aria-modal")
  (snu_ariaSelected, "aria-selected") (snu_ariaExpanded, "aria-expanded") (snu_ariaCurrent, "aria-current")
  (snu_ariaHaspopup, "aria-haspopup") (snu_ariaControls, "aria-controls") (snu_rows, "rows") (snu_cols, "cols")
  (snu_min, "min") (snu_max, "max") (snu_step, "step") (snu_tabindex, "tabindex") (snu_target, "target")
  (snu_rel, "rel") (snu_accept, "accept") (snu_autocomplete, "autocomplete")
  (snu_popover, "popover") (snu_closedby, "closedby") (snu_inputmode, "inputmode") (snu_enterkeyhint, "enterkeyhint")
  (snu_autocorrect, "autocorrect") (snu_autocapitalize, "autocapitalize") (snu_spellcheck, "spellcheck")
  (snu_dataQedModal, "data-qed-modal") (snu_dataQedPopoverOpen, "data-qed-popover-open") (snu_dataQedToasts, "data-qed-toasts")
qedGenSa (sa_click, "click") (sa_input, "input") (sa_change, "change") (sa_keydown, "keydown") (sa_keyup, "keyup")
  (sa_escape, "escape") (sa_submit, "submit") (sa_blur, "blur") (sa_focus, "focus") (sa_dblclick, "dblclick")
  (sa_mousedown, "mousedown") (sa_mouseup, "mouseup") (sa_mouseover, "mouseover") (sa_mouseout, "mouseout")
  (sa_mouseenter, "mouseenter") (sa_mouseleave, "mouseleave") (sa_pointerover, "pointerover") (sa_pointerout, "pointerout")
  (sa_pointerenter, "pointerenter") (sa_pointerleave, "pointerleave") (sa_disabled, "disabled") (sa_required, "required")
  (sa_checked, "checked") (sa_readonly, "readonly") (sa_selected, "selected") (sa_multiple, "multiple") (sa_hidden, "hidden")
  (sa_close, "close") (sa_cancel, "cancel") (sa_toggle, "toggle") (sa_open, "open") (sa_switch, "switch") (sa_novalidate, "novalidate")
qedGenNv (nv_div, "div") (nv_span, "span") (nv_p, "p") (nv_a, "a") (nv_button, "button") (nv_form, "form") (nv_label, "label")
  (nv_ul, "ul") (nv_ol, "ol") (nv_li, "li") (nv_h1, "h1") (nv_h2, "h2") (nv_h3, "h3") (nv_h4, "h4") (nv_h5, "h5") (nv_h6, "h6")
  (nv_section, "section") (nv_article, "article") (nv_aside, "aside") (nv_header, "header") (nv_footer, "footer") (nv_main, "main")
  (nv_nav, "nav") (nv_blockquote, "blockquote") (nv_pre, "pre") (nv_code, "code") (nv_strong, "strong") (nv_em, "em")
  (nv_small, "small") (nv_b, "b") (nv_i, "i") (nv_u, "u") (nv_s, "s") (nv_mark, "mark") (nv_time, "time") (nv_kbd, "kbd")
  (nv_table, "table") (nv_thead, "thead") (nv_tbody, "tbody") (nv_tr, "tr") (nv_td, "td") (nv_th, "th") (nv_select, "select")
  (nv_option, "option") (nv_textarea, "textarea") (nv_fieldset, "fieldset") (nv_legend, "legend") (nv_figure, "figure")
  (nv_figcaption, "figcaption") (nv_summary, "summary") (nv_dialog, "dialog") (nv_details, "details") (nv_progress, "progress")
qedGenStepP .normal false (step_div, "div") (step_section, "section") (step_article, "article") (step_aside, "aside")
  (step_header, "header") (step_footer, "footer") (step_main, "main") (step_nav, "nav") (step_blockquote, "blockquote")
  (step_pre, "pre") (step_fieldset, "fieldset") (step_figure, "figure") (step_figcaption, "figcaption") (step_hr, "hr")
qedGenStepP .normal true (step_p, "p") (step_h1, "h1") (step_h2, "h2") (step_h3, "h3") (step_h4, "h4") (step_h5, "h5") (step_h6, "h6")
qedGenStepP .ulOl false (step_ul, "ul") (step_ol, "ol")
qedGenStepP .table false (step_table, "table")
qedGenStepPI (step_span, "span") (step_strong, "strong") (step_em, "em") (step_code, "code") (step_small, "small")
  (step_b, "b") (step_i, "i") (step_u, "u") (step_s, "s") (step_mark, "mark") (step_time, "time") (step_kbd, "kbd")
  (step_img, "img") (step_br, "br") (step_legend, "legend") (step_dialog, "dialog") (step_progress, "progress")
qedGenStepI .normal true (step_button, "button") (step_a, "a") (step_summary, "summary")
qedGenStepI .normal false (step_input, "input") (step_label, "label")
qedGenStepI .textarea true (step_textarea, "textarea")
qedGenStepI .select true (step_select, "select")
qedGenStepM step_li "li" .ulOl .normal true
qedGenStepM step_thead "thead" .table .tableSection true
qedGenStepM step_tbody "tbody" .table .tableSection true
qedGenStepM step_tr "tr" .tableSection .tableRow true
qedGenStepM step_td "td" .tableRow .normal true
qedGenStepM step_th "th" .tableRow .normal true
qedGenStepM step_option "option" .select .option false

theorem valid_value {msg α : Type} [ToString α] (v : α) : (Qed.value v : Attr msg).valid = true := attr_nonUrl "value" (toString v) snu_value
theorem valid_onCheck {msg : Type} (f : Bool → msg) : (Qed.onCheck f).valid = true := sa_change
theorem valid_vOnCheck {σ msg : Type} (s : σ) (f : σ → Bool → msg) : (VAttr.eval s (V.onCheck' f)).valid = true := sa_change
theorem step_form : stepHtmlCtx { mode := .normal, inP := false, interactive := false, inForm := false } "form" =
    some { mode := .normal, inP := false, interactive := false, inForm := true } := rfl
theorem step_details (f : Bool) : stepHtmlCtx { mode := .normal, inP := false, interactive := false, inForm := f } "details" =
    some { mode := .normal, inP := false, interactive := false, inForm := f } := mk_normalStep "details" .normal false false false false rfl false false f false false rfl rfl rfl rfl

end ValidLemmas
end Qed

end
