module
prelude
public import Qed.Prelude
public import Qed.Style.Core
public import Qed.View.Core
import Init.Data.String.Lemmas

@[expose] public section

namespace Qed
section
variable {msg : Type}

def attrClasses : List (Attr msg) → List String
  | [] => [] | .cls c :: r => c :: attrClasses r
  | .attr k c :: r | .signalAttr _ k c :: r => if k == "class" then c :: attrClasses r else attrClasses r
  | _ :: r => attrClasses r

abbrev attrTestId : List (Attr msg) → Option String := attrValue "data-testid"

mutual
def everyElement (p : String → List (Attr msg) → Bool) : Html msg → Bool
  | .text _ => true | .element t a k => p t a && everyElementL p k
def everyElementL (p : String → List (Attr msg) → Bool) : List (Html msg) → Bool
  | [] => true | h :: t => everyElement p h && everyElementL p t
end

private theorem everyElement_eq_fold (p : String → List (Attr msg) → Bool) (h : Html msg) :
    everyElement p h = Html.fold (fun _ => true) (fun t a _ r => p t a && r) true (· && ·) h :=
  Html.fold_eq_node (everyElement p) (everyElementL p) _ _ _ _ (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ _ => rfl) h

private theorem everyElementL_eq_fold (p : String → List (Attr msg) → Bool) (cs : List (Html msg)) :
    everyElementL p cs = Html.foldList (fun _ => true) (fun t a _ r => p t a && r) true (· && ·) cs :=
  Html.fold_eq_list (everyElement p) (everyElementL p) _ _ _ _ (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ _ => rfl) cs

abbrev countStyles (styles : List Style) (cs : List String) : Nat := (cs.filter fun c => (styles.map (·.className)).contains c).length
abbrev matchTestId (id : String) (p : List String → Bool) : Html msg → Bool := everyElement fun _ a => !(attrTestId a == some id) || p (attrClasses a)
abbrev matchTag (tag : String) (p : List String → Bool) : Html msg → Bool := everyElement fun t a => !(t == tag) || p (attrClasses a)

def hasTestId (id : String) (h : Html msg) : Bool := !everyElement (fun _ a => !(attrTestId a == some id)) h
def hasTag (tag : String) (h : Html msg) : Bool := !everyElement (fun t _ => !(t == tag)) h
def hasOneClass (styles : List Style) (a : List (Attr msg)) : Bool := countStyles styles (attrClasses a) == 1
def testIdHasOneOf (id : String) (styles : List Style) : Html msg → Bool := matchTestId id (countStyles styles · == 1)
def tagHasOneOf (tag : String) (styles : List Style) : Html msg → Bool := matchTag tag (countStyles styles · == 1)
def testIdHas (id : String) (s : Style) (h : Html msg) : Bool := hasTestId id h && matchTestId id (·.contains s.className) h
def testIdHasOnly (id : String) (chosen excluded : Style) (h : Html msg) : Bool := testIdHas id chosen h && testIdHasOneOf id [chosen, excluded] h
def testIdLacks (id : String) (s : Style) : Html msg → Bool := matchTestId id (!·.contains s.className)
def tagLacks (tag : String) (s : Style) : Html msg → Bool := matchTag tag (!·.contains s.className)
def testIdHasAll (id : String) (styles : List Style) (h : Html msg) : Bool := hasTestId id h && matchTestId id (fun cs => styles.all fun s => cs.contains s.className) h
def tagHas (tag : String) (s : Style) (h : Html msg) : Bool := hasTag tag h && matchTag tag (·.contains s.className) h
def noConflictingStyles (styles : List Style) : Html msg → Bool := everyElement fun _ a => countStyles styles (attrClasses a) ≤ 1
def both (p q : Html msg → Bool) : Html msg → Bool := fun h => p h && q h
def either (p q : Html msg → Bool) : Html msg → Bool := fun h => p h || q h
def exactlyOne (idA idB : String) (on off : Style) : Html msg → Bool :=
  either (both (testIdHasOnly idA on off) (testIdHasOnly idB off on)) (both (testIdHasOnly idA off on) (testIdHasOnly idB on off))
def allTestIdsOff : List String → Style → Style → Html msg → Bool
  | [], _, _, _ => true | r :: rs, on, off, h => testIdHasOnly r off on h && allTestIdsOff rs on off h
def exactlyOneOf (ids : List String) (on off : Style) (h : Html msg) : Bool :=
  let rec go (before : List String) : List String → Bool
    | [] => false | r :: rs => (allTestIdsOff before on off h && testIdHasOnly r on off h && allTestIdsOff rs on off h) || go (r :: before) rs
  go [] ids

theorem attrClasses_map {α β} (f : α → β) : ∀ (a : List (Attr α)), attrClasses (a.map (Attr.map f)) = attrClasses a
  | [] => rfl
  | x :: xs => by
      cases x with
      | attr k _ | signalAttr _ k _ => by_cases hk : (k == "class") <;> simp [Attr.map, attrClasses, hk, attrClasses_map f xs]
      | _ => simp [attrClasses, Attr.map, attrClasses_map f xs]

theorem attrTestId_map {α β} (f : α → β) (a : List (Attr α)) : attrTestId (a.map (Attr.map f)) = attrTestId a := attrValue_map "data-testid" f a

theorem everyElement_map {α β} (f : α → β) {pα : String → List (Attr α) → Bool} {pβ : String → List (Attr β) → Bool}
    (hp : ∀ t a, pβ t (a.map (Attr.map f)) = pα t a) (h : Html α) : everyElement pβ (h.map f) = everyElement pα h := by
  rw [everyElement_eq_fold, everyElement_eq_fold]; exact Html.fold_map f _ _ _ true (· && ·) (fun t a _ _ => by simp [hp]) h

theorem everyElementL_mapList {α β} (p) (g : β → Html α) (l : List β) :
    everyElementL p (l.map g) = true ↔ ∀ x ∈ l, everyElement p (g x) = true := by
  simp only [everyElementL_eq_fold, everyElement_eq_fold]; exact Html.foldList_all_mapList _ _ g l

theorem everyElementL_mapList_of {α β} {p} {g : β → Html α} {l : List β} (h : ∀ x ∈ l, everyElement p (g x) = true) :
    everyElementL p (l.map g) = true := (everyElementL_mapList p g l).2 h

@[simp] theorem testIdLacks_map {α β} (f : α → β) (r s) (h : Html α) : testIdLacks r s (h.map f) = testIdLacks r s h :=
  everyElement_map f (fun _ _ => by simp [attrClasses_map]) h
@[simp] theorem tagLacks_map {α β} (f : α → β) (tag s) (h : Html α) : tagLacks tag s (h.map f) = tagLacks tag s h :=
  everyElement_map f (fun _ _ => by simp [attrClasses_map]) h

theorem everyElement_through_map {α β} (f : α → β) {Pα : String → List (Attr α) → Bool} {Pβ : String → List (Attr β) → Bool}
    (h : Html α) (hP : ∀ t a, Pβ t (a.map (Attr.map f)) = Pα t a) (hc : everyElement Pα h = true) :
    everyElement Pβ (h.map f) = true := (everyElement_map f hP h).trans hc

@[simp] theorem attrClasses_canonical : ∀ (a : List (Attr msg)), attrClasses (a.filterMap Attr.canonical) = attrClasses a
  | [] => rfl
  | x :: xs => by
      cases x with
      | attr k _ | signalAttr _ k _ => by_cases hk : (k == "class") <;> simp [Attr.canonical, attrClasses, hk, attrClasses_canonical xs]
      | _ => simp [List.filterMap_cons, Attr.canonical, attrClasses, attrClasses_canonical xs]

@[simp] theorem attrTestId_canonical (a : List (Attr msg)) : attrTestId (a.filterMap Attr.canonical) = attrTestId a := attrValue_canonical "data-testid" (by decide) a

private theorem attrClasses_of_onlySignalBind : ∀ a : List (Attr msg), onlySignalBind a = true → attrClasses a = []
  | [.signalBind _], _ => rfl | .key _ :: rest, h => attrClasses_of_onlySignalBind rest h

theorem everyElement_canonical {p : String → List (Attr msg) → Bool}
    (hcanonical : ∀ t a, p t (a.filterMap Attr.canonical) = p t a) (hspan : ∀ a, onlySignalBind a = true → p "span" a = true)
    (h : Html msg) : everyElement p (Html.canonical h) = everyElement p h := by
  rw [everyElement_eq_fold, everyElement_eq_fold]
  exact Html.fold_canonical _ _ true (· && ·) (fun a _ _ ha => by simp [hspan a ha]) (fun t a _ _ => by simp [hcanonical t a]) h

private theorem everyElement_attr_canonical (p : String → Option String → List String → Bool) (hspan : p "span" none [] = true) (h : Html msg) :
    everyElement (fun t a => p t (attrTestId a) (attrClasses a)) (Html.canonical h) = everyElement (fun t a => p t (attrTestId a) (attrClasses a)) h :=
  everyElement_canonical (fun _ _ => by simp)
    (fun a ha => by rw [show attrTestId a = none from attrValue_of_onlySignalBind "data-testid" a ha, attrClasses_of_onlySignalBind a ha, hspan]) h

private theorem matchTestId_canonical (r : String) (p : List String → Bool) (h : Html msg) : matchTestId r p (Html.canonical h) = matchTestId r p h :=
  everyElement_attr_canonical (fun _ tid cs => !(tid == some r) || p cs) rfl h
private theorem matchTag_canonical (tag : String) (p : List String → Bool) (h : Html msg) (hspan : (!("span" == tag) || p []) = true) :
    matchTag tag p (Html.canonical h) = matchTag tag p h :=
  everyElement_attr_canonical (fun t _ cs => !(t == tag) || p cs) hspan h

private theorem not_span_beq {tag : String} (ht : tag ≠ "span") : (!("span" == tag)) = true := congrArg Bool.not (beq_false_of_ne ht.symm)
private theorem not_span_beq_or {tag : String} (ht : tag ≠ "span") (b : Bool) : (!("span" == tag) || b) = true := (congrArg (· || b) (not_span_beq ht)).trans (Bool.true_or b)
private theorem and_congr_eq {a₁ a₂ b₁ b₂ : Bool} (ha : a₁ = a₂) (hb : b₁ = b₂) : (a₁ && b₁) = (a₂ && b₂) := ha ▸ hb ▸ rfl

@[simp] theorem hasTestId_canonical (r : String) (h : Html msg) : hasTestId r (Html.canonical h) = hasTestId r h := congrArg Bool.not (everyElement_attr_canonical (fun _ tid _ => !(tid == some r)) rfl h)
theorem hasTag_canonical (tag : String) (h : Html msg) (ht : tag ≠ "span") : hasTag tag (Html.canonical h) = hasTag tag h := congrArg Bool.not (everyElement_attr_canonical (fun t _ _ => !(t == tag)) (not_span_beq ht) h)
@[simp] theorem testIdHasOneOf_canonical (r : String) (styles : List Style) (h : Html msg) : testIdHasOneOf r styles (Html.canonical h) = testIdHasOneOf r styles h := matchTestId_canonical r (countStyles styles · == 1) h
@[simp] theorem testIdLacks_canonical (r : String) (s : Style) (h : Html msg) : testIdLacks r s (Html.canonical h) = testIdLacks r s h := matchTestId_canonical r (!·.contains s.className) h
@[simp] theorem tagLacks_canonical (tag : String) (s : Style) (h : Html msg) : tagLacks tag s (Html.canonical h) = tagLacks tag s h := matchTag_canonical tag (!·.contains s.className) h (Bool.or_true _)
@[simp] theorem testIdHasAll_canonical (r : String) (styles : List Style) (h : Html msg) : testIdHasAll r styles (Html.canonical h) = testIdHasAll r styles h := and_congr_eq (hasTestId_canonical r h) (matchTestId_canonical r _ h)
theorem tagHas_canonical (tag : String) (s : Style) (h : Html msg) (ht : tag ≠ "span") : tagHas tag s (Html.canonical h) = tagHas tag s h := and_congr_eq (hasTag_canonical tag h ht) (matchTag_canonical tag _ h (not_span_beq_or ht _))
@[simp] theorem noConflictingStyles_canonical (styles : List Style) (h : Html msg) : noConflictingStyles styles (Html.canonical h) = noConflictingStyles styles h := everyElement_attr_canonical (fun _ _ cs => countStyles styles cs ≤ 1) rfl h
theorem tagHasOneOf_canonical (tag : String) (styles : List Style) (h : Html msg) (ht : tag ≠ "span") : tagHasOneOf tag styles (Html.canonical h) = tagHasOneOf tag styles h := matchTag_canonical tag (countStyles styles · == 1) h (not_span_beq_or ht _)
@[simp] theorem testIdHas_canonical (r : String) (s : Style) (h : Html msg) : testIdHas r s (Html.canonical h) = testIdHas r s h := and_congr_eq (hasTestId_canonical r h) (matchTestId_canonical r _ h)
@[simp] theorem testIdHasOnly_canonical (r : String) (chosen excluded : Style) (h : Html msg) : testIdHasOnly r chosen excluded (Html.canonical h) = testIdHasOnly r chosen excluded h := by simp [testIdHasOnly]
@[simp] theorem allTestIdsOff_canonical (ids : List String) (on off : Style) (h : Html msg) : allTestIdsOff ids on off (Html.canonical h) = allTestIdsOff ids on off h := by induction ids with | nil => rfl | cons _ _ ih => simp [allTestIdsOff, ih]
@[simp] theorem exactlyOne_canonical (rA rB : String) (on off : Style) (h : Html msg) : exactlyOne rA rB on off (Html.canonical h) = exactlyOne rA rB on off h := by simp [exactlyOne, both, either]
@[simp] theorem exactlyOneOf_canonical (ids : List String) (on off : Style) (h : Html msg) : exactlyOneOf ids on off (Html.canonical h) = exactlyOneOf ids on off h := by
  let rec go (before : List String) : ∀ rest, exactlyOneOf.go on off (Html.canonical h) before rest = exactlyOneOf.go on off h before rest
    | [] => rfl | r :: rs => by simp [exactlyOneOf.go, go (r :: before) rs]
  exact go [] ids
theorem canonical_congr_pred {P : Html msg → Bool} {h₁ h₂ : Html msg} (hcan : Html.canonical h₁ = Html.canonical h₂)
    (heq₁ : P (Html.canonical h₁) = P h₁) (heq₂ : P (Html.canonical h₂) = P h₂) : P h₁ = P h₂ := by rw [← heq₁, hcan, heq₂]

abbrev a11yPredImgs (tag : String) (attrs : List (Attr msg)) (_ : List (Html msg)) : Bool := tag != "img" || hasAttr "alt" attrs
abbrev a11yPredBtns (tag : String) (attrs : List (Attr msg)) (kids : List (Html msg)) : Bool := !(tag == "button" || tag == "a") || Html.elemHasAccessibleName attrs kids
abbrev a11yPredRoles (_ : String) (attrs : List (Attr msg)) (_ : List (Html msg)) : Bool := attrsValidAriaRoles attrs
abbrev a11yPredLabels (tag : String) (attrs : List (Attr msg)) (kids : List (Html msg)) : Bool := tag != "label" || hasNonBlankAttr "for" attrs || Html.containsFormControlList kids
abbrev a11yPredLang (tag : String) (attrs : List (Attr msg)) (_ : List (Html msg)) : Bool := tag != "html" || hasNonBlankAttr "lang" attrs
abbrev a11yFB (p : String → List (Attr msg) → List (Html msg) → Bool) := Html.fold (fun _ => true) (fun t a k r => p t a k && r) true (· && ·)
abbrev a11yFBL (p : String → List (Attr msg) → List (Html msg) → Bool) := Html.foldList (fun _ => true) (fun t a k r => p t a k && r) true (· && ·)

theorem a11yValid_intro {h : Html msg} (h1 : Html.imgsHaveAlt h = true) (h2 : Html.buttonsAccessible h = true)
    (h3 : Html.validAriaRoles h = true) (h4 : Html.labelsAssociated h = true) (h5 : Html.noDuplicateIds h = true)
    (h6 : Html.headingsOrdered h = true) (h7 : Html.htmlHasLang h = true) : Html.a11yValid h = true := by
  simp only [Html.a11yValid, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]
theorem a11y_eq_ite {α β : Type} (f : α → β) {p : Prop} [Decidable p] {a b : α} {y : β}
    (ht : p → f a = y) (hf : ¬p → f b = y) : f (if p then a else b) = y := by
  by_cases h : p <;> simp only [h, ↓reduceIte] <;> first | exact ht h | exact hf h
theorem a11y_eq_dite {α β : Type} (f : α → β) {p : Prop} [Decidable p] {a : p → α} {b : ¬p → α} {y : β}
    (ht : ∀ h : p, f (a h) = y) (hf : ∀ h : ¬p, f (b h) = y) : f (if h : p then a h else b h) = y := by
  by_cases h : p <;> simp only [h, ↓reduceDIte] <;> first | exact ht h | exact hf h
theorem a11y_prop_ite {α : Type} (P : α → Prop) {p : Prop} [Decidable p] {a b : α}
    (ht : p → P a) (hf : ¬p → P b) : P (if p then a else b) := by
  by_cases h : p <;> simp only [h, ↓reduceIte] <;> first | exact ht h | exact hf h
theorem a11y_prop_dite {α : Type} (P : α → Prop) {p : Prop} [Decidable p] {a : p → α} {b : ¬p → α}
    (ht : ∀ h : p, P (a h)) (hf : ∀ h : ¬p, P (b h)) : P (if h : p then a h else b h) := by
  by_cases h : p <;> simp only [h, ↓reduceDIte] <;> first | exact ht h | exact hf h

theorem a11y_foldBool_elem (p : String → List (Attr msg) → List (Html msg) → Bool) {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)}
    (hp : p tag attrs kids = true) (hk : a11yFBL p kids = true) : a11yFB p (.element tag attrs kids) = true := by simp only [a11yFB, Html.fold, hp, hk, Bool.and_self]
theorem a11y_foldBool_cons (p : String → List (Attr msg) → List (Html msg) → Bool) {c : Html msg} {cs : List (Html msg)}
    (hc : a11yFB p c = true) (hcs : a11yFBL p cs = true) : a11yFBL p (c :: cs) = true := by simp only [a11yFBL, Html.foldList, hc, hcs, Bool.and_self]
theorem a11y_foldBool_append (p : String → List (Attr msg) → List (Html msg) → Bool) {a b : List (Html msg)}
    (ha : a11yFBL p a = true) (hb : a11yFBL p b = true) : a11yFBL p (a ++ b) = true := by
  induction a with | nil => exact hb | cons x xs ih => simp only [a11yFBL, List.cons_append, Html.foldList, Bool.and_eq_true] at ha ⊢; exact ⟨ha.1, ih ha.2⟩
theorem a11y_foldList_append_nil {α : Type} (step : String → List (Attr msg) → List (Html msg) → List α → List α)
    (a b : List (Html msg)) (ha : Html.foldList (fun _ => []) step [] (· ++ ·) a = []) (hb : Html.foldList (fun _ => []) step [] (· ++ ·) b = []) :
    Html.foldList (fun _ => []) step [] (· ++ ·) (a ++ b) = [] := by
  induction a with | nil => exact hb | cons x xs ih => simp only [List.cons_append, Html.foldList, List.append_eq_nil_iff] at ha ⊢; exact ⟨ha.1, ih ha.2⟩

theorem a11yLabels_of_ctrl {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)} (hc : Html.containsFormControlList kids = true) : a11yPredLabels tag attrs kids = true := by simp only [a11yPredLabels, hc, Bool.or_true]
theorem a11yCtrlList_here {c : Html msg} {cs : List (Html msg)} (hc : Html.containsFormControl c = true) : Html.containsFormControlList (c :: cs) = true := by change (Html.containsFormControl c || Html.containsFormControlList cs) = true; simp only [hc, Bool.true_or]
theorem a11yCtrlList_there {c : Html msg} {cs : List (Html msg)} (hcs : Html.containsFormControlList cs = true) : Html.containsFormControlList (c :: cs) = true := by change (Html.containsFormControl c || Html.containsFormControlList cs) = true; simp only [hcs, Bool.or_true]
theorem a11yCtrl_tag {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)} (ht : isFormControlTag tag = true) : Html.containsFormControl (.element tag attrs kids) = true := by change (isFormControlTag tag || Html.containsFormControlList kids) = true; simp only [ht, Bool.true_or]
theorem a11yCtrl_kids {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)} (hk : Html.containsFormControlList kids = true) : Html.containsFormControl (.element tag attrs kids) = true := by change (isFormControlTag tag || Html.containsFormControlList kids) = true; simp only [hk, Bool.or_true]

theorem a11yRoles_attr_role {v : String} {r : List (Attr msg)} (hv : isValidAriaRole v = true) (hr : attrsValidAriaRoles r = true) : attrsValidAriaRoles (Attr.attr "role" v :: r) = true := by simp only [attrsValidAriaRoles, hv, Bool.or_true, Bool.true_and, hr]
theorem a11yRoles_opt_ne {k v : String} {r : List (Attr msg)} (hk : (k == "role") = false) (hr : attrsValidAriaRoles r = true) : attrsValidAriaRoles (Attr.opt k v :: r) = true := by rw [attrsValidAriaRoles_opt_ne k v r hk]; exact hr
theorem a11yRoles_step_true {a : Attr msg} {r : List (Attr msg)} (ha : attrsValidAriaRoles [a] = true) (hr : attrsValidAriaRoles r = true) : attrsValidAriaRoles (a :: r) = true := by cases a <;> simp only [attrsValidAriaRoles, Bool.and_true, Bool.and_eq_true] at ha ⊢ <;> first | exact hr | exact ⟨ha, hr⟩
theorem a11yAttrRoles_append {a b : List (Attr msg)} (ha : attrsValidAriaRoles a = true) (hb : attrsValidAriaRoles b = true) : attrsValidAriaRoles (a ++ b) = true := by
  induction a with | nil => exact hb | cons x xs ih => cases x <;> simp only [List.cons_append, attrsValidAriaRoles, Bool.and_eq_true] at ha ⊢ <;> first | exact ⟨ha.1, ih ha.2⟩ | exact ih ha

theorem a11yAttrVal_skip {key : String} {a : Attr msg} {r : List (Attr msg)} (ha : attrValue key [a] = none) : attrValue key (a :: r) = attrValue key r := by
  cases a with
  | attr k _ | signalAttr _ k _ =>
      simp only [attrValue] at ha ⊢; split at ha; · cases ha
      · rename_i hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl
theorem a11yHd_elem_none {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)} (ht : headingLevel? tag = none) (hk : Html.collectHeadingsList kids = []) : Html.collectHeadings (.element tag attrs kids) = [] := by
  change (match headingLevel? tag with | some lvl => lvl :: Html.collectHeadingsList kids | none => Html.collectHeadingsList kids) = []; simp only [ht, hk]
theorem a11yHd_cons_nil {c : Html msg} {cs : List (Html msg)} (hc : Html.collectHeadings c = []) (hcs : Html.collectHeadingsList cs = []) : Html.collectHeadingsList (c :: cs) = [] := by change Html.collectHeadings c ++ Html.collectHeadingsList cs = []; simp only [hc, hcs, List.nil_append]
theorem a11yHd_append_nil {a b : List (Html msg)} (ha : Html.collectHeadingsList a = []) (hb : Html.collectHeadingsList b = []) : Html.collectHeadingsList (a ++ b) = [] := a11y_foldList_append_nil _ a b ha hb
theorem a11yHdOrdered_of_nil {h : Html msg} (hh : Html.collectHeadings h = []) : Html.headingsOrdered h = true := by simp only [Html.headingsOrdered, hh]; rfl

def a11yIdsOk (ids bound : List String) : Prop := listNoDups ids = true ∧ ∀ x, ids.contains x = true → bound.contains x = true
def a11yAttrIdIn (attrs : List (Attr msg)) (bound : List String) : Prop := ∀ x, attrValue "id" attrs = some x → x.isEmpty = false → bound.contains x = true

theorem a11yNoDupIds_of_ok {h : Html msg} {bound : List String} (hok : a11yIdsOk (Html.collectIds h) bound) : Html.noDuplicateIds h = true := hok.1
theorem a11yIdsOk_nil : a11yIdsOk [] [] := ⟨rfl, fun _ h => nomatch h⟩
theorem a11yIdsOk_eq {a b bound : List String} (heq : a = b) (hb : a11yIdsOk b bound) : a11yIdsOk a bound := heq ▸ hb
theorem a11yIdsOk_sub {ids b1 b2 : List String} (h : a11yIdsOk ids b1) (hsub : ∀ x, b1.contains x = true → b2.contains x = true) : a11yIdsOk ids b2 := ⟨h.1, fun x hx => hsub x (h.2 x hx)⟩
theorem a11yIdsOk_append {a b ba bb : List String} (ha : a11yIdsOk a ba) (hb : a11yIdsOk b bb)
    (hd : ∀ x, ba.contains x = true → bb.contains x = false) : a11yIdsOk (a ++ b) (ba ++ bb) := by
  refine ⟨?_, fun x hx => by simp only [List.contains_append, Bool.or_eq_true] at hx ⊢; exact hx.elim (fun h => .inl (ha.2 x h)) (fun h => .inr (hb.2 x h))⟩
  have hda : ∀ x, a.contains x = true → b.contains x = false := fun x hx => by
    cases hbx : b.contains x with | false => rfl | true => have h1 := hd x (ha.2 x hx); have h2 := hb.2 x hbx; rw [h1] at h2; cases h2
  have hnd := ha.1; clear ha
  induction a with
  | nil => exact hb.1
  | cons y ys ih =>
      simp only [listNoDups, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      simp only [List.cons_append, listNoDups, List.contains_append, Bool.or_eq_false_iff, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨⟨hnd.1, hda y (by simp only [List.contains_cons, beq_self_eq_true, Bool.true_or])⟩,
        ih (fun x hx => hda x (by simp only [List.contains_cons, hx, Bool.or_true])) hnd.2⟩
theorem a11yIdsOk_elem {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)} {ba bk : List String}
    (ha : a11yAttrIdIn attrs ba) (hk : a11yIdsOk (Html.collectIdsList kids) bk)
    (hd : ∀ x, ba.contains x = true → bk.contains x = false) : a11yIdsOk (Html.collectIds (.element tag attrs kids)) (ba ++ bk) := by
  change a11yIdsOk (match attrValue "id" attrs with | some v => if v.isEmpty then Html.collectIdsList kids else v :: Html.collectIdsList kids | none => Html.collectIdsList kids) (ba ++ bk)
  have hsubR : a11yIdsOk (Html.collectIdsList kids) (ba ++ bk) := a11yIdsOk_sub hk fun x hx => by simp only [List.contains_append, hx, Bool.or_true]
  cases hv : attrValue "id" attrs with
  | none => exact hsubR
  | some v =>
      dsimp only; cases he : v.isEmpty with
      | true => simp only [↓reduceIte]; exact hsubR
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact a11yIdsOk_append (a := [v]) ⟨rfl, fun x hx => by simp only [List.contains_cons, List.contains_nil, Bool.or_false] at hx; rw [beq_iff_eq.1 hx]; exact ha v hv he⟩ hk hd
theorem a11yIds_list_append (a b : List (Html msg)) : Html.collectIdsList (a ++ b) = Html.collectIdsList a ++ Html.collectIdsList b := by
  induction a with | nil => rfl | cons c cs ih => change Html.collectIds c ++ Html.collectIdsList (cs ++ b) = (Html.collectIds c ++ Html.collectIdsList cs) ++ Html.collectIdsList b; rw [ih, List.append_assoc]

theorem a11yAttrIdIn_nil : a11yAttrIdIn ([] : List (Attr msg)) [] := fun _ h => nomatch h
theorem a11yAttrIdIn_eq {a b : List (Attr msg)} {bound : List String} (heq : attrValue "id" a = attrValue "id" b) (hb : a11yAttrIdIn b bound) : a11yAttrIdIn a bound := fun x hx => hb x (heq ▸ hx)
theorem a11yAttrIdIn_sub {attrs : List (Attr msg)} {b1 b2 : List String} (h : a11yAttrIdIn attrs b1) (hsub : ∀ x, b1.contains x = true → b2.contains x = true) : a11yAttrIdIn attrs b2 := fun x hx hne => hsub x (h x hx hne)
theorem a11yAttrIdIn_attr {v : String} {r : List (Attr msg)} : a11yAttrIdIn (Attr.attr "id" v :: r) [v] := by
  intro x hx _; simp only [attrValue, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hx; simp only [List.contains_cons, hx, beq_self_eq_true, Bool.true_or]
theorem a11yAttrIdIn_opt {v : String} {r : List (Attr msg)} {br : List String} (hr : a11yAttrIdIn r br) : a11yAttrIdIn (Attr.opt "id" v :: r) (v :: br) := by
  intro x hx hne; rw [attrValue_opt_eq] at hx; cases hv : (v == "") <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at hx
  · simp only [List.contains_cons, Option.some.inj hx, beq_self_eq_true, Bool.true_or]
  · simp only [List.contains_cons, hr x hx hne, Bool.or_true]
theorem a11yAttrIdIn_append {a b : List (Attr msg)} {ba bb : List String} (ha : a11yAttrIdIn a ba) (hb : a11yAttrIdIn b bb) : a11yAttrIdIn (a ++ b) (ba ++ bb) := by
  intro x hx hne
  have hval : attrValue "id" (a ++ b) = match attrValue "id" a with | some v => some v | none => attrValue "id" b := by
    clear ha hb hx hne; induction a with
    | nil => rfl
    | cons y ys ih => cases y with | attr _ _ | signalAttr _ _ _ => simp only [List.cons_append, attrValue]; split <;> (first | rfl | exact ih) | _ => exact ih
  rw [hval] at hx; cases h : attrValue "id" a with
  | some _ => rw [h] at hx; simp only [List.contains_append, ha x (h.trans hx) hne, Bool.true_or]
  | none => rw [h] at hx; simp only [List.contains_append, hb x hx hne, Bool.or_true]

theorem a11yAllIn_nil (b : List String) (r : Bool) : ∀ x, ([] : List String).contains x = true → b.contains x = r := fun _ h => nomatch h
theorem a11yAllIn_cons (b : List String) (r : Bool) {v : String} {vs : List String} (hv : b.contains v = r) (hvs : ∀ x, vs.contains x = true → b.contains x = r) :
    ∀ x, (v :: vs).contains x = true → b.contains x = r := by intro x hx; simp only [List.contains_cons, Bool.or_eq_true] at hx; exact hx.elim (fun h => by rw [beq_iff_eq.1 h]; exact hv) (hvs x)
theorem a11yIn_here (v : String) (ws : List String) : (v :: ws).contains v = true := by simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
theorem a11yIn_there (w : String) {ws : List String} {v : String} (h : ws.contains v = true) : (w :: ws).contains v = true := by simp only [List.contains_cons, h, Bool.or_true]
theorem a11yNotIn_cons {w : String} {ws : List String} {v : String} (hne : (v == w) = false) (hws : ws.contains v = false) : (w :: ws).contains v = false := by simp only [List.contains_cons, hne, hws, Bool.or_false]
theorem a11yStr_append_ne (v s1 s2 : String) (hne : (s1 == s2) = false) : (v ++ s1 == v ++ s2) = false :=
  beq_eq_false_iff_ne.2 fun h => (beq_eq_false_iff_ne.1 hne) (by
    have h1 : v.toList ++ s1.toList = v.toList ++ s2.toList := by simpa [String.toList_append] using congrArg String.toList h
    exact String.toList_inj.1 (List.append_cancel_left h1))
theorem a11yStr_self_ne_append (v sfx : String) (hne : ("" == sfx) = false) : (v == v ++ sfx) = false := by
  simpa [String.append_empty] using a11yStr_append_ne v "" sfx hne
theorem a11yStr_append_ne_self (v sfx : String) (hne : (sfx == "") = false) : (v ++ sfx == v) = false := by
  simpa [String.append_empty] using a11yStr_append_ne v sfx "" hne
theorem a11yRoles_optAttrMap_ne {α : Type} [ToString α] {k : String} {v : Option α} {r : List (Attr msg)} (hk : (k == "role") = false) (hr : attrsValidAriaRoles r = true) :
    attrsValidAriaRoles (optAttrMap k v :: r) = true := by rw [attrsValidAriaRoles_optAttrMap_ne k v r hk]; exact hr
theorem a11yRoles_toStyleAttr_string {s : String} {r : List (Attr msg)} (hr : attrsValidAriaRoles r = true) :
    attrsValidAriaRoles (Qed.toStyleAttr s :: r) = true := by unfold Qed.toStyleAttr ToStyleAttr.toStyleAttr instToStyleAttrString; dsimp only; split <;> simpa [Attr.empty, attrsValidAriaRoles] using hr
theorem a11yRoles_toStyleAttr_optStyle {o : Option Style} {r : List (Attr msg)} (hr : attrsValidAriaRoles r = true) :
    attrsValidAriaRoles (Qed.toStyleAttr o :: r) = true := by cases o <;> exact hr
theorem a11yRoles_toStyleAttr_optString {o : Option String} {r : List (Attr msg)} (hr : attrsValidAriaRoles r = true) :
    attrsValidAriaRoles (Qed.toStyleAttr o :: r) = true := by cases o with | none => exact hr | some s => exact a11yRoles_toStyleAttr_string hr
theorem a11yAttrVal_toStyleAttr_string {key s : String} {r : List (Attr msg)} (hk : (key == "style") = false) :
    attrValue key (Qed.toStyleAttr s :: r) = attrValue key r := by
  unfold Qed.toStyleAttr ToStyleAttr.toStyleAttr instToStyleAttrString; dsimp only; split
  · rfl
  · have hne : ("style" == key) = false := beq_eq_false_iff_ne.2 fun h => (beq_eq_false_iff_ne.1 hk) h.symm
    simp only [attrValue, hne, Bool.false_eq_true, ↓reduceIte]
theorem a11yAttrVal_toStyleAttr_optStyle {key : String} {o : Option Style} {r : List (Attr msg)} :
    attrValue key (Qed.toStyleAttr o :: r) = attrValue key r := by cases o <;> rfl
theorem a11yAttrVal_toStyleAttr_optString {key : String} {o : Option String} {r : List (Attr msg)} (hk : (key == "style") = false) :
    attrValue key (Qed.toStyleAttr o :: r) = attrValue key r := by cases o with | none => rfl | some s => exact a11yAttrVal_toStyleAttr_string hk

end

theorem Html.liftA11yWithKey {α β msg : Type} {P : ∀ {m : Type}, Html m → Bool} {PL : ∀ {m : Type}, List (Html m) → Bool}
    (hML : ∀ {γ m : Type} (g : γ → Html m) (l : List γ), PL (l.map g) = true ↔ ∀ x ∈ l, P (g x) = true)
    (hCan : ∀ {m : Type} (h : Html m), P h.canonical = P h) (hMap : ∀ {γ δ : Type} (f : γ → δ) (h : Html γ), P (h.map f) = P h)
    {k : α → String} {f : α → β → msg} {v : α → Html β} {l : List α} (hc : ∀ c : α, P (v c) = true) :
    PL (l.map fun c => withKey (k c) ((v c).map (f c))) = true :=
  (hML _ _).2 fun c _ => by rw [← hCan, Html.canonical_withKey, hCan, hMap]; exact hc c

theorem Html.liftA11yPlain {α β msg : Type} {P : ∀ {m : Type}, Html m → Bool} {PL : ∀ {m : Type}, List (Html m) → Bool}
    (hML : ∀ {γ m : Type} (g : γ → Html m) (l : List γ), PL (l.map g) = true ↔ ∀ x ∈ l, P (g x) = true)
    (hMap : ∀ {γ δ : Type} (f : γ → δ) (h : Html γ), P (h.map f) = P h)
    {f : α → β → msg} {v : α → Html β} {l : List α} (hc : ∀ c : α, P (v c) = true) :
    PL (l.map fun c => (v c).map (f c)) = true :=
  (hML _ _).2 fun c _ => (hMap (f c) (v c)).trans (hc c)

end Qed

end
