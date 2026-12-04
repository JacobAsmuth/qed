import Qed.Invariant.Predicates
import Qed.Runtime.Verify

namespace Qed
open Lean Elab Tactic Qed.Verify.Core Qed.ValidLemmas

section A11yCompositionalLemmas
variable {msg : Type}
private abbrev a11yPredImgs (tag : String) (attrs : List (Attr msg)) (_ : List (Html msg)) : Bool := tag != "img" || hasAttr "alt" attrs
private abbrev a11yPredBtns (tag : String) (attrs : List (Attr msg)) (kids : List (Html msg)) : Bool := !(tag == "button" || tag == "a") || Html.elemHasAccessibleName attrs kids
private abbrev a11yPredRoles (_ : String) (attrs : List (Attr msg)) (_ : List (Html msg)) : Bool := attrsValidAriaRoles attrs
private abbrev a11yPredLabels (tag : String) (attrs : List (Attr msg)) (kids : List (Html msg)) : Bool := tag != "label" || hasNonBlankAttr "for" attrs || Html.containsFormControlList kids
private abbrev a11yPredLang (tag : String) (attrs : List (Attr msg)) (_ : List (Html msg)) : Bool := tag != "html" || hasNonBlankAttr "lang" attrs
private abbrev a11yOptIdList (v : String) : List String := if v == "" then [] else [v]
private abbrev a11yFB (p : String → List (Attr msg) → List (Html msg) → Bool) := Html.fold (fun _ => true) (fun t a k r => p t a k && r) true (· && ·)
private abbrev a11yFBL (p : String → List (Attr msg) → List (Html msg) → Bool) := Html.foldList (fun _ => true) (fun t a k r => p t a k && r) true (· && ·)

private theorem a11yValid_intro {h : Html msg} (h1 : Html.imgsHaveAlt h = true) (h2 : Html.buttonsAccessible h = true)
    (h3 : Html.validAriaRoles h = true) (h4 : Html.labelsAssociated h = true) (h5 : Html.noDuplicateIds h = true)
    (h6 : Html.headingsOrdered h = true) (h7 : Html.htmlHasLang h = true) : Html.a11yValid h = true := by
  simp only [Html.a11yValid, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]
private theorem a11y_eq_ite {α β : Type} (f : α → β) {p : Prop} [Decidable p] {a b : α} {y : β}
    (ht : p → f a = y) (hf : ¬p → f b = y) : f (if p then a else b) = y := by
  by_cases h : p <;> simp only [h, ↓reduceIte] <;> first | exact ht h | exact hf h
private theorem a11y_eq_dite {α β : Type} (f : α → β) {p : Prop} [Decidable p] {a : p → α} {b : ¬p → α} {y : β}
    (ht : ∀ h : p, f (a h) = y) (hf : ∀ h : ¬p, f (b h) = y) : f (if h : p then a h else b h) = y := by
  by_cases h : p <;> simp only [h, ↓reduceDIte] <;> first | exact ht h | exact hf h

private theorem a11y_foldBool_elem (p : String → List (Attr msg) → List (Html msg) → Bool) {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)}
    (hp : p tag attrs kids = true) (hk : a11yFBL p kids = true) : a11yFB p (.element tag attrs kids) = true := by simp only [a11yFB, Html.fold, hp, hk, Bool.and_self]
private theorem a11y_foldBool_cons (p : String → List (Attr msg) → List (Html msg) → Bool) {c : Html msg} {cs : List (Html msg)}
    (hc : a11yFB p c = true) (hcs : a11yFBL p cs = true) : a11yFBL p (c :: cs) = true := by simp only [a11yFBL, Html.foldList, hc, hcs, Bool.and_self]
private theorem a11y_foldBool_append (p : String → List (Attr msg) → List (Html msg) → Bool) {a b : List (Html msg)}
    (ha : a11yFBL p a = true) (hb : a11yFBL p b = true) : a11yFBL p (a ++ b) = true := by
  induction a with | nil => exact hb | cons x xs ih => simp only [a11yFBL, List.cons_append, Html.foldList, Bool.and_eq_true] at ha ⊢; exact ⟨ha.1, ih ha.2⟩
private theorem a11y_foldList_append_nil {α : Type} (step : String → List (Attr msg) → List (Html msg) → List α → List α)
    (a b : List (Html msg)) (ha : Html.foldList (fun _ => []) step [] (· ++ ·) a = []) (hb : Html.foldList (fun _ => []) step [] (· ++ ·) b = []) :
    Html.foldList (fun _ => []) step [] (· ++ ·) (a ++ b) = [] := by
  induction a with | nil => exact hb | cons x xs ih => simp only [List.cons_append, Html.foldList, List.append_eq_nil_iff] at ha ⊢; exact ⟨ha.1, ih ha.2⟩

private theorem a11yLabels_of_ctrl {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)} (hc : Html.containsFormControlList kids = true) : a11yPredLabels tag attrs kids = true := by simp only [a11yPredLabels, hc, Bool.or_true]
private theorem a11yCtrlList_here {c : Html msg} {cs : List (Html msg)} (hc : Html.containsFormControl c = true) : Html.containsFormControlList (c :: cs) = true := by change (Html.containsFormControl c || Html.containsFormControlList cs) = true; simp only [hc, Bool.true_or]
private theorem a11yCtrlList_there {c : Html msg} {cs : List (Html msg)} (hcs : Html.containsFormControlList cs = true) : Html.containsFormControlList (c :: cs) = true := by change (Html.containsFormControl c || Html.containsFormControlList cs) = true; simp only [hcs, Bool.or_true]
private theorem a11yCtrl_tag {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)} (ht : isFormControlTag tag = true) : Html.containsFormControl (.element tag attrs kids) = true := by change (isFormControlTag tag || Html.containsFormControlList kids) = true; simp only [ht, Bool.true_or]
private theorem a11yCtrl_kids {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)} (hk : Html.containsFormControlList kids = true) : Html.containsFormControl (.element tag attrs kids) = true := by change (isFormControlTag tag || Html.containsFormControlList kids) = true; simp only [hk, Bool.or_true]

private theorem a11yRoles_attr_role {v : String} {r : List (Attr msg)} (hv : isValidAriaRole v = true) (hr : attrsValidAriaRoles r = true) : attrsValidAriaRoles (Attr.attr "role" v :: r) = true := by simp only [attrsValidAriaRoles, hv, Bool.or_true, Bool.true_and, hr]
private theorem a11yRoles_opt_ne {k v : String} {r : List (Attr msg)} (hk : (k == "role") = false) (hr : attrsValidAriaRoles r = true) : attrsValidAriaRoles (Attr.opt k v :: r) = true := by rw [attrsValidAriaRoles_opt_ne k v r hk]; exact hr
private theorem a11yRoles_step_true {a : Attr msg} {r : List (Attr msg)} (ha : attrsValidAriaRoles [a] = true) (hr : attrsValidAriaRoles r = true) : attrsValidAriaRoles (a :: r) = true := by cases a <;> simp only [attrsValidAriaRoles, Bool.and_true, Bool.and_eq_true] at ha ⊢ <;> first | exact hr | exact ⟨ha, hr⟩
private theorem a11yAttrRoles_append {a b : List (Attr msg)} (ha : attrsValidAriaRoles a = true) (hb : attrsValidAriaRoles b = true) : attrsValidAriaRoles (a ++ b) = true := by
  induction a with | nil => exact hb | cons x xs ih => cases x <;> simp only [List.cons_append, attrsValidAriaRoles, Bool.and_eq_true] at ha ⊢ <;> first | exact ⟨ha.1, ih ha.2⟩ | exact ih ha

private theorem a11yAttrVal_skip {key : String} {a : Attr msg} {r : List (Attr msg)} (ha : attrValue key [a] = none) : attrValue key (a :: r) = attrValue key r := by
  cases a with
  | attr k _ | signalAttr _ k _ =>
      simp only [attrValue] at ha ⊢; split at ha; · cases ha
      · rename_i hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl
private theorem a11yAttrVal_opt_eq_none {k v : String} {r : List (Attr msg)} (hr : attrValue k r = none) : attrValue k (Attr.opt k v :: r) = if v == "" then none else some v := by rw [attrValue_opt_eq, hr]
private theorem a11yAttrVal_append_none {key : String} {a b : List (Attr msg)} (ha : attrValue key a = none) : attrValue key (a ++ b) = attrValue key b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | attr k _ | signalAttr _ k _ =>
          simp only [attrValue] at ha; split at ha; · cases ha
          · rename_i hne; simp only [List.cons_append, attrValue, hne, Bool.false_eq_true, ↓reduceIte]; exact ih ha
      | _ => exact ih ha

private theorem a11yHd_elem_none {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)} (ht : headingLevel? tag = none) (hk : Html.collectHeadingsList kids = []) : Html.collectHeadings (.element tag attrs kids) = [] := by
  change (match headingLevel? tag with | some lvl => lvl :: Html.collectHeadingsList kids | none => Html.collectHeadingsList kids) = []; simp only [ht, hk]
private theorem a11yHd_cons_nil {c : Html msg} {cs : List (Html msg)} (hc : Html.collectHeadings c = []) (hcs : Html.collectHeadingsList cs = []) : Html.collectHeadingsList (c :: cs) = [] := by change Html.collectHeadings c ++ Html.collectHeadingsList cs = []; simp only [hc, hcs, List.nil_append]
private theorem a11yHd_append_nil {a b : List (Html msg)} (ha : Html.collectHeadingsList a = []) (hb : Html.collectHeadingsList b = []) : Html.collectHeadingsList (a ++ b) = [] := a11y_foldList_append_nil _ a b ha hb
private theorem a11yHdOrdered_of_nil {h : Html msg} (hh : Html.collectHeadings h = []) : Html.headingsOrdered h = true := by simp only [Html.headingsOrdered, hh]; rfl

private theorem a11yIds_elem_none {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)} {ids : List String} (ha : attrValue "id" attrs = none) (hk : Html.collectIdsList kids = ids) : Html.collectIds (.element tag attrs kids) = ids := by
  change (match attrValue "id" attrs with | some v => if v.isEmpty then Html.collectIdsList kids else v :: Html.collectIdsList kids | none => Html.collectIdsList kids) = ids; simp only [ha, hk]
private theorem a11yIds_elem_opt {tag v : String} {attrs : List (Attr msg)} {kids : List (Html msg)} (ha : attrValue "id" attrs = if v == "" then none else some v) (hk : Html.collectIdsList kids = []) : Html.collectIds (.element tag attrs kids) = a11yOptIdList v := by
  change (match attrValue "id" attrs with | some x => if x.isEmpty then Html.collectIdsList kids else x :: Html.collectIdsList kids | none => Html.collectIdsList kids) = _
  rw [ha, hk]; cases hv : (v == "") <;> simp only [a11yOptIdList, hv, Bool.false_eq_true, ↓reduceIte]
  have hne : v.isEmpty = false := by simpa [String.isEmpty] using hv
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
private theorem a11yIds_cons_nil_l {c : Html msg} {cs : List (Html msg)} {ids : List String} (hc : Html.collectIds c = []) (hcs : Html.collectIdsList cs = ids) : Html.collectIdsList (c :: cs) = ids := by change Html.collectIds c ++ Html.collectIdsList cs = ids; simp only [hc, hcs, List.nil_append]
private theorem a11yIds_cons_nil_r {c : Html msg} {cs : List (Html msg)} {ids : List String} (hc : Html.collectIds c = ids) (hcs : Html.collectIdsList cs = []) : Html.collectIdsList (c :: cs) = ids := by change Html.collectIds c ++ Html.collectIdsList cs = ids; simp only [hc, hcs, List.append_nil]
private theorem a11yIds_append_nil {a b : List (Html msg)} (ha : Html.collectIdsList a = []) (hb : Html.collectIdsList b = []) : Html.collectIdsList (a ++ b) = [] := a11y_foldList_append_nil _ a b ha hb
private theorem a11yNoDupIds_of_eq {h : Html msg} {ids : List String} (heq : Html.collectIds h = ids) (hnd : listNoDups ids = true) : Html.noDuplicateIds h = true := by simp only [Html.noDuplicateIds, heq, hnd]
private theorem a11yListNoDups_opt (v : String) : listNoDups (a11yOptIdList v) = true := by unfold a11yOptIdList; cases (v == "") <;> rfl
end A11yCompositionalLemmas

private inductive A11yFoldKind where | imgs | btns | roles | labels | lang deriving BEq
private def A11yFoldKind.info : A11yFoldKind → Name × Name × Name × Name × Name
  | .imgs   => (``Html.imgsHaveAlt, ``Html.imgsHaveAltList, ``a11yPredImgs, ``Html.imgsHaveAlt_map, ``Html.imgsHaveAlt_canonical)
  | .btns   => (``Html.buttonsAccessible, ``Html.buttonsAccessibleList, ``a11yPredBtns, ``Html.buttonsAccessible_map, ``Html.buttonsAccessible_canonical)
  | .roles  => (``Html.validAriaRoles, ``Html.validAriaRolesList, ``a11yPredRoles, ``Html.validAriaRoles_map, ``Html.validAriaRoles_canonical)
  | .labels => (``Html.labelsAssociated, ``Html.labelsAssociatedList, ``a11yPredLabels, ``Html.labelsAssociated_map, ``Html.labelsAssociated_canonical)
  | .lang   => (``Html.htmlHasLang, ``Html.htmlHasLangList, ``a11yPredLang, ``Html.htmlHasLang_map, ``Html.htmlHasLang_canonical)

private def isRflEq (e tgt : Expr) : MetaM Bool := do
  try Meta.withTransparency .default (Meta.isDefEq e tgt) catch _ => pure false
private def mkSingletonAttr (msgTy hd : Expr) : Expr :=
  let aTy := mkApp (mkConst ``Attr) msgTy
  mkApp3 (mkConst ``List.cons [Level.zero]) aTy hd (mkApp (mkConst ``List.nil [Level.zero]) aTy)

@[noinline, nospecialize] private def proveIteFold {α : Type} (fnExpr rhsTy : Expr) (toRhs : α → Expr) (expr : Expr)
    (proveRec : Expr → MetaM (Option (α × Expr))) : MetaM (Option (α × Expr)) := do
  let isD := expr.isAppOfArity ``dite 5
  unless isD || expr.isAppOfArity ``ite 5 do return none
  let a := expr.getAppArgs
  let brArg (i : Nat) (fv : Expr) := if isD then (mkApp a[i]! fv).headBeta else a[i]!
  let some (r1, pt) ← Meta.withLocalDeclD `_h a[1]! fun fv => do
    let some (r, p) ← proveRec (brArg 3 fv) | return none
    if isD && (toRhs r).containsFVar fv.fvarId! then return none
    return some (r, ← Meta.mkLambdaFVars #[fv] p) | return none
  let rhs := toRhs r1
  let some pf ← Meta.withLocalDeclD `_h (mkApp (mkConst ``Not) a[1]!) fun fv => do
    let some (r2, p) ← proveRec (brArg 4 fv) | return none
    if ← Meta.isDefEq (toRhs r2) rhs then return some (← Meta.mkLambdaFVars #[fv] p) else return none | return none
  return some (r1, mkAppN (mkConst (if isD then ``a11y_eq_dite else ``a11y_eq_ite)) #[a[0]!, rhsTy, fnExpr, a[1]!, a[2]!, a[3]!, a[4]!, rhs, pt, pf])

private def proveIteEq (fnExpr rhs expr : Expr) (proveRec : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  Option.map Prod.snd <$> proveIteFold fnExpr (← Meta.inferType rhs) (fun _ => rhs) expr fun br =>
    Option.map ((), ·) <$> proveRec br

@[noinline] private partial def proveValidAriaRoleVal (v : Expr) (fuel : Nat := 16) : MetaM (Option Expr) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      let v := stripLetE 64 v
      if let some s := strLitVal? v then return if Qed.isValidAriaRole s then some rflBoolTrue else none
      proveIteEq (mkConst ``Qed.isValidAriaRole) (mkConst ``Bool.true) v (proveValidAriaRoleVal · fuel)

@[noinline] private partial def proveAttrsValidRoles (msgTy attrs : Expr) (fuel : Nat := 128) : MetaM (Option Expr) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      let attrs := stripLetE 64 attrs; let a := attrs.getAppArgs
      if attrs.isAppOfArity ``List.nil 1 then return some rflBoolTrue
      if attrs.isAppOfArity ``HAppend.hAppend 6 then
        let some pa ← proveAttrsValidRoles msgTy a[4]! fuel | return none
        let some pb ← proveAttrsValidRoles msgTy a[5]! fuel | return none
        return some (mkAppN (mkConst ``a11yAttrRoles_append) #[msgTy, a[4]!, a[5]!, pa, pb])
      if attrs.isAppOfArity ``List.cons 3 then
        let hd := stripLetE 64 a[1]!; let tl := a[2]!; let hArgs := hd.getAppArgs
        let some hr ← proveAttrsValidRoles msgTy tl fuel | return none
        if hd.isAppOfArity ``Attr.opt 3 then
          if let some ks := strLitVal? hArgs[1]! then
            if ks != "role" then return some (mkAppN (mkConst ``a11yRoles_opt_ne) #[msgTy, hArgs[1]!, hArgs[2]!, tl, rflBoolFalse, hr])
        let roleV? := if hd.isAppOfArity ``Attr.attr 3 && strLitVal? hArgs[1]! == some "role" then some hArgs[2]!
          else if hd.isAppOfArity ``Qed.ariaRole 2 then some hArgs[1]! else none
        if let some rv := roleV? then
          if let some hv ← proveValidAriaRoleVal rv 16 then return some (mkAppN (mkConst ``a11yRoles_attr_role) #[msgTy, rv, tl, hv, hr])
        if hd.isAppOfArity ``ite 5 || hd.isAppOfArity ``dite 5 then
          let aTy := mkApp (mkConst ``Attr) msgTy
          let fnE := Expr.lam `_a aTy (mkApp2 (mkConst ``attrsValidAriaRoles) msgTy (mkApp3 (mkConst ``List.cons [Level.zero]) aTy (.bvar 0) tl)) .default
          return ← proveIteEq fnE (mkConst ``Bool.true) hd fun br =>
            proveAttrsValidRoles msgTy (mkApp3 (mkConst ``List.cons [Level.zero]) aTy br tl) fuel
        if ← isRflEq (mkApp2 (mkConst ``attrsValidAriaRoles) msgTy (mkSingletonAttr msgTy hd)) (mkConst ``Bool.true) then
          return some (mkAppN (mkConst ``a11yRoles_step_true) #[msgTy, hd, tl, rflBoolTrue, hr])
      return none

@[noinline] private partial def proveContainsCtrl (msgTy node : Expr) (fuel : Nat := 64) : MetaM (Option Expr) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      let node := stripLetE 64 node; let a := node.getAppArgs
      if node.isAppOfArity ``Html.element 4 || node.isAppOfArity ``Qed.el 4 then
        let (tagE, attrsE, kidsE) := (a[1]!, a[2]!, a[3]!)
        if let some tagS := strLitVal? tagE then
          if Qed.isFormControlTag tagS then return some (mkAppN (mkConst ``a11yCtrl_tag) #[msgTy, tagE, attrsE, kidsE, rflBoolTrue])
        if let some hk ← proveContainsCtrlList msgTy kidsE fuel then
          return some (mkAppN (mkConst ``a11yCtrl_kids) #[msgTy, tagE, attrsE, kidsE, hk])
      return none
where
  proveContainsCtrlList (msgTy kids : Expr) (fuel : Nat) : MetaM (Option Expr) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
        let kids := stripLetE 64 kids; let a := kids.getAppArgs
        if kids.isAppOfArity ``List.cons 3 then
          if let some hc ← proveContainsCtrl msgTy a[1]! fuel then return some (mkAppN (mkConst ``a11yCtrlList_here) #[msgTy, a[1]!, a[2]!, hc])
          if let some hcs ← proveContainsCtrlList msgTy a[2]! fuel then return some (mkAppN (mkConst ``a11yCtrlList_there) #[msgTy, a[1]!, a[2]!, hcs])
        return none

private structure HtmlFoldSpec (α : Type) where
  (fnNm flistNm : Name) (rhsTy : Expr) (toRhs : α → Expr) (baseRes : α) (basePf : Expr)
  (mapCanon? : Option (Name × Name) := none)
  (mkElem : Expr → Expr → Expr → Expr → α → Expr → MetaM (Option (α × Expr)))
  (mkCons : Expr → Expr → Expr → α → α → Expr → Expr → Option (α × Expr))
  (mkAppend : Expr → Expr → Expr → α → α → Expr → Expr → Option (α × Expr))

mutual
  @[noinline, nospecialize] private partial def proveHtmlFold {α : Type} (spec : HtmlFoldSpec α) (msgTy node : Expr) (fuel : Nat := 256) : MetaM (Option (α × Expr)) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
        let node := stripLetE 64 node; let a := node.getAppArgs
        if node.isAppOfArity ``Html.text 2 || node.isAppOfArity ``Qed.text 4 || node.isAppOfArity ``Html.empty 1 then return some (spec.baseRes, spec.basePf)
        if node.isAppOfArity ``Html.ofOption 2 then
          let opt := stripLetE 64 a[1]!
          if opt.isAppOfArity ``Option.none 1 then return some (spec.baseRes, spec.basePf)
          if opt.isAppOfArity ``Option.some 2 then return ← proveHtmlFold spec msgTy opt.getAppArgs[1]! fuel
          return none
        if let some (mapLem, canonLem) := spec.mapCanon? then
          if node.isAppOfArity ``Html.map 4 then
            if let some (r, h) ← proveHtmlFold spec a[0]! a[3]! fuel then return some (r, ← Meta.mkEqTrans (mkAppN (mkConst mapLem) #[a[0]!, a[1]!, a[2]!, a[3]!]) h)
          if node.isAppOfArity ``Html.canonical 2 then
            if let some (r, h) ← proveHtmlFold spec msgTy a[1]! fuel then return some (r, ← Meta.mkEqTrans (mkApp2 (mkConst canonLem) msgTy a[1]!) h)
        if node.isAppOfArity ``Html.element 4 || node.isAppOfArity ``Qed.el 4 then
          let some (rk, hk) ← proveHtmlFoldList spec msgTy a[3]! fuel | return none
          return ← spec.mkElem msgTy a[1]! a[2]! a[3]! rk hk
        if node.isAppOfArity ``ite 5 || node.isAppOfArity ``dite 5 then
          return ← proveIteFold (mkApp (mkConst spec.fnNm) msgTy) spec.rhsTy spec.toRhs node (proveHtmlFold spec msgTy · fuel)
        if spec.mapCanon?.isSome && node.isAppOfArity ``Qed.withKey 3 then
          if let some unf ← Meta.unfoldDefinition? node then return ← proveHtmlFold spec msgTy unf fuel
        return none

  @[noinline, nospecialize] private partial def proveHtmlFoldList {α : Type} (spec : HtmlFoldSpec α) (msgTy kids : Expr) (fuel : Nat := 256) : MetaM (Option (α × Expr)) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
        let kids := stripLetE 64 kids; let a := kids.getAppArgs
        if kids.isAppOfArity ``List.nil 1 then return some (spec.baseRes, spec.basePf)
        if kids.isAppOfArity ``List.cons 3 then
          let some (rc, hc) ← proveHtmlFold spec msgTy a[1]! fuel | return none
          let some (rcs, hcs) ← proveHtmlFoldList spec msgTy a[2]! fuel | return none
          return spec.mkCons msgTy a[1]! a[2]! rc rcs hc hcs
        if kids.isAppOfArity ``HAppend.hAppend 6 then
          let some (ra, ha) ← proveHtmlFoldList spec msgTy a[4]! fuel | return none
          let some (rb, hb) ← proveHtmlFoldList spec msgTy a[5]! fuel | return none
          return spec.mkAppend msgTy a[4]! a[5]! ra rb ha hb
        if kids.isAppOfArity ``ite 5 || kids.isAppOfArity ``dite 5 then
          return ← proveIteFold (mkApp (mkConst spec.flistNm) msgTy) spec.rhsTy spec.toRhs kids (proveHtmlFoldList spec msgTy · fuel)
        return none
end

private def mkBoolFoldSpec (kind : A11yFoldKind) : HtmlFoldSpec Unit :=
  let (fnNm, flistNm, predNm, mapLem, canonLem) := kind.info
  let predE (m : Expr) := mkApp (mkConst predNm) m
  { fnNm, flistNm, rhsTy := mkConst ``Bool, toRhs := fun _ => mkConst ``Bool.true, baseRes := (), basePf := rflBoolTrue, mapCanon? := some (mapLem, canonLem),
    mkElem := fun msgTy tagE attrsE kidsE _ hk => do
      let some tagS := strLitVal? tagE | return none
      let chk (cond : Bool) (e : Expr) := do
        if cond then return some rflBoolTrue else if ← isRflEq e (mkConst ``Bool.true) then return some rflBoolTrue else return none
      let hp? ← match kind with
        | .imgs   => chk (tagS != "img") (mkApp3 (mkConst ``hasAttr) msgTy (toExpr "alt") attrsE)
        | .btns   => chk (tagS != "button" && tagS != "a") (mkApp3 (mkConst ``Html.elemHasAccessibleName) msgTy attrsE kidsE)
        | .roles  => proveAttrsValidRoles msgTy attrsE 128
        | .labels =>
            if tagS != "label" then pure (some rflBoolTrue)
            else if let some hc ← proveContainsCtrl.proveContainsCtrlList msgTy kidsE 64 then
              pure (some (mkAppN (mkConst ``a11yLabels_of_ctrl) #[msgTy, tagE, attrsE, kidsE, hc]))
            else chk false (mkApp3 (mkConst ``hasNonBlankAttr) msgTy (toExpr "for") attrsE)
        | .lang   => chk (tagS != "html") (mkApp3 (mkConst ``hasNonBlankAttr) msgTy (toExpr "lang") attrsE)
      return hp?.map fun hp => ((), mkAppN (mkConst ``a11y_foldBool_elem) #[msgTy, predE msgTy, tagE, attrsE, kidsE, hp, hk])
    mkCons := fun msgTy c cs _ _ hc hcs => some ((), mkAppN (mkConst ``a11y_foldBool_cons) #[msgTy, predE msgTy, c, cs, hc, hcs])
    mkAppend := fun msgTy l1 l2 _ _ ha hb => some ((), mkAppN (mkConst ``a11y_foldBool_append) #[msgTy, predE msgTy, l1, l2, ha, hb]) }

private inductive IdAttrRes where | none | optId (v : Expr)
private def strOptNone : Expr := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``String)
private def strListTy : Expr := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)
private def strListNil : Expr := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``String)

@[noinline] private partial def proveAttrIdVal (msgTy attrs : Expr) (fuel : Nat := 128) : MetaM (Option (IdAttrRes × Expr)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      let attrs := stripLetE 64 attrs; let a := attrs.getAppArgs
      if attrs.isAppOfArity ``List.nil 1 then return some (.none, ← Meta.mkEqRefl strOptNone)
      if attrs.isAppOfArity ``HAppend.hAppend 6 then
        let some (.none, ha) ← proveAttrIdVal msgTy a[4]! fuel | return none
        let some (rb, hb) ← proveAttrIdVal msgTy a[5]! fuel | return none
        return some (rb, ← Meta.mkEqTrans (mkAppN (mkConst ``a11yAttrVal_append_none) #[msgTy, toExpr "id", a[4]!, a[5]!, ha]) hb)
      if attrs.isAppOfArity ``List.cons 3 then
        let hd := stripLetE 64 a[1]!; let tl := a[2]!; let hArgs := hd.getAppArgs
        if hd.isAppOfArity ``Attr.opt 3 then
          if let some ks := strLitVal? hArgs[1]! then
            if ks != "id" then
              let some (rt, ht) ← proveAttrIdVal msgTy tl fuel | return none
              return some (rt, ← Meta.mkEqTrans (mkAppN (mkConst ``attrValue_opt_ne) #[msgTy, toExpr "id", hArgs[1]!, hArgs[2]!, tl, rflBoolFalse]) ht)
            let some (.none, ht) ← proveAttrIdVal msgTy tl fuel | return none
            return some (.optId hArgs[2]!, mkAppN (mkConst ``a11yAttrVal_opt_eq_none) #[msgTy, toExpr "id", hArgs[2]!, tl, ht])
        let skipOne (x : Expr) : MetaM (Option Expr) := do
          if ← isRflEq (mkApp3 (mkConst ``attrValue) msgTy (toExpr "id") (mkSingletonAttr msgTy x)) strOptNone then
            return some (mkAppN (mkConst ``a11yAttrVal_skip) #[msgTy, toExpr "id", x, tl, ← Meta.mkEqRefl strOptNone])
          return none
        if hd.isAppOfArity ``ite 5 || hd.isAppOfArity ``dite 5 then
          let some (rt, ht) ← proveAttrIdVal msgTy tl fuel | return none
          let aTy := mkApp (mkConst ``Attr) msgTy
          let fnE := Expr.lam `_a aTy (mkApp3 (mkConst ``attrValue) msgTy (toExpr "id") (mkApp3 (mkConst ``List.cons [Level.zero]) aTy (.bvar 0) tl)) .default
          let some hite ← proveIteEq fnE (mkApp3 (mkConst ``attrValue) msgTy (toExpr "id") tl) hd skipOne | return none
          return some (rt, ← Meta.mkEqTrans hite ht)
        if let some hskip ← skipOne hd then
          let some (rt, ht) ← proveAttrIdVal msgTy tl fuel | return none
          return some (rt, ← Meta.mkEqTrans hskip ht)
      return none

private inductive IdListRes where | nil | opt (v : Expr)
private def IdListRes.toExpr : IdListRes → Expr
  | .nil => strListNil | .opt v => mkApp (mkConst ``a11yOptIdList) v

@[noinline] private def proveNoDupIdsComp (msgTy hExpr : Expr) : MetaM (Option Expr) := do
  let idSpec : HtmlFoldSpec IdListRes := {
    fnNm := ``Html.collectIds, flistNm := ``Html.collectIdsList, rhsTy := strListTy, toRhs := IdListRes.toExpr,
    baseRes := .nil, basePf := ← Meta.mkEqRefl strListNil,
    mkElem := fun m tagE attrsE kidsE rk hk => do
      let some (ra, ha) ← proveAttrIdVal m attrsE 128 | return none
      return match ra, rk with
        | .none, rk => some (rk, mkAppN (mkConst ``a11yIds_elem_none) #[m, tagE, attrsE, kidsE, rk.toExpr, ha, hk])
        | .optId v, .nil => some (.opt v, mkAppN (mkConst ``a11yIds_elem_opt) #[m, tagE, v, attrsE, kidsE, ha, hk])
        | _, _ => none
    mkCons := fun m c cs rc rcs hc hcs => match rc, rcs with
      | .nil, rcs => some (rcs, mkAppN (mkConst ``a11yIds_cons_nil_l) #[m, c, cs, rcs.toExpr, hc, hcs])
      | rc, .nil => some (rc, mkAppN (mkConst ``a11yIds_cons_nil_r) #[m, c, cs, rc.toExpr, hc, hcs])
      | _, _ => none
    mkAppend := fun m l1 l2 ra rb ha hb => match ra, rb with
      | .nil, .nil => some (.nil, mkAppN (mkConst ``a11yIds_append_nil) #[m, l1, l2, ha, hb])
      | _, _ => none }
  match ← proveHtmlFold idSpec msgTy hExpr with
  | some (.nil, heq) => return some (mkApp5 (mkConst ``a11yNoDupIds_of_eq) msgTy hExpr strListNil heq (mkConst ``listNoDups_nil))
  | some (.opt v, heq) => return some (mkApp5 (mkConst ``a11yNoDupIds_of_eq) msgTy hExpr (IdListRes.opt v).toExpr heq (mkApp (mkConst ``a11yListNoDups_opt) v))
  | none => return none

@[noinline] private def proveHdOrderedComp (msgTy hExpr : Expr) : MetaM (Option Expr) := do
  let nilNat := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
  let noneNatRefl ← Meta.mkEqRefl (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Nat))
  let hdSpec : HtmlFoldSpec Unit := {
    fnNm := ``Html.collectHeadings, flistNm := ``Html.collectHeadingsList,
    rhsTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat), toRhs := fun _ => nilNat, baseRes := (), basePf := ← Meta.mkEqRefl nilNat,
    mkElem := fun m tagE attrsE kidsE _ hk => do
      let some tagS := strLitVal? tagE | return none
      return if (Qed.headingLevel? tagS).isSome then none else some ((), mkAppN (mkConst ``a11yHd_elem_none) #[m, tagE, attrsE, kidsE, noneNatRefl, hk])
    mkCons := fun m c cs _ _ hc hcs => some ((), mkAppN (mkConst ``a11yHd_cons_nil) #[m, c, cs, hc, hcs])
    mkAppend := fun m l1 l2 _ _ ha hb => some ((), mkAppN (mkConst ``a11yHd_append_nil) #[m, l1, l2, ha, hb]) }
  return (← proveHtmlFold hdSpec msgTy hExpr).map fun (_, hh) => mkApp3 (mkConst ``a11yHdOrdered_of_nil) msgTy hExpr hh

@[noinline] private def proveSingleA11yPred (fnNm : Name) (msgTy hExpr : Expr) : MetaM (Option Expr) := do
  let pfBool (k : A11yFoldKind) := Option.map Prod.snd <$> proveHtmlFold (mkBoolFoldSpec k) msgTy hExpr
  match fnNm with
  | ``Qed.imgsHaveAlt | ``Qed.Html.imgsHaveAlt => pfBool .imgs
  | ``Qed.buttonsAccessible | ``Qed.Html.buttonsAccessible => pfBool .btns
  | ``Qed.validAriaRoles | ``Qed.Html.validAriaRoles => pfBool .roles
  | ``Qed.labelsAssociated | ``Qed.Html.labelsAssociated => pfBool .labels
  | ``Qed.htmlHasLang | ``Qed.Html.htmlHasLang => pfBool .lang
  | ``Qed.headingsOrdered | ``Qed.Html.headingsOrdered => proveHdOrderedComp msgTy hExpr
  | ``Qed.noDuplicateIds | ``Qed.Html.noDuplicateIds => proveNoDupIdsComp msgTy hExpr
  | ``Qed.a11yValid | ``Qed.Html.a11yValid =>
      let some h1 ← pfBool .imgs | return none
      let some h2 ← pfBool .btns | return none
      let some h3 ← pfBool .roles | return none
      let some h4 ← pfBool .labels | return none
      let some h5 ← proveNoDupIdsComp msgTy hExpr | return none
      let some h6 ← proveHdOrderedComp msgTy hExpr | return none
      let some h7 ← pfBool .lang | return none
      return some (mkAppN (mkConst ``a11yValid_intro) #[msgTy, hExpr, h1, h2, h3, h4, h5, h6, h7])
  | _ => return none

@[noinline] private def tryProveA11yCompositional (g : MVarId) : MetaM Bool :=
  tryRestoreM false id <| g.withContext do
    let some (_, lhsRaw, rhs) := (← instantiateMVars (← g.getType)).consumeMData.headBeta.eq? | return false
    unless rhs.consumeMData.isConstOf ``Bool.true do return false
    let lhs := lhsRaw.consumeMData.headBeta; let a := lhs.getAppArgs
    if a.size != 2 then return false
    let some fnNm := lhs.getAppFn.constName? | return false
    let some pf ← proveSingleA11yPred fnNm a[0]! a[1]! | return false
    if ← Meta.isDefEq (← Meta.inferType pf) (← g.getType) then g.assign pf; return true
    return false

private def pureA11yPredNames : Array Name := #[
  ``Qed.a11yValid, ``Qed.Html.a11yValid, ``Qed.imgsHaveAlt, ``Qed.Html.imgsHaveAlt,
  ``Qed.buttonsAccessible, ``Qed.Html.buttonsAccessible, ``Qed.validAriaRoles, ``Qed.Html.validAriaRoles,
  ``Qed.labelsAssociated, ``Qed.Html.labelsAssociated, ``Qed.noDuplicateIds, ``Qed.Html.noDuplicateIds,
  ``Qed.headingsOrdered, ``Qed.Html.headingsOrdered, ``Qed.htmlHasLang, ``Qed.Html.htmlHasLang]

private def isPureA11yGoal (g : MVarId) : MetaM Bool := g.withContext do
  let some (_, lhs, _) := (← instantiateMVars (← g.getType)).eq? | return false
  return lhs.getAppFn.constName?.any pureA11yPredNames.contains

@[noinline] private def runUnfoldViewHelpers (skipStyle : Bool := false) : TacticM Unit :=
  qedUnfoldHelperLoop 6 fun env n => do
    if !qedIsHelper env n || (n.getString! == "view" && env.contains (n.getPrefix ++ `keyOf)) then return false
    if skipStyle then
      if let some ci := env.find? n then
        if ci.type.getForallBody.getAppFn.constName? == some ``Qed.Style then return false
    return (← getProjectionFnInfo? n).isNone

@[noinline] private def generalizeAndCases (g : MVarId) (e : Expr) : MetaM (Option (List MVarId)) :=
  tryRestoreM none Option.isSome <| g.withContext do
    if e.isFVar then return some ((← g.cases e.fvarId!).toList.map (·.mvarId))
    let (fvs, g1) ← g.generalize #[{ expr := e, xName? := some `_qed_enum_x }]
    match fvs[0]? with | some fv => return some ((← g1.cases fv).toList.map (·.mvarId)) | none => return none

@[noinline] private def runCloseExhaustiveEnum (g : MVarId) : MetaM Bool := do
  let lhsList ← g.withContext <| collectLCtxDecls fun d => do
    let inner := match ← instantiateMVars d.type with | .app (.const ``Not _) t => t | t => t
    return match inner with
      | .app (.app (.app (.const ``Eq _) _) (.app (.app (.app (.app (.const ``BEq.beq _) _) _) lhs) _)) _
      | .app (.app (.app (.const ``Eq _) _) lhs) _ => some lhs | _ => none
  lhsList.toList.anyM fun lhs => tryRestoreM false id do
    let some sub ← generalizeAndCases g lhs | return false
    closeAllGoals (fun sg => do
      if ← sg.contradictionCore {} then return true
      if ← tryDirectDecide sg then return true
      match ← trySimpAll sg (← mkSimpCtxWithBase) with | none => return true | some sg' => tryDirectDecide sg') sub

private partial def findFiniteEnumExpr (env : Environment) (e : Expr) : MetaM (Option Expr) := do
  if e.hasLooseBVars then return none
  if !e.isConst && !(e.getAppFn.constName?.any env.isConstructor) then
    let ty ← Meta.inferType e
    if let .const nm _ := ty.getAppFn then
      if nm != ``Unit && nm != ``PUnit && (e.isFVar || nm != ``Bool) then
        if let some k := nullaryEnumCtorCount? env ty then if 2 ≤ k && k ≤ 8 then return some e
  match e with
  | .app f a => (← findFiniteEnumExpr env a).elim (findFiniteEnumExpr env f) (pure ∘ some)
  | .letE _ _ v b _ => (← findFiniteEnumExpr env v).elim (if !b.hasLooseBVars then findFiniteEnumExpr env b else pure none) (pure ∘ some)
  | _ => return none

private def evalGroundBoolGoal (g : MVarId) (tgt : Expr) : MetaM (Option (List MVarId)) := g.withContext do
  if let some (_, lhs, rhs) := tgt.eq? then
    if rhs.isConstOf ``Bool.true then
      let v ← try Meta.whnf lhs catch _ => pure lhs
      if v.isConstOf ``Bool.true then g.assign rflBoolTrue; return some []
      if v.isConstOf ``Bool.false then
        let gf ← Meta.mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
        g.assign (mkApp2 (mkConst ``False.elim [Level.zero]) tgt gf); return some [gf.mvarId!]
      return none
  if ← tryReflGoal g then return some [] else return none

@[noinline] private def evalGroundGoals (chk : Std.HashSet MVarId) (gs : List MVarId) : MetaM (List MVarId × Std.HashSet MVarId × Bool) :=
  let rec go (chk : Std.HashSet MVarId) (prog : Bool) (acc : List MVarId) : List MVarId → MetaM (List MVarId × Std.HashSet MVarId × Bool)
    | [] => pure (acc.reverse, chk, prog)
    | g :: rest => do
        let tgt ← g.withContext do instantiateMVars (← g.getType)
        if !tgt.isFalse && !tgt.hasFVar && !chk.contains g then
          match ← evalGroundBoolGoal g tgt with | some gs' => go (chk.insert g) true (gs'.reverse ++ acc) rest | none => go (chk.insert g) prog (g :: acc) rest
        else go chk prog (g :: acc) rest
  go chk false [] gs

@[noinline] private def runSplitFiniteEnums : TacticM Unit := do
  let rec rounds (chk : Std.HashSet MVarId) : Nat → TacticM (Std.HashSet MVarId)
    | 0 => pure chk
    | n + 1 => do
        if (← getGoals).isEmpty then return chk
        let (gs, chk', prog0) ← evalGroundGoals chk (← getGoals)
        let (next, prog) ← foldlMeta gs.toArray (#[], prog0) fun (acc, p) g => do
          let sub? ← g.withContext do
            let tgt ← instantiateMVars (← g.getType)
            if tgt.isFalse then return none
            match ← findFiniteEnumExpr (← getEnv) tgt with | some e => generalizeAndCases g e | none => pure none
          match sub? with | some gs' => pure (acc ++ gs'.toArray, true) | none => pure (acc.push g, p)
        setGoals next.toList; if prog then rounds chk' n else pure chk'
  let chk ← rounds {} 2
  setGoals (← evalGroundGoals chk (← getGoals)).1

private def a11yReduceNames : Array Name := #[
  ``Qed.Html.fold, ``Qed.Html.foldList, ``Qed.Html.a11yValid, ``Qed.Html.imgsHaveAlt, ``Qed.Html.imgsHaveAltList,
  ``Qed.Html.buttonsAccessible, ``Qed.Html.buttonsAccessibleList, ``Qed.Html.elemHasAccessibleName, ``Qed.Html.hasAccessibleNameChild,
  ``Qed.Html.hasAccessibleNameChildren, ``Qed.Html.validAriaRoles, ``Qed.Html.validAriaRolesList, ``Qed.attrsValidAriaRoles,
  ``Qed.Html.labelsAssociated, ``Qed.Html.labelsAssociatedList, ``Qed.Html.containsFormControl, ``Qed.Html.containsFormControlList,
  ``Qed.isFormControlTag, ``Qed.Html.noDuplicateIds, ``Qed.Html.collectIds, ``Qed.Html.collectIdsList, ``Qed.Html.headingsOrdered,
  ``Qed.Html.collectHeadings, ``Qed.Html.collectHeadingsList, ``Qed.Html.htmlHasLang, ``Qed.Html.htmlHasLangList,
  ``Qed.attrValue, ``Qed.hasAttr, ``Qed.hasNonBlankAttr]

private def a11yLeafNames : Array Name := #[
  ``Qed.isNonBlank, ``Qed.isValidAriaRole, ``Qed.headingLevel?, ``Qed.headingLevelsOrderedFrom, ``Qed.listNoDups,
  ``Qed.listNoDups_nil, ``Qed.listNoDups_singleton, ``Qed.listNoDups_ite, ``Qed.collectIdOpt_eq, ``ite_self]

private def styleLeafCoreNames : Array Name := #[``Qed.everyElement, ``Qed.everyElementL, ``Qed.attrClasses, ``Qed.attrRole, ``Qed.hasOneClass,
  ``Qed.Attr.opt_map, ``Qed.attrValue_opt_ne, ``Qed.attrValue_opt_eq, ``Qed.attrsValidAriaRoles_opt_ne]
private def styleReduceCoreNames : Array Name := #[
  ``Qed.roleHasOneOf, ``Qed.tagHasOneOf, ``Qed.roleHas, ``Qed.roleHasOnly, ``Qed.roleLacks, ``Qed.tagLacks, ``Qed.roleHasAll, ``Qed.tagHas,
  ``Qed.noConflictingStyles, ``Qed.hasRole, ``Qed.hasTag, ``Qed.both, ``Qed.either, ``Qed.exactlyOne, ``Qed.allRolesOff, ``Qed.exactlyOneOf,
  ``Qed.exactlyOneOf.go] ++ styleLeafCoreNames ++ a11yReduceNames ++ #[
  ``Qed.Html.imgsHaveAlt_map, ``Qed.Html.buttonsAccessible_map, ``Qed.Html.validAriaRoles_map, ``Qed.Html.labelsAssociated_map,
  ``Qed.Html.noDuplicateIds_map, ``Qed.Html.headingsOrdered_map, ``Qed.Html.htmlHasLang_map, ``Qed.Html.a11yValid_map,
  ``Qed.Html.map, ``Qed.Html.mapChildren, ``Qed.Html.mapAttrs, ``Qed.Html.mapAttrsList, ``Qed.Attr.map, ``Qed.Lang.QedVal.val_id,
  ``Qed.Lang.QedSeqLit.ofList_array, ``Qed.Lang.QedSeqLit.ofList_list, ``Qed.Lang.QedMem.mem_array, ``Qed.Lang.QedMem.mem_list,
  ``Qed.Lang.QedMem.mem_string, ``Qed.Lang.QedMemProp.memProp_array, ``Qed.Lang.QedMemProp.memProp_list, ``Qed.Lang.QedMemProp.memProp_string,
  ``beq_self_eq_true, ``eq_self, ``decide_true, ``decide_false] ++ boolConstSimpNames
private def styleReduceOptNames : Array Name := Qed.viewCoreUnfolds ++ #[
  `Qed.View.mapScope, `Qed.View.mapScopeEach, `Qed.VAttr.mapScope, `Qed.View.memo,
  `Qed.Attr.empty, `Qed.Html.ofOption, `Qed.toString_string, `Qed.withKey, `Qed.ToHref.toHref] ++ Qed.qedForEachHelperNames ++ Qed.qedHtmlHelperNames
private def styleLeafFastNames : Array Name := styleLeafCoreNames ++ boolConstSimpNames ++ #[
  ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.false_eq_true, ``List.all_cons, ``List.all_nil, ``List.any_cons, ``List.any_nil, ``beq_self_eq_true, ``eq_self, ``decide_true, ``decide_false]

private def isUnprovableFalseGoal (g : MVarId) : MetaM Bool := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let isFalseEq := tgt.isFalse || match tgt.eq? with | some (_, l, r) => l.consumeMData.isConstOf ``Bool.false && r.consumeMData.isConstOf ``Bool.true | none => false
  if !isFalseEq then return false
  return (← findLCtxDecl? fun d => do if ← isPropSafe d.type then pure (some ()) else pure none).isNone

@[noinline] private def runStyleLeafClose (g : MVarId) : MetaM (List MVarId) := do
  if ← tryReflGoal g then return []
  let some g1 ← trySimpAll g (← mkCachedSimpCtx "styleLeafFast" styleLeafFastNames).1 | return []
  if ← tryReflGoal g1 then return []
  if ← isUnprovableFalseGoal g1 then return [g1]
  let some g2 ← trySimpAll g1 (← mkSimpCtxWithBase (styleLeafCoreNames ++ a11yReduceNames ++ a11yLeafNames) (cacheKey? := some "styleLeafFull")) #[← Meta.Simp.getSimprocs] | return []
  if ← tryDirectDecide g2 then return []
  if ← tryDirectOmega g2 then return []
  if ← runCloseExhaustiveEnum g2 then return []
  return [g2]

@[noinline] private def reduceOneStyleGoal (g1 : MVarId) : TacticM Unit := do
  if (← g1.withContext (instantiateMVars (← g1.getType))).isFalse then return
  let pureA11y ← isPureA11yGoal g1
  runUnfoldViewHelpers pureA11y
  if let [g] ← getGoals then
    if pureA11y then if ← tryProveA11yCompositional g then setGoals []; return
    if ← tryReflGoal g then setGoals []; return
    if ← tryRestoreM false id (do closeAllGoals tryReflGoal (← splitTargetsRec 32 [g])) then setGoals []; return
  if let g :: rest ← getGoals then
    try
      let env ← getEnv; let used ← collectGoalConsts g false
      let ctx ← mkDynamicSimpCtx (styleReduceOptNames.filter fun n => env.contains n && used.contains n) (some ("styleReduceCore", styleReduceCoreNames)) (withEqns := false)
      setGoals (match ← simpGoalOnly g ctx #[← Meta.Simp.getSimprocs] with | none => rest | some g' => g' :: rest)
    catch _ => pure ()
  if !(← getGoals).isEmpty then
    setGoals (← foldlMeta (← splitTargetsRec 32 (← getGoals)).toArray #[] fun acc g => return acc ++ (← runStyleLeafClose g).toArray).toList

@[noinline] def runStyleReduce (view : Ident) : TacticM Unit := do
  let viewCtx? ← try some <$> mkDynamicSimpCtx #[← realizeGlobalConstNoOverload view] none (withEqns := false) catch _ => pure none
  runSplitFiniteEnums
  forEachGoal fun g0 => do
    if (← g0.withContext (instantiateMVars (← g0.getType))).isFalse then return
    if let some vCtx := viewCtx? then
      match ← simpGoalOnly g0 vCtx with | none => setGoals []; return | some g1 => setGoals [g1]
    else
      evalTactic (← `(tactic| try dsimp only [$view:ident]))
    runSplitFiniteEnums; forEachGoal reduceOneStyleGoal

private def a11yDiagTable : Array (String × String) := #[
  ("imgsHaveAlt", "An `<img>` element in `{v}` is missing an `alt` attribute. Add `alt=\"...\"` (or `alt=\"\"` for decorative images)."),
  ("buttonsAccessible", "A `<button>` or `<a>` element in `{v}` has no accessible name in some branch. Provide non-empty text, `aria-label`, `aria-labelledby`, `title`, or a child `<img>` with non-empty `alt`."),
  ("validAriaRoles", "An element in `{v}` has an unrecognized WAI-ARIA `role` attribute. Use a valid WAI-ARIA 1.2 role name."),
  ("labelsAssociated", "A `<label>` element in `{v}` neither has a non-empty `for` attribute nor wraps a form control (`<input>`, `<select>`, `<textarea>`)."),
  ("noDuplicateIds", "Two elements in `{v}` share the same `id` attribute in some branch. Ensure every non-empty `id` is unique."),
  ("headingsOrdered", "Headings in `{v}` skip a level (e.g. `<h1>` directly to `<h3>`). Use sequential heading levels."),
  ("htmlHasLang", "An `<html>` element in `{v}` is missing a non-empty `lang` attribute (e.g. `<html lang=\"en\">`)."),
  ("a11yValid", "An accessibility check failed in `{v}` (check `<img alt>`, `<button>`/`<a>` accessible names, WAI-ARIA `role`, `<label>` association, unique `id`s, heading order, and `<html lang>`).")]

private def diagnoseStyling (predStr : String) (vName : Name) : String × String :=
  match a11yDiagTable.find? (fun (k, _) => predStr.contains k) with
  | some (_, tmpl) => ("Accessibility invariant", tmpl.replace "{v}" vName.toString)
  | none => ("Styling invariant",
      if predStr.contains "roleLacks" || predStr.contains "tagLacks" then s!"A matching element in `{vName}` carries a forbidden style class in some branch. Remove that style from the matching element or guard it so it cannot apply there."
      else if predStr.contains "exactlyOne" then s!"In some branch of `{vName}`, either none or more than one of the listed roles carries the active style, a role is missing the inactive style, or one of the roles is not rendered."
      else if (predStr.contains "hasRole" || predStr.contains "hasTag") && !(predStr.contains "roleHas" || predStr.contains "tagHas") then s!"No element with the required `role`/tag is rendered in some branch of `{vName}`. Check every conditional branch of `{vName}`."
      else s!"Check that the matching `role`/tag is rendered and receives exactly one allowed style in every branch of `{vName}`.")

@[noinline] private def runDischargeStyling (view nm : Ident) (predLit : StrLit) : TacticM Unit := do
  let (_, g1) ← (← getMainGoal).intro `m
  let g2 ← if (← g1.withContext (Meta.whnf (← g1.getType))).isForall then pure (← g1.intro `_qed_h_assume).2 else pure g1
  let g3? ← match ← g2.withContext <| findLCtxDecl? fun d => do if d.userName == `_qed_h_assume then return (← instantiateMVars d.type).getAppFn.constName? else return none with
    | some c => simpGoalAllHyps g2 (← mkDynamicSimpCtx #[c] none (withEqns := false)) | none => pure (some g2)
  setGoals <| ← match g3? with
    | none => pure []
    | some g3 => g3.withContext do
        let tgt ← instantiateMVars (← g3.getType)
        if let some (_, lhs, _) := tgt.eq? then
          let (fn, args) := (lhs.getAppFn, lhs.getAppArgs)
          if (fn.isConstOf ``Qed.roleHasOneOf || fn.isConstOf ``Qed.tagHasOneOf) && args.size == 4 then
            let gHas ← Meta.mkFreshExprSyntheticOpaqueMVar (mkBoolEqTrue (← Meta.mkAppM (if fn.isConstOf ``Qed.roleHasOneOf then ``Qed.hasRole else ``Qed.hasTag) #[args[1]!, args[3]!]))
            let gMain ← Meta.mkFreshExprSyntheticOpaqueMVar tgt; g3.assign gMain; return [gHas.mvarId!, gMain.mvarId!]
        return [g3]
  withOptions (fun o => maxRecDepth.set o (max (maxRecDepth.get o) 16384)) do forEachGoal fun _ => withFreshHeartbeatsT (runStyleReduce view)
  let predStr := predLit.getString; let (label, diagnosis) := diagnoseStyling predStr view.getId
  Qed.Diag.throwUnsolvedGoals m!"{label} `{nm.getId}` failed in `{view.getId}`:\n  • `{predStr}` does not hold in every state"
    m!"\n\nHint: {diagnosis}" (ref? := some nm)
    (formatGoal? := some fun g => g.withContext do
      let s ← Qed.Diag.ppQedExpr (← g.getType) ["m"]
      return if s == "False" || s == "false = true" then none else some s!"  • view must satisfy:  {s}")

elab "qedStyleReduce " view:ident : tactic => runStyleReduce view
elab "qedDischargeStyling" view:ident nm:ident predLit:str : tactic => withFreshHeartbeatsT (runDischargeStyling view nm predLit)

section InvariantViewParsers
open Lean Parser Qed.Lang
@[command_parser] def invariantCmd : Parser := opaqueP (node `Qed.invariantCmd (
  optional Command.docComment >> withPosition (
    atomic (optional (symbol "private") >> identEq `invariant >> ident >> ":") >> sepBy1 (categoryParser `qedExpr 0) "," >>
    optional (node `Qed.invHoldsIn (atomic (identEq `holds_in) >> ident >> optional (atomic (identEq `assuming) >> categoryParser `qedExpr 0))) >>
    qedOptProof)))
end InvariantViewParsers

section InvariantViewElab
open Lean Elab Command
@[noinline] private def elabInvariantViewCmd (doc? : Option (TSyntax ``Lean.Parser.Command.docComment)) (isPrivate : Bool)
    (name view : Ident) (rawPreds : Array Syntax) (assumeE : Option Syntax) (pf : Option Term) : CommandElabM Unit := do
  let lowered ← Qed.Lang.mapCmd rawPreds fun p => liftMacroM (Qed.Lang.lowerSimpleQedExpr .val p)
  let some p := lowered[0]? | throwErrorAt name "empty view invariant"
  let predStr := String.intercalate ", " (rawPreds.toList.map fun p => (p.reprint.getD "this rule").trimmed)
  let assumeP? ← match assumeE with
    | none => pure none
    | some a =>
        let uA := Qed.Lang.unwrapParens1 a
        let aT ← liftMacroM (Qed.Lang.lowerSimpleQedExpr (if uA.getKind == ``Qed.Lang.qedLam1 || uA.getKind == ``Qed.Lang.qedLamN then .propInv else .val) a)
        some <$> if aT.raw.isIdent then try liftTermElabM (extractInvPred ⟨aT.raw⟩) catch _ => pure aT else pure aT
  let cmd ← Qed.Lang.runPQ do
    let pred ← Qed.Lang.foldlPQ (lowered.extract 1 lowered.size) p fun acc q => `(Qed.both $acc $q)
    let prop ← match assumeP? with
      | some P => `(∀ m, ($P) m → ($pred) ($view m) = true) | none => `(∀ m, ($pred) ($view m) = true)
    match pf with
    | some pfT => `(command| $[$doc?:docComment]? theorem $name:ident : $prop := $pfT)
    | none => `(command| set_option linter.unusedSimpArgs false in $[$doc?:docComment]? theorem $name:ident : $prop := by qedDischargeStyling $view $name $(Syntax.mkStrLit predStr))
  Qed.Lang.elabCmdWithVis isPrivate cmd

@[noinline, command_elab invariantCmd] def elabInvariantCmd : CommandElab := fun stx => do
  let doc? := Qed.Lang.extractOptDoc (stx.getArg 0)
  let isPrivate := (stx.getArg 1).getNumArgs == 1
  let name : Ident := ⟨stx.getArg 3⟩
  let rawPreds := (stx.getArg 5).getSepArgs
  let holdsOpt := stx.getArg 6
  let pf? : Option Term ← match Qed.Lang.parseOptTacSeq (stx.getArg 7) with
    | some tacSeq => some <$> Qed.Lang.runPQ `(by $tacSeq)
    | none => pure none
  if holdsOpt.getNumArgs == 1 then
    let h := holdsOpt.getArg 0
    let view : Ident := ⟨h.getArg 1⟩
    let assumeE? := if (h.getArg 2).getNumArgs == 2 then some ((h.getArg 2).getArg 1) else none
    elabInvariantViewCmd doc? isPrivate name view rawPreds assumeE? pf?
  else
    let fullName := (← getCurrNamespace) ++ name.getId.eraseMacroScopes
    Qed.Verify.Core.elabStaticMetaInv "" fullName #[] #[] name rawPreds pf? doc? isPrivate (allowUserUnfold := true)
end InvariantViewElab
end Qed
