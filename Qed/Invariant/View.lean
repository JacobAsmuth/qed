import Qed.Invariant.Predicates
import Qed.Runtime.Verify

namespace Qed
open Lean Elab Tactic Qed.Verify.Core Qed.ValidLemmas

section A11yCompositionalLemmas
private theorem a11yValid_intro {msg : Type} {h : Html msg}
    (h1 : Html.imgsHaveAlt h = true) (h2 : Html.buttonsAccessible h = true)
    (h3 : Html.validAriaRoles h = true) (h4 : Html.labelsAssociated h = true)
    (h5 : Html.noDuplicateIds h = true) (h6 : Html.headingsOrdered h = true)
    (h7 : Html.htmlHasLang h = true) : Html.a11yValid h = true := by
  simp only [Html.a11yValid, h1, h2, h3, h4, h5, h6, h7, Bool.and_self]

private theorem a11y_eq_ite {α β : Type} (f : α → β) {p : Prop} [Decidable p] {a b : α} {y : β}
    (ht : p → f a = y) (hf : ¬p → f b = y) : f (if p then a else b) = y := by
  by_cases h : p <;> simp only [h, ↓reduceIte] <;> first | exact ht h | exact hf h

private theorem a11y_eq_dite {α β : Type} (f : α → β) {p : Prop} [Decidable p] {a : p → α} {b : ¬p → α} {y : β}
    (ht : ∀ h : p, f (a h) = y) (hf : ∀ h : ¬p, f (b h) = y) : f (if h : p then a h else b h) = y := by
  by_cases h : p <;> simp only [h, ↓reduceDIte] <;> first | exact ht h | exact hf h

private theorem a11y_foldList_append {msg : Type} (step : String → List (Attr msg) → List (Html msg) → Bool → Bool)
    (a b : List (Html msg))
    (ha : Html.foldList (fun _ => true) step true (· && ·) a = true)
    (hb : Html.foldList (fun _ => true) step true (· && ·) b = true) :
    Html.foldList (fun _ => true) step true (· && ·) (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
      simp only [List.cons_append, Html.foldList, Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, ih ha.2⟩

private theorem a11y_foldList_append_nil {msg α : Type} (step : String → List (Attr msg) → List (Html msg) → List α → List α)
    (a b : List (Html msg))
    (ha : Html.foldList (fun _ => []) step [] (· ++ ·) a = [])
    (hb : Html.foldList (fun _ => []) step [] (· ++ ·) b = []) :
    Html.foldList (fun _ => []) step [] (· ++ ·) (a ++ b) = [] := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
      simp only [List.cons_append, Html.foldList, List.append_eq_nil_iff] at ha ⊢
      exact ⟨ha.1, ih ha.2⟩

local macro "a11y_comp_lemmas" nm:ident fn:ident flist:ident " | " pred:term : command => do
  let eNm := Lean.mkIdent (nm.getId.appendAfter "_elem")
  let cNm := Lean.mkIdent (nm.getId.appendAfter "_cons")
  let aNm := Lean.mkIdent (nm.getId.appendAfter "_append")
  `(private theorem $eNm {msg : Type} {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)}
      (hp : ($pred) tag attrs kids = true) (hk : $flist kids = true) : $fn (.element tag attrs kids) = true := by
      change (($pred) tag attrs kids && $flist kids) = true; simp only [hp, hk, Bool.and_self]
    private theorem $cNm {msg : Type} {c : Html msg} {cs : List (Html msg)}
      (hc : $fn c = true) (hcs : $flist cs = true) : $flist (c :: cs) = true := by
      change ($fn c && $flist cs) = true; simp only [hc, hcs, Bool.and_self]
    private theorem $aNm {msg : Type} {a b : List (Html msg)}
      (ha : $flist a = true) (hb : $flist b = true) : $flist (a ++ b) = true := a11y_foldList_append _ a b ha hb)

a11y_comp_lemmas a11yImgs Html.imgsHaveAlt Html.imgsHaveAltList | (fun tag attrs _ => tag != "img" || hasAttr "alt" attrs)
a11y_comp_lemmas a11yBtns Html.buttonsAccessible Html.buttonsAccessibleList | (fun tag attrs kids => !(tag == "button" || tag == "a") || Html.elemHasAccessibleName attrs kids)
a11y_comp_lemmas a11yRoles Html.validAriaRoles Html.validAriaRolesList | (fun _ attrs _ => attrsValidAriaRoles attrs)
a11y_comp_lemmas a11yLabels Html.labelsAssociated Html.labelsAssociatedList | (fun tag attrs kids => tag != "label" || hasNonBlankAttr "for" attrs || Html.containsFormControlList kids)
a11y_comp_lemmas a11yLang Html.htmlHasLang Html.htmlHasLangList | (fun tag attrs _ => tag != "html" || hasNonBlankAttr "lang" attrs)

private theorem a11yLabels_of_ctrl {msg : Type} {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)}
    (hc : Html.containsFormControlList kids = true) :
    (tag != "label" || hasNonBlankAttr "for" attrs || Html.containsFormControlList kids) = true := by
  simp only [hc, Bool.or_true]
private theorem a11yCtrlList_here {msg : Type} {c : Html msg} {cs : List (Html msg)}
    (hc : Html.containsFormControl c = true) : Html.containsFormControlList (c :: cs) = true := by
  change (Html.containsFormControl c || Html.containsFormControlList cs) = true; simp only [hc, Bool.true_or]
private theorem a11yCtrlList_there {msg : Type} {c : Html msg} {cs : List (Html msg)}
    (hcs : Html.containsFormControlList cs = true) : Html.containsFormControlList (c :: cs) = true := by
  change (Html.containsFormControl c || Html.containsFormControlList cs) = true; simp only [hcs, Bool.or_true]
private theorem a11yCtrl_tag {msg : Type} {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)}
    (ht : isFormControlTag tag = true) : Html.containsFormControl (.element tag attrs kids) = true := by
  change (isFormControlTag tag || Html.containsFormControlList kids) = true; simp only [ht, Bool.true_or]
private theorem a11yCtrl_kids {msg : Type} {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)}
    (hk : Html.containsFormControlList kids = true) : Html.containsFormControl (.element tag attrs kids) = true := by
  change (isFormControlTag tag || Html.containsFormControlList kids) = true; simp only [hk, Bool.or_true]

private theorem a11yRoles_attr_role {msg : Type} {v : String} {r : List (Attr msg)}
    (hv : isValidAriaRole v = true) (hr : attrsValidAriaRoles r = true) : attrsValidAriaRoles (Attr.attr "role" v :: r) = true := by
  simp only [attrsValidAriaRoles, hv, Bool.or_true, Bool.true_and, hr]
private theorem a11yRoles_opt_ne {msg : Type} {k v : String} {r : List (Attr msg)}
    (hk : (k == "role") = false) (hr : attrsValidAriaRoles r = true) : attrsValidAriaRoles (Attr.opt k v :: r) = true := by
  rw [attrsValidAriaRoles_opt_ne k v r hk]; exact hr
private theorem a11yAttrRoles_append {msg : Type} {a b : List (Attr msg)}
    (ha : attrsValidAriaRoles a = true) (hb : attrsValidAriaRoles b = true) : attrsValidAriaRoles (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
      cases x <;> simp only [List.cons_append, attrsValidAriaRoles, Bool.and_eq_true] at ha ⊢
      all_goals first | exact ⟨ha.1, ih ha.2⟩ | exact ih ha

private theorem a11yAttrVal_opt_eq_none {msg : Type} {k v : String} {r : List (Attr msg)}
    (hr : attrValue k r = none) : attrValue k (Attr.opt k v :: r) = if v == "" then none else some v := by
  rw [attrValue_opt_eq, hr]
private theorem a11yAttrVal_append_none {msg : Type} {key : String} {a b : List (Attr msg)}
    (ha : attrValue key a = none) : attrValue key (a ++ b) = attrValue key b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      cases x with
      | attr k v =>
          simp only [attrValue] at ha; split at ha
          · cases ha
          · rename_i hne; simp only [List.cons_append, attrValue, hne, Bool.false_eq_true, ↓reduceIte]; exact ih ha
      | signalAttr n k v =>
          simp only [attrValue] at ha; split at ha
          · cases ha
          · rename_i hne; simp only [List.cons_append, attrValue, hne, Bool.false_eq_true, ↓reduceIte]; exact ih ha
      | _ => exact ih ha

private theorem a11yHd_elem_none {msg : Type} {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)}
    (ht : headingLevel? tag = none) (hk : Html.collectHeadingsList kids = []) : Html.collectHeadings (.element tag attrs kids) = [] := by
  change (match headingLevel? tag with | some lvl => lvl :: Html.collectHeadingsList kids | none => Html.collectHeadingsList kids) = []
  simp only [ht, hk]
private theorem a11yHd_cons_nil {msg : Type} {c : Html msg} {cs : List (Html msg)}
    (hc : Html.collectHeadings c = []) (hcs : Html.collectHeadingsList cs = []) : Html.collectHeadingsList (c :: cs) = [] := by
  change Html.collectHeadings c ++ Html.collectHeadingsList cs = []; simp only [hc, hcs, List.nil_append]
private theorem a11yHd_append_nil {msg : Type} {a b : List (Html msg)}
    (ha : Html.collectHeadingsList a = []) (hb : Html.collectHeadingsList b = []) : Html.collectHeadingsList (a ++ b) = [] :=
  a11y_foldList_append_nil _ a b ha hb
private theorem a11yHdOrdered_of_nil {msg : Type} {h : Html msg} (hh : Html.collectHeadings h = []) : Html.headingsOrdered h = true := by
  simp only [Html.headingsOrdered, hh]; rfl

private theorem a11yIds_elem_none {msg : Type} {tag : String} {attrs : List (Attr msg)} {kids : List (Html msg)} {ids : List String}
    (ha : attrValue "id" attrs = none) (hk : Html.collectIdsList kids = ids) : Html.collectIds (.element tag attrs kids) = ids := by
  change (match attrValue "id" attrs with | some v => if v.isEmpty then Html.collectIdsList kids else v :: Html.collectIdsList kids | none => Html.collectIdsList kids) = ids
  simp only [ha, hk]
private theorem a11yIds_elem_opt {msg : Type} {tag v : String} {attrs : List (Attr msg)} {kids : List (Html msg)}
    (ha : attrValue "id" attrs = if v == "" then none else some v) (hk : Html.collectIdsList kids = []) :
    Html.collectIds (.element tag attrs kids) = if v == "" then [] else [v] := by
  change (match attrValue "id" attrs with | some x => if x.isEmpty then Html.collectIdsList kids else x :: Html.collectIdsList kids | none => Html.collectIdsList kids) = _
  rw [ha, hk]; cases hv : (v == "") <;> simp only [Bool.false_eq_true, ↓reduceIte]
  have hne : v.isEmpty = false := by simpa [String.isEmpty] using hv
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
private theorem a11yIds_cons_nil_l {msg : Type} {c : Html msg} {cs : List (Html msg)} {ids : List String}
    (hc : Html.collectIds c = []) (hcs : Html.collectIdsList cs = ids) : Html.collectIdsList (c :: cs) = ids := by
  change Html.collectIds c ++ Html.collectIdsList cs = ids; simp only [hc, hcs, List.nil_append]
private theorem a11yIds_cons_nil_r {msg : Type} {c : Html msg} {cs : List (Html msg)} {ids : List String}
    (hc : Html.collectIds c = ids) (hcs : Html.collectIdsList cs = []) : Html.collectIdsList (c :: cs) = ids := by
  change Html.collectIds c ++ Html.collectIdsList cs = ids; simp only [hc, hcs, List.append_nil]
private theorem a11yIds_append_nil {msg : Type} {a b : List (Html msg)}
    (ha : Html.collectIdsList a = []) (hb : Html.collectIdsList b = []) : Html.collectIdsList (a ++ b) = [] :=
  a11y_foldList_append_nil _ a b ha hb
private theorem a11yNoDupIds_of_eq {msg : Type} {h : Html msg} {ids : List String}
    (heq : Html.collectIds h = ids) (hnd : listNoDups ids = true) : Html.noDuplicateIds h = true := by
  simp only [Html.noDuplicateIds, heq, hnd]
private theorem a11yListNoDups_opt (v : String) : listNoDups (if v == "" then [] else [v]) = true := by
  cases (v == "") <;> rfl
private theorem a11yRoles_step_true {msg : Type} {a : Attr msg} {r : List (Attr msg)}
    (ha : attrsValidAriaRoles [a] = true) (hr : attrsValidAriaRoles r = true) : attrsValidAriaRoles (a :: r) = true := by
  cases a <;> simp only [attrsValidAriaRoles, Bool.and_true, Bool.and_eq_true] at ha ⊢ <;> first | exact hr | exact ⟨ha, hr⟩
private theorem a11yAttrVal_skip {msg : Type} {key : String} {a : Attr msg} {r : List (Attr msg)}
    (ha : attrValue key [a] = none) : attrValue key (a :: r) = attrValue key r := by
  cases a with
  | attr k v =>
      simp only [attrValue] at ha ⊢; split at ha
      · cases ha
      · rename_i hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
  | signalAttr _ k v =>
      simp only [attrValue] at ha ⊢; split at ha
      · cases ha
      · rename_i hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl
end A11yCompositionalLemmas

private inductive A11yFoldKind where | imgs | btns | roles | labels | lang deriving BEq
private def A11yFoldKind.names : A11yFoldKind → Name × Name × Name × Name × Name × Name × Name
  | .imgs   => (``Html.imgsHaveAlt, ``Html.imgsHaveAltList, ``a11yImgs_elem, ``a11yImgs_cons, ``a11yImgs_append, ``Html.imgsHaveAlt_map, ``Html.imgsHaveAlt_canonical)
  | .btns   => (``Html.buttonsAccessible, ``Html.buttonsAccessibleList, ``a11yBtns_elem, ``a11yBtns_cons, ``a11yBtns_append, ``Html.buttonsAccessible_map, ``Html.buttonsAccessible_canonical)
  | .roles  => (``Html.validAriaRoles, ``Html.validAriaRolesList, ``a11yRoles_elem, ``a11yRoles_cons, ``a11yRoles_append, ``Html.validAriaRoles_map, ``Html.validAriaRoles_canonical)
  | .labels => (``Html.labelsAssociated, ``Html.labelsAssociatedList, ``a11yLabels_elem, ``a11yLabels_cons, ``a11yLabels_append, ``Html.labelsAssociated_map, ``Html.labelsAssociated_canonical)
  | .lang   => (``Html.htmlHasLang, ``Html.htmlHasLangList, ``a11yLang_elem, ``a11yLang_cons, ``a11yLang_append, ``Html.htmlHasLang_map, ``Html.htmlHasLang_canonical)

private def isRflTrue (e : Expr) : MetaM Bool := do
  try Meta.withTransparency .default (Meta.isDefEq e (mkConst ``Bool.true)) catch _ => pure false
private def isRflNone (ty e : Expr) : MetaM Bool := do
  try Meta.withTransparency .default (Meta.isDefEq e (mkApp (mkConst ``Option.none [Level.zero]) ty)) catch _ => pure false

private def mkSingletonAttr (msgTy hd : Expr) : Expr :=
  let aTy := mkApp (mkConst ``Attr) msgTy
  mkApp3 (mkConst ``List.cons [Level.zero]) aTy hd (mkApp (mkConst ``List.nil [Level.zero]) aTy)

private def proveIteEq (fnExpr rhs expr : Expr) (proveRec : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let a := expr.getAppArgs
  let β ← Meta.inferType rhs
  if expr.isAppOfArity ``ite 5 then
    let some pt ← Meta.withLocalDeclD `_h a[1]! fun fv => do (← proveRec a[3]!).mapM (Meta.mkLambdaFVars #[fv] ·) | return none
    let some pf ← Meta.withLocalDeclD `_h (mkApp (mkConst ``Not) a[1]!) fun fv => do (← proveRec a[4]!).mapM (Meta.mkLambdaFVars #[fv] ·) | return none
    return some (mkAppN (mkConst ``a11y_eq_ite) #[a[0]!, β, fnExpr, a[1]!, a[2]!, a[3]!, a[4]!, rhs, pt, pf])
  if expr.isAppOfArity ``dite 5 then
    let some pt ← Meta.withLocalDeclD `_h a[1]! fun fv => do (← proveRec (mkApp a[3]! fv).headBeta).mapM (Meta.mkLambdaFVars #[fv] ·) | return none
    let some pf ← Meta.withLocalDeclD `_h (mkApp (mkConst ``Not) a[1]!) fun fv => do (← proveRec (mkApp a[4]! fv).headBeta).mapM (Meta.mkLambdaFVars #[fv] ·) | return none
    return some (mkAppN (mkConst ``a11y_eq_dite) #[a[0]!, β, fnExpr, a[1]!, a[2]!, a[3]!, a[4]!, rhs, pt, pf])
  return none

private def proveIteBool (fnExpr expr : Expr) (proveRec : Expr → MetaM (Option Expr)) : MetaM (Option Expr) :=
  proveIteEq fnExpr (mkConst ``Bool.true) expr proveRec

@[noinline] private partial def proveValidAriaRoleVal (v : Expr) (fuel : Nat := 16) : MetaM (Option Expr) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      let v := stripLetE 64 v
      if let some s := strLitVal? v then return if Qed.isValidAriaRole s then some rflBoolTrue else none
      if v.isAppOfArity ``ite 5 || v.isAppOfArity ``dite 5 then
        return ← proveIteBool (mkConst ``Qed.isValidAriaRole) v (proveValidAriaRoleVal · fuel)
      return none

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
        let hd := stripLetE 64 a[1]!; let tl := a[2]!
        let some hr ← proveAttrsValidRoles msgTy tl fuel | return none
        let hArgs := hd.getAppArgs
        if hd.isAppOfArity ``Attr.opt 3 then
          if let some ks := strLitVal? hArgs[1]! then
            if ks != "role" then return some (mkAppN (mkConst ``a11yRoles_opt_ne) #[msgTy, hArgs[1]!, hArgs[2]!, tl, rflBoolFalse, hr])
        if hd.isAppOfArity ``Attr.attr 3 && strLitVal? hArgs[1]! == some "role" then
          if let some hv ← proveValidAriaRoleVal hArgs[2]! 16 then
            return some (mkAppN (mkConst ``a11yRoles_attr_role) #[msgTy, hArgs[2]!, tl, hv, hr])
        if hd.isAppOfArity ``Qed.ariaRole 2 then
          if let some hv ← proveValidAriaRoleVal hArgs[1]! 16 then
            return some (mkAppN (mkConst ``a11yRoles_attr_role) #[msgTy, hArgs[1]!, tl, hv, hr])
        if hd.isAppOfArity ``ite 5 || hd.isAppOfArity ``dite 5 then
          let fnE := Expr.lam `_a (mkApp (mkConst ``Attr) msgTy)
            (mkApp2 (mkConst ``attrsValidAriaRoles) msgTy (mkApp3 (mkConst ``List.cons [Level.zero]) (mkApp (mkConst ``Attr) msgTy) (.bvar 0) tl)) .default
          return ← proveIteBool fnE hd fun br =>
            proveAttrsValidRoles msgTy (mkApp3 (mkConst ``List.cons [Level.zero]) (mkApp (mkConst ``Attr) msgTy) br tl) fuel
        if ← isRflTrue (mkApp2 (mkConst ``attrsValidAriaRoles) msgTy (mkSingletonAttr msgTy hd)) then
          return some (mkAppN (mkConst ``a11yRoles_step_true) #[msgTy, hd, tl, rflBoolTrue, hr])
        return none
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
          if let some hc ← proveContainsCtrl msgTy a[1]! fuel then
            return some (mkAppN (mkConst ``a11yCtrlList_here) #[msgTy, a[1]!, a[2]!, hc])
          if let some hcs ← proveContainsCtrlList msgTy a[2]! fuel then
            return some (mkAppN (mkConst ``a11yCtrlList_there) #[msgTy, a[1]!, a[2]!, hcs])
        return none

mutual
  @[noinline] private partial def proveAllElem (kind : A11yFoldKind) (msgTy node : Expr) (fuel : Nat := 256) : MetaM (Option Expr) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
        let (fnNm, _, elemLem, _, _, mapLem, canonLem) := kind.names
        let node := stripLetE 64 node; let a := node.getAppArgs; let c? := node.getAppFn.constName?
        if node.isAppOfArity ``Html.text 2 || node.isAppOfArity ``Qed.text 4 || node.isAppOfArity ``Html.empty 1 then return some rflBoolTrue
        if node.isAppOfArity ``Html.ofOption 2 then
          let opt := stripLetE 64 a[1]!
          if opt.isAppOfArity ``Option.none 1 then return some rflBoolTrue
          if opt.isAppOfArity ``Option.some 2 then return ← proveAllElem kind msgTy opt.getAppArgs[1]! fuel
          return none
        if node.isAppOfArity ``Html.map 4 then
          if let some h ← proveAllElem kind a[0]! a[3]! fuel then
            return some (← Meta.mkEqTrans (mkAppN (mkConst mapLem) #[a[0]!, a[1]!, a[2]!, a[3]!]) h)
        if node.isAppOfArity ``Html.canonical 2 then
          if let some h ← proveAllElem kind msgTy a[1]! fuel then
            return some (← Meta.mkEqTrans (mkApp2 (mkConst canonLem) msgTy a[1]!) h)
        if node.isAppOfArity ``Html.element 4 || node.isAppOfArity ``Qed.el 4 then
          let (tagE, attrsE, kidsE) := (a[1]!, a[2]!, a[3]!)
          let some tagS := strLitVal? tagE | return none
          let stepPf? : Option Expr ← match kind with
            | .imgs =>
                if tagS != "img" then pure (some rflBoolTrue)
                else if ← isRflTrue (mkApp2 (mkConst ``hasAttr) msgTy (toExpr "alt") |> (mkApp · attrsE)) then pure (some rflBoolTrue) else pure none
            | .btns =>
                if tagS != "button" && tagS != "a" then pure (some rflBoolTrue)
                else if ← isRflTrue (mkApp3 (mkConst ``Html.elemHasAccessibleName) msgTy attrsE kidsE) then pure (some rflBoolTrue) else pure none
            | .roles => proveAttrsValidRoles msgTy attrsE 128
            | .labels =>
                if tagS != "label" then pure (some rflBoolTrue)
                else if let some hc ← proveContainsCtrl.proveContainsCtrlList msgTy kidsE 64 then
                  pure (some (mkAppN (mkConst ``a11yLabels_of_ctrl) #[msgTy, tagE, attrsE, kidsE, hc]))
                else if ← isRflTrue (mkApp3 (mkConst ``hasNonBlankAttr) msgTy (toExpr "for") attrsE) then pure (some rflBoolTrue)
                else pure none
            | .lang =>
                if tagS != "html" then pure (some rflBoolTrue)
                else if ← isRflTrue (mkApp3 (mkConst ``hasNonBlankAttr) msgTy (toExpr "lang") attrsE) then pure (some rflBoolTrue) else pure none
          let some hp := stepPf? | return none
          let some hk ← proveAllElemList kind msgTy kidsE fuel | return none
          return some (mkAppN (mkConst elemLem) #[msgTy, tagE, attrsE, kidsE, hp, hk])
        if node.isAppOfArity ``ite 5 || node.isAppOfArity ``dite 5 then
          return ← proveIteBool (mkApp (mkConst fnNm) msgTy) node (proveAllElem kind msgTy · fuel)
        if c? == some ``Qed.withKey && a.size == 3 then
          if let some unf ← Meta.unfoldDefinition? node then return ← proveAllElem kind msgTy unf fuel
        return none

  @[noinline] private partial def proveAllElemList (kind : A11yFoldKind) (msgTy kids : Expr) (fuel : Nat := 256) : MetaM (Option Expr) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
        let (_, flistNm, _, consLem, appLem, _, _) := kind.names
        let kids := stripLetE 64 kids; let a := kids.getAppArgs
        if kids.isAppOfArity ``List.nil 1 then return some rflBoolTrue
        if kids.isAppOfArity ``List.cons 3 then
          let some hc ← proveAllElem kind msgTy a[1]! fuel | return none
          let some hcs ← proveAllElemList kind msgTy a[2]! fuel | return none
          return some (mkAppN (mkConst consLem) #[msgTy, a[1]!, a[2]!, hc, hcs])
        if kids.isAppOfArity ``HAppend.hAppend 6 then
          let some ha ← proveAllElemList kind msgTy a[4]! fuel | return none
          let some hb ← proveAllElemList kind msgTy a[5]! fuel | return none
          return some (mkAppN (mkConst appLem) #[msgTy, a[4]!, a[5]!, ha, hb])
        if kids.isAppOfArity ``ite 5 || kids.isAppOfArity ``dite 5 then
          return ← proveIteBool (mkApp (mkConst flistNm) msgTy) kids (proveAllElemList kind msgTy · fuel)
        return none
end

mutual
  @[noinline] private partial def proveHdNil (msgTy node : Expr) (fuel : Nat := 256) : MetaM (Option Expr) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
        let node := stripLetE 64 node; let a := node.getAppArgs
        let nilNat := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
        if node.isAppOfArity ``Html.text 2 || node.isAppOfArity ``Qed.text 4 || node.isAppOfArity ``Html.empty 1 then return some (← Meta.mkEqRefl nilNat)
        if node.isAppOfArity ``Html.ofOption 2 then
          let opt := stripLetE 64 a[1]!
          if opt.isAppOfArity ``Option.none 1 then return some (← Meta.mkEqRefl nilNat)
          if opt.isAppOfArity ``Option.some 2 then return ← proveHdNil msgTy opt.getAppArgs[1]! fuel
          return none
        if node.isAppOfArity ``Html.element 4 || node.isAppOfArity ``Qed.el 4 then
          let (tagE, attrsE, kidsE) := (a[1]!, a[2]!, a[3]!)
          let some tagS := strLitVal? tagE | return none
          if (Qed.headingLevel? tagS).isSome then return none
          let some hk ← proveHdListNil msgTy kidsE fuel | return none
          return some (mkAppN (mkConst ``a11yHd_elem_none) #[msgTy, tagE, attrsE, kidsE, ← Meta.mkEqRefl (mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``Nat)), hk])
        if node.isAppOfArity ``ite 5 || node.isAppOfArity ``dite 5 then
          return ← proveIteEq (mkApp (mkConst ``Html.collectHeadings) msgTy) nilNat node (proveHdNil msgTy · fuel)
        return none

  @[noinline] private partial def proveHdListNil (msgTy kids : Expr) (fuel : Nat := 256) : MetaM (Option Expr) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
        let kids := stripLetE 64 kids; let a := kids.getAppArgs
        let nilNat := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
        if kids.isAppOfArity ``List.nil 1 then return some (← Meta.mkEqRefl nilNat)
        if kids.isAppOfArity ``List.cons 3 then
          let some hc ← proveHdNil msgTy a[1]! fuel | return none
          let some hcs ← proveHdListNil msgTy a[2]! fuel | return none
          return some (mkAppN (mkConst ``a11yHd_cons_nil) #[msgTy, a[1]!, a[2]!, hc, hcs])
        if kids.isAppOfArity ``HAppend.hAppend 6 then
          let some ha ← proveHdListNil msgTy a[4]! fuel | return none
          let some hb ← proveHdListNil msgTy a[5]! fuel | return none
          return some (mkAppN (mkConst ``a11yHd_append_nil) #[msgTy, a[4]!, a[5]!, ha, hb])
        if kids.isAppOfArity ``ite 5 || kids.isAppOfArity ``dite 5 then
          return ← proveIteEq (mkApp (mkConst ``Html.collectHeadingsList) msgTy) nilNat kids (proveHdListNil msgTy · fuel)
        return none
end

private inductive IdAttrRes where | none | optId (v : Expr)
private def strOptNone : Expr := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``String)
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
        let hd := stripLetE 64 a[1]!; let tl := a[2]!
        let hArgs := hd.getAppArgs
        if hd.isAppOfArity ``Attr.opt 3 then
          if let some ks := strLitVal? hArgs[1]! then
            if ks != "id" then
              let some (rt, ht) ← proveAttrIdVal msgTy tl fuel | return none
              return some (rt, ← Meta.mkEqTrans (mkAppN (mkConst ``attrValue_opt_ne) #[msgTy, toExpr "id", hArgs[1]!, hArgs[2]!, tl, rflBoolFalse]) ht)
            else
              let some (.none, ht) ← proveAttrIdVal msgTy tl fuel | return none
              return some (.optId hArgs[2]!, mkAppN (mkConst ``a11yAttrVal_opt_eq_none) #[msgTy, toExpr "id", hArgs[2]!, tl, ht])
        if hd.isAppOfArity ``ite 5 || hd.isAppOfArity ``dite 5 then
          let some (rt, ht) ← proveAttrIdVal msgTy tl fuel | return none
          let fnE := Expr.lam `_a (mkApp (mkConst ``Attr) msgTy)
            (mkApp3 (mkConst ``attrValue) msgTy (toExpr "id") (mkApp3 (mkConst ``List.cons [Level.zero]) (mkApp (mkConst ``Attr) msgTy) (.bvar 0) tl)) .default
          let some hite ← proveIteEq fnE (mkApp3 (mkConst ``attrValue) msgTy (toExpr "id") tl) hd (fun br => do
            if ← isRflNone (mkConst ``String) (mkApp3 (mkConst ``attrValue) msgTy (toExpr "id") (mkSingletonAttr msgTy br)) then
              return some (mkAppN (mkConst ``a11yAttrVal_skip) #[msgTy, toExpr "id", br, tl, ← Meta.mkEqRefl strOptNone])
            return none) | return none
          return some (rt, ← Meta.mkEqTrans hite ht)
        if ← isRflNone (mkConst ``String) (mkApp3 (mkConst ``attrValue) msgTy (toExpr "id") (mkSingletonAttr msgTy hd)) then
          let some (rt, ht) ← proveAttrIdVal msgTy tl fuel | return none
          return some (rt, ← Meta.mkEqTrans (mkAppN (mkConst ``a11yAttrVal_skip) #[msgTy, toExpr "id", hd, tl, ← Meta.mkEqRefl strOptNone]) ht)
        return none
      return none

private inductive IdListRes where | nil | opt (v : Expr)
private def IdListRes.toExpr : IdListRes → Expr
  | .nil => strListNil
  | .opt v =>
      let beq := mkApp4 (mkConst ``BEq.beq [Level.zero]) (mkConst ``String)
        (mkApp2 (mkConst ``instBEqOfDecidableEq [Level.zero]) (mkConst ``String) (mkConst ``instDecidableEqString)) v (Lean.toExpr "")
      let cond := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) beq (mkConst ``Bool.true)
      mkApp5 (mkConst ``ite [Level.one]) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) cond
        (mkApp2 (mkConst ``instDecidableEqBool) beq (mkConst ``Bool.true))
        strListNil (mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``String) v strListNil)

mutual
  @[noinline] private partial def proveCollectIds (msgTy node : Expr) (fuel : Nat := 256) : MetaM (Option (IdListRes × Expr)) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
        let node := stripLetE 64 node; let a := node.getAppArgs
        if node.isAppOfArity ``Html.text 2 || node.isAppOfArity ``Qed.text 4 || node.isAppOfArity ``Html.empty 1 then return some (.nil, ← Meta.mkEqRefl strListNil)
        if node.isAppOfArity ``Html.ofOption 2 then
          let opt := stripLetE 64 a[1]!
          if opt.isAppOfArity ``Option.none 1 then return some (.nil, ← Meta.mkEqRefl strListNil)
          if opt.isAppOfArity ``Option.some 2 then return ← proveCollectIds msgTy opt.getAppArgs[1]! fuel
          return none
        if node.isAppOfArity ``Html.element 4 || node.isAppOfArity ``Qed.el 4 then
          let (tagE, attrsE, kidsE) := (a[1]!, a[2]!, a[3]!)
          let some (ra, ha) ← proveAttrIdVal msgTy attrsE 128 | return none
          let some (rk, hk) ← proveCollectIdsList msgTy kidsE fuel | return none
          match ra, rk with
          | .none, rk => return some (rk, mkAppN (mkConst ``a11yIds_elem_none) #[msgTy, tagE, attrsE, kidsE, rk.toExpr, ha, hk])
          | .optId v, .nil => return some (.opt v, mkAppN (mkConst ``a11yIds_elem_opt) #[msgTy, tagE, v, attrsE, kidsE, ha, hk])
          | _, _ => return none
        if node.isAppOfArity ``ite 5 || node.isAppOfArity ``dite 5 then
          let r1? ← if node.isAppOfArity ``ite 5 then
              (← proveCollectIds msgTy a[3]! fuel).mapM fun (r, _) => pure r
            else
              Meta.withLocalDeclD `_h a[1]! fun fv => do
                let some (r, _) ← proveCollectIds msgTy (mkApp a[3]! fv).headBeta fuel | return none
                if r.toExpr.containsFVar fv.fvarId! then return none else return some r
          let some r1 := r1? | return none
          let rhs := r1.toExpr
          let some h ← proveIteEq (mkApp (mkConst ``Html.collectIds) msgTy) rhs node (fun br => do
            let some (r, pf) ← proveCollectIds msgTy br fuel | return none
            if ← Meta.isDefEq r.toExpr rhs then return some pf else return none) | return none
          return some (r1, h)
        return none

  @[noinline] private partial def proveCollectIdsList (msgTy kids : Expr) (fuel : Nat := 256) : MetaM (Option (IdListRes × Expr)) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
        let kids := stripLetE 64 kids; let a := kids.getAppArgs
        if kids.isAppOfArity ``List.nil 1 then return some (.nil, ← Meta.mkEqRefl strListNil)
        if kids.isAppOfArity ``List.cons 3 then
          let some (rc, hc) ← proveCollectIds msgTy a[1]! fuel | return none
          let some (rcs, hcs) ← proveCollectIdsList msgTy a[2]! fuel | return none
          match rc, rcs with
          | .nil, rcs => return some (rcs, mkAppN (mkConst ``a11yIds_cons_nil_l) #[msgTy, a[1]!, a[2]!, rcs.toExpr, hc, hcs])
          | rc, .nil => return some (rc, mkAppN (mkConst ``a11yIds_cons_nil_r) #[msgTy, a[1]!, a[2]!, rc.toExpr, hc, hcs])
          | _, _ => return none
        if kids.isAppOfArity ``HAppend.hAppend 6 then
          let some (.nil, ha) ← proveCollectIdsList msgTy a[4]! fuel | return none
          let some (.nil, hb) ← proveCollectIdsList msgTy a[5]! fuel | return none
          return some (.nil, mkAppN (mkConst ``a11yIds_append_nil) #[msgTy, a[4]!, a[5]!, ha, hb])
        if kids.isAppOfArity ``ite 5 || kids.isAppOfArity ``dite 5 then
          let some h ← proveIteEq (mkApp (mkConst ``Html.collectIdsList) msgTy) strListNil kids (fun br => do
            let some (.nil, pf) ← proveCollectIdsList msgTy br fuel | return none
            return some pf) | return none
          return some (.nil, h)
        return none
end

@[noinline] private def proveNoDupIdsComp (msgTy hExpr : Expr) : MetaM (Option Expr) := do
  match ← proveCollectIds msgTy hExpr with
  | some (.nil, heq) => return some (mkApp5 (mkConst ``a11yNoDupIds_of_eq) msgTy hExpr strListNil heq (mkConst ``listNoDups_nil))
  | some (.opt v, heq) => return some (mkApp5 (mkConst ``a11yNoDupIds_of_eq) msgTy hExpr (IdListRes.opt v).toExpr heq (mkApp (mkConst ``a11yListNoDups_opt) v))
  | none => return none

@[noinline] private def proveHdOrderedComp (msgTy hExpr : Expr) : MetaM (Option Expr) := do
  return (← proveHdNil msgTy hExpr).map fun hh => mkApp3 (mkConst ``a11yHdOrdered_of_nil) msgTy hExpr hh

@[noinline] private def proveSingleA11yPred (fnNm : Name) (msgTy hExpr : Expr) : MetaM (Option Expr) := do
  match fnNm with
  | ``Qed.imgsHaveAlt | ``Qed.Html.imgsHaveAlt => proveAllElem .imgs msgTy hExpr
  | ``Qed.buttonsAccessible | ``Qed.Html.buttonsAccessible => proveAllElem .btns msgTy hExpr
  | ``Qed.validAriaRoles | ``Qed.Html.validAriaRoles => proveAllElem .roles msgTy hExpr
  | ``Qed.labelsAssociated | ``Qed.Html.labelsAssociated => proveAllElem .labels msgTy hExpr
  | ``Qed.htmlHasLang | ``Qed.Html.htmlHasLang => proveAllElem .lang msgTy hExpr
  | ``Qed.headingsOrdered | ``Qed.Html.headingsOrdered => proveHdOrderedComp msgTy hExpr
  | ``Qed.noDuplicateIds | ``Qed.Html.noDuplicateIds => proveNoDupIdsComp msgTy hExpr
  | ``Qed.a11yValid | ``Qed.Html.a11yValid =>
      let some h1 ← proveAllElem .imgs msgTy hExpr | return none
      let some h2 ← proveAllElem .btns msgTy hExpr | return none
      let some h3 ← proveAllElem .roles msgTy hExpr | return none
      let some h4 ← proveAllElem .labels msgTy hExpr | return none
      let some h5 ← proveNoDupIdsComp msgTy hExpr | return none
      let some h6 ← proveHdOrderedComp msgTy hExpr | return none
      let some h7 ← proveAllElem .lang msgTy hExpr | return none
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
    if ← Meta.isDefEq (← Meta.inferType pf) (← g.getType) then
      g.assign pf; return true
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
