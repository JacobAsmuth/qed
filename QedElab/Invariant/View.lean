module
public import Qed.Invariant.Predicates
public import QedElab.Runtime.Verify

public section

namespace Qed
open Lean Elab Tactic Qed.Verify.Core Qed.ValidLemmas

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
        if hd.isAppOfArity ``Qed.optAttrMap 5 then
          if let some ks := strLitVal? hArgs[3]! then
            if ks != "role" then return some (mkAppN (mkConst ``a11yRoles_optAttrMap_ne) #[msgTy, hArgs[1]!, hArgs[2]!, hArgs[3]!, hArgs[4]!, tl, rflBoolFalse, hr])
        if hd.isAppOfArity ``Qed.toStyleAttr 4 then
          match hArgs[2]!.getAppFn.constName? with
          | some ``Qed.instToStyleAttrString => return some (mkAppN (mkConst ``a11yRoles_toStyleAttr_string) #[msgTy, hArgs[3]!, tl, hr])
          | some ``Qed.instToStyleAttrOptionStyle => return some (mkAppN (mkConst ``a11yRoles_toStyleAttr_optStyle) #[msgTy, hArgs[3]!, tl, hr])
          | some ``Qed.instToStyleAttrOptionString => return some (mkAppN (mkConst ``a11yRoles_toStyleAttr_optString) #[msgTy, hArgs[3]!, tl, hr])
          | some ``Qed.instToStyleAttrAttr =>
              let aTy := mkApp (mkConst ``Attr) msgTy
              return ← proveAttrsValidRoles msgTy (mkApp3 (mkConst ``List.cons [Level.zero]) aTy hArgs[3]! tl) fuel
          | _ => pure ()
        let roleV? := if hd.isAppOfArity ``Attr.attr 3 && strLitVal? hArgs[1]! == some "role" then some hArgs[2]!
          else if hd.isAppOfArity ``Qed.role 2 then some hArgs[1]! else none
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
        if (spec.mapCanon?.isSome && node.isAppOfArity ``Qed.withKey 3) || node.isAppOfArity ``Qed.withAttrs 3 then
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

private def mkStrList : List Expr → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``String)
  | x :: xs => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``String) x (mkStrList xs)

private def splitStrSfx (e : Expr) : Expr × Option (Expr × String) :=
  let e := stripLetE 64 e; let a := e.getAppArgs
  let p? := if e.isAppOfArity ``HAppend.hAppend 6 then some (a[4]!, a[5]!) else if e.isAppOfArity ``String.append 2 then some (a[0]!, a[1]!) else none
  if let some (b, sE) := p? then if let some s := strLitVal? sE then if !s.isEmpty then (b, some (sE, s)) else (e, none) else (e, none) else (e, none)

private def proveStrNe (v w : Expr) : MetaM (Option Expr) := do
  let v := stripLetE 64 v; let w := stripLetE 64 w
  if !v.hasFVar && !w.hasFVar then if ← isRflEq (← Meta.mkAppM ``BEq.beq #[v, w]) (mkConst ``Bool.false) then return some rflBoolFalse
  let (b1, s1?) := splitStrSfx v; let (b2, s2?) := splitStrSfx w
  if let some (s2E, _) := s2? then if ← Meta.isDefEq v b2 then return some (mkApp3 (mkConst ``a11yStr_self_ne_append) v s2E rflBoolFalse)
  if let some (s1E, s1) := s1? then
    if ← Meta.isDefEq b1 w then return some (mkApp3 (mkConst ``a11yStr_append_ne_self) w s1E rflBoolFalse)
    if let some (s2E, s2) := s2? then if s1 != s2 then if ← Meta.isDefEq b1 b2 then return some (mkApp4 (mkConst ``a11yStr_append_ne) b1 s1E s2E rflBoolFalse)
  return none

private def proveBoundRel (isSub : Bool) (a b : List Expr) : MetaM (Option Expr) := do
  let bE := mkStrList b; let rE := mkConst (if isSub then ``Bool.true else ``Bool.false)
  let rec inB (v : Expr) : List Expr → MetaM (Option Expr)
    | [] => return none
    | w :: ws => do
        if ← Meta.isDefEq v w then return some (mkApp2 (mkConst ``a11yIn_here) w (mkStrList ws))
        return (← inB v ws).map (mkApp4 (mkConst ``a11yIn_there) w (mkStrList ws) v)
  let rec notInB (v : Expr) : List Expr → MetaM (Option Expr)
    | [] => return some rflBoolFalse
    | w :: ws => do
        let some hne ← proveStrNe v w | return none
        return (← notInB v ws).map (mkApp5 (mkConst ``a11yNotIn_cons) w (mkStrList ws) v hne)
  let rec go : List Expr → MetaM (Option Expr)
    | [] => return some (mkApp2 (mkConst ``a11yAllIn_nil) bE rE)
    | v :: vs => do
        let some hv ← (if isSub then inB v b else notInB v b) | return none
        return (← go vs).map (mkAppN (mkConst ``a11yAllIn_cons) #[bE, rE, v, mkStrList vs, hv, ·])
  go a

@[noinline] private def proveIteBound (isAttr : Bool) (msgTy : Expr) (mkTgt : Expr → Expr) (expr : Expr)
    (proveBr : Expr → MetaM (Option (List Expr × Expr))) : MetaM (Option (List Expr × Expr)) := do
  let isD := expr.isAppOfArity ``dite 5; unless isD || expr.isAppOfArity ``ite 5 do return none
  let a := expr.getAppArgs
  if !a[1]!.hasFVar && !a[2]!.hasFVar then
    let iw ← try Meta.whnf a[2]! catch _ => pure a[2]!
    if iw.isAppOfArity ``Decidable.isTrue 2 then return ← proveBr (if isD then (mkApp a[3]! iw.appArg!).headBeta else a[3]!)
    if iw.isAppOfArity ``Decidable.isFalse 2 then return ← proveBr (if isD then (mkApp a[4]! iw.appArg!).headBeta else a[4]!)
  let brArg (i : Nat) (fv : Expr) := if isD then (mkApp a[i]! fv).headBeta else a[i]!
  let notP := mkApp (mkConst ``Not) a[1]!
  let runBr (hTy : Expr) (i : Nat) := Meta.withLocalDeclD `_h hTy fun fv => do
    let some (b, p) ← proveBr (brArg i fv) | return none
    if isD && b.any (·.containsFVar fv.fvarId!) then return none
    return some (b, ← Meta.mkLambdaFVars #[fv] p)
  let some (b1, pt) ← runBr a[1]! 3 | return none
  let some (b2, pf) ← runBr notP 4 | return none
  let b ← b2.foldlM (init := b1) fun acc x => do if ← acc.anyM (Meta.isDefEq x ·) then pure acc else pure (acc ++ [x])
  let bE := mkStrList b
  let lift (hTy : Expr) (i : Nat) (bi : List Expr) (pi : Expr) : MetaM (Option Expr) := do
    if bi == b then return some pi
    let some hsub ← proveBoundRel true bi b | return none
    Meta.withLocalDeclD `_h hTy fun fv => do
      let (tgt, p) := (mkTgt (brArg i fv), (mkApp pi fv).headBeta)
      return some (← Meta.mkLambdaFVars #[fv] (if isAttr then mkAppN (mkConst ``a11yAttrIdIn_sub) #[msgTy, tgt, mkStrList bi, bE, p, hsub] else mkAppN (mkConst ``a11yIdsOk_sub) #[tgt, mkStrList bi, bE, p, hsub]))
  let some pt' ← lift a[1]! 3 b1 pt | return none
  let some pf' ← lift notP 4 b2 pf | return none
  let predLam ← Meta.withLocalDeclD `_x a[0]! fun xv => Meta.mkLambdaFVars #[xv] (if isAttr then mkApp3 (mkConst ``a11yAttrIdIn) msgTy (mkTgt xv) bE else mkApp2 (mkConst ``a11yIdsOk) (mkTgt xv) bE)
  return some (b, mkAppN (mkConst (if isD then ``a11y_prop_dite else ``a11y_prop_ite)) #[a[0]!, predLam, a[1]!, a[2]!, a[3]!, a[4]!, pt', pf'])

@[noinline] private partial def proveAttrIdIn (msgTy attrs : Expr) (fuel : Nat := 128) : MetaM (Option (List Expr × Expr)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let attrs := stripLetE 64 attrs; let a := attrs.getAppArgs
    if attrs.isAppOfArity ``List.nil 1 then return some ([], mkApp (mkConst ``a11yAttrIdIn_nil) msgTy)
    if attrs.isAppOfArity ``HAppend.hAppend 6 then
      let some (ba, ha) ← proveAttrIdIn msgTy a[4]! fuel | return none
      let some (bb, hb) ← proveAttrIdIn msgTy a[5]! fuel | return none
      return some (ba ++ bb, mkAppN (mkConst ``a11yAttrIdIn_append) #[msgTy, a[4]!, a[5]!, mkStrList ba, mkStrList bb, ha, hb])
    if attrs.isAppOfArity ``ite 5 || attrs.isAppOfArity ``dite 5 then return ← proveIteBound true msgTy id attrs (proveAttrIdIn msgTy · fuel)
    if attrs.isAppOfArity ``List.cons 3 then
      let hd := stripLetE 64 a[1]!; let tl := a[2]!; let hArgs := hd.getAppArgs
      let (aTy, idStr, noneStr) := (mkApp (mkConst ``Attr) msgTy, toExpr "id", mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``String))
      let consE (x : Expr) := mkApp3 (mkConst ``List.cons [Level.zero]) aTy x tl
      let idVal? := if hd.isAppOfArity ``Attr.attr 3 && strLitVal? hArgs[1]! == some "id" then some hArgs[2]!
        else if hd.isAppOfArity ``Qed.attr 5 && hArgs[2]!.getAppFn.constName? == some ``Qed.instToAttrValString && strLitVal? hArgs[3]! == some "id" then some hArgs[4]! else none
      if let some vId := idVal? then let v := stripLetE 64 vId; return some ([v], mkApp3 (mkConst ``a11yAttrIdIn_attr) msgTy v tl)
      let rec skipAttr (x : Expr) (f : Nat) : MetaM (Option Expr) := do
        match f with
        | 0 => return none
        | f + 1 =>
          let x := stripLetE 64 x; let xa := x.getAppArgs
          if x.isAppOfArity ``Attr.opt 3 then if let some ks := strLitVal? xa[1]! then if ks != "id" then return some (mkAppN (mkConst ``attrValue_opt_ne) #[msgTy, idStr, xa[1]!, xa[2]!, tl, rflBoolFalse])
          let optM? := if x.isAppOfArity ``Qed.optAttrMap 5 then some (xa[1]!, xa[2]!, xa[3]!, xa[4]!)
            else if x.isAppOfArity ``Qed.attr 5 && xa[2]!.getAppFn.constName? == some ``Qed.instToAttrValOption && xa[2]!.getAppArgs.size == 2 then some (xa[2]!.getAppArgs[0]!, xa[2]!.getAppArgs[1]!, xa[3]!, xa[4]!) else none
          if let some (αE, iE, kE, vE) := optM? then if let some ks := strLitVal? kE then if ks != "id" then return some (mkAppN (mkConst ``attrValue_optAttrMap_ne) #[msgTy, αE, iE, idStr, kE, vE, tl, rflBoolFalse])
          if x.isAppOfArity ``Qed.toStyleAttr 4 then match xa[2]!.getAppFn.constName? with
            | some ``Qed.instToStyleAttrString => return some (mkAppN (mkConst ``a11yAttrVal_toStyleAttr_string) #[msgTy, idStr, xa[3]!, tl, rflBoolFalse])
            | some ``Qed.instToStyleAttrOptionStyle => return some (mkAppN (mkConst ``a11yAttrVal_toStyleAttr_optStyle) #[msgTy, idStr, xa[3]!, tl])
            | some ``Qed.instToStyleAttrOptionString => return some (mkAppN (mkConst ``a11yAttrVal_toStyleAttr_optString) #[msgTy, idStr, xa[3]!, tl, rflBoolFalse])
            | some ``Qed.instToStyleAttrAttr => return ← skipAttr xa[3]! f
            | _ => pure ()
          if x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5 then
            let fnE := Expr.lam `_a aTy (mkApp3 (mkConst ``attrValue) msgTy idStr (mkApp3 (mkConst ``List.cons [Level.zero]) aTy (.bvar 0) tl)) .default
            if let some h ← proveIteEq fnE (mkApp3 (mkConst ``attrValue) msgTy idStr tl) x (skipAttr · f) then return some h
          if ← isRflEq (mkApp3 (mkConst ``attrValue) msgTy idStr (mkSingletonAttr msgTy x)) noneStr then return some (mkAppN (mkConst ``a11yAttrVal_skip) #[msgTy, idStr, x, tl, ← Meta.mkEqRefl noneStr])
          return none
      if let some heq ← skipAttr hd 16 then
        let some (bt, ht) ← proveAttrIdIn msgTy tl fuel | return none
        return some (bt, mkAppN (mkConst ``a11yAttrIdIn_eq) #[msgTy, consE hd, tl, mkStrList bt, heq, ht])
      if hd.isAppOfArity ``Attr.opt 3 && strLitVal? hArgs[1]! == some "id" then
        let v := stripLetE 64 hArgs[2]!
        if v.isAppOfArity ``ite 5 || v.isAppOfArity ``dite 5 then
          let mkA (s : Expr) := consE (mkApp3 (mkConst ``Attr.opt) msgTy hArgs[1]! s)
          return ← proveIteBound true msgTy mkA v (fun br => proveAttrIdIn msgTy (mkA br) fuel)
        let some (bt, ht) ← proveAttrIdIn msgTy tl fuel | return none
        return some (v :: bt, mkAppN (mkConst ``a11yAttrIdIn_opt) #[msgTy, v, tl, mkStrList bt, ht])
      if hd.isAppOfArity ``ite 5 || hd.isAppOfArity ``dite 5 then return ← proveIteBound true msgTy consE hd (fun br => proveAttrIdIn msgTy (consE br) fuel)
    return none

mutual
  @[noinline] private partial def proveIdsOk (msgTy node : Expr) (fuel : Nat := 256) : MetaM (Option (List Expr × Expr)) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let node := stripLetE 64 node; let a := node.getAppArgs
      let cid (m h : Expr) := mkApp2 (mkConst ``Html.collectIds) m h
      let okEq (lhs rhs : Expr) (b : List Expr) (heq h : Expr) := mkAppN (mkConst ``a11yIdsOk_eq) #[lhs, rhs, mkStrList b, heq, h]
      if node.isAppOfArity ``Html.text 2 || node.isAppOfArity ``Qed.text 4 || node.isAppOfArity ``Html.empty 1 then return some ([], mkConst ``a11yIdsOk_nil)
      if node.isAppOfArity ``Html.ofOption 2 then
        let opt := stripLetE 64 a[1]!
        if opt.isAppOfArity ``Option.none 1 then return some ([], mkConst ``a11yIdsOk_nil)
        if opt.isAppOfArity ``Option.some 2 then return ← proveIdsOk msgTy opt.getAppArgs[1]! fuel
        if opt.isAppOfArity ``ite 5 || opt.isAppOfArity ``dite 5 then
          return ← proveIteBound false msgTy (fun o => cid msgTy (mkApp2 (mkConst ``Html.ofOption) msgTy o)) opt (fun br => proveIdsOk msgTy (mkApp2 (mkConst ``Html.ofOption) msgTy br) fuel)
        return none
      if node.isAppOfArity ``Html.map 4 then
        let some (b, h) ← proveIdsOk a[0]! a[3]! fuel | return none
        return some (b, okEq (cid a[1]! node) (cid a[0]! a[3]!) b (mkAppN (mkConst ``Html.collectIds_map) #[a[0]!, a[1]!, a[2]!, a[3]!]) h)
      if node.isAppOfArity ``Html.canonical 2 then
        let some (b, h) ← proveIdsOk msgTy a[1]! fuel | return none
        return some (b, okEq (cid msgTy node) (cid msgTy a[1]!) b (mkApp2 (mkConst ``Html.collectIds_canonical) msgTy a[1]!) h)
      if node.isAppOfArity ``Qed.withKey 3 then
        let some (b, h) ← proveIdsOk msgTy a[2]! fuel | return none
        let heq ← Meta.mkEqTrans (← Meta.mkEqSymm (mkApp2 (mkConst ``Html.collectIds_canonical) msgTy node))
          (← Meta.mkEqTrans (← Meta.mkCongrArg (mkApp (mkConst ``Html.collectIds) msgTy) (mkApp3 (mkConst ``Html.canonical_withKey) msgTy a[1]! a[2]!)) (mkApp2 (mkConst ``Html.collectIds_canonical) msgTy a[2]!))
        return some (b, okEq (cid msgTy node) (cid msgTy a[2]!) b heq h)
      if node.isAppOfArity ``Qed.withAttrs 3 then
        let unf ← Meta.whnf node
        if unf != node then return ← proveIdsOk msgTy unf fuel
      if node.isAppOfArity ``Html.element 4 || node.isAppOfArity ``Qed.el 4 then
        let some (ba, ha) ← proveAttrIdIn msgTy a[2]! 128 | return none
        let some (bk, hk) ← proveIdsOkList msgTy a[3]! fuel | return none
        let some hd ← proveBoundRel false ba bk | return none
        return some (ba ++ bk, mkAppN (mkConst ``a11yIdsOk_elem) #[msgTy, a[1]!, a[2]!, a[3]!, mkStrList ba, mkStrList bk, ha, hk, hd])
      if node.isAppOfArity ``ite 5 || node.isAppOfArity ``dite 5 then return ← proveIteBound false msgTy (cid msgTy) node (proveIdsOk msgTy · fuel)
      return none

  @[noinline] private partial def proveIdsOkList (msgTy kids : Expr) (fuel : Nat := 256) : MetaM (Option (List Expr × Expr)) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let kids := stripLetE 64 kids; let a := kids.getAppArgs; let cidL (h : Expr) := mkApp2 (mkConst ``Html.collectIdsList) msgTy h
      let join (ids1 ids2 : Expr) (r1 r2 : List Expr × Expr) : MetaM (Option (List Expr × Expr)) := do
        let some hd ← proveBoundRel false r1.1 r2.1 | return none
        return some (r1.1 ++ r2.1, mkAppN (mkConst ``a11yIdsOk_append) #[ids1, ids2, mkStrList r1.1, mkStrList r2.1, r1.2, r2.2, hd])
      if kids.isAppOfArity ``List.nil 1 then return some ([], mkConst ``a11yIdsOk_nil)
      if kids.isAppOfArity ``List.cons 3 then
        let some r1 ← proveIdsOk msgTy a[1]! fuel | return none
        let some r2 ← proveIdsOkList msgTy a[2]! fuel | return none
        return ← join (mkApp2 (mkConst ``Html.collectIds) msgTy a[1]!) (cidL a[2]!) r1 r2
      if kids.isAppOfArity ``HAppend.hAppend 6 then
        let some r1 ← proveIdsOkList msgTy a[4]! fuel | return none
        let some r2 ← proveIdsOkList msgTy a[5]! fuel | return none
        let (idsA, idsB) := (cidL a[4]!, cidL a[5]!)
        let some (b, hApp) ← join idsA idsB r1 r2 | return none
        return some (b, mkAppN (mkConst ``a11yIdsOk_eq) #[cidL kids, mkApp3 (mkConst ``List.append [Level.zero]) (mkConst ``String) idsA idsB, mkStrList b, mkApp3 (mkConst ``a11yIds_list_append) msgTy a[4]! a[5]!, hApp])
      if kids.isAppOfArity ``ite 5 || kids.isAppOfArity ``dite 5 then return ← proveIteBound false msgTy cidL kids (proveIdsOkList msgTy · fuel)
      return none
end

@[noinline] private def proveNoDupIdsComp (msgTy hExpr : Expr) : MetaM (Option Expr) := do
  return (← proveIdsOk msgTy hExpr).map fun (b, hok) => mkApp4 (mkConst ``a11yNoDupIds_of_ok) msgTy hExpr (mkStrList b) hok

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

private def styleLeafCoreNames : Array Name := #[``Qed.everyElement, ``Qed.everyElementL, ``Qed.attrClasses, ``Qed.attrTestId, ``Qed.hasOneClass,
  ``Qed.Attr.opt_map, ``Qed.attrValue_opt_ne, ``Qed.attrValue_opt_eq, ``Qed.attrsValidAriaRoles_opt_ne,
  ``Qed.attrValue_optAttrMap_ne, ``Qed.attrsValidAriaRoles_optAttrMap_ne,
  ``Qed.toAttr_string, ``Qed.toAttr_toString, ``Qed.toAttr_option,
  ``Qed.toStyleAttr_style, ``Qed.toStyleAttr_attr, ``Qed.toStyleAttr_string, ``Qed.toStyleAttr_optStyle, ``Qed.toStyleAttr_optString,
  ``Qed.toStyleAttrs_listAttr, ``Qed.toStyleAttrs_listStyle, ``Qed.toStyleAttrs_one]
private def styleReduceCoreNames : Array Name := #[
  ``Qed.testIdHasOneOf, ``Qed.tagHasOneOf, ``Qed.testIdHas, ``Qed.testIdHasOnly, ``Qed.testIdLacks, ``Qed.tagLacks, ``Qed.testIdHasAll, ``Qed.tagHas,
  ``Qed.noConflictingStyles, ``Qed.hasTestId, ``Qed.hasTag, ``Qed.both, ``Qed.either, ``Qed.exactlyOne, ``Qed.allTestIdsOff, ``Qed.exactlyOneOf,
  ``Qed.exactlyOneOf.go] ++ styleLeafCoreNames ++ a11yReduceNames ++ #[
  ``Qed.Html.imgsHaveAlt_map, ``Qed.Html.buttonsAccessible_map, ``Qed.Html.validAriaRoles_map, ``Qed.Html.labelsAssociated_map,
  ``Qed.Html.noDuplicateIds_map, ``Qed.Html.headingsOrdered_map, ``Qed.Html.htmlHasLang_map, ``Qed.Html.a11yValid_map,
  ``Qed.Html.map, ``Qed.Html.mapChildren, ``Qed.Html.mapAttrs, ``Qed.Html.mapAttrsList, ``Qed.Attr.map, ``Qed.Lang.QedVal.val_id,
  ``Qed.Lang.QedSeqLit.ofList_array, ``Qed.Lang.QedSeqLit.ofList_list, ``Qed.Lang.QedMem.mem_array, ``Qed.Lang.QedMem.mem_list,
  ``Qed.Lang.QedMem.mem_string, ``Qed.Lang.QedMem.mem_string_str, ``Qed.Lang.QedMemProp.memProp_array, ``Qed.Lang.QedMemProp.memProp_list,
  ``Qed.Lang.QedMemProp.memProp_string, ``Qed.Lang.QedMemProp.memProp_string_str,
  ``beq_self_eq_true, ``eq_self, ``decide_true, ``decide_false] ++ boolConstSimpNames
private def styleReduceOptNames : Array Name := Qed.viewCoreUnfolds ++ #[
  `Qed.View.mapScope, `Qed.View.mapScopeEach, `Qed.VAttr.mapScope, `Qed.View.memo,
  `Qed.Attr.empty, `Qed.Html.ofOption, `Qed.toString_string, `Qed.withKey, `Qed.withAttrs, `Qed.ToHref.toHref,
  `Qed.toStyleAttr, `Qed.toStyleAttrs] ++ Qed.qedForEachHelperNames ++ Qed.qedHtmlHelperNames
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
      if predStr.contains "testIdLacks" || predStr.contains "tagLacks" then s!"A matching element in `{vName}` carries a forbidden style class in some branch. Remove that style from the matching element or guard it so it cannot apply there."
      else if predStr.contains "exactlyOne" then s!"In some branch of `{vName}`, either none or more than one of the listed `testId`s carries the active style, a `testId` is missing the inactive style, or one of the `testId`s is not rendered."
      else if (predStr.contains "hasTestId" || predStr.contains "hasTag") && !(predStr.contains "testIdHas" || predStr.contains "tagHas") then s!"No element with the required `testId`/tag is rendered in some branch of `{vName}`. Check every conditional branch of `{vName}`."
      else s!"Check that the matching `testId`/tag is rendered and receives exactly one allowed style in every branch of `{vName}`.")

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
          if (fn.isConstOf ``Qed.testIdHasOneOf || fn.isConstOf ``Qed.tagHasOneOf) && args.size == 4 then
            let gHas ← Meta.mkFreshExprSyntheticOpaqueMVar (mkBoolEqTrue (← Meta.mkAppM (if fn.isConstOf ``Qed.testIdHasOneOf then ``Qed.hasTestId else ``Qed.hasTag) #[args[1]!, args[3]!]))
            let gMain ← Meta.mkFreshExprSyntheticOpaqueMVar tgt; g3.assign gMain; return [gHas.mvarId!, gMain.mvarId!]
        return [g3]
  Qed.Diag.withInternalProverDiag s!"verifying view invariant `{nm.getId}` in `{view.getId}`" "styling" (some nm) ["m"] do
    withOptions (fun o => maxRecDepth.set o (max (maxRecDepth.get o) 16384)) do forEachGoal fun _ => withFreshHeartbeatsT (runStyleReduce view)
  let predStr := predLit.getString; let (label, diagnosis) := diagnoseStyling predStr view.getId
  Qed.Diag.throwUnsolvedGoals m!"{label} `{nm.getId}` failed in `{view.getId}`:\n  • `{predStr}` does not hold in every state"
    m!"\n\nHint: {diagnosis}" (ref? := some nm)
    (formatGoal? := some fun g => g.withContext do
      let s ← Qed.Diag.ppQedExpr (← g.getType) ["m"]
      return if s == "False" || s == "false = true" then none else some s!"  • view must satisfy:  {s}")

def elabQedStyleReduce : Tactic := fun stx => match stx with
  | `(tactic| qedStyleReduce $view:ident) => runStyleReduce view
  | _ => throwUnsupportedSyntax
def elabQedDischargeStyling : Tactic := fun stx => match stx with
  | `(tactic| qedDischargeStyling $view:ident $nm:ident $predLit:str) => withFreshHeartbeatsT (runDischargeStyling view nm predLit)
  | _ => throwUnsupportedSyntax

section InvariantViewParsers
open Lean Parser Qed.Lang
def invariantCmd : Parser := opaqueP (node `Qed.invariantCmd (
  optional Command.docComment >> withPosition (
    atomic (optional (symbol "private") >> identEq `invariant >> ident >> ":") >> sepBy1 (categoryParser `qedExpr 0) "," >>
    optional (node `Qed.invHoldsIn (atomic (identEq `holdsIn) >> ident >> optional (atomic (identEq `assuming) >> categoryParser `qedExpr 0))) >>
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

@[noinline] def elabInvariantCmd : CommandElab := fun stx => do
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

initialize do
  Qed.Diag.addBuiltinLead `command ``invariantCmd invariantCmd
  Lean.Elab.Command.commandElabAttribute.addBuiltin ``invariantCmd ``elabInvariantCmd elabInvariantCmd
  Tactic.tacticElabAttribute.addBuiltin ``qedStyleReduceTac ``elabQedStyleReduce elabQedStyleReduce
  Tactic.tacticElabAttribute.addBuiltin ``qedDischargeStylingTac ``elabQedDischargeStyling elabQedDischargeStyling

end Qed

end
