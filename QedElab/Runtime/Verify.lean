module
public import Qed.Runtime.ValidLemmas
public import QedElab.Verify.Core

public section

namespace Qed.ValidLemmas
open Lean

private def camelValidName (pfx s : String) : String :=
  match s.splitOn "-" with
  | [] => pfx | h :: t => pfx ++ h ++ String.join (t.map fun p => match p.toList with | [] => "" | c :: cs => String.ofList (c.toUpper :: cs))
private def validThmName (pfx s : String) : Name := .str (.str (.str .anonymous "Qed") "ValidLemmas") (camelValidName pfx s)
private def modeStepInfo : String → TagMode × TagMode × Bool
  | "li" => (.ulOl, .normal, true) | "thead" | "tbody" => (.table, .tableSection, true)
  | "tr" => (.tableSection, .tableRow, true) | "option" => (.select, .option, false) | _ => (.tableRow, .normal, true)
def tagModeTable : Array (Name × TagMode) := #[
  (``TagMode.normal, .normal), (``TagMode.ulOl, .ulOl), (``TagMode.dl, .dl), (``TagMode.table, .table),
  (``TagMode.colgroup, .colgroup), (``TagMode.tableSection, .tableSection), (``TagMode.tableRow, .tableRow),
  (``TagMode.select, .select), (``TagMode.optgroup, .optgroup), (``TagMode.option, .option),
  (``TagMode.rawStyle, .rawStyle), (``TagMode.textarea, .textarea), (``TagMode.svg, .svg)]
def tagModeConst (m : TagMode) : Name := (tagModeTable.find? (·.2 == m)).map Prod.fst |>.getD ``TagMode.normal

private def snuRaw : String := "data-testid data-qed-link data-invalid value placeholder name alt title style type class id for role aria-label aria-labelledby aria-invalid aria-live aria-busy aria-checked aria-hidden aria-describedby aria-modal aria-selected aria-expanded aria-current aria-haspopup aria-controls rows cols min max step tabindex target rel accept autocomplete popover closedby inputmode enterkeyhint autocorrect autocapitalize spellcheck data-qed-modal data-qed-popover-open data-qed-toasts"
private def saRaw : String := "click input change keydown keyup escape submit blur focus dblclick mousedown mouseup mouseover mouseout mouseenter mouseleave pointerover pointerout pointerenter pointerleave disabled required checked readonly selected multiple hidden close cancel toggle open switch novalidate"
private def blockRaw : String := "div section article aside header footer main nav blockquote pre fieldset figure figcaption hr"
private def headingRaw : String := "p h1 h2 h3 h4 h5 h6"
private def modeBlockRaw : String := "ul ol table"
private def inlineRaw : String := "span strong em code small b i u s mark time kbd img br legend dialog progress"
private def interRaw : String := "button a summary"
private def inputRaw : String := "input label"
private def modeInterRaw : String := "textarea select"
private def modeStepRaw : String := "li thead tbody tr td th option"
private def nvRaw : String := "div span p a button form label ul ol li h1 h2 h3 h4 h5 h6 section article aside header footer main nav blockquote pre code strong em small b i u s mark time kbd table thead tbody tr td th select option textarea fieldset legend figure figcaption summary dialog details progress"

private def mkNameMap (pfx raw : String) : Std.HashMap String Name :=
  (raw.splitOn " ").foldl (fun m s => m.insert s (validThmName pfx s)) {}

def safeNonUrlAttrMap : Std.HashMap String Name := mkNameMap "snu_" snuRaw
def safeAttrMap : Std.HashMap String Name := mkNameMap "sa_" saRaw
private def stepBlockMap : Std.HashMap String Name := mkNameMap "step_" (blockRaw ++ " " ++ headingRaw ++ " " ++ modeBlockRaw)
def stepInlineMap : Std.HashMap String Name := mkNameMap "step_" inlineRaw
private def stepNonInterMap : Std.HashMap String Name := mkNameMap "step_" (interRaw ++ " " ++ inputRaw ++ " " ++ modeInterRaw)
private def stepModeMap : Std.HashMap (Nat × String) Name := (modeStepRaw.splitOn " ").foldl (fun m s => m.insert ((modeStepInfo s).1.ctorIdx, s) (validThmName "step_" s)) {}
def nonVoidTagMap : Std.HashMap String Name := mkNameMap "nv_" nvRaw

def strLitVal? (e : Expr) : Option String := match e.consumeMData with | .lit (.strVal s) => some s | _ => none

def proveStepHtmlCtx (ctxV : HtmlCtx) (tagS : String) (childCtxE : Expr) : Expr :=
  let (bP, bI, bF) := (toExpr ctxV.inP, toExpr ctxV.interactive, toExpr ctxV.inForm)
  let rflStep := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``Option [Level.zero]) (mkConst ``HtmlCtx))
    (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``HtmlCtx) childCtxE)
  match ctxV.mode with
  | .normal =>
      if let some lm := if !ctxV.inP then stepBlockMap[tagS]? else none then mkApp2 (mkConst lm) bI bF
      else if !ctxV.inP && !ctxV.interactive && !ctxV.inForm && tagS == "form" then mkConst ``step_form
      else if !ctxV.inP && !ctxV.interactive && tagS == "details" then mkApp (mkConst ``step_details) bF
      else if let some lm := if !ctxV.interactive then stepNonInterMap[tagS]? else none then mkApp2 (mkConst lm) bP bF
      else if let some lm := stepInlineMap[tagS]? then mkApp3 (mkConst lm) bP bI bF
      else rflStep
  | m => (stepModeMap[(m.ctorIdx, tagS)]?.map fun lm => mkApp3 (mkConst lm) bP bI bF).getD rflStep

def qedAttrWrapperMap : Std.HashMap Name (Name × String × Name) :=
  let add (comb : Name) (tbl : Std.HashMap String Name) (ps : Array (Name × String)) (m : Std.HashMap Name (Name × String × Name)) :=
    ps.foldl (fun m (fn, key) => match tbl[key]? with | some lm => m.insert fn (comb, key, lm) | none => m) m
  {} |> add ``attr_nonUrl safeNonUrlAttrMap #[(``Qed.role, "role"), (``Qed.testId, "data-testid"), (``Qed.placeholder, "placeholder"), (``Qed.name, "name"),
          (``Qed.alt, "alt"), (``Qed.title, "title"), (``Qed.style, "style"), (``Qed.type', "type")]
     |> add ``on_safe safeAttrMap #[(``Qed.onClick, "click"), (``Qed.onSubmit, "submit"), (``Qed.onBlur, "blur"), (``Qed.onFocus, "focus"),
          (``Qed.onDoubleClick, "dblclick"), (``Qed.onMouseDown, "mousedown"), (``Qed.onMouseUp, "mouseup"),
          (``Qed.onMouseOver, "mouseover"), (``Qed.onMouseOut, "mouseout"), (``Qed.onMouseEnter, "mouseenter"), (``Qed.onMouseLeave, "mouseleave"),
          (``Qed.onPointerOver, "pointerover"), (``Qed.onPointerOut, "pointerout"), (``Qed.onPointerEnter, "pointerenter"), (``Qed.onPointerLeave, "pointerleave"),
          (``Qed.onEscape, "escape"), (``Qed.onClose, "close"), (``Qed.onCancel, "cancel"), (``Qed.onToggle, "toggle")]
     |> add ``onValue_safe safeAttrMap #[(``Qed.onInput, "input"), (``Qed.onChange, "input"), (``Qed.onKeyDown, "keydown"), (``Qed.onKeyUp, "keyup")]
     |> add ``flag_safe safeAttrMap #[(``Qed.disabled, "disabled"), (``Qed.required, "required"), (``Qed.checked, "checked"), (``Qed.readOnly, "readonly")]

private def fastAttrCtorMap : Std.HashMap Name (Nat × Nat × Bool × Name) :=
  #[(``Attr.attr, (3, 1, true, ``attr_nonUrl)), (``Attr.opt, (3, 1, true, ``Attr.opt_nonUrl)), (``Attr.signalAttr, (4, 2, true, ``signalAttr_nonUrl)),
    (``Attr.flag, (3, 1, false, ``flag_safe)), (``Attr.on, (3, 1, false, ``on_safe)),
    (``Attr.signalOn, (4, 2, false, ``signalOn_safe)), (``Attr.onValue, (3, 1, false, ``onValue_safe))].foldl (fun m (k, v) => m.insert k v) {}

def fastAttrValidProof? (msgTy a : Expr) : Option Expr :=
  let a := a.consumeMData; let args := a.getAppArgs
  a.getAppFn.constName?.bind fun fn => match fn, args.size with
    | ``VAttr.eval, 4 =>
        let va := args[3]!.consumeMData
        if va.isAppOfArity ``V.onCheck' 3 then some (mkApp4 (mkConst ``valid_vOnCheck) args[0]! args[1]! args[2]! va.getAppArgs[2]!) else none
    | ``Qed.value, 4 => some (mkApp4 (mkConst ``valid_value) args[0]! args[1]! args[2]! args[3]!)
    | ``Qed.onCheck, 2 => some (mkApp2 (mkConst ``valid_onCheck) args[0]! args[1]!)
    | ``Qed.attr, 5 => (strLitVal? args[3]! >>= (safeNonUrlAttrMap[·]?)).map fun lem =>
        mkAppN (mkConst ``valid_attr_nonUrl) #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, mkConst lem]
    | ``Qed.optAttrMap, 5 => (strLitVal? args[3]! >>= (safeNonUrlAttrMap[·]?)).map fun lem =>
        mkAppN (mkConst ``Attr.valid_optAttrMap) #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, mkConst lem]
    | ``Qed.toStyleAttr, 4 =>
        match args[2]!.getAppFn.constName? with
        | some ``Qed.instToStyleAttrString => some (mkApp2 (mkConst ``valid_toStyleAttr_string) msgTy args[3]!)
        | some ``Qed.instToStyleAttrOptionStyle => some (mkApp2 (mkConst ``valid_toStyleAttr_optStyle) msgTy args[3]!)
        | some ``Qed.instToStyleAttrOptionString => some (mkApp2 (mkConst ``valid_toStyleAttr_optString) msgTy args[3]!)
        | _ => none
    | _, 2 => qedAttrWrapperMap[fn]?.map fun (comb, key, lem) => mkApp4 (mkConst comb) msgTy (toExpr key) args[1]! (mkConst lem)
    | _, sz => fastAttrCtorMap[fn]?.bind fun (arity, keyIdx, nonUrl, thm) =>
        if sz != arity then none else (strLitVal? args[keyIdx]! >>= ((if nonUrl then safeNonUrlAttrMap else safeAttrMap)[·]?)).map fun lem =>
          mkAppN (mkConst thm) (#[msgTy] ++ args.extract 1 arity ++ #[mkConst lem])

end Qed.ValidLemmas

namespace Qed
open Lean Meta Elab Tactic Qed.Verify.Core Qed.ValidLemmas

private def mkAppNode (c : Name) (xs : Array Expr) : Expr := mkAppN (mkConst c) xs

private def boolVal? (e : Expr) : MetaM (Option Bool) := do
  let r ← whnf e
  return if r.isConstOf ``Bool.true then some true else if r.isConstOf ``Bool.false then some false else none

private def htmlCtxVal? (e : Expr) : MetaM (Option HtmlCtx) := do
  if e.hasFVar || e.hasMVar then return none
  let r ← whnf e; if !r.isAppOfArity ``HtmlCtx.mk 4 then return none
  let a := r.getAppArgs; let modeR ← whnf a[0]!
  let some (_, mode) := tagModeTable.find? (fun (n, _) => modeR.isConstOf n) | return none
  let some inP ← boolVal? a[1]! | return none
  let some interactive ← boolVal? a[2]! | return none
  let some inForm ← boolVal? a[3]! | return none
  return some { mode, inP, interactive, inForm }

private def htmlCtxExpr (c : HtmlCtx) : Expr :=
  mkApp4 (mkConst ``HtmlCtx.mk) (mkConst (tagModeConst c.mode)) (toExpr c.inP) (toExpr c.interactive) (toExpr c.inForm)

builtin_dsimproc reduceStepHtmlCtx (stepHtmlCtx _ _) := fun e => do
  let a := e.getAppArgs; if a.size != 2 then return .continue
  let some tag := strLitVal? a[1]! | return .continue
  let some ctx ← htmlCtxVal? a[0]! | return .continue
  return .done <| match Qed.stepHtmlCtx ctx tag with
    | some next => mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``HtmlCtx) (htmlCtxExpr next)
    | none      => mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``HtmlCtx)

private def strBoolSimproc (f : String → Bool) : Simp.DSimproc := fun e => do
  let some s := strLitVal? e.appArg! | return .continue
  return .done (toExpr (f s))

builtin_dsimproc reduceIsVoidTag (isVoidTag _) := strBoolSimproc Qed.isVoidTag
builtin_dsimproc reduceIsSafeAttrName (isSafeAttrName _) := strBoolSimproc Qed.isSafeAttrName
builtin_dsimproc reduceIsUrlAttrName (isUrlAttrName _) := strBoolSimproc Qed.isUrlAttrName
builtin_dsimproc reduceIsSafeUrl (isSafeUrl _) := strBoolSimproc Qed.isSafeUrl
builtin_dsimproc reduceTagBlocksDirectSpan (tagBlocksDirectSpan _) := strBoolSimproc Qed.tagBlocksDirectSpan
builtin_dsimproc reduceTagBlocksSpanSubtree (tagBlocksSpanSubtree _) := strBoolSimproc Qed.tagBlocksSpanSubtree
private def mkContainsCloseSeqProof (toListThm : Name) (s : String) : MetaM Simp.Step := do
  let csExpr := toExpr s.toList
  let pf ← Meta.mkCongrArg (mkConst ``Qed.containsCloseSeq) (mkApp (mkConst toListThm) csExpr)
  return .done { expr := toExpr (Qed.containsCloseSeq s.toList), proof? := some pf }

builtin_simproc ↓ reduceContainsCloseSeq (containsCloseSeq (String.toList _)) := fun e => do
  let some s := strLitVal? e.appArg!.appArg! | return .continue
  mkContainsCloseSeqProof ``String.toList_ofList s

builtin_simproc ↓ reduceContainsCloseSeqChars (containsCloseSeq (Qed.Str.toChars _)) := fun e => do
  let some s := strLitVal? e.appArg!.appArg! | return .continue
  mkContainsCloseSeqProof ``Qed.Str.toChars_ofList s

private def isUnfoldableUserDef (env : Environment) (viewOnly : Bool) (n : Name) : MetaM Bool := do
  if !qedIsHelper env n then return false
  if viewOnly && (qedLooksGenerated n || match n with
      | .str _ "formView" | .str _ "keyOf" | .str _ "update" | .str _ "updateKeyed" | .str _ "regs" | .str _ "reg" | .str _ "init" | .str _ "subscriptions" => true | _ => false) then return false
  if (← getProjectionFnInfo? n).isSome then return false
  let some (.defnInfo d) := env.find? n | return false
  match d.type.getAppFn.constName?, d.type.getAppNumArgs with
  | some ``Qed.Url, 0 | some `Qed.LocalDef, 0
  | some ``Qed.TypedToken, 1 | some `Qed.Codec, 1 | some `Qed.App, 2 | some `Qed.Dehydrate, 1 => return false
  | _, _ =>
      return !viewOnly || d.type.getForallBody.getUsedConstants.any fun c =>
        c == ``Qed.Html || c == ``Qed.View || c == ``Qed.Attr || c == ``Qed.VAttr || c == `Qed.Component

def qedHtmlHelperNames : Array Name := #[
  ``Qed.text, ``Qed.lazy, ``Qed.el, ``Qed.link, ``Qed.linkTo, ``Qed.cls, ``Qed.attr, ``Qed.optAttrMap, ``Qed.role, ``Qed.testId,
  ``Qed.on, ``Qed.onValue, ``Qed.onClick, ``Qed.onInput, ``Qed.onChange, ``Qed.onCheck, ``Qed.onKeyDown, ``Qed.onKeyUp,
  ``Qed.onSubmit, ``Qed.onBlur, ``Qed.onFocus, ``Qed.onDoubleClick, ``Qed.onMouseDown, ``Qed.onMouseUp,
  ``Qed.onMouseOver, ``Qed.onMouseOut, ``Qed.onMouseEnter, ``Qed.onMouseLeave,
  ``Qed.onPointerOver, ``Qed.onPointerOut, ``Qed.onPointerEnter, ``Qed.onPointerLeave, ``Qed.onEscape, ``Qed.onClose, ``Qed.onCancel, ``Qed.onToggle,
  ``Qed.key, ``Qed.value, ``Qed.placeholder, ``Qed.name, ``Qed.href, ``Qed.src, ``Qed.action, ``Qed.alt, ``Qed.title,
  ``Qed.style, ``Qed.toStyleAttr, ``Qed.toStyleAttrs, ``Qed.inlineStyle, ``Qed.styleVars, ``Qed.type', ``Qed.disabled, ``Qed.required, ``Qed.checked, ``Qed.readOnly]
def qedForEachHelperNames : Array Name := #[`Qed.ForEachItems.toList_array, `Qed.ForEachItems.toList_list, `Qed.ForEachItems.toArray, `Qed.mapList_eq]
private def viewEquivHelperNames (env : Environment) : Array Name :=
  #[``V.bindAttr, ``V.dynAttr, ``V.onClick', ``V.onInput', ``V.onCheck'] ++ qedHtmlHelperNames ++
    (#[`Qed.Component.render, `Qed.localMount, `Qed.localMountWith] ++ qedForEachHelperNames).filter env.contains
def viewCoreUnfolds : Array Name := #[
  ``View.render, ``View.renderEach, ``View.showIf, ``View.ofHtml, ``VAttr.eval, ``V.el, ``V.text, ``V.dyn,
  ``V.ifElse, ``V.static, ``V.dynNode, ``V.memo, ``V.render_forEach, ``View.isDyn]
private def viewFrameworkUnfolds (env : Environment) : Array Name :=
  #[``Html.valid, ``Html.validIn, ``Html.validListIn, ``Attr.validKeyValue, ``Attr.opt, ``View.renderSig, ``View.renderSigList,
    ``View.hasOpaque, ``View.hasOpaqueList, ``View.collectDyn, ``View.collectDynList, ``dynValGets, ``SoundMemo.ofLawful] ++ viewCoreUnfolds ++ viewEquivHelperNames env

private def qedUnfoldHelpers (maxIters : Nat) (allowView : Bool) (extraLemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[])
    (includeLCtx : Bool := false) (tryRfl : Bool := false) : TacticM Unit :=
  qedUnfoldHelperLoop maxIters (isUnfoldableUserDef · allowView ·) extraLemmas (includeLCtx := includeLCtx) (tryRfl := tryRfl)
private def filterMapGoals (f : MVarId → MetaM (Option MVarId)) : TacticM Unit := do
  setGoals (← foldlMeta (← getGoals).toArray #[] fun acc g => do match ← f g with | some g' => pure (acc.push g') | none => pure acc).toList
private def simpAllGoalsWith (ctx : Simp.Context) (sp : Simp.SimprocsArray := #[]) : TacticM Unit := filterMapGoals (simpGoalOnly · ctx sp)

private def runGoalsFixpoint (maxIters : Nat) (step : TacticM Unit) : TacticM Unit := do
  let snap := fun () => do mapMeta (← getGoals).toArray fun g => g.withContext do instantiateMVars (← g.getType)
  let rec go : Nat → TacticM Unit
    | 0 => pure () | n + 1 => do if !(← getGoals).isEmpty then let before ← snap (); step; if !(← getGoals).isEmpty then if before != (← snap ()) then go n
  go maxIters

private abbrev ProveValidM := StateRefT (Array MVarId) MetaM
private def defaultHtmlCtx : HtmlCtx := {}
private def defaultHtmlCtxExpr : Expr := htmlCtxExpr defaultHtmlCtx
private def emitValidMVar (goalTy : Expr) : ProveValidM Expr := do let m ← Meta.mkFreshExprSyntheticOpaqueMVar goalTy; modify (·.push m.mvarId!); return m
private def isMatcherOrCases (fn : Name) : MetaM Bool := do
  if ← Meta.isMatcher fn then return true else return match fn with | .str _ "casesOn" | .str _ "recOn" => true | _ => false
private def isSafeKeyLit (k : Expr) : Bool := (strLitVal? k).any Qed.isSafeAttrName
private def isSafeKeyValLit (k v : Expr) : Bool := (strLitVal? k).any fun ks => Qed.isSafeAttrName ks && (!Qed.isUrlAttrName ks || (strLitVal? v).any Qed.isSafeUrl)
private def stripLetFuel : Nat := 256
private def stripLetProj (fuel : Nat) (e : Expr) : MetaM Expr :=
  let rec go : Nat → Expr → MetaM Expr
    | 0, e => pure e.consumeMData.headBeta
    | fuel + 1, e => do
        match e.consumeMData.headBeta with
        | .letE _ _ val body _ => go fuel (body.instantiate1 val)
        | .proj sNm i s =>
            let s' ← go fuel s
            if let some r ← Meta.reduceProj? (.proj sNm i s') then go fuel r else pure (.proj sNm i s')
        | e' =>
            if let some fn := e'.getAppFn.constName? then
              if let some pInfo ← getProjectionFnInfo? fn then
                if !pInfo.fromClass then
                  if let some (.ctorInfo ci) := (← getEnv).find? pInfo.ctorName then
                    let args := e'.getAppArgs
                    if h : pInfo.numParams < args.size then
                      let s' ← go fuel args[pInfo.numParams]
                      if let some r ← Meta.reduceProj? (.proj ci.induct pInfo.i s') then
                        return ← go fuel (mkAppN r (args.extract (pInfo.numParams + 1) args.size))
            pure e'
  go fuel e

def stripLetE : Nat → Expr → Expr
  | 0, e => e.consumeMData.headBeta
  | fuel + 1, e => match e.consumeMData.headBeta with | .letE _ _ val body _ => stripLetE fuel (body.instantiate1 val) | e => e

private inductive AttrKind where | zeroCostNonCell | zeroCostCell | nonCellSafe | nonCellCheck (defValid : Bool) | unknown
private def classifyAttr (a : Expr) : AttrKind :=
  let a := stripLetE stripLetFuel a; let args := a.getAppArgs
  match a.getAppFn.constName? with
  | some ``Attr.cls | some ``Qed.cls | some ``Attr.key | some ``Qed.key | some ``Attr.empty | some ``Attr.signalBind => .zeroCostNonCell
  | some ``Attr.localCell | some `Qed.localMount | some `Qed.localMountWith => .zeroCostCell
  | some ``Qed.onCheck | some ``Qed.value => .nonCellSafe
  | some ``Attr.flag | some ``Attr.on | some ``Attr.onValue => .nonCellCheck (args.size >= 3 && isSafeKeyLit args[1]!)
  | some ``Attr.attr | some ``Attr.signalAttr => .nonCellCheck (args.size >= 3 && isSafeKeyValLit args[args.size - 2]! args[args.size - 1]!)
  | some ``Qed.attr =>
      if args.size == 5 && args[2]!.getAppFn.constName? != some ``Qed.instToAttrValOption then .nonCellCheck (isSafeKeyValLit args[3]! args[4]!) else .unknown
  | some ``Qed.toStyleAttr =>
      if args.size == 4 && args[2]!.getAppFn.constName? == some ``Qed.instToStyleAttrStyle then .zeroCostNonCell else .unknown
  | some ``Qed.href | some ``Qed.src | some ``Qed.action => .nonCellCheck false
  | some fn =>
      if qedAttrWrapperMap.contains fn || (fn == ``VAttr.eval && args.size == 4 && args[3]!.consumeMData.getAppFn.constName? == some ``V.onCheck') then .nonCellSafe else .unknown
  | none => .unknown
private def AttrKind.isZeroCost : AttrKind → Bool | .zeroCostNonCell | .zeroCostCell => true | _ => false
private def AttrKind.isDefValid : AttrKind → Bool | .zeroCostNonCell | .zeroCostCell | .nonCellSafe | .nonCellCheck true => true | _ => false
private def AttrKind.isNonCell : AttrKind → Bool | .zeroCostNonCell | .nonCellSafe | .nonCellCheck _ => true | _ => false

private def evalVAttrExpr (sigmaTy msgTy sExpr va : Expr) : Expr :=
  let va := va.consumeMData; let a := va.getAppArgs
  match va.getAppFn.constName?, a.size with
  | some ``VAttr.stat, 3 => a[2]! | some ``VAttr.bind, 3 | some ``V.bindAttr, 3 => (mkApp a[2]! sExpr).headBeta
  | some ``VAttr.dynVal, 4 | some ``V.dynAttr, 4 => mkApp3 (mkConst ``Attr.attr) a[1]! a[2]! (mkApp a[3]! sExpr)
  | some ``VAttr.dynOn, 4 => mkApp3 (mkConst ``Attr.on) a[1]! a[2]! (mkApp a[3]! sExpr)
  | some ``V.onClick', 3 => mkApp3 (mkConst ``Attr.on) a[1]! (toExpr "click") (mkApp a[2]! sExpr)
  | some ``V.onInput', 3 => mkApp3 (mkConst ``Attr.onValue) a[1]! (toExpr "input") (mkApp a[2]! sExpr)
  | some ``ToVAttr.toVAttr, 6 =>
      match a[1]!.getAppFn.constName? with
      | some ``Qed.instToVAttrString => mkApp3 (mkConst ``Attr.attr) a[3]! a[4]! (mkApp a[5]! sExpr)
      | some ``Qed.instToVAttrToString => mkApp3 (mkConst ``Attr.attr) a[3]! a[4]! (mkApp3 (mkConst ``toString [Level.zero]) a[0]! a[1]!.appArg! (mkApp a[5]! sExpr))
      | some ``Qed.instToVAttrOption =>
          let iArgs := a[1]!.getAppArgs
          if iArgs.size == 2 then mkAppN (mkConst ``Qed.optAttrMap) #[a[3]!, iArgs[0]!, iArgs[1]!, a[4]!, mkApp a[5]! sExpr]
          else mkApp4 (mkConst ``VAttr.eval) sigmaTy msgTy sExpr va
      | _ => mkApp4 (mkConst ``VAttr.eval) sigmaTy msgTy sExpr va
  | _, _ => mkApp4 (mkConst ``VAttr.eval) sigmaTy msgTy sExpr va

private def expandVAttrMap (sigmaTy msgTy sExpr : Expr) : Nat → Expr → Expr
  | fuel, vattrs =>
      let fallback := mkAppN (mkConst ``List.map [Level.zero, Level.zero]) #[mkApp2 (mkConst ``VAttr) sigmaTy msgTy, mkApp (mkConst ``Attr) msgTy, mkApp3 (mkConst ``VAttr.eval) sigmaTy msgTy sExpr, vattrs]
      match fuel with
      | 0 => fallback
      | fuel + 1 =>
          let v := vattrs.consumeMData.headBeta
          if v.isAppOfArity ``List.nil 1 then mkApp (mkConst ``List.nil [Level.zero]) (mkApp (mkConst ``Attr) msgTy)
          else if v.isAppOfArity ``List.cons 3 then
            let a := v.getAppArgs
            mkApp3 (mkConst ``List.cons [Level.zero]) (mkApp (mkConst ``Attr) msgTy) (evalVAttrExpr sigmaTy msgTy sExpr a[1]!) (expandVAttrMap sigmaTy msgTy sExpr fuel a[2]!)
          else fallback

private def normalizeAttrsExpr (attrs : Expr) : Expr :=
  let attrs := attrs.consumeMData.headBeta
  if attrs.isAppOfArity ``List.map 4 then
    let a := attrs.getAppArgs; let fn := a[2]!.consumeMData
    if fn.isAppOfArity ``VAttr.eval 3 then let f := fn.getAppArgs; expandVAttrMap f[0]! f[1]! f[2]! 128 a[3]! else attrs
  else attrs

private def allAttrList (p : AttrKind → Bool) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, attrs => let a := attrs.consumeMData; a.isAppOfArity ``List.nil 1 || (a.isAppOfArity ``List.cons 3 && p (classifyAttr a.getAppArgs[1]!) && allAttrList p fuel a.getAppArgs[2]!)

private def withHypLam (ty : Expr) (k : Expr → ProveValidM Expr) : ProveValidM Expr := withLocalDeclD `_qed_h ty fun h => do mkLambdaFVars #[h] (← k h)
private def proveResBranches (α ready loading failed idle : Expr) (k : Expr → ProveValidM Expr) : ProveValidM (Array Expr) := do
  return #[← k idle, ← k loading, ← withHypLam α (k <| mkApp ready ·), ← withHypLam (mkConst ``String) (k <| mkApp failed ·)]

private structure CtrlFlowSpec where
  (iteLem? diteLem? : Option Name := none) (prefixArgs postBranchArgs : Array Expr := #[]) (allowSplit allowUnfold : Bool := true)

@[noinline] private def proveCtrlFlow? (env : Environment) (spec : CtrlFlowSpec) (e : Expr) (proveRec : Expr → ProveValidM Expr) (onSplit : ProveValidM Expr) : ProveValidM (Option Expr) := do
  let a := e.getAppArgs
  let branch (lem : Name) (isDite : Bool) := do
    let pfT ← withHypLam a[1]! fun fv => proveRec (if isDite then mkApp a[3]! fv else a[3]!)
    let pfF ← withHypLam (mkApp (mkConst ``Not) a[1]!) fun fv => proveRec (if isDite then mkApp a[4]! fv else a[4]!)
    return some <| mkAppNode lem (spec.prefixArgs ++ #[a[1]!, a[2]!, a[3]!, a[4]!] ++ spec.postBranchArgs ++ #[pfT, pfF])
  if let some lem := spec.iteLem? then if e.isAppOfArity ``ite 5 then return ← branch lem false
  if let some lem := spec.diteLem? then if e.isAppOfArity ``dite 5 then return ← branch lem true
  if let some fn := e.getAppFn.constName? then
    if spec.allowSplit then if ← isMatcherOrCases fn then return some (← onSplit)
    if spec.allowUnfold then if ← liftM (isUnfoldableUserDef env true fn) then
      if let some eUnf ← Meta.unfoldDefinition? e then return some (← proveRec eUnf)
  return none

private structure ListCombinatorSpec where
  (nilExpr? : Option Expr := none) (consLem : Name) (appendLem? mapLem? toListMapLem? : Option Name := none) (prefixArgs : Array Expr) (postArgs : Array Expr := #[])

@[noinline] private def proveListCombinator? (spec : ListCombinatorSpec) (xs : Expr) (proveElem proveRec : Expr → ProveValidM Expr) : ProveValidM (Option Expr) := do
  let a := xs.getAppArgs
  if let some nilPf := spec.nilExpr? then if xs.isAppOfArity ``List.nil 1 then return some nilPf
  if xs.isAppOfArity ``List.cons 3 then return some <| mkAppNode spec.consLem (spec.prefixArgs ++ #[a[1]!, a[2]!] ++ spec.postArgs ++ #[← proveElem a[1]!, ← proveRec a[2]!])
  if let some appLem := spec.appendLem? then if xs.isAppOfArity ``HAppend.hAppend 6 then
    return some <| mkAppNode appLem (spec.prefixArgs ++ #[a[4]!, a[5]!] ++ spec.postArgs ++ #[← proveRec a[4]!, ← proveRec a[5]!])
  let proveMap (lem : Name) (m : Array Expr) := do
    return some <| mkAppNode lem (#[m[0]!] ++ spec.prefixArgs ++ #[m[3]!, m[2]!] ++ spec.postArgs ++ #[← withHypLam m[0]! fun x => proveElem (mkApp m[2]! x)])
  if let some mapLem := spec.mapLem? then if xs.isAppOfArity ``List.map 4 then return ← proveMap mapLem a
  if let some tlmLem := spec.toListMapLem? then
    if xs.isAppOfArity ``Array.toList 2 then let inner := a[1]!.consumeMData; if inner.isAppOfArity ``Array.map 4 then return ← proveMap tlmLem inner.getAppArgs
  return none

@[noinline] private def proveAttrValid (env : Environment) (msgTy a : Expr) : Nat → ProveValidM Expr
  | 0 => emitValidMVar (mkBoolEqTrue (mkApp2 (mkConst ``Attr.valid) msgTy a))
  | fuel + 1 => do
      let a := stripLetE stripLetFuel a; let kind := classifyAttr a
      if kind.isZeroCost then return rflBoolTrue
      if let some pf := fastAttrValidProof? msgTy a then return pf
      if kind.isDefValid then return rflBoolTrue
      let args := a.getAppArgs
      match a.getAppFn.constName?, args.size with
      | some ``Qed.href, 4 => return mkAppNode ``Qed.Attr.valid_href args
      | some ``Qed.src, 4 => return mkAppNode ``Qed.Attr.valid_src args
      | some ``Qed.action, 4 => return mkAppNode ``Qed.Attr.valid_action args
      | some ``Qed.toStyleAttr, 4 =>
          if args[2]!.getAppFn.constName? == some ``Qed.instToStyleAttrAttr then return ← proveAttrValid env msgTy args[3]! fuel
      | some `Qed.Attr.localProps, 5 | some `Qed.Attr.localInit, 5 =>
          let lem := if a.getAppFn.constName? == some `Qed.Attr.localProps then `Qed.Attr.valid_localProps_intro else `Qed.Attr.valid_localInit_intro
          if env.contains lem then return mkAppNode lem (args.push (← proveAttrValid env msgTy args[3]! fuel))
      | some ``Attr.attr, 3 => if isSafeKeyLit args[1]! then let val := args[2]!.consumeMData; if val.isAppOfArity ``Qed.ToHref.toHref 3 then let t := val.getAppArgs; return mkAppNode ``Qed.ToHref.valid_attr #[args[0]!, t[0]!, t[1]!, args[1]!, t[2]!, rflBoolTrue]
      | _, _ => pure ()
      let goalTy := mkBoolEqTrue (mkApp2 (mkConst ``Attr.valid) msgTy a)
      if let some pf ← proveCtrlFlow? env { iteLem? := some ``Qed.Attr.valid_ite_intro, diteLem? := some ``ValidLemmas.attr_valid_dite_intro, prefixArgs := #[msgTy], allowSplit := false } a (proveAttrValid env msgTy · fuel) (emitValidMVar goalTy) then return pf
      emitValidMVar goalTy

private def unwrapToStyleAttrsExpr (msgTy attrs : Expr) : Expr :=
  let attrs := attrs.consumeMData.headBeta
  if attrs.isAppOfArity ``Qed.toStyleAttrs 4 then
    let a := attrs.getAppArgs
    match a[2]!.getAppFn.constName? with
    | some ``Qed.instToStyleAttrsListAttr => a[3]!
    | some ``Qed.instToStyleAttrsOne =>
        let aTy := mkApp (mkConst ``Attr) msgTy
        let inner := mkAppN (mkConst ``Qed.toStyleAttr) #[a[0]!, msgTy, a[2]!.appArg!, a[3]!]
        mkApp3 (mkConst ``List.cons [Level.zero]) aTy inner (mkApp (mkConst ``List.nil [Level.zero]) aTy)
    | _ => attrs
  else attrs

private def proveAttrValidList (env : Environment) (msgTy attrs : Expr) : Nat → ProveValidM Expr
  | 0 => emitValidMVar (mkBoolEqTrue (mkApp2 (mkConst ``Attr.validList) msgTy attrs))
  | fuel + 1 => do
      let attrs := unwrapToStyleAttrsExpr msgTy (normalizeAttrsExpr attrs)
      if allAttrList AttrKind.isZeroCost 128 attrs then return rflBoolTrue
      if let some pf ← proveListCombinator? { consLem := ``Qed.Attr.validList_cons_intro, appendLem? := some ``Qed.Attr.validList_append_intro, prefixArgs := #[msgTy] } attrs (proveAttrValid env msgTy · fuel) (proveAttrValidList env msgTy · fuel) then return pf
      emitValidMVar (mkBoolEqTrue (mkApp2 (mkConst ``Attr.validList) msgTy attrs))

private def proveAttrIsLocalCellFalse (msgTy a : Expr) : Nat → Option Expr
  | 0 => none
  | fuel + 1 =>
      let a := stripLetE stripLetFuel a
      if (classifyAttr a).isNonCell then some rflBoolFalse
      else if a.isAppOfArity ``Attr.opt 3 then
        let args := a.getAppArgs; some (mkApp3 (mkConst ``Attr.opt_isLocalCell) args[0]! args[1]! args[2]!)
      else if a.isAppOfArity ``Qed.attr 5 then some (mkAppN (mkConst ``Attr.isLocalCell_qedAttr) a.getAppArgs)
      else if a.isAppOfArity ``Qed.optAttrMap 5 then some (mkAppN (mkConst ``Attr.isLocalCell_optAttrMap) a.getAppArgs)
      else if a.isAppOfArity ``Qed.toStyleAttr 4 then
        let args := a.getAppArgs
        match args[2]!.getAppFn.constName? with
        | some ``Qed.instToStyleAttrString => some (mkApp2 (mkConst ``isLocalCell_toStyleAttr_string) msgTy args[3]!)
        | some ``Qed.instToStyleAttrOptionStyle => some (mkApp2 (mkConst ``isLocalCell_toStyleAttr_optStyle) msgTy args[3]!)
        | some ``Qed.instToStyleAttrOptionString => some (mkApp2 (mkConst ``isLocalCell_toStyleAttr_optString) msgTy args[3]!)
        | some ``Qed.instToStyleAttrAttr => proveAttrIsLocalCellFalse msgTy args[3]! fuel
        | _ => none
      else
        let args := a.getAppArgs
        let branch? := if a.isAppOfArity ``ite 5 then some (``Qed.Attr.isLocalCell_ite_eq_false, `_qed_h, `_qed_h, args[3]!, args[4]!)
          else if a.isAppOfArity ``dite 5 then match args[3]!.consumeMData, args[4]!.consumeMData with
            | .lam nT _ bT _, .lam nF _ bF _ => if !bT.hasLooseBVars && !bF.hasLooseBVars then some (``ValidLemmas.attr_isLocalCell_dite_eq_false, nT, nF, bT, bF) else none | _, _ => none
          else none
        branch?.bind fun (lem, nT, nF, bT, bF) => do
          return mkAppNode lem #[msgTy, args[1]!, args[2]!, args[3]!, args[4]!, .lam nT args[1]! (← proveAttrIsLocalCellFalse msgTy bT fuel) .default, .lam nF (mkApp (mkConst ``Not) args[1]!) (← proveAttrIsLocalCellFalse msgTy bF fuel) .default]

private def proveAttrHasLocalCellFalse (msgTy attrs : Expr) : Nat → Option Expr
  | 0 => none
  | fuel + 1 =>
      let attrs := unwrapToStyleAttrsExpr msgTy (normalizeAttrsExpr attrs); let a := attrs.getAppArgs
      if allAttrList AttrKind.isNonCell 128 attrs then some rflBoolFalse
      else if attrs.isAppOfArity ``List.cons 3 then do return mkAppNode ``Qed.Attr.hasLocalCell_cons_eq_false #[msgTy, a[1]!, a[2]!, ← proveAttrIsLocalCellFalse msgTy a[1]! fuel, ← proveAttrHasLocalCellFalse msgTy a[2]! fuel]
      else if attrs.isAppOfArity ``HAppend.hAppend 6 then do return mkAppNode ``Qed.Attr.hasLocalCell_append_eq_false #[msgTy, a[4]!, a[5]!, ← proveAttrHasLocalCellFalse msgTy a[4]! fuel, ← proveAttrHasLocalCellFalse msgTy a[5]! fuel]
      else none

private def proveNotOrEmpty (elemTy predE kids : Expr) (pFalse? : Option Expr) : ProveValidM Expr := do
  let notP := mkApp (mkConst ``Bool.not) predE
  if kids.consumeMData.isAppOfArity ``List.nil 1 then return mkApp (mkConst ``Bool.or_true) notP
  let isEmptyE := mkApp2 (mkConst ``List.isEmpty [Level.zero]) elemTy kids
  if let some pF := pFalse? then return mkApp3 (mkConst ``Qed.Bool.not_false_or) predE isEmptyE pF
  emitValidMVar (mkBoolEqTrue (mkApp2 (mkConst ``Bool.or) notP isEmptyE))

private def proveTextValidIn (ctxV : HtmlCtx) (str goalTy : Expr) : ProveValidM Expr := do
  match ctxV.mode with
  | .normal | .option | .textarea | .svg => return rflBoolTrue
  | .rawStyle =>
      if let some s := strLitVal? str then
        if s.isEmpty then return rflBoolTrue
        if !Qed.containsCloseSeq s.toList then
          let csExpr := toExpr s.toList
          let notClose := mkLambda `cs .default (mkApp (mkConst ``List [Level.zero]) (mkConst ``Char))
            (mkApp (mkConst ``Bool.not) (mkApp (mkConst ``Qed.containsCloseSeq) (.bvar 0)))
          return ← Meta.mkCongrArg notClose (mkApp (mkConst ``Qed.Str.toChars_ofList) csExpr)
      if str.consumeMData.isAppOfArity ``Qed.escapeRawText 1 then return mkApp4 (mkConst ``Qed.validTextIn_rawStyle_escape) (toExpr ctxV.inP) (toExpr ctxV.interactive) (toExpr ctxV.inForm) str.consumeMData.appArg!
      emitValidMVar goalTy
  | _ => if strLitVal? str == some "" then return rflBoolTrue else emitValidMVar goalTy

private inductive TargetKind where | html | view (sigmaTy sExpr : Expr)
private def htmlNodeWrappers : List (Name × Nat × Name) := [(``Qed.withKey, 3, ``Qed.Html.validIn_withKey_intro), (``Html.prefixSignals, 3, ``Qed.Html.validIn_prefixSignals_intro), (``Html.map, 4, ``Qed.Html.validIn_map_intro)]
private def htmlListWrappers : List (Name × Nat × Name) := [(``Html.prefixSignalsList, 3, ``Qed.Html.validListIn_prefixSignalsList_intro), (``Html.mapChildren, 4, ``Qed.Html.validListIn_mapChildren_intro)]

@[noinline] private def proveWrapper? (wrappers : List (Name × Nat × Name)) (fn? : Option Name) (a : Array Expr)
    (ctxE msgTy : Expr) (proveRec : Expr → Expr → ProveValidM Expr) : ProveValidM (Option Expr) := do
  let some fn := fn? | return none
  let some (_, ar, lem) := wrappers.find? fun (c, n, _) => c == fn && n == a.size | return none
  if ar == 3 then return some <| mkAppNode lem #[msgTy, ctxE, a[1]!, a[2]!, ← proveRec msgTy a[2]!]
  else return some <| mkAppNode lem #[a[0]!, a[1]!, ctxE, a[2]!, a[3]!, ← proveRec a[0]! a[3]!]

@[noinline] private def proveElementCore (env : Environment) (kind : TargetKind) (ctxV : HtmlCtx) (msgTy tagE attrs kids : Expr) (tagS : String) :
    ProveValidM (Option (HtmlCtx × Expr × Expr × Expr × Expr × Expr)) := do
  let some childCtx := Qed.stepHtmlCtx ctxV tagS | return none
  let childCtxE := htmlCtxExpr childCtx
  let (evalAttrs, elemTy) := match kind with | .html => (attrs, mkApp (mkConst ``Html) msgTy) | .view σ s => (expandVAttrMap σ msgTy s 128 attrs, mkApp2 (mkConst ``View) σ msgTy)
  let hvoid ← if !Qed.isVoidTag tagS then
      pure (match nonVoidTagMap[tagS]? with | some lem => mkApp3 (mkConst ``ValidLemmas.not_isVoidTag_or) tagE (mkApp2 (mkConst ``List.isEmpty [Level.zero]) elemTy kids) (mkConst lem) | none => rflBoolTrue)
    else proveNotOrEmpty elemTy (mkApp (mkConst ``Qed.isVoidTag) tagE) kids none
  let hcell ← if allAttrList AttrKind.isNonCell 128 evalAttrs then pure rflBoolTrue
    else proveNotOrEmpty elemTy (mkApp2 (mkConst ``Attr.hasLocalCell) msgTy evalAttrs) kids (proveAttrHasLocalCellFalse msgTy evalAttrs 128)
  return some (childCtx, childCtxE, proveStepHtmlCtx ctxV tagS childCtxE, ← proveAttrValidList env msgTy evalAttrs 128, hvoid, hcell)

@[noinline] private def finishForEachProof (env : Environment) (ctxV : HtmlCtx)
    (sigmaTy msgTy ctxE childCtxE tagE alpha items key child attrs sigPrefix sExpr pfChild : Expr) (tagS : String) : ProveValidM Expr := do
  let evalAttrs := expandVAttrMap sigmaTy msgTy sExpr 128 attrs
  let hcell ← if allAttrList AttrKind.isNonCell 128 evalAttrs then pure rflBoolTrue
    else if let some pF := proveAttrHasLocalCellFalse msgTy evalAttrs 128 then Meta.mkAppM ``congrArg #[mkConst ``Bool.not, pF]
    else emitValidMVar (mkBoolEqTrue (mkApp (mkConst ``Bool.not) (mkApp2 (mkConst ``Attr.hasLocalCell) msgTy evalAttrs)))
  let partialArgs := #[alpha, sigmaTy, msgTy, ctxE, childCtxE, tagE, items, key, child, attrs, sigPrefix, sExpr,
    proveStepHtmlCtx ctxV tagS childCtxE, (nonVoidTagMap[tagS]?.map mkConst).getD rflBoolFalse, hcell, ← proveAttrValidList env msgTy evalAttrs 128, pfChild]
  let hsigTy := (← Meta.inferType (mkAppNode ``V.validIn_render_forEach partialArgs)).bindingDomain!
  let hsig ← if ← Meta.isDefEq hsigTy (mkBoolEqTrue (mkConst ``Bool.true)) then pure rflBoolTrue else emitValidMVar hsigTy
  return mkAppNode ``V.validIn_render_forEach (partialArgs.push hsig)

mutual
  @[noinline] private partial def proveSplitSubgoal (fuel : Nat) (env : Environment) (goalTy : Expr) : ProveValidM Expr := do
    match fuel with
    | 0 => emitValidMVar goalTy
    | fuel + 1 =>
        let m ← Meta.mkFreshExprSyntheticOpaqueMVar goalTy
        match ← try m.mvarId!.withContext do Meta.splitTarget? m.mvarId! catch _ => pure none with
        | some sgs => sgs.forM (proveGoalMVar fuel env); instantiateMVars m | none => modify (·.push m.mvarId!); return m

  @[noinline] private partial def tryApplyStatelessValidLem (fuel : Nat) (env : Environment) (lem : Name) (lemTy : Expr)
      (ctxV : HtmlCtx) (msgTy : Expr) (propsArg? : Option Expr) : ProveValidM (Option Expr) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
        let baseArgs : Array Expr := match propsArg? with | some p => #[msgTy, p] | none => #[msgTy]
        let instTy ← Meta.instantiateForall lemTy baseArgs
        let (hyps, concl) ← Meta.forallTelescopeReducing instTy fun fvs body => do
          return (← fvs.mapM (fun fv => do instantiateMVars (← Meta.inferType fv)), ← instantiateMVars body)
        let some (_, lhsRaw, rhs) := concl.consumeMData.headBeta.eq? | return none
        unless rhs.consumeMData.isConstOf ``Bool.true do return none
        let lhs := lhsRaw.consumeMData.headBeta
        unless lhs.isAppOfArity ``Html.validIn 3 do return none
        let some lemCtxV ← htmlCtxVal? lhs.getAppArgs[1]! | return none
        unless lemCtxV == ctxV do return none
        let mut parsedHyps : Array (Bool × HtmlCtx × Expr × Expr × Expr) := #[]
        for hTy in hyps do
          let some (_, hLhsRaw, hRhs) := hTy.consumeMData.headBeta.eq? | return none
          unless hRhs.consumeMData.isConstOf ``Bool.true do return none
          let hLhs := hLhsRaw.consumeMData.headBeta; let ha := hLhs.getAppArgs
          let isList := hLhs.isAppOfArity ``Html.validListIn 3
          unless isList || hLhs.isAppOfArity ``Html.validIn 3 do return none
          let some hcV ← htmlCtxVal? ha[1]! | return none
          parsedHyps := parsedHyps.push (isList, hcV, ha[1]!, ha[0]!, ha[2]!)
        let hProofs ← parsedHyps.mapM fun (isList, hcV, hcE, hm, hNode) =>
          if isList then proveNodeList fuel env .html hcV hcE hm hNode else proveNode fuel env .html hcV hcE hm hNode
        return some (mkAppNode lem (baseArgs ++ hProofs))

  @[noinline] private partial def proveHtmlNode (fuel : Nat) (env : Environment) (ctxV : HtmlCtx) (ctxE msgTy node goalTy : Expr) : ProveValidM (Option Expr) := do
    let a := node.getAppArgs; let fn? := node.getAppFn.constName?; let recH := proveNode fuel env .html ctxV ctxE msgTy
    if let some pf ← proveWrapper? htmlNodeWrappers fn? a ctxE msgTy (proveNode fuel env .html ctxV ctxE) then return some pf
    match fn?, a.size with
    | some ``Qed.withAttrs, 3 =>
        let he ← proveAttrValidList env msgTy a[1]! 128
        let hl ← match proveAttrHasLocalCellFalse msgTy a[1]! 128 with
          | some pf => pure pf
          | none => emitValidMVar (mkBoolEq (mkApp2 (mkConst ``Attr.hasLocalCell) msgTy a[1]!) (mkConst ``Bool.false))
        return some (mkAppNode ``Qed.Html.validIn_withAttrs_intro #[msgTy, ctxE, a[1]!, a[2]!, he, hl, ← recH a[2]!])
    | some ``Html.text, 2 => some <$> proveTextValidIn ctxV a[1]! goalTy
    | some ``Qed.text, 4 => pure (match ctxV.mode with | .normal | .option | .textarea | .svg => some rflBoolTrue | _ => none)
    | some ``Html.ofOption, 2 =>
        let opt := a[1]!.consumeMData
        if opt.isAppOfArity ``Option.none 1 then pure (some (mkApp (mkConst ``Qed.validTextIn_empty) ctxE))
        else if opt.isAppOfArity ``Option.some 2 then some <$> recH opt.getAppArgs[1]! else some <$> proveSplitSubgoal fuel env goalTy
    | some ``View.render, 4 => some <$> proveNode fuel env (.view a[0]! a[3]!) ctxV ctxE a[1]! a[2]!
    | some ``Qed.lazy, 5 => some <$> recH (mkApp a[3]! a[4]!).headBeta
    | some ``Qed.link, _ | some ``Qed.linkTo, _ => match ← Meta.unfoldDefinition? node with | some hUnf => some <$> recH hUnf | none => pure none
    | some `Qed.Resource.awaitView, 9 =>
        if env.contains `Qed.Resource.validIn_awaitView_intro then
          return some (mkAppNode `Qed.Resource.validIn_awaitView_intro (#[a[0]!, a[1]!, msgTy, a[3]!, ctxE, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!] ++ (← proveResBranches a[1]! a[5]! a[6]! a[7]! a[8]! recH)))
        else pure none
    | some `Qed.Resource.view, 7 | some `Qed.Cached.view, 7 =>
        let isCached := fn? == some `Qed.Cached.view
        if env.contains `Qed.Resource.validIn_view_intro && (!isCached || env.contains `Qed.Cached.state) then
          let r := if isCached then mkApp2 (mkConst `Qed.Cached.state) a[0]! a[2]! else a[2]!
          return some (mkAppNode `Qed.Resource.validIn_view_intro (#[a[0]!, msgTy, ctxE, r, a[3]!, a[4]!, a[5]!, a[6]!] ++ (← proveResBranches a[0]! a[3]! a[4]! a[5]! a[6]! recH)))
        else pure none
    | some fn, sz =>
        if Qed.Diag.nameHasDotLeaf fn "formView" && sz >= 4 && ctxV.mode == .normal && !ctxV.inP && !ctxV.interactive && !ctxV.inForm then
          let lem := fn.getPrefix ++ `formView_validIn
          if env.contains lem then
            let pf := mkAppNode lem a
            if ← Meta.isTypeCorrect pf then return some pf
        if let .str pfx "view" := fn then
          if sz == 1 || sz == 2 then
            let lem := pfx ++ `_validIn_view
            if let some ci := env.find? lem then
              if let some pf ← tryApplyStatelessValidLem fuel env lem ci.type ctxV msgTy (if sz == 2 then some a[1]! else none) then
                return some pf
        if ← isUnfoldableUserDef env true fn then
          if let some (.defnInfo d) := env.find? fn then
            if !d.value.getUsedConstants.any fun c => c == fn || c == ``WellFounded.fix then
              if let some hUnf ← Meta.unfoldDefinition? node then return some (← recH hUnf)
        pure none
    | _, _ => pure none

  @[noinline] private partial def proveViewNode (fuel : Nat) (env : Environment) (sigmaTy sExpr : Expr) (ctxV : HtmlCtx) (ctxE msgTy node : Expr) : ProveValidM (Option Expr) := do
    let kind := TargetKind.view sigmaTy sExpr; let a := node.getAppArgs; let recV := proveNode fuel env kind ctxV ctxE msgTy; let recH := proveNode fuel env .html ctxV ctxE msgTy
    match node.getAppFn.constName?, a.size with
    | some ``View.text, 3 | some ``V.text, 3 => some <$> recH (mkApp2 (mkConst ``Html.text) msgTy a[2]!)
    | some ``View.dyn, 3 | some ``V.dyn, 3 => some <$> recH (mkApp2 (mkConst ``Html.text) msgTy (mkApp a[2]! sExpr))
    | some ``View.static, 3 | some ``V.static, 3 => some <$> recH a[2]!
    | some ``View.dynNode, 3 | some ``V.dynNode, 3 | some ``View.ofHtml, 3 => some <$> recH (mkApp a[2]! sExpr)
    | some ``V.memo, 6 => some <$> recH (mkApp a[4]! (mkApp a[5]! sExpr))
    | some ``View.memo, 3 => if a[2]!.consumeMData.isAppOfArity ``SoundMemo.ofLawful 6 then let sm := a[2]!.consumeMData.getAppArgs; some <$> recH (mkApp sm[4]! (mkApp sm[5]! sExpr)) else pure none
    | some ``View.showIf, 4 | some ``V.showIf, 4 =>
        return some (mkAppNode ``View.validIn_render_showIf #[sigmaTy, msgTy, ctxE, a[2]!, a[3]!, sExpr, ← withHypLam (mkBoolEqTrue (mkApp a[2]! sExpr)) fun _ => recV a[3]!])
    | some ``View.ifElse, 5 | some ``V.ifElse, 5 =>
        let pfY ← withHypLam (mkBoolEqTrue (mkApp a[2]! sExpr)) fun _ => recV a[3]!
        let pfN ← withHypLam (mkBoolEq (mkApp a[2]! sExpr) (mkConst ``Bool.false)) fun _ => recV a[4]!
        return some (mkAppNode ``View.validIn_render_ifElse #[sigmaTy, msgTy, ctxE, a[2]!, a[3]!, a[4]!, sExpr, pfY, pfN])
    | some ``V.forEach, 9 =>
        if let some tagS := strLitVal? a[3]! then if !Qed.isVoidTag tagS then if let some childCtx := Qed.stepHtmlCtx ctxV tagS then
          let childCtxE := htmlCtxExpr childCtx
          let pfChild ← withHypLam a[2]! fun x => proveNode fuel env (.view a[2]! x) childCtx childCtxE msgTy a[6]!
          return some (← finishForEachProof env ctxV sigmaTy msgTy ctxE childCtxE a[3]! a[2]! a[4]! a[5]! a[6]! a[7]! a[8]! sExpr pfChild tagS)
        pure none
    | some ``View.mapScope, 5 =>
        return some (mkAppNode ``Qed.View.validIn_render_mapScope_intro #[sigmaTy, a[1]!, msgTy, ctxE, a[3]!, a[4]!, sExpr, ← proveNode fuel env (.view a[1]! (mkApp a[3]! sExpr)) ctxV ctxE msgTy a[4]!])
    | _, _ => pure none

  @[noinline] private partial def proveNode (fuel : Nat) (env : Environment) (kind : TargetKind) (ctxV : HtmlCtx) (ctxE msgTy node : Expr) : ProveValidM Expr := do
    match fuel with
    | 0 =>
        let goalTy := mkBoolEqTrue <| mkApp3 (mkConst ``Html.validIn) msgTy ctxE <| match kind with | .html => node | .view σ s => mkApp4 (mkConst ``View.render) σ msgTy node s
        emitValidMVar goalTy
    | fuel + 1 =>
        let node ← stripLetProj stripLetFuel node; let a := node.getAppArgs
        let goalTy := mkBoolEqTrue <| mkApp3 (mkConst ``Html.validIn) msgTy ctxE <| match kind with | .html => node | .view σ s => mkApp4 (mkConst ``View.render) σ msgTy node s
        let elemArgs? := match kind with
          | .html => if node.isAppOfArity ``Html.element 4 || node.isAppOfArity ``Qed.el 4 then some (a[1]!, a[2]!, a[3]!) else none
          | .view _ _ => if node.isAppOfArity ``View.element 5 || node.isAppOfArity ``V.el 5 then some (a[2]!, a[3]!, a[4]!) else none
        if let some (tagE, attrsE, kidsE) := elemArgs? then
          if let some tagS := strLitVal? tagE then
            if let some (childCtx, childCtxE, hstep, hattrs, hvoid, hcell) ← proveElementCore env kind ctxV msgTy tagE attrsE kidsE tagS then
              let hkids ← proveNodeList fuel env kind childCtx childCtxE msgTy kidsE
              return match kind with
                | .html => mkAppNode ``Qed.Html.validIn_element_intro #[msgTy, ctxE, childCtxE, tagE, attrsE, kidsE, hstep, hattrs, hvoid, hcell, hkids]
                | .view σ s => mkAppNode ``View.validIn_render_element_intro #[σ, msgTy, ctxE, childCtxE, tagE, attrsE, kidsE, s, hstep, hattrs, hvoid, hcell, hkids]
          return ← emitValidMVar goalTy
        let (specific?, ctrlSpec) ← match kind with
          | .html => pure (← proveHtmlNode fuel env ctxV ctxE msgTy node goalTy,
              { iteLem? := some ``Qed.Html.validIn_ite_intro, diteLem? := some ``Qed.Html.validIn_dite_intro, prefixArgs := #[msgTy, ctxE] })
          | .view σ s => pure (← proveViewNode fuel env σ s ctxV ctxE msgTy node,
              { iteLem? := some ``Qed.View.validIn_render_ite_intro, prefixArgs := #[σ, msgTy, ctxE], postBranchArgs := #[s] })
        if let some pf := specific? then return pf
        if let some pf ← proveCtrlFlow? env ctrlSpec node (proveNode fuel env kind ctxV ctxE msgTy) (proveSplitSubgoal fuel env goalTy) then return pf
        emitValidMVar goalTy

  @[noinline] private partial def proveNodeList (fuel : Nat) (env : Environment) (kind : TargetKind) (ctxV : HtmlCtx) (ctxE msgTy cs : Expr) : ProveValidM Expr := do
    match fuel with
    | 0 =>
        let goalTy := mkBoolEqTrue <| mkApp3 (mkConst ``Html.validListIn) msgTy ctxE <| match kind with | .html => cs | .view σ s => mkApp4 (mkConst ``View.renderEach) σ msgTy cs s
        emitValidMVar goalTy
    | fuel + 1 =>
        let cs ← stripLetProj stripLetFuel cs; let a := cs.getAppArgs; let fn? := cs.getAppFn.constName?
        let goalTy := mkBoolEqTrue <| mkApp3 (mkConst ``Html.validListIn) msgTy ctxE <| match kind with | .html => cs | .view σ s => mkApp4 (mkConst ``View.renderEach) σ msgTy cs s
        if fn? == some `Qed.ForEachItems.toList || fn? == some ``Qed.mapList then
          if let some csUnf ← Meta.unfoldDefinition? cs then return ← proveNodeList fuel env kind ctxV ctxE msgTy csUnf
        let listSpec : ListCombinatorSpec := match kind with
          | .html => { nilExpr? := some (mkApp2 (mkConst ``Qed.Html.validListIn_nil) msgTy ctxE), consLem := ``Qed.Html.validListIn_cons_intro, appendLem? := some ``Qed.Html.validListIn_append_intro, mapLem? := some ``Qed.Html.validListIn_map_intro, toListMapLem? := some ``Qed.Html.validListIn_toList_map_intro, prefixArgs := #[msgTy, ctxE] }
          | .view σ s => { nilExpr? := some (mkAppNode ``Qed.View.validListIn_renderEach_nil #[σ, msgTy, ctxE, s]), consLem := ``Qed.View.validListIn_renderEach_cons, mapLem? := some ``Qed.View.validListIn_renderEach_map_intro, prefixArgs := #[σ, msgTy, ctxE], postArgs := #[s] }
        if let some pf ← proveListCombinator? listSpec cs (proveNode fuel env kind ctxV ctxE msgTy) (proveNodeList fuel env kind ctxV ctxE msgTy) then return pf
        match kind with
        | .html =>
            if let some pf ← proveWrapper? htmlListWrappers fn? a ctxE msgTy (proveNodeList fuel env .html ctxV ctxE) then return pf
            if cs.isAppOfArity ``View.renderEach 4 then return ← proveNodeList fuel env (.view a[0]! a[3]!) ctxV ctxE a[1]! a[2]!
            if fn? == some `Qed.Codec.formFieldRow && a.size == 10 && env.contains `Qed.Codec.formFieldRow_validListIn && ctxV.mode == .normal && !ctxV.inP && !ctxV.interactive then
              return mkAppNode `Qed.Codec.formFieldRow_validListIn (#[msgTy, toExpr ctxV.inForm] ++ a.extract 1 10 ++ #[← proveNode fuel env .html ctxV ctxE msgTy a[9]!])
            if fn? == some `Qed.Resource.viewList && a.size == 7 && env.contains `Qed.Resource.validListIn_viewList_intro then
              let recH := proveNode fuel env .html ctxV ctxE msgTy; let recL := proveNodeList fuel env .html ctxV ctxE msgTy
              return mkAppNode `Qed.Resource.validListIn_viewList_intro
                #[a[0]!, msgTy, ctxE, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!,
                  ← recH a[6]!, ← recH a[4]!, ← withHypLam a[0]! (recL <| mkApp a[3]! ·), ← withHypLam (mkConst ``String) (recH <| mkApp a[5]! ·)]
            if let some pf ← proveCtrlFlow? env { iteLem? := some ``Qed.Html.validListIn_ite_intro, diteLem? := some ``ValidLemmas.validListIn_dite_intro, prefixArgs := #[msgTy, ctxE] } cs (proveNodeList fuel env .html ctxV ctxE msgTy) (proveSplitSubgoal fuel env goalTy) then return pf
            emitValidMVar goalTy
        | .view sigmaTy sExpr =>
            if cs.isAppOfArity ``View.mapScopeEach 5 then
              return mkAppNode ``Qed.View.validListIn_renderEach_mapScopeEach_intro #[sigmaTy, a[1]!, msgTy, ctxE, a[3]!, a[4]!, sExpr, ← proveNodeList fuel env (.view a[1]! (mkApp a[3]! sExpr)) ctxV ctxE msgTy a[4]!]
            if let some fn := fn? then if ← isMatcherOrCases fn then return ← proveSplitSubgoal fuel env goalTy
            proveNodeList fuel env .html ctxV ctxE msgTy (mkApp4 (mkConst ``View.renderEach) sigmaTy msgTy cs sExpr)

  @[noinline] private partial def proveGoalMVar (fuel : Nat) (env : Environment) (g : MVarId) : ProveValidM Unit := do
    if ← g.isAssigned then return
    match fuel with
    | 0 => modify (·.push g)
    | fuel + 1 =>
        let (_, g') ← g.intros
        g'.withContext do
          let some (_, lhsRaw, rhs) := (← instantiateMVars (← g'.getType)).consumeMData.headBeta.eq? | modify (·.push g'); return
          if !rhs.consumeMData.isConstOf ``Bool.true then modify (·.push g'); return
          let lhs := lhsRaw.consumeMData.headBeta; let a := lhs.getAppArgs
          let pf? : Option Expr ←
            if lhs.isAppOfArity ``Html.valid 2 then some <$> proveNode fuel env .html defaultHtmlCtx defaultHtmlCtxExpr a[0]! a[1]!
            else if lhs.isAppOfArity ``Html.validIn 3 || lhs.isAppOfArity ``Html.validListIn 3 then
              (← htmlCtxVal? a[1]!).mapM fun ctxV => (if lhs.isAppOfArity ``Html.validIn 3 then proveNode else proveNodeList) fuel env .html ctxV a[1]! a[0]! a[2]!
            else pure none
          match pf? with | some pf => g'.assign pf | none => modify (·.push g')
end

private def styleRawTextMsg : String := "unescaped dynamic text inside `<style>` (use a `style`/`theme` block or wrap with `escapeRawText`)"

private def tagModeDiag : TagMode → Option (String × String × String × String)
  | .ulOl => some ("`<ul>` or `<ol>`", "`<li>`", "`<ul>`/`<ol>`", " (wrap it in `<li>`)") | .dl => some ("`<dl>`", "`<dt>` or `<dd>`", "`<dl>`", " (wrap it in `<dt>` or `<dd>`)")
  | .table => some ("`<table>`", "`<thead>`, `<tbody>`, `<tfoot>`, `<caption>`, or `<colgroup>`", "`<table>`/`<tbody>`", " (wrap it in `<tr>`/`<td>`)") | .colgroup => some ("`<colgroup>`", "`<col>`", "`<colgroup>`", "")
  | .tableSection => some ("`<thead>`/`<tbody>`/`<tfoot>`", "`<tr>`", "`<table>`/`<tbody>`", " (wrap it in `<tr>`/`<td>`)") | .tableRow => some ("`<tr>`", "`<td>` or `<th>`", "`<tr>`", " (wrap it in `<td>` or `<th>`)")
  | .select => some ("`<select>`", "`<option>` or `<optgroup>`", "`<select>`", " (wrap it in `<option>`)") | .optgroup => some ("`<optgroup>`", "`<option>`", "`<select>`", " (wrap it in `<option>`)")
  | _ => none

private def diagnoseHtmlStepFailure (ctx : HtmlCtx) (tag : String) : Option String :=
  if isForbiddenTag tag then some s!"`<{tag}>` is forbidden in Qed views (untrusted script/plugin sink)"
  else if !isSafeTagName tag then some s!"invalid HTML tag name `<{tag}>`"
  else if let some (parent, expected, _, _) := tagModeDiag ctx.mode then some s!"`<{tag}>` cannot be a direct child of {parent} (expected {expected})"
  else match ctx.mode with
    | .option | .textarea | .rawStyle => some s!"`<{tag}>` cannot be nested inside a text-only element (`<option>`, `<textarea>`, or `<style>`)"
    | .normal =>
        if isContextOnlyTag tag then some s!"`<{tag}>` must be placed inside its required parent container (e.g. `<li>` in `<ul>`/`<ol>`, `<tr>` in `<tbody>`, `<td>`/`<th>` in `<tr>`, `<option>` in `<select>`)"
        else if ctx.inP && closesPTag tag then some s!"`<{tag}>` cannot be nested inside `<p>` or a heading (`<h1>-<h6>`)"
        else if ctx.interactive && (isInteractiveTag tag || tag == "label" || tag == "form") then some s!"`<{tag}>` cannot be nested inside an interactive element (`<a>`, `<button>`, `<details>`, `<summary>`, `<textarea>`, or `<select>`)"
        else if ctx.inForm && tag == "form" then some "`<form>` cannot be nested inside another `<form>`" else none
    | _ => none

@[noinline] private def diagnoseValidGoal (g : MVarId) : MetaM (Option String) := g.withContext do
  let some (_, lhsRaw, rhs) := (← instantiateMVars (← g.getType)).consumeMData.headBeta.eq? | return none
  unless rhs.consumeMData.isConstOf ``Bool.true do return none
  let lhs := lhsRaw.consumeMData.headBeta; let a := lhs.getAppArgs
  if lhs.isAppOfArity ``Html.validIn 3 then
    if let some ctxV ← htmlCtxVal? a[1]! then
      let node := a[2]!.consumeMData.headBeta
      if node.isAppOfArity ``Html.element 4 || node.isAppOfArity ``Qed.el 4 then
        if let some reason := (strLitVal? node.getAppArgs[1]!).bind (diagnoseHtmlStepFailure ctxV) then return some reason
      else if node.isAppOfArity ``Html.text 2 || node.isAppOfArity ``Qed.text 4 then
        if ctxV.mode == .rawStyle then return some styleRawTextMsg
        if let some (_, _, rawPar, wrap) := tagModeDiag ctxV.mode then return some s!"raw text cannot appear directly inside {rawPar}{wrap}"
  let attrKey? := if lhs.isAppOfArity ``Attr.validKeyValue 2 then some a[0]!
    else if lhs.isAppOfArity ``Attr.valid 2 then let atE := a[1]!.consumeMData.headBeta; if atE.isAppOfArity ``Attr.attr 3 then some atE.getAppArgs[1]! else none else none
  if let some k := attrKey?.bind strLitVal? then
    let kl := k.toLower
    if kl == "srcdoc" || kl.startsWith "on" then return some s!"forbidden attribute `{k}` (inline event handlers and `srcdoc` are disallowed)"
    if Qed.isUrlAttrName k then return some s!"URL attribute `{k}` must use a typed `Router` route or `Url` (raw dynamic strings are disallowed)"
  if lhs.isAppOfArity ``Bool.or 2 && a[0]!.consumeMData.headBeta.isAppOfArity ``Bool.not 1 then
    let inner := a[0]!.consumeMData.headBeta.getAppArgs[0]!.consumeMData.headBeta
    if inner.isAppOfArity ``Qed.isVoidTag 1 then if let some tagS := strLitVal? inner.getAppArgs[0]! then return some s!"`<{tagS}>` is an HTML5 void element and cannot have children; write it self-closing (`<{tagS} .../>`)"
    if inner.isAppOfArity ``Attr.hasLocalCell 2 then return some "a mounted local component cannot have extra children directly on its mount element"
  let cs := lhs.getUsedConstants
  if cs.contains ``Qed.containsCloseSeq then return some styleRawTextMsg
  if cs.contains ``Qed.Url.isSafe then return some "dynamic URL attribute must use a typed `Router` route or `Url` (raw strings are disallowed)"
  return none

@[noinline] private def runProveValidHtml : TacticM Unit := do
  let introGs ← mapMeta (← getGoals).toArray fun g => return (← g.intros).2
  let env ← getEnv
  let residuals ← foldlMeta introGs #[] fun acc g => return acc ++ (← (proveGoalMVar 2048 env g).run #[]).2
  let preDiags ← mapMeta residuals fun r => return (r, ← diagnoseValidGoal r)
  setGoals residuals.toList
  if !(← getGoals).isEmpty then
    let fwCtx ← mkSimpCtxWithBase (viewFrameworkUnfolds env) (cacheKey? := some "validHtmlFw"); let sp := #[← Simp.getSimprocs]
    let splitSimp (ctx : Simp.Context) : TacticM Unit := do
      let out ← foldlMeta (← getGoals).toArray #[] fun acc g => do
        match ← trySplitTarget g with
        | some sgs => foldlMeta sgs.toArray acc fun a sg => do match ← simpGoalOnly sg ctx sp with | some sg' => pure (a.push sg') | none => pure a
        | none => pure (acc.push g)
      setGoals out.toList
    runGoalsFixpoint 4 do
      forEachGoal fun _ => qedUnfoldHelpers 8 true
      if (← getGoals).isEmpty then return
      simpAllGoalsWith fwCtx sp; if (← getGoals).isEmpty then return
      splitSimp fwCtx
    if !(← getGoals).isEmpty then
      setGoals (← filterUnsolvedM (fun g => do if ← tryReflGoal g then pure true else tryDirectDecide g) (← getGoals))
      splitSimp (← mkSimpCtxWithBase)
  if (← getUnsolvedGoals).isEmpty then return
  let specific ← foldlMeta preDiags #[] fun acc (origG, diag?) => do
    if (← instantiateMVars (mkMVar origG)).hasExprMVar then if let some d := diag? then if !acc.contains d then return acc.push d
    return acc
  if !specific.isEmpty then throwError m!"Invalid HTML / XSS check failed for this view:\n{String.intercalate "\n" (specific.toList.map (s!"  • {·}"))}"
  Qed.Diag.throwUnsolvedGoals m!"Invalid HTML / XSS check failed for this view:"
    m!"\n\nCommon causes:\n    • Invalid HTML5 tag nesting (e.g. `<div>` inside `<p>`, `<button>` inside `<a>`/`<button>`, non-`<li>` inside `<ul>`/`<ol>`, non-`<tr>` inside `<tbody>`, non-`<option>` inside `<select>`)\n    • Non-empty children on a void element (`<input>`, `<img>`, `<br>`, …) or local component mount\n    • Forbidden tag (`<script>`, `<base>`, `<applet>`, `<object>`, `<embed>`) or raw `on*`/`srcdoc` attribute\n    • Dynamic URL-bearing attribute (`href`, `src`, `action`, …) not routed through `Router` or `Url`\n    • Unescaped dynamic text inside `<style>` (use a `style`/`theme` block or wrap with `escapeRawText`)"
    (formatGoal? := some fun g => do match ← diagnoseValidGoal g with | some d => return some s!"  • {d}" | none => g.withContext do return some s!"  • unsolved validity obligation: {← Qed.Diag.ppQedExpr (← g.getType) ["m"]}")

private def dehydrateProjLemmas (env0 : Environment) : Array Name :=
  (appProjSimpNames env0 #["template", "dehydrate", "rehydrate"] |>.filter fun n => n != `Qed.Internal.App.withDehydrate_dehydrate && n != `Qed.Internal.App.withDehydrate_rehydrate) ++ #[
    `Qed.Internal.App.withFullDehydrate, `Qed.Internal.App.withFullDehydrate_rehydrate_dehydrate, `Qed.Internal.App.withDehydrate_rehydrate_dehydrate, `Qed.App.guardRehydrate_template, `Qed.App.guardRehydrate_dehydrate,
    `Qed.Dehydrate.full_project, `Qed.Dehydrate.slice_project, `Qed.Dehydrate.const_project, `Qed.InvTarget.proj_id, `Qed.InvTarget.proj_fst].filter env0.contains

private def tryFastFullDehydrateInv (tgt : Expr) : MetaM (Option Expr) := do
  let .forallE _ _ (.forallE _ _ (.forallE _ invDom (.forallE _ eqDom _ _) _) _) _ := tgt | return none
  if invDom.hasLooseBVar 0 then return none
  let some (_, lhsRaw, _) := eqDom.consumeMData.eq? | return none
  let lhs := lhsRaw.consumeMData; if !lhs.isAppOfArity `Qed.App.rehydrate 4 then return none
  let lArgs := lhs.getAppArgs; let (modelTy, msgTy, appE) := (lArgs[0]!, lArgs[1]!, lArgs[2]!)
  let appC := appE.consumeMData
  unless appC.isAppOfArity `Qed.Internal.App.withFullDehydrate 4 do return none
  let rt := mkApp4 (mkConst `Qed.Internal.App.withFullDehydrate_rehydrate_dehydrate) modelTy msgTy appC.getAppArgs[2]! appC.getAppArgs[3]!
  let invLam := Expr.lam `_m modelTy (invDom.lowerLooseBVars 1 1) .default
  let hprojLam := Expr.lam `_m modelTy (Expr.lam `_h (mkApp invLam (Expr.bvar 0)) (Expr.bvar 0) .default) .default
  let pf := mkAppNode `Qed.Internal.App.dehydrate_preserves_of_project #[modelTy, msgTy, invLam, appE, mkApp (mkConst ``id [Level.one]) modelTy, rt, hprojLam]
  return if ← Meta.isDefEq (← Meta.inferType pf) tgt then some pf else none

@[noinline] def runProveDehydrate (isInv : Bool) : TacticM Unit := do
  let env0 ← getEnv; let pNames := dehydrateProjLemmas env0
  if isInv && env0.contains `Qed.Internal.App.dehydrate_preserves_of_project && env0.contains `Qed.Dehydrate.full then
    if ← tryRestoreM false id <| withMainContext do
        let g ← getMainGoal
        let some pf ← tryFastFullDehydrateInv (← instantiateMVars (← g.getType)) | return false
        g.assign pf; setGoals []; return true
    then return
  let g0 :: rest ← getGoals | return
  let simpNames ← if !isInv then
      let (_, g1) ← g0.intro `_qed_m; setGoals (g1 :: rest); closeGoalsByRfl; if (← getGoals).isEmpty then return
      let vNames := pNames ++ viewCoreUnfolds.filter env0.contains
      simpAllGoalsWith (← mkCachedSimpCtx "dehydrateViewProj" vNames).1; closeGoalsByRfl; pure vNames
    else
      let (fvs, g1) ← g0.introN 4 [`_qed_m, `_qed_m', `_qed_hinv, `_qed_hre]
      match (← Meta.simpGoal g1 (← mkCachedSimpCtx "dehydrateInvProj" pNames).1 #[] none false #[fvs[3]!]).1 with
      | none => setGoals rest; return
      | some (newFvs, g2) =>
          let gs ← try pure ((← g2.cases (newFvs.getD 0 fvs[3]!)).toList.map (·.mvarId)) catch _ => pure [g2]
          setGoals ((← filterUnsolvedM (fun sg => withTransparency .reducible sg.assumptionCore) gs) ++ rest); pure pNames
  if !(← getGoals).isEmpty then qedUnfoldHelpers 6 false (← namesToSimpLemmas simpNames) isInv true
  if !(← getGoals).isEmpty then
    let sp := #[← Simp.getSimprocs]
    if !isInv then simpAllGoalsWith (← mkSimpCtxWithBase simpNames (cacheKey? := some "dehydrateViewFull")) sp; closeGoalsByRfl
    else
      let baseCtx ← mkSimpCtxWithBase
      let closeInv (sg : MVarId) : MetaM Bool := do
        if ← tryCloseBasic sg then return true
        tryRestoreM false id do match ← trySimpAll sg baseCtx sp with | none => return true | some sg' => tryCloseBasic sg'
      setGoals (← filterUnsolvedM closeInv (← splitTargetsRec 16 (← getGoals)))
      if !(← getGoals).isEmpty && env0.contains `Qed.Lang.QedVal.val_id then simpAllGoalsWith (← mkCachedSimpCtx "valIdOnly" #[``Qed.Lang.QedVal.val_id]).1
  let (hdr, hint, bullet) := if !isInv then
    (m!"SSR hydration mismatch: `ephemeral` field affects the rendered view:", m!"\n\nHint: Do not mark fields read by `view:` as `ephemeral` (rehydration resets them to their initial value).", "  • view mismatch after rehydration:  ")
  else (m!"SSR rehydration can violate the component's state invariant:", m!"\n\nHint: Rehydration resets `ephemeral` fields to their initial value. Remove `ephemeral` from fields constrained by an `invariant`, or weaken the invariant.", "  • after rehydration must satisfy:  ")
  Qed.Diag.throwUnsolvedGoals hdr hint (stripPrefixes := ["_qed_m", "m"]) (bulletPrefix := bullet)

private def viewEquivCoreNames : Array Name :=
  (viewCoreUnfolds.filter fun n => n != ``V.render_forEach && n != ``View.isDyn) ++ #[
    ``View.render_mapScope, ``View.renderEach_mapScopeEach, ``List.map_cons, ``List.map_nil,
    ``Qed.toVAttr_string, ``Qed.toVAttr_toString, ``Qed.toVAttr_option,
    ``Qed.toAttr_string, ``Qed.toAttr_toString, ``Qed.toAttr_option,
    ``Qed.toStyleAttr_style, ``Qed.toStyleAttr_attr, ``Qed.toStyleAttr_string, ``Qed.toStyleAttr_optStyle, ``Qed.toStyleAttr_optString,
    ``Qed.toStyleAttrs_listAttr, ``Qed.toStyleAttrs_listStyle, ``Qed.toStyleAttrs_one]

private def viewEquivBaseNames : Array Name :=
  viewEquivCoreNames ++ #[
    ``V.canonical_render_forEach, ``SoundMemo.ofLawful, ``SoundMemo.eval, ``Html.ofOption, ``Html.canonical, ``Html.canonicalList, ``Html.canonicalList_map,
    ``Attr.isSignalBind, ``Attr.isSignalBind_ite, ``Attr.canonical_ite, ``List.map_map, ``List.filterMap_cons, ``List.filterMap_nil, ``List.all_cons, ``List.all_nil,
    ``List.isEmpty_cons, ``List.isEmpty_nil, ``Function.comp_def, ``Array.toList_map, ``id_eq, ``Bool.false_eq_true, ``Option.map_some, ``Option.map_none,
    ``mkCanonicalElem, ``onlySignalBind, ``Attr.canonical, `Qed.toString_field, ``toString_string] ++ boolConstSimpNames

@[noinline] private def runProveViewEquiv (appId viewId : Ident) : TacticM Unit := do
  let (appName, viewName, env0) := (← realizeGlobalConstNoOverloadWithInfo appId, ← realizeGlobalConstNoOverloadWithInfo viewId, ← getEnv)
  let stage1 := #[appName, viewName] ++ (#[`Qed.App.view, `Qed.Internal.App.withFullDehydrate, `Qed.App.guardRehydrate_template].filter env0.contains) ++ appProjSimpNames env0 #["template"]
  simpAllGoalsWith (← mkDynamicSimpCtx stage1); if (← getGoals).isEmpty then return
  simpAllGoalsWith (← mkCachedSimpCtx "viewEquivCore" viewEquivCoreNames).1; closeGoalsByRfl; if (← getGoals).isEmpty then return
  let used ← match ← getGoals with | g :: _ => collectGoalConsts g false | [] => pure {}
  simpAllGoalsWith (← mkDynamicSimpCtx ((viewEquivHelperNames env0).filter used.contains) (some ("viewEquivBase", viewEquivBaseNames)))
  closeGoalsByRfl; if (← getGoals).isEmpty then return
  let fwCtx0 ← mkSimpCtxWithBase (viewEquivBaseNames ++ viewEquivHelperNames env0) (cacheKey? := some "viewEquivFull")
  let fwCtx ← Simp.mkContext fwCtx0.config (fwCtx0.simpTheorems.map (·.eraseCore (.decl ``Qed.V.render_forEach))) fwCtx0.congrTheorems
  let sp := #[← Simp.getSimprocs]
  simpAllGoalsWith fwCtx sp; runGoalsFixpoint 5 do qedUnfoldHelpers 8 true; simpAllGoalsWith fwCtx sp
  if !(← getGoals).isEmpty then
    let canonCtx ← mkSimpCtxWithBase #[``Qed.mkCanonicalElem, ``Qed.onlySignalBind, ``Qed.Attr.canonical] (cacheKey? := some "viewEquivCanon")
    closeGoalsByRfl; setGoals (← splitTargetsRec 16 (← getGoals)); filterMapGoals (trySimpAll · canonCtx sp)

def elabQedProveValidHtml : Tactic := fun _ => runProveValidHtml
def elabQedProveDehydrateView : Tactic := fun _ => runProveDehydrate false
def elabQedProveDehydrateInv : Tactic := fun _ => runProveDehydrate true
def elabQedProveViewEquiv : Tactic := fun stx => match stx with
  | `(tactic| qedProveViewEquiv $appId:ident $viewId:ident) => runProveViewEquiv appId viewId
  | _ => throwUnsupportedSyntax

private def rootCtxForTag : Option String → HtmlCtx
  | some "li" => { mode := .ulOl }
  | some "dt" | some "dd" => { mode := .dl }
  | some "tr" => { mode := .tableSection }
  | some "td" | some "th" => { mode := .tableRow }
  | some "option" | some "optgroup" => { mode := .select }
  | _ => {}

@[noinline] def tryEmitStatelessValidView (compFullName : Name) (needsProps : Bool) (rootTag? : Option String) (ref : Syntax) : Command.CommandElabM Unit := do
  let viewName := compFullName ++ `view
  let propsName := compFullName ++ `Props
  let thmName := compFullName ++ `_validIn_view
  let env ← getEnv
  unless env.contains viewName && (!needsProps || env.contains propsName) do return
  let rootCtx := rootCtxForTag rootTag?; let rootCtxE := htmlCtxExpr rootCtx
  Elab.withEnableInfoTree false <| Command.liftTermElabM do
    let saved ← saveState
    try
      let thmOpt? ← withLocalDecl `msg .implicit (mkSort Level.one) fun msgFv => do
        let runWith (baseFvs : Array Expr) (viewApp : Expr) : MetaM (Option (Expr × Expr)) := do
          let some viewUnf ← Meta.unfoldDefinition? viewApp | return none
          let (pf0, residuals) ← (proveNode 2048 env .html rootCtx rootCtxE msgFv viewUnf).run #[]
          let mut pf ← instantiateMVars pf0
          let mut hypPairs : Array (Expr × Array MVarId) := #[]
          let allowedFvs : Std.HashSet FVarId := baseFvs.foldl (fun s fv => s.insert fv.fvarId!) {}
          for mv in residuals do
            if ← mv.isAssigned then continue
            let rTy ← mv.withContext do instantiateMVars (← mv.getType)
            if rTy.hasMVar then return none
            let some (_, rLhsRaw, rRhs) := rTy.consumeMData.headBeta.eq? | return none
            unless rRhs.consumeMData.isConstOf ``Bool.true do return none
            let rLhs := rLhsRaw.consumeMData.headBeta
            unless rLhs.isAppOfArity ``Html.validIn 3 || rLhs.isAppOfArity ``Html.validListIn 3 do return none
            if (← htmlCtxVal? rLhs.getAppArgs[1]!).isNone then return none
            let usedFvs := (Lean.collectFVars {} rTy).fvarSet
            if usedFvs.any (!allowedFvs.contains ·) then return none
            match hypPairs.findIdx? (·.1 == rTy) with
            | some idx => let (t, ms) := hypPairs[idx]!; hypPairs := hypPairs.set! idx (t, ms.push mv)
            | none => hypPairs := hypPairs.push (rTy, #[mv])
          let rec bindHyps (i : Nat) (hFvs : Array Expr) (pfCur : Expr) : MetaM (Option (Expr × Expr)) := do
            if h : i < hypPairs.size then
              let (hTy, mvs) := hypPairs[i]
              withLocalDeclD (Name.mkSimple s!"_hv{i}") hTy fun hFv => do
                let pfNext := pfCur.replace fun e => match e with
                  | .mvar mid => if mvs.contains mid then some hFv else none
                  | _ => none
                bindHyps (i + 1) (hFvs.push hFv) pfNext
            else
              let allFvs := baseFvs ++ hFvs
              let goalTy := mkBoolEqTrue (mkApp3 (mkConst ``Html.validIn) msgFv rootCtxE viewApp)
              let fullTy ← mkForallFVars allFvs goalTy
              let fullPf ← mkLambdaFVars allFvs pfCur
              if fullTy.hasMVar || fullPf.hasMVar || fullPf.hasSorry then return none
              return some (fullTy, fullPf)
          bindHyps 0 #[] pf
        if needsProps then
          withLocalDeclD `p (mkApp (mkConst propsName) msgFv) fun pFv =>
            runWith #[msgFv, pFv] (mkApp2 (mkConst viewName) msgFv pFv)
        else
          runWith #[msgFv] (mkApp (mkConst viewName) msgFv)
      if let some (ty, pf) := thmOpt? then
        Qed.Lang.withQedExporting false do
          addDecl (.thmDecl { name := thmName, levelParams := [], type := ty, value := pf })
        addDeclarationRangesFromSyntax thmName ref
      else restoreState saved
    catch _ => restoreState saved

initialize do
  Tactic.tacticElabAttribute.addBuiltin ``qedProveValidHtmlTac ``elabQedProveValidHtml elabQedProveValidHtml
  Tactic.tacticElabAttribute.addBuiltin ``qedProveDehydrateViewTac ``elabQedProveDehydrateView elabQedProveDehydrateView
  Tactic.tacticElabAttribute.addBuiltin ``qedProveDehydrateInvTac ``elabQedProveDehydrateInv elabQedProveDehydrateInv
  Tactic.tacticElabAttribute.addBuiltin ``qedProveViewEquivTac ``elabQedProveViewEquiv elabQedProveViewEquiv

end Qed

end
