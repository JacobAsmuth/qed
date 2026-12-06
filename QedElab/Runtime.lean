module
public import Qed.Runtime.Cmd
public import Qed.Runtime.App
public import Qed.Ssr
public import QedElab.Style.Syntax
public import QedElab.Runtime.Verify

public section

namespace Qed.Internal
open Lean Elab Term Meta

private def isStyleConstructorFn (env : Environment) (fn : Name) : Bool :=
  fn == ``Qed.Style.mk ||
  match env.find? fn with | some (.defnInfo d) => d.type.getForallBody.isConstOf ``Qed.Style && !d.type.isConstOf ``Qed.Style | _ => false

@[noinline] private partial def collectInlineStylesFromExpr (env : Environment) (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  match e with
  | .app f a =>
      if let .const fnName _ := e.getAppFn then
        if !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && isStyleConstructorFn env fnName then
          if (← try pure ((← whnf (← inferType e)).isConstOf ``Qed.Style) catch _ => pure false) then
            return if acc.contains e then acc else acc.push e
      collectInlineStylesFromExpr env a (← collectInlineStylesFromExpr env f acc)
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => collectInlineStylesFromExpr env b acc
  | .letE _ _ v b _ => collectInlineStylesFromExpr env b (← collectInlineStylesFromExpr env v acc)
  | _ => return acc

@[noinline] private partial def walkAppDefs (value : Expr) (onMount : Name → MetaM Unit) (onDef : Name → DefinitionVal → MetaM Bool) : MetaM Unit := do
  let env ← getEnv
  let rec go (seen : NameSet) : List Name → MetaM Unit
    | [] => pure ()
    | n :: rest => do
        if seen.contains n then return ← go seen rest
        let seen' := seen.insert n
        let isMount := match n with | .str _ s => s == "_qed_mount" || s == "_qed_mountWithOpt" | _ => false
        let reg := n.getPrefix ++ `regs
        if isMount && env.contains reg then
          onMount reg; let compView := n.getPrefix ++ `view
          go seen' (if env.contains compView then compView :: rest else rest)
        else if let some (.defnInfo d) := env.find? n then
          let ok ← onDef n d
          go seen' (if ok && Qed.Diag.isUserOrUiDef env n then d.value.getUsedConstants.toList ++ rest else rest)
        else go seen' rest
  go {} value.getUsedConstants.toList

@[noinline] private def discoverRegistrations (value : Expr) : TermElabM Expr := do
  let regsRef ← IO.mkRef (#[] : Array Expr)
  walkAppDefs value (fun reg => regsRef.modify (·.push (Lean.mkConst reg))) fun _ d =>
    pure (!d.type.isConstOf ``Qed.Style)
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [Level.zero]) (Lean.mkConst ``LocalDef)
  mkAppM ``LocalDef.dedupe #[← (← regsRef.get).foldlM (init := nilE) fun acc reg => mkAppM ``List.append #[acc, reg]]

@[noinline] private def discoverStyles (value : Expr) : TermElabM Expr := do
  let env ← getEnv
  let (styleMetaMap, tokMetaMap) := (Qed.StyleDsl.styleMetaRegistry.getState env, Qed.StyleDsl.tokenMetaRegistry.getState env)
  let stRef ← IO.mkRef ((#[] : Array Expr), (#[] : Array Expr), ({} : NameSet), ← collectInlineStylesFromExpr env value #[])
  let addDepStyles (init : List Name) : MetaM Unit := do
    let rec go (fuel : Nat) : List Name → MetaM Unit
      | [] => pure ()
      | depNm :: rest => match fuel with
        | 0 => pure ()
        | fuel' + 1 => do
            let (s, ds, seen, i) ← stRef.get
            if seen.contains depNm then go fuel' rest
            else
              let ds' := if env.contains depNm then ds.push (Lean.mkConst depNm) else ds
              stRef.set (s, ds', seen.insert depNm, i)
              let next := match styleMetaMap.find? depNm with | some sm => sm.depStyles ++ rest | none => rest
              go fuel' next
    go 256 init
  walkAppDefs value (fun _ => pure ()) fun n d => do
    if d.type.isConstOf ``Qed.Style then
      stRef.modify fun (s, ds, sn, i) => (s.push (Lean.mkConst n), ds, sn, i)
      if let some sm := styleMetaMap.find? n then addDepStyles sm.depStyles
      return false
    if let some tm := tokMetaMap.find? n then
      if let some ownerNm := tm.ownerStyle? then addDepStyles [ownerNm]
      return false
    if Qed.Diag.isUserOrUiDef env n then let (s, ds, sn, i) ← stRef.get; stRef.set (s, ds, sn, ← collectInlineStylesFromExpr env d.value i); return true
    return false
  let (styles, depStyles, _, inlines) ← stRef.get
  mkListLit (Lean.mkConst ``Qed.Style) ((styles ++ inlines).foldl (init := depStyles) fun acc s => if acc.contains s then acc else acc.push s).toList

private def elabValueThen (f : Expr → TermElabM Expr) : TermElab := fun stx _ => do let value ← elabTerm stx[1] none; synthesizeSyntheticMVarsNoPostponing; f (← instantiateMVars value)
def elabRegistrations : TermElab := elabValueThen discoverRegistrations
def elabStyles : TermElab := elabValueThen discoverStyles
end Qed.Internal

namespace Qed
section AutoDehydrate
open Lean Meta Elab Term

private def mkTy2 (c : Name) (a b : Expr) : Expr := mkApp2 (Lean.mkConst c [Level.zero, Level.zero]) a b
private def prodTypeOf (pad : Bool) : List Expr → Expr | [] => Lean.mkConst ``Unit | [t] => if pad then mkTy2 ``Prod t (Lean.mkConst ``Unit) else t | t :: ts => mkTy2 ``Prod t (prodTypeOf false ts)
private def mkTupleVal (pad : Bool) : List (Expr × Expr) → Expr
  | [] => Lean.mkConst ``Unit.unit
  | [(ty, v)] => if pad then mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) ty (Lean.mkConst ``Unit) v (Lean.mkConst ``Unit.unit) else v
  | (ty, v) :: r => mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) ty (prodTypeOf false (r.map Prod.fst)) v (mkTupleVal false r)
private def projTupleVals (pad : Bool) : List Expr → Expr → List Expr
  | [], _ => [] | [_], p => [if pad then Expr.proj ``Prod 0 p else p] | _ :: rest, p => Expr.proj ``Prod 0 p :: projTupleVals false rest (Expr.proj ``Prod 1 p)
private def sumTypeOf : List Expr → Expr | [] => Lean.mkConst ``Unit | [t] => t | t :: ts => mkTy2 ``Sum t (sumTypeOf ts)
private def injSumVal : List Expr → Nat → Expr → Expr
  | [], _, v | [_], _, v => v
  | p :: ps, 0, v => mkApp3 (Lean.mkConst ``Sum.inl [Level.zero, Level.zero]) p (sumTypeOf ps) v
  | p :: ps, j + 1, v => mkApp3 (Lean.mkConst ``Sum.inr [Level.zero, Level.zero]) p (sumTypeOf ps) (injSumVal ps j v)

@[noinline] private def buildSumFromB (ty : Expr) : List (Expr × Bool × List Expr × Expr) → MetaM Expr
  | [] => withLocalDeclD `u (Lean.mkConst ``Unit) fun u => mkLambdaFVars #[u] u
  | [(cApp, pad, fTys, pTy)] => withLocalDeclD `p pTy fun p => mkLambdaFVars #[p] (mkAppN cApp (projTupleVals pad fTys p).toArray)
  | (cApp, pad, fTys, pTy) :: rest => do
      let rSumTy := sumTypeOf (rest.map (·.2.2.2)); let sTy := mkTy2 ``Sum pTy rSumTy
      let leftFn ← withLocalDeclD `p pTy fun p => mkLambdaFVars #[p] (mkAppN cApp (projTupleVals pad fTys p).toArray)
      let rightFn ← buildSumFromB ty rest
      let motive ← withLocalDeclD `s sTy fun s => mkLambdaFVars #[s] ty
      withLocalDeclD `s sTy fun s => do mkLambdaFVars #[s] (← mkAppOptM ``Sum.casesOn #[some pTy, some rSumTy, some motive, some s, some leftFn, some rightFn])

private def substFVar (fv val e : Expr) : Expr := (e.abstract #[fv]).instantiate1 val
private def isClosedType0 (t : Expr) : MetaM Bool := do if t.hasMVar || t.hasFVar then return false else return (← whnf (← inferType t)) == .sort Level.one

private def synthDirect? (ty : Expr) : MetaM (Option (Expr × Option Expr)) := do
  let .some inst ← trySynthInstance (Lean.mkApp (Lean.mkConst ``Qed.LawfulJson) ty) | return none
  return some (inst, (← trySynthInstance (mkApp2 (Lean.mkConst ``Qed.NonNullJson) ty (← mkAppOptM ``Qed.LawfulJson.toToJson #[ty, inst]))).toOption)

private def withLocalInst (nm cls : Name) (ty val : Expr) (k : Expr → MetaM (Option (Expr × Option Expr))) : MetaM (Option (Expr × Option Expr)) :=
  withLetDecl nm ty val fun fv => do
    let res? ← withLCtx (← getLCtx) ((← getLocalInstances).push { className := cls, fvar := fv }) (k fv)
    return res?.map fun (i, n?) => (substFVar fv val i, n?.map (substFVar fv val))

@[noinline] private def withEnsuredTypes (synth : Expr → MetaM (Option (Expr × Option Expr))) : List Expr → MetaM (Option (Expr × Option Expr)) → MetaM (Option (Expr × Option Expr))
  | [], k => k
  | t :: ts, k => do
      let t ← instantiateMVars t
      if !(← isClosedType0 t) then withEnsuredTypes synth ts k
      else if (← synthDirect? t).isSome then withEnsuredTypes synth ts k
      else
        let some (tInst, tNN?) ← synth t | return none
        withLocalInst `_qed_lj ``Qed.LawfulJson (Lean.mkApp (Lean.mkConst ``Qed.LawfulJson) t) tInst fun fvLJ =>
          match tNN? with
          | none => withEnsuredTypes synth ts k
          | some nnVal => do withLocalInst `_qed_nn ``Qed.NonNullJson (mkApp2 (Lean.mkConst ``Qed.NonNullJson) t (← mkAppOptM ``Qed.LawfulJson.toToJson #[t, fvLJ])) nnVal fun _ => withEnsuredTypes synth ts k

@[noinline] private def extractCtorRaw (env : Environment) (ctorLevels : List Level) (args : Array Expr) (cName : Name) : OptionT MetaM (Expr × List Expr) := OptionT.mk do
  let some (.ctorInfo cVal) := env.find? cName | return none
  let cApp := mkAppN (Lean.mkConst cName ctorLevels) args
  forallBoundedTelescope (← inferType cApp) (some cVal.numFields) fun fvars _ => do
    let some fTys ← (fvars.toList.mapM fun fv => OptionT.mk do
      let fTy ← instantiateMVars (← inferType fv)
      if fvars.any (fun o => o != fv && fTy.containsFVar o.fvarId!) then return none
      if (← whnf (← inferType fTy)) != .sort Level.one then return none
      return some fTy).run | return none
    return some (cApp, fTys)

@[noinline] private def mkCasesFnFor (casesName : Name) (ty : Expr) (args : Array Expr) (motiveBody : Expr → Expr) (minors : List Expr) : MetaM Expr := do
  let motive ← withLocalDeclD `x ty fun x => mkLambdaFVars #[x] (motiveBody x)
  withLocalDeclD `x ty fun x => do mkLambdaFVars #[x] (← mkAppOptM casesName (args.map some ++ #[some motive, some x] ++ minors.toArray.map some))

@[noinline] private def buildIsoForCtors (casesName : Name) (ty : Expr) (args : Array Expr) (ctorRaw : List (Expr × List Expr)) : MetaM (Option (Expr × Option Expr)) := do
  let ctorEntries ← ctorRaw.mapM fun (cApp, fTys) => do
    let pad ← match ctorRaw.length == 1, fTys with | true, [fTy] => pure ((← synthDirect? fTy).bind Prod.snd).isNone | _, _ => pure false
    return (cApp, pad, fTys, prodTypeOf pad fTys)
  let payloadTys := ctorEntries.map (·.2.2.2); let sumTy := sumTypeOf payloadTys
  let some (sumInst, some sumNN) ← synthDirect? sumTy | return none
  let mkDecls (fTys : List Expr) := ((List.range fTys.length).zip fTys).map (fun (i, fTy) => (Name.mkSimple s!"_x_{i}", fTy)) |>.toArray
  let toMinors ← ((List.range ctorEntries.length).zip ctorEntries).mapM fun (j, (_, pad, fTys, _)) =>
    withLocalDeclsDND (mkDecls fTys) fun xs => mkLambdaFVars xs (injSumVal payloadTys j (mkTupleVal pad (fTys.zip xs.toList)))
  let (toB, fromB) := (← mkCasesFnFor casesName ty args (fun _ => sumTy) toMinors, ← buildSumFromB ty ctorEntries)
  let some invMinors ← (OptionT.run <| ctorEntries.mapM fun (cApp, _, fTys, _) => OptionT.mk <|
    withLocalDeclsDND (mkDecls fTys) fun xs => do
      let cTerm := mkAppN cApp xs
      unless ← isDefEq (Lean.mkApp fromB (Lean.mkApp toB cTerm)) cTerm do return none
      some <$> mkLambdaFVars xs (mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) ty cTerm)) | return none
  let leftInv ← mkCasesFnFor casesName ty args (fun x => mkApp3 (Lean.mkConst ``Eq [Level.one]) ty (Lean.mkApp fromB (Lean.mkApp toB x)) x) invMinors
  let isoInst := mkApp6 (Lean.mkConst ``Qed.LawfulJson.iso) ty sumTy sumInst toB fromB leftInv
  unless ← isTypeCorrect isoInst do return none
  return some (isoInst, some (mkApp7 (Lean.mkConst ``Qed.NonNullJson.iso) ty sumTy sumInst sumNN toB fromB leftInv))

@[noinline] def synthLawfulJsonAux : Nat → Expr → MetaM (Option (Expr × Option Expr))
  | 0, _ => return none
  | fuel + 1, rawTy => do
      let ty ← instantiateMVars rawTy; if !(← isClosedType0 ty) then return none
      if let some hit ← synthDirect? ty then return some hit
      let ty ← whnfR ty; let (fn, args) := ty.getAppFnArgs
      withEnsuredTypes (synthLawfulJsonAux fuel) args.toList do
        if let some hit ← synthDirect? ty then return some hit
        let env ← getEnv; if Qed.Diag.isToolchainRoot (Qed.Diag.modRootOf env fn) then return none
        let some (.inductInfo indVal) := env.find? fn | return none
        let casesName := mkCasesOnName fn
        if indVal.isRec || indVal.numIndices != 0 || args.size != indVal.numParams || indVal.ctors.isEmpty || !env.contains casesName then return none
        let some ctorRaw ← (indVal.ctors.mapM (extractCtorRaw env ty.getAppFn.constLevels! args)).run | return none
        withEnsuredTypes (synthLawfulJsonAux fuel) (ctorRaw.foldr (fun (_, fs) acc => fs ++ acc) []) (buildIsoForCtors casesName ty args ctorRaw)

private def fieldJsonStatus (modelTy : Expr) (field : Name) : MetaM (Option (Expr × Bool)) :=
  withLocalDeclD `_qed_m modelTy fun m => try
    let fTy ← instantiateMVars (← inferType (← mkProjection m field)); return some (fTy, (← synthLawfulJsonAux 16 fTy).isSome)
  catch _ => return none

private def elabClosed (stx : Syntax) (ty? : Option Expr) : TermElabM Expr := do
  let e ← match ty? with | some ty => elabTermEnsuringType stx ty | none => elabTerm stx none
  synthesizeSyntheticMVarsNoPostponing; instantiateMVars e

@[noinline] def elabStructFieldsSlice (ref : Syntax) (initVal modelTy : Expr) (fArr : Array Ident) : TermElabM Expr := do
  if fArr.isEmpty then return mkApp2 (Lean.mkConst ``Dehydrate.const) modelTy initVal
  let (mId, pId) := (mkIdentFrom ref `_qed_m, mkIdentFrom ref `_qed_p)
  let (getterStx, setterStx) ← liftMacroM <| Qed.Lang.runPureQuot do
    let getterBody ← Qed.Lang.buildTupleValPure (← Qed.Lang.mapPQ fArr fun f => `($mId.$f:ident))
    let projTerms ← Qed.Lang.extractTupleProjectionsPure pId fArr.size
    return (← `(fun $mId => $getterBody), ← `(fun $mId $pId => { $mId with $[$fArr:ident := $projTerms],* }))
  let alphaMVar ← mkFreshExprMVar (mkSort Level.one)
  let getterVal ← elabClosed getterStx (some (← mkArrow modelTy alphaMVar)); let alphaTy ← instantiateMVars alphaMVar
  let setterVal ← elabClosed setterStx (some (← mkArrow modelTy (← mkArrow alphaTy modelTy)))
  let some (instAlpha, _) ← synthLawfulJsonAux 16 alphaTy | do
    let badFields ← Qed.Verify.Core.foldlMeta fArr #[] fun acc f => do
      if let some (fTy, false) ← fieldJsonStatus modelTy f.getId then return acc.push m!"`{f.getId} : {← ppExpr fTy}`" else return acc
    if !badFields.isEmpty then
      throwErrorAt ref m!"cannot serialize dehydrated state field(s) {MessageData.joinSep badFields.toList ", "} for SSR (missing `LawfulJson` instance).\nMark non-serializable fields as `ephemeral` (if not rendered by the view or constrained by an invariant), or define `LawfulJson` for their type."
    throwErrorAt ref m!"could not synthesize a verified JSON codec (`LawfulJson`) for dehydrated field slice `{← ppExpr alphaTy}`"
  return mkApp6 (Lean.mkConst ``Dehydrate.slice) modelTy alphaTy instAlpha initVal getterVal setterVal

def elabDehydrateExcept : TermElab := fun stx _ => match stx with
  | `(Dehydrate.except $init:term [ $es:ident,* ]) => do
      let exArr := es.getElems; let initVal ← elabClosed init none; let modelTy ← instantiateMVars (← inferType initVal)
      let (fn, _) := (← whnfR modelTy).getAppFnArgs; let env ← getEnv
      unless isStructure env fn do throwError m!"Dehydrate.except requires a structure model type, got `{← ppExpr modelTy}`"
      let allFields := getStructureFieldsFlattened env fn (includeSubobjectFields := false)
      exArr.forM fun e => unless allFields.contains e.getId do throwErrorAt e m!"unknown field `{e.getId}` on `{fn}` (fields: {allFields.toList})"
      let ref ← getRef; elabStructFieldsSlice ref initVal modelTy (allFields.filter (fun f => !exArr.any (·.getId == f)) |>.map (mkIdentFrom ref))
  | _ => throwUnsupportedSyntax

def elabQedInternalAutoDehydrate : TermElab := fun stx expectedType? => match stx with
  | `(qedInternalAutoDehydrate% $init:term $app:term) => do
      let expectedType ← match expectedType? with | some ty => pure ty | none => mkFreshTypeMVar
      let appVal ← elabClosed app (some expectedType)
      let (appFn, appArgs) := (← instantiateMVars (← whnfR (← inferType appVal))).getAppFnArgs
      unless appFn == ``Qed.App && appArgs.size == 2 do return appVal
      let modelTy ← instantiateMVars appArgs[0]!; let msgTy ← instantiateMVars appArgs[1]!
      if let some (instModel, _) ← synthLawfulJsonAux 16 modelTy then return mkApp4 (Lean.mkConst ``Internal.App.withFullDehydrate) modelTy msgTy instModel appVal
      let (fn, _) := (← whnfR modelTy).getAppFnArgs; let env ← getEnv
      if isStructure env fn then
        let initVal ← elabClosed init (some modelTy)
        let goodFields ← Qed.Verify.Core.foldlMeta (getStructureFieldsFlattened env fn (includeSubobjectFields := false)) #[] fun acc f => do
          if (← fieldJsonStatus modelTy f).any Prod.snd then return acc.push f else return acc
        if !goodFields.isEmpty then
          let saved ← saveState; let preMsgs := Qed.Diag.msgLogSize (← Core.getMessageLog)
          let sliceAttempt? ← try
              let dSlice ← elabStructFieldsSlice stx initVal modelTy (goodFields.map (mkIdentFrom stx))
              let fn4 := mkApp4 (Lean.mkConst ``Qed.Internal.App.withDehydrate) modelTy msgTy dSlice appVal
              let pfMVar ← mkFreshExprMVar (← inferType fn4).bindingDomain!
              let unsolved ← Tactic.run pfMVar.mvarId! (runProveDehydrate false); let pf ← instantiateMVars pfMVar
              if unsolved.isEmpty && !pf.hasExprMVar then
                let curLog ← Core.getMessageLog
                if !Qed.Diag.hasSliceErr curLog.unreported preMsgs curLog.unreported.size then pure (some (Lean.mkApp fn4 pf)) else pure none
              else pure none
            catch _ => pure none
          if let some wrapped := sliceAttempt? then return wrapped
          restoreState saved
      return appVal
  | _ => throwUnsupportedSyntax

initialize do
  Term.termElabAttribute.addBuiltin ``Internal.registrationsTerm ``Internal.elabRegistrations Internal.elabRegistrations
  Term.termElabAttribute.addBuiltin ``Internal.stylesTerm ``Internal.elabStyles Internal.elabStyles
  Term.termElabAttribute.addBuiltin ``qedDehydrateExceptTerm ``elabDehydrateExcept elabDehydrateExcept
  Term.termElabAttribute.addBuiltin ``qedInternalAutoDehydrateTerm ``elabQedInternalAutoDehydrate elabQedInternalAutoDehydrate

end AutoDehydrate
end Qed

end
