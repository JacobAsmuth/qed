module
public import QedElab.Component.AwaitLift
public import Qed.Speculative.Core
public import QedElab.Server.Invariant
public import Lean.Meta.Tactic.Unfold

public section

namespace Qed
section CompElab
open Lean Elab Command Term Meta Qed.Lang

structure CheckOrigin where mk ::
  (callRef : Syntax) (srvShort methodName : String) (argExprs : Array Expr)
  (lctx : LocalContext) (localInsts : LocalInstances) (mctx : MetavarContext)

structure PendingRpcCheck extends CheckOrigin where mk ::
  (reqConst? : Option Name) (reqLabel : String) (requiresAuth : Bool) (sessionVar? : Option Name)

structure PendingPredictCheck extends CheckOrigin where mk ::
  (ensConst : Name) (isOptWrap : Bool) (predExpr : Expr)

initialize pendingRpcChecks      : IO.Ref (Array PendingRpcCheck)     ← IO.mkRef #[]
initialize pendingPredictChecks  : IO.Ref (Array PendingPredictCheck) ← IO.mkRef #[]
initialize currentCompSessionRef : IO.Ref (Option Ident)              ← IO.mkRef none

/-! ## Speculative Prediction Lowering & `_specClassify` Codegen -/

@[noinline] private def lowerPredictExpr (stx : Syntax) : CommandElabM Term :=
  liftMacroM <| lowerSimpleQedExpr .val stx
    (wrapNamedField := fun t => pure ⟨Syntax.node .none ``Qed.Server.srvAutoFieldStx #[Syntax.atom .none "srvAutoField(", t.raw, Syntax.atom .none ")"]⟩)
    (lowerIndex? := some fun _ arrT idxT mode =>
      finishTermMode mode ⟨Syntax.node .none ``Qed.Server.srvGetElemStx #[Syntax.atom .none "srvGetElem(", arrT.raw, Syntax.atom .none ", ", idxT.raw, Syntax.atom .none ")"]⟩)

@[noinline] private def lowerPredictStmts (wrapVal : Term → CommandElabM Term) (stmts : List Syntax) : CommandElabM Term :=
  let badStmt (st : Syntax) : CommandElabM Term := throwErrorAt st "`predict:` only supports pure `let`, `if`, `if let`, `match`, `pass`, and `return`"
  lowerPureStmtsM {
    withVal := fun _ s k => do k (← lowerPredictExpr s)
    withGuard := fun _ s k => do k (← lowerCompExpr .propGuard s)
    extendLocals := fun _ _ => ()
    onEmpty := fun _ => Lang.runPQ `(Option.none)
    onReturn := fun _ st _ => do
      if (st.getArg 1).getNumArgs == 0 then Lang.runPQ `(Option.none)
      else let v ← wrapVal (← lowerPredictExpr ((st.getArg 1).getArg 0)); Lang.runPQ `(Option.some ($v))
    onExpr := fun _ st _ => badStmt st
    onMissingElse := fun _ _ => Lang.runPQ `(Option.none)
    onUnsupported := badStmt
    letClauseErr := "`predict`/`catch` clauses are not supported inside `predict:`"
  } () stmts

@[noinline] private def mkSpecDispatchNodePure (spec : ComponentSpec) (node : SpecDispatchNode) (predOptTerm : Term) : PureQuotM Term := do
  let (tId, srvId, methId, rpcArgs) := (spec.t.getId, mkIdentFrom node.ref node.srvInfo.serverName, mkIdentFrom node.ref (Name.mkSimple node.mInfo.name), node.rpcArgs)
  let preMsgOpt : Term ← match node.preCtor? with
    | none => `(Option.none)
    | some preCtor => `(Option.some ($(← mkAppTermsPure (mkIdentFrom node.ref (tId ++ `Msg ++ preCtor)) node.preArgs)))
  let contBase ← mkAppTermsPure (mkIdentFrom node.ref (tId ++ `Msg ++ node.contCtor)) node.capturedArgs
  let (txVar, predVar) := (mkIdent `_specTxId, mkIdent `_specPredVal)
  let resCb ← mkAppTermsPure (← `($(mkIdentFrom node.ref (tId ++ `Msg ++ node.resCtor)) $txVar)) (node.capturedArgs.push predVar)
  let rpcCall ← withRef node.ref `(qedCheckRpcCall% $srvId:ident $methId:ident [$[$rpcArgs:term],*] $resCb)
  let mkDisp (arg : Term) := `(Qed.SpecAction.dispatch $preMsgOpt Qed.Cmd.none ($contBase $arg) (fun $txVar:ident => $rpcCall))
  let dispatchBody ← match ensuredWrapKind node.mInfo node.catchHasNone, node.mInfo.ensPredConst with
    | .optEnsured, some ensConst =>
        let ensApp ← mkAppTermsPure (mkIdent ensConst) rpcArgs
        let dNone ← mkDisp (← `((Option.none : Option (Qed.Ensured $(node.innerEnsTy?.getD node.predValTy) ($ensApp)))))
        let dSome ← mkDisp (← `(Option.some (Qed.Ensured.mk _pv _hSpecEns)))
        `(match $predVar:ident with | Option.none => $dNone | Option.some _pv => if _hSpecEns : ($ensApp) _pv then $dSome else Qed.SpecAction.normal)
    | .ensured, some ensConst =>
        let ensApp ← mkAppTermsPure (mkIdent ensConst) rpcArgs
        let disp ← mkDisp (← `(Qed.Ensured.mk $predVar:ident _hSpecEns))
        `(if _hSpecEns : ($ensApp) $predVar:ident then $disp else Qed.SpecAction.normal)
    | _, _ => mkDisp predVar
  let matched ← `(match ($predOptTerm : Option $(node.predValTy)) with | Option.none => Qed.SpecAction.normal | Option.some $predVar:ident => $dispatchBody)
  Lang.foldrPQ node.hoistDefs matched fun (tmpId, pTy, argT) acc => `(let $tmpId:ident : $pTy := $argT; $acc)

@[noinline] private def compileSpecDispatchNode (spec : ComponentSpec) (node : SpecDispatchNode) : CommandElabM Term := do
  if ensuredWrapKind node.mInfo node.catchHasNone != .plain && node.mInfo.ensPredConst.isNone then
    throwErrorAt node.ref "internal: missing server `ensures` predicate in `predict`"
  let (srvId, methId, rpcArgs) := (mkIdentFrom node.ref node.srvInfo.serverName, mkIdentFrom node.ref (Name.mkSimple node.mInfo.name), node.rpcArgs)
  let wrapVal (valT : Term) : CommandElabM Term :=
    if node.mInfo.hasEnsures then withRef node.ref <| Lang.runPQ `(qedCheckPredict% $srvId:ident $methId:ident [$[$rpcArgs:term],*] ($valT : $(node.predValTy)))
    else Lang.runPQ `(($valT : $(node.predValTy)))
  let predOptTerm ← match node.predBody with
    | .expr eStx    => let v ← wrapVal (← lowerPredictExpr eStx); Lang.runPQ `(Option.some ($v))
    | .block pStmts => lowerPredictStmts wrapVal pStmts.toList
  Lang.runPQ (mkSpecDispatchNodePure spec node predOptTerm)

@[noinline] private partial def compileClassifyStmts (spec : ComponentSpec) : List Syntax → CommandElabM Term
  | [] => Lang.runPQ `(Qed.SpecAction.normal)
  | st :: rest => do
      if let some idx := matchSpecDispatchMarker? st then return ← compileSpecDispatchNode spec spec.specNodes[idx]!
      match st.getKind with
      | ``qedStmtPass => compileClassifyStmts spec rest
      | ``qedStmtLet  => lowerLetStmt st (lowerCompExpr .val) (← compileClassifyStmts spec rest)
      | ``qedStmtLetMut =>
          let (rhsT, ty?) := (← lowerCompExpr .val (st.getArg 5), ← lowerOptType (st.getArg 3))
          Lang.runPQ (mkLetBindTerm (st.getArg 2) ty? rhsT (← compileClassifyStmts spec rest))
      | ``qedStmtLetElse =>
          let (patT, scrutT) := (← liftMacroM (lowerQedPat (st.getArg 1)), ← lowerCompExpr .val (st.getArg 3))
          let thenT ← compileClassifyStmts spec rest
          let elseT ← compileClassifyStmts spec (extractLetElseStmts st).toList
          Lang.runPQ `(match $(mkIdent `_qedLetElse):ident : $scrutT:term with | $patT:term => $thenT | _ => $elseT)
      | ``qedStmtIf | ``qedStmtMatch => lowerControlFlowStmt st (lowerCompExpr .val) fun _ seq => compileClassifyStmts spec seq.toList
      | _ => if let some (_, wrap) ← lowerMutStmt? spec st false then wrap (← compileClassifyStmts spec rest) else compileClassifyStmts spec rest

@[noinline] private def mkSpecResolveArmPure (spec : ComponentSpec) (rs : SpecResolveSite) : PureQuotM MatchAltStx := do
  let (txId, predId, outId, vId) := (rs.txIdParam, rs.predParam, rs.outParam, mkIdent `_specOkVal)
  let capIds : Array Term := rs.capturedParams.map (⟨·.1.raw⟩)
  let allPatIds : Array Term := #[⟨txId.raw⟩] ++ capIds ++ #[⟨predId.raw⟩, ⟨outId.raw⟩]
  let okCtorId := mkIdent ((if rs.mInfo.domainErrTags.isEmpty then `Qed.RpcSimpleOutcome else `Qed.RpcOutcome) ++ `ok)
  let mkCtorApp (ctorNm : Name) (arg : Term) := mkAppTermsPure (spec.msgCtor ctorNm) (capIds.push arg)
  let (contMsg, confirmMsg?, rollbackMsg?, catchMsg?) := (← mkCtorApp rs.contCtor vId, ← rs.confirmCtor?.mapM (mkCtorApp · vId), ← rs.rollbackCtor?.mapM (mkCtorApp · vId), ← rs.catchCtor?.mapM (mkCtorApp · outId))
  let optList : Option Term → PureQuotM Term | some m => `([$m]) | none => `(([] : List $(spec.msgId)))
  let okReplList ← match confirmMsg? with | some cm => `([$contMsg, $cm]) | none => `([$contMsg])
  let rawValTerm ← match ensuredWrapKind rs.mInfo rs.catchHasNone with | .optEnsured => `(($vId).map Qed.Ensured.val) | .ensured => `(($vId).val) | .plain => `($vId)
  let (confHit, missRepl) := (← optList confirmMsg?, ← match rollbackMsg? with | some rm => `([$rm]) | none => pure okReplList)
  let okBranchBody ← `(if (Qed.SpecEq.eq $rawValTerm $predId) then Qed.SpecAction.resolve $txId true $okReplList $confHit
    else Qed.SpecAction.resolve $txId false $missRepl ([] : List $(spec.msgId)))
  let okPat ← if rs.mInfo.isOption && rs.catchHasNone then `($okCtorId (Option.some $vId:ident)) else `($okCtorId $vId:ident)
  let matchTerm ← `(match $outId:ident with | $okPat => $okBranchBody | _ => Qed.SpecAction.resolve $txId false $(← optList catchMsg?) ([] : List $(spec.msgId)))
  `(Lean.Parser.Term.matchAltExpr| | $(spec.msgCtor rs.resCtor):ident $allPatIds* => $matchTerm)

@[noinline] def mkSpecClassifyCmds (spec : ComponentSpec) : CommandElabM (Array CmdStx) := do
  if !spec.hasSpeculative then return #[]
  let dispBodies ← Lang.mapCmd spec.specDispatches fun da => return (da, ← compileClassifyStmts spec da.stmts.toList)
  let (ns, env) := (← getCurrNamespace, ← getEnv)
  let dsimpIds : Array Ident :=
    (#[compStepOwnSub, compReconcileSub] ++ spec.specNodes.map fun n => compActionSub n.contCtor).foldl (init := #[spec.updateId]) fun acc sub =>
      if env.contains (ns ++ spec.t.getId ++ sub) then
        let id := spec.id sub
        if acc.any (·.getId == id.getId) then acc else acc.push id
      else acc
  Lang.runPQ do
    let clsId := spec.id `_specClassify
    let dispArms ← Lang.mapPQ dispBodies fun (da, rhs0) => do
      let (paramNames, ids) := (da.params.map (·.1.getId.eraseMacroScopes), (da.params.map (⟨·.1.raw⟩) : Array Term))
      let rhs ← bindMentionedFieldsPure spec (mentionsIdent rhs0.raw) rhs0 (exclude := paramNames.contains)
      if ids.isEmpty then `(Lean.Parser.Term.matchAltExpr| | $(spec.msgCtor da.ctor):ident => $rhs)
      else `(Lean.Parser.Term.matchAltExpr| | $(spec.msgCtor da.ctor):ident $ids* => $rhs)
    let resArms ← Lang.mapPQ spec.specResolves (mkSpecResolveArmPure spec)
    let arms := dispArms ++ resArms |>.push (← `(Lean.Parser.Term.matchAltExpr| | _ => Qed.SpecAction.normal))
    return #[
      ← `(command| set_option linter.unusedVariables false in def $clsId (s : $(spec.stateId)) : $(spec.msgId) → Qed.SpecAction $(spec.msgId) := fun m => match m with $[$arms:matchAlt]*),
      ← `(command| set_option linter.unusedVariables false in
          theorem $(spec.id `specClassify_pure) (s : $(spec.stateId)) (m : $(spec.msgId)) (preMsg? : Option $(spec.msgId))
              (preCmd : Qed.Cmd $(spec.msgId)) (specMsg : $(spec.msgId)) (rpcCmd : Nat → Qed.Cmd $(spec.msgId))
              (h : $clsId s m = Qed.SpecAction.dispatch preMsg? preCmd specMsg rpcCmd) : ∀ s', ($(spec.updateId) s' specMsg).2 = Qed.Cmd.none := by
            intro s'; unfold $clsId at h; cases m <;> dsimp only at h
            all_goals repeat (first | (injection h with _ _ _hspec _; subst _hspec; dsimp only [$[$dsimpIds:ident],*]; repeat (first | rfl | (split <;> try dsimp only))) | (cases h) | (split at h <;> try dsimp only at h)))]

/-! ## Deferred RPC, Predict & Channel Contract Verification -/

private def elabArgExprs (argTerms : Array Term) (paramTypeConsts : Array Name) : TermElabM (Array Expr) :=
  argTerms.zipIdx.mapM fun (aT, i) => do instantiateMVars (← elabTermEnsuringType aT (Lean.mkConst paramTypeConsts[i]!))

private def captureOrigin (callRef : Syntax) (srvShort methodName : String) (argExprs : Array Expr) : TermElabM CheckOrigin :=
  return .mk callRef srvShort methodName argExprs (← getLCtx) (← getLocalInstances) (← getMCtx)

@[noinline] private def elabAndRecordRpcLikeCheck (stx : Syntax) (expectedType? : Option Expr) (fullCall : Term)
    (fnConst : Name) (argTerms : Array Term) (paramCount : Nat) (paramTypeConsts : Array Name)
    (srvShort methodName : String) (reqConst? : Option Name) (reqLabel : String) (requiresAuth shouldRecord : Bool) : TermElabM Expr := do
  let resExpr ← instantiateMVars (← elabTerm fullCall expectedType?)
  let fnArgs := resExpr.getAppArgs
  let argExprs ← if resExpr.isAppOf fnConst && fnArgs.size ≥ 2 + paramCount then
    (Array.range paramCount).mapM fun i => instantiateMVars fnArgs[2 + i]! else elabArgExprs argTerms paramTypeConsts
  if shouldRecord then
    pendingRpcChecks.modify (·.push (.mk (← captureOrigin stx srvShort methodName argExprs) reqConst? reqLabel requiresAuth ((← currentCompSessionRef.get).map (·.getId))))
  return resExpr

private def lookupCheckedMethod (stx : Syntax) (srvId methId : Ident) (label : String) : TermElabM (ServerInfo × ServerMethodInfo) := do
  let (srvName, methStr) := (srvId.getId, methId.getId.toString)
  let some srvInfo := (serverRegistry.getState (← getEnv)).find? srvName | throwErrorAt stx s!"internal: unknown server `{srvName}` in {label}"
  let some mInfo := srvInfo.methods.find? (·.name == methStr) | throwErrorAt stx s!"internal: unknown method `{methStr}` on `{srvName}` in {label}"
  return (srvInfo, mInfo)

@[noinline] def elabQedCheckRpcCall : TermElab := fun stx expectedType? => do
  let argTerms : Array Term := (stx.getArg 4).getSepArgs.map (⟨·⟩)
  let (srvInfo, mInfo) ← lookupCheckedMethod stx ⟨stx.getArg 1⟩ ⟨stx.getArg 2⟩ "RPC check"
  let fullCall ← runPureQuot (mkAppTermsPure (mkIdentFrom stx mInfo.rawRpcConst) (argTerms.push ⟨stx.getArg 6⟩))
  elabAndRecordRpcLikeCheck stx expectedType? fullCall mInfo.rawRpcConst argTerms mInfo.paramCount mInfo.paramTypeConsts
    srvInfo.shortName mInfo.name mInfo.clientReqConst mInfo.clientReqLabel mInfo.requiresAuth (mInfo.hasClientReq || mInfo.requiresAuth)

@[noinline] def elabQedCheckPredict : TermElab := fun stx expectedType? => do
  let argTerms : Array Term := (stx.getArg 4).getSepArgs.map (⟨·⟩)
  let (srvInfo, mInfo) ← lookupCheckedMethod stx ⟨stx.getArg 1⟩ ⟨stx.getArg 2⟩ "predict check"
  let predExpr ← elabTerm (stx.getArg 6) expectedType?; synthesizeSyntheticMVarsNoPostponing
  let predExpr ← instantiateMVars predExpr
  if mInfo.hasEnsures then if let some ensConst := mInfo.ensPredConst then
    let origin ← captureOrigin stx srvInfo.shortName mInfo.name (← elabArgExprs argTerms mInfo.paramTypeConsts)
    let predTy ← Meta.whnf (← Meta.inferType predExpr)
    pendingPredictChecks.modify (·.push (.mk origin ensConst (mInfo.isOption && predTy.isAppOfArity ``Option 1) predExpr))
  return predExpr

private def mkProofLctx (lctx : LocalContext) : LocalContext := lctx.foldl (init := {}) fun acc decl =>
  if decl.isAuxDecl then acc else match decl with
  | .ldecl _ fv nm ty val _ k => acc.mkLetDecl fv nm ty val (nondep := false) (kind := k)
  | .cdecl _ fv nm ty bi k    => acc.mkLocalDecl fv nm ty bi (kind := k)

@[noinline] private def buildInvProps (stateConstName : Name) (invPreds : Array Term) : TermElabM (Array Expr × Option Expr) := do
  let fnTy := Expr.forallE `_ (Lean.mkConst stateConstName) (Expr.sort Level.zero) .default
  let decls ← Qed.Verify.Core.collectLCtxDecls (includeLet := false) fun d => pure (some d)
  let mut invProps : Array Expr := #[]; let mut stateFVar? : Option Expr := none
  for decl in decls do
    if (← Meta.whnf decl.type).isConstOf stateConstName then
      if stateFVar?.isNone then stateFVar? := some decl.toExpr
      for predT in invPreds do
        let predExpr ← Term.elabTermEnsuringType predT fnTy; Term.synthesizeSyntheticMVarsNoPostponing
        invProps := invProps.push ((Expr.app (← instantiateMVars predExpr) decl.toExpr).headBeta)
  return (invProps, stateFVar?)

@[noinline] private def tryDischargeOriginGoal (invProps : Array Expr) (goalBody : Expr) (tac : Tactic.TacticM Unit)
    (fallbackUnfold : Expr → MetaM Expr) : TermElabM (Except String (Expr × Expr)) := do
  let cleanGoal (e : Expr) : MetaM String := do Qed.Diag.ppQedExpr (← Meta.zetaReduce (← instantiateMVars e)) ["m"]
  let fullGoal ← instantiateMVars (invProps.foldr (init := goalBody) fun hyp acc => Expr.forallE `_ hyp acc .default)
  let mv ← Meta.mkFreshExprSyntheticOpaqueMVar fullGoal
  try
    let unsolved ← Tactic.run mv.mvarId! tac
    if unsolved.isEmpty then return .ok (fullGoal, mv)
    return .error (← unsolved[0]!.withContext do cleanGoal (← unsolved[0]!.getType))
  catch _ => return .error (← cleanGoal (← fallbackUnfold goalBody))

@[noinline] private def withCheckOrigin (stateConstName : Name) (invPreds : Array Term) (o : CheckOrigin)
    (k : LocalContext → Array Expr → Option Expr → TermElabM Unit) : CommandElabM Unit :=
  liftTermElabM do
    let proofLctx := mkProofLctx o.lctx
    Meta.withMCtx o.mctx <| withLCtx proofLctx o.localInsts do
      let (invProps, stateFVar?) ← buildInvProps stateConstName invPreds; k proofLctx invProps stateFVar?

private def fmtObl (obl : String) : String := if obl.isEmpty then "" else s!"\n  • must satisfy:  {obl}"

@[noinline] private def verifyOneRpcCheck (spec : ComponentSpec) (stateConstName : Name) (invPreds : Array Term) (chk : PendingRpcCheck) : CommandElabM Unit :=
  withCheckOrigin stateConstName invPreds chk.toCheckOrigin fun _ invProps stateFVar? => do
    let tryDischarge (g : Expr) := tryDischargeOriginGoal invProps g (do Tactic.evalTactic (← runPQTactic `(tactic| intros; qedProveRpcReq))) (fun e => return (← Meta.unfoldDefinition? e).getD e)
    if chk.requiresAuth then
      let some sfName := chk.sessionVar?
        | throwErrorAt chk.callRef m!"RPC `{chk.srvShort}.{chk.methodName}` requires an authenticated session (`ctx.userId != none`), but `{spec.t.getId}` has no `session` field.\n\nHint: Add `session user` to `{spec.t.getId}` and guard the call with `if user.isSome:`."
      let sfExpr : Expr ← match chk.lctx.findDecl? fun d => if !d.isImplementationDetail && d.userName.eraseMacroScopes == sfName then some d.toExpr else none with
        | some e => pure e
        | none   => let some sFVar := stateFVar? | throwErrorAt chk.callRef m!"internal: could not locate component state while checking session auth for `{chk.srvShort}.{chk.methodName}`"
                    Meta.mkProjection sFVar sfName
      let sfTy ← Meta.whnf (← Meta.inferType sfExpr)
      let elemTy := if sfTy.isAppOfArity ``Option 1 then sfTy.appArg! else Lean.mkConst ``String
      if (← tryDischarge (← Meta.mkAppM ``Ne #[sfExpr, ← Meta.mkAppOptM ``Option.none #[some elemTy]])) matches .error _ then
        throwErrorAt chk.callRef m!"RPC `{chk.srvShort}.{chk.methodName}` requires an authenticated session (`{sfName} != none`), which could not be proved here.\n\nHint: Guard this call with `if {sfName}.isSome:` or `invariant ...: {sfName}.isSome`."
    if let some reqConst := chk.reqConst? then
      if let .error obl ← tryDischarge (mkAppN (Lean.mkConst reqConst) chk.argExprs) then
        throwErrorAt chk.callRef m!"RPC `{chk.srvShort}.{chk.methodName}` precondition `{chk.reqLabel}` could not be proved here:{fmtObl obl}\n\nHint: Pass valid arguments, guard with `if ...:`, or add a component `invariant`."

@[noinline] private def verifyOnePredictCheck (spec : ComponentSpec) (stateConstName currNs : Name) (invPreds : Array Term) (chk : PendingPredictCheck) (idx : Nat) : CommandElabM Unit :=
  withCheckOrigin stateConstName invPreds chk.toCheckOrigin fun proofLctx invProps _ => do
    let ensGoal : Expr ← if chk.isOptWrap then
      let innerTy := (← Meta.whnf (← Meta.inferType chk.predExpr)).appArg!
      Meta.withLocalDeclD `_predInner innerTy fun vFVar => do
        let eqHyp ← Meta.mkEq chk.predExpr (← Meta.mkAppOptM ``Option.some #[some innerTy, some vFVar])
        Meta.mkForallFVars #[vFVar] (Expr.forallE `_hPredSome eqHyp (mkAppN (Lean.mkConst chk.ensConst) (chk.argExprs.push vFVar)) .default)
    else pure (mkAppN (Lean.mkConst chk.ensConst) (chk.argExprs.push chk.predExpr))
    let ensId := mkIdent (`_root_ ++ chk.ensConst)
    match ← tryDischargeOriginGoal invProps ensGoal (do Tactic.evalTactic (← runPQTactic `(tactic| intros; try simp only [$ensId:ident]; try qedProveRpcReq))) (fun e => return (← Meta.unfold e chk.ensConst).expr) with
    | .ok (fullGoal, mv) =>
        let fvars := proofLctx.foldl (init := #[]) fun acc d => if d.isAuxDecl then acc else acc.push d.toExpr
        let closedType ← instantiateMVars (← Meta.mkForallFVars (usedOnly := false) (usedLetOnly := false) fvars fullGoal)
        let closedVal ← instantiateMVars (← Meta.mkLambdaFVars (usedOnly := false) (usedLetOnly := false) fvars (← instantiateMVars mv))
        let levelParams := (collectLevelParams (collectLevelParams {} closedType) closedVal).params.toList
        Qed.Lang.withQedExporting false do
          Lean.addDecl (.thmDecl { name := currNs ++ spec.t.getId ++ Name.mkSimple s!"_specPredict_ens_{idx}", levelParams, type := closedType, value := closedVal })
    | .error obl =>
        throwErrorAt chk.callRef m!"Predicted response for `{chk.srvShort}.{chk.methodName}` does not satisfy server `ensures` postcondition:{fmtObl obl}\n\nHint: Ensure the predicted value satisfies the server method's `ensures` clause (or guard it inside a `predict:` block)."

@[noinline] def verifyPendingRpcChecks (spec : ComponentSpec) (invPreds : Array Term) : CommandElabM Unit := do
  let (checks, predChecks) := (← pendingRpcChecks.get, ← pendingPredictChecks.get)
  if checks.isEmpty && predChecks.isEmpty then return
  let stateConstName ← liftCoreM <| realizeGlobalConstNoOverload spec.stateId
  Lang.foldlCmd checks () fun _ chk => verifyOneRpcCheck spec stateConstName invPreds chk
  let currNs ← getCurrNamespace
  Lang.foldlCmd predChecks.zipIdx () fun _ (chk, idx) => verifyOnePredictCheck spec stateConstName currNs invPreds chk idx

@[noinline] private def elabAndRecordChanCheck (stx : Syntax) (expectedType? : Option Expr) (label : String)
    (argTerms : Array Term) (slotTerm : Term) (trailingArgs : Array Term) (isSub : Bool) : TermElabM Expr := do
  let chFullName := (stx.getArg 1).getId
  let some chInfo := (Qed.channelRegistry.getState (← getEnv)).find? chFullName | throwErrorAt stx s!"internal: unknown channel `{chFullName}` in {label}"
  let (helperConst, paramCount, paramTypeConsts, methodName, reqConst?, reqLabel, requiresAuth) :=
    if isSub then (chInfo.subHelperConst, chInfo.paramCount, chInfo.paramTypeConsts, chInfo.channelName, chInfo.clientReqConst, chInfo.clientReqLabel, chInfo.requiresAuth)
    else (chInfo.sendHelperConst, chInfo.sendParamCount, chInfo.sendParamTypeConsts, s!"{chInfo.channelName}.send", chInfo.sendReqConst, chInfo.sendReqLabel, false)
  let fullCall ← runPureQuot do Lang.foldlPQ (argTerms ++ trailingArgs) (← `($(mkIdentFrom stx helperConst) $slotTerm)) fun acc a => `($acc ($a))
  elabAndRecordRpcLikeCheck stx expectedType? fullCall helperConst argTerms paramCount paramTypeConsts chInfo.ownerShort methodName reqConst? reqLabel requiresAuth (reqConst?.isSome || requiresAuth)

@[noinline] def elabCheckChanSub : TermElab := fun stx expectedType? =>
  elabAndRecordChanCheck stx expectedType? "subscription check" ((stx.getArg 3).getSepArgs.map (⟨·⟩)) ⟨stx.getArg 5⟩ #[⟨stx.getArg 7⟩, ⟨stx.getArg 9⟩, ⟨stx.getArg 11⟩, ⟨stx.getArg 13⟩] true

@[noinline] def elabCheckChanSend : TermElab := fun stx expectedType? =>
  elabAndRecordChanCheck stx expectedType? "send check" ((stx.getArg 3).getSepArgs.map (⟨·⟩)) ⟨stx.getArg 5⟩ #[] false

initialize do
  Term.termElabAttribute.addBuiltin ``qedCheckRpcCallTerm ``elabQedCheckRpcCall elabQedCheckRpcCall
  Term.termElabAttribute.addBuiltin ``qedCheckPredictTerm ``elabQedCheckPredict elabQedCheckPredict
  Term.termElabAttribute.addBuiltin ``qedCheckChanSubTerm ``elabCheckChanSub elabCheckChanSub
  Term.termElabAttribute.addBuiltin ``qedCheckChanSendTerm ``elabCheckChanSend elabCheckChanSend

end CompElab
end Qed

end
