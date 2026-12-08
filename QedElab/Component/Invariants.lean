module
public import QedElab.Component.AwaitLift
public import QedElab.Invariant.State
public import QedElab.Invariant.ForEach
public import Qed.Invariant.Reachability

public section

namespace Qed

private def reachBaseSimpNames : Array Lean.Name :=
  #[``Qed.runTrace, ``Qed.runTrace_nil, ``Qed.runTrace_cons, ``Qed.runTraceEmits, ``Qed.optSat,
    ``Qed.InvTarget.proj_id, ``Qed.InvTarget.proj_fst, ``Qed.InvOut.projOut, ``Qed.InvCmd.projCmd,
    ``Qed.Lang.QedVal.val_id] ++ Qed.Verify.Core.dictSimpNames
private def reachBoolSimpNames : Array Lean.Name := Qed.Verify.Core.boolSimpNames ++ #[``decide_eq_false_iff_not]

private partial def extractHeadIdent? (stx : Lean.Syntax) : Option Lean.Syntax :=
  if stx.isIdent then some stx
  else if stx.getKind == ``Lean.Parser.Term.paren then extractHeadIdent? (stx.getArg 1)
  else if stx.getKind == ``Lean.Parser.Term.app then extractHeadIdent? (stx.getArg 0)
  else none

section ReachabilityTactic
open Lean Meta Elab Tactic Qed.Verify.Core

@[noinline] private def runReachPass (allDynNames unfoldDyn : Array Name) (projSt? : Option SimpTheorems) : TacticM Unit := do
  if let g :: rest ← getGoals then
    let closedRfl ← if projSt?.isNone then tryReflGoal g else pure false
    if closedRfl then setGoals rest
    else
      let baseCtx ← mkDynamicSimpCtx unfoldDyn (some ("reachBase", reachBaseSimpNames)) (withEqns := false)
      let g2? ← match projSt? with
        | some st => simpGoalOnly g (← Simp.mkContext baseCtx.config (baseCtx.simpTheorems.push st) baseCtx.congrTheorems)
        | none => match ← simpGoalOnly g baseCtx (dsimpOnly := true) with | none => pure none | some g1 => simpGoalOnly g1 baseCtx
      let g3? ← match g2? with
        | none => pure none
        | some g2 => if ← tryCloseBasic g2 (reducibleOnly := true) then pure none else if projSt?.isSome then pure (some g2) else trySimpAll g2 (← mkSimpCtxWithBase) #[← Meta.Simp.getSimprocs]
      setGoals (match g3? with | none => rest | some g' => g' :: rest)
  if !(← getGoals).isEmpty then
    if let [g] ← getGoals then
      if ← tryCloseGroundKernel g (check := true) then setGoals []; return
    let (bCtx, _) ← mkCachedSimpCtx "reachBool" reachBoolSimpNames; let dCtx ← mkEmptyDsimpCtx
    let splitSimp : TacticM Unit := do setGoals (← splitTargetsRec 16 (← (← getGoals).filterMapM (simpGoalAllHyps · bCtx)) (some dCtx))
    splitSimp; if !(← getGoals).isEmpty && projSt?.isNone then runUnfoldPresent #[] allDynNames; splitSimp
    let closeLeaf (g : MVarId) : MetaM Bool := do if ← tryCloseBasic g then pure true else tryCloseGroundKernel g (check := true)
    forEachGoal fun g => do
      if ← closeLeaf g then setGoals []; return
      let some g' ← trySimpAll g (← mkSimpCtxWithBase) #[← Meta.Simp.getSimprocs] | setGoals []; return
      if ← closeLeaf g' then setGoals [] else setGoals [g']; discard <| tryTac (requireClosed := true) (Qed.Lang.runPQTactic `(tactic| qedAutoClose))

@[noinline] private def runDischargeReachable (upd initT : Term) (nm : Ident) (labelLit : StrLit) : TacticM Unit := withFreshHeartbeatsT do
  Qed.Diag.withInternalProverDiag s!"verifying example `{nm.getId}`" "reachability" (some nm) ["s"] do
    if let g0 :: _ ← getGoals then
      if (← g0.withContext (Lean.instantiateMVars (← g0.getType))).getUsedConstants.contains ``Qed.optSat then
        if ← tryCloseGroundKernel g0 (check := true) then replaceMainGoal []; return
    let dynNames ← foldlMeta #[upd, initT] #[] fun acc raw =>
      match extractHeadIdent? raw.raw with
      | none => pure acc
      | some idStx => return (← resolveCompUpdateUnfolds idStx).foldl (fun a n => if a.contains n then a else a.push n) acc
    try
      let solvedFast ← match ← getGoals with
        | g0 :: _ => match ← buildFastReconThms? g0 (dynNames.filter (·.getString! == "_reconcileHoisted")) with
            | some projSt => tryRestoreM false id (do runReachPass dynNames (dynNames.filter (·.getString! != "_reconcileHoisted")) (some projSt); return (← getGoals).isEmpty)
            | none => pure false
        | [] => pure false
      unless solvedFast do runReachPass dynNames dynNames none
    catch _ => pure ()
  let lbl := labelLit.getString
  Qed.Diag.throwUnsolvedGoals m!"Example `{nm.getId}` failed to prove `{lbl}`:"
    m!"\n\nHint: Verify the action sequence reaches a state satisfying `{lbl}` (or strengthen the `where` preconditions for parametric examples)." (ref? := some nm)

def elabQedDischargeReachable : Tactic := fun stx => match stx with
  | `(tactic| qedDischargeReachable $upd:term $initT:term $nm:ident $labelLit:str) => runDischargeReachable upd initT nm labelLit
  | _ => throwUnsupportedSyntax

initialize Tactic.tacticElabAttribute.addBuiltin ``qedDischargeReachableTac ``elabQedDischargeReachable elabQedDischargeReachable
end ReachabilityTactic

section CompElab
open Lean Elab Command Qed.Lang

def resolveInvIdent (invStx : Syntax) (compId : Name) : Ident :=
  let idStx := (invStx.getArg 1).getArg 0; mkIdentFrom idStx (compId ++ idStx.getId)

/-- Elaborate a generated component verification theorem with an isolated heartbeat budget
    so large component definitions do not starve their `invariant` or `example` clauses. -/
def elabIsolatedTheorem (cmd : CmdStx) (ref? : Option Syntax := none) (what : String := "component verification") : CommandElabM Unit := do
  let saved ← IO.getNumHeartbeats; IO.setNumHeartbeats 0
  let ref := ref?.getD cmd.raw
  try Elab.withEnableInfoTree false (Qed.Diag.elabCmdWithContext ref what cmd) finally IO.setNumHeartbeats saved

@[noinline] private def lowerCompExprs (mode : ExprMode) (xs : Array Syntax) : CommandElabM (Array Term) :=
  Lang.mapCmd xs (lowerCompExpr mode)

/-! ## Inline Invariant Elaboration -/

def mkViewPredAndStr (invStx : Syntax) (rawClauses : Array Syntax) (clauses : Array Term) (emptyMsg : String) : CommandElabM (Term × String) := do
  if clauses.isEmpty then throwErrorAt invStx emptyMsg
  let vPred ← if clauses.size == 1 then pure clauses[0]!
    else Lang.runPQ (Lang.foldlPQ (clauses.extract 1 clauses.size) clauses[0]! fun acc q => `(Qed.both $acc $q))
  return (vPred, String.intercalate ", " (rawClauses.toList.map fun c => (c.reprint.getD "this rule").trimmed))

private def isViewPred (msgId : Ident) (pred : Term) : CommandElabM Bool :=
  Qed.Diag.probeTermElabOk do
    discard <| Term.elabTermEnsuringType pred (← Term.elabType (← runPureQuot `(Html $msgId → Bool)))
    Term.synthesizeSyntheticMVarsNoPostponing; return true

private def isForEachStyled (invStx tail : Syntax) : CommandElabM Bool := do
  if (tail.getArg 2).getNumArgs > 0 then return true
  let pred ← lowerCompExpr .val (invStx.getArg 2)
  let using? : Option Ident := if (tail.getArg 3).getNumArgs == 2 then some ⟨(tail.getArg 3).getArg 1⟩ else none
  let some pid := using?.or (if pred.raw.isIdent then some ⟨pred.raw⟩ else none) | return false
  liftTermElabM do try Meta.forallTelescope (← getConstInfo (← realizeGlobalConstNoOverload pid)).type fun _ body => return body.eq?.isSome catch _ => return false

@[noinline] private def elabForEachInlineInv (spec : ComponentSpec) (invStx tail : Syntax) (isStyled : Bool) : CommandElabM (Option Term) := do
  let (invId, pred, colField) := (resolveInvIdent invStx spec.t.getId, ← lowerCompExpr .val (invStx.getArg 2), (⟨tail.getArg 1⟩ : Ident))
  let using? : Option Ident := if (tail.getArg 3).getNumArgs == 2 then some ⟨(tail.getArg 3).getArg 1⟩ else none
  let pf? : Option Term ← match parseOptTacSeq (tail.getArg 4) with | some ts => some <$> Lang.runPQ `(by $ts) | none => pure none
  let (predToEmit, childInv) ← match using? with
    | some u => pure (pred, u)
    | none =>
        unless pred.raw.isIdent do throwErrorAt invStx (if pf?.isSome then "specify `using <ChildInvariant>` when proving a custom predicate" else "specify `using <ChildInvariant>` for an inline `forEach` predicate")
        let cid : Ident := ⟨pred.raw⟩
        pure (← liftTermElabM (if isStyled then extractViewInvPred cid else extractInvPred cid), cid)
  let cmd ← Lang.runPQ do
    if isStyled then
      let rhs ← pf?.getDM `(by qedDischargeStyledForEach $(spec.viewId) $colField $childInv $invId $predToEmit)
      `(command| set_option linter.unusedSimpArgs false in theorem $invId:ident : ∀ m, ($predToEmit) ($(spec.viewId) m) = true := $rhs)
    else
      let rhs ← pf?.getDM `(by qedDischargeForEach $(spec.updateId) $childInv $invId $predToEmit)
      `(command| theorem $invId:ident : ∀ m msg, (∀ c ∈ m.$colField, ($predToEmit) c) → (∀ c ∈ (InvTarget.proj ($(spec.updateId) m msg)).$colField, ($predToEmit) c) := $rhs)
  elabIsolatedTheorem cmd (some invStx) s!"`forEach` invariant `{invId.getId}` on component `{spec.t.getId}`"
  if isStyled then return none
  try return some (← liftTermElabM (extractInvPred invId)) catch _ => return none

@[noinline] private def mkViewAppInvCmdPure (spec : ComponentSpec) (invId : Ident) (compFull : Name) (vPred : Term) (assumePred? : Option Term) : PureQuotM CmdStx := do
  let stateOfM : Term ← if spec.hasSpeculative then `(m.visible) else `(m)
  let simpCan ← `(by simp (discharger := decide) [Qed.both, Qed.either, Qed.hasTag_canonical, Qed.tagHasOneOf_canonical])
  let congr ← `(Qed.canonical_congr_pred ($(mkIdent (compFull ++ `app_view_eq)) m) $simpCan $simpCan)
  let (appId, appViewFn) := (mkIdent (compFull ++ `app), mkIdent `Qed.App.view)
  let (appProp, appPf) ← match assumePred? with
    | some P => pure (← `(∀ m, ($P) $stateOfM → ($vPred) ($appViewFn $appId m) = true), ← `(fun m ha => ($congr).trans ($invId $stateOfM ha)))
    | none   => pure (← `(∀ m, ($vPred) ($appViewFn $appId m) = true), ← `(fun m => ($congr).trans ($invId $stateOfM)))
  `(command| set_option linter.unusedSimpArgs false in theorem $(mkIdentFrom invId (invId.getId.appendAfter "_app")) : $appProp := $appPf)

@[noinline] private def elabViewInlineInv (spec : ComponentSpec) (invStx : Syntax) (invId : Ident)
    (rawClauses : Array Syntax) (clauses : Array Term) (assume? pf? : Option Term) : CommandElabM Unit := do
  let (vPred, predStr) ← mkViewPredAndStr invStx rawClauses clauses "empty view styling invariant"
  let what := s!"view invariant `{invId.getId}` on component `{spec.t.getId}`"
  if spec.hasProps then
    let cmd ← Lang.runPQ do
      let rhs ← pf?.getDM `(by let _qed_hv := $(spec.viewId) p; change ∀ m, ($vPred) (_qed_hv m) = true; qedDischargeStyling _qed_hv $invId $(Syntax.mkStrLit predStr))
      `(command| set_option linter.unusedSimpArgs false in theorem $invId:ident (p : $(spec.propsId)) : ∀ m, ($vPred) ($(spec.viewId) p m) = true := $rhs)
    elabIsolatedTheorem cmd (some invStx) what
  else
    let assumePred? ← assume?.mapM fun a => if a.raw.isIdent then try liftTermElabM (extractInvPred ⟨a.raw⟩) catch _ => pure a else pure a
    let cmd ← Lang.runPQ do
      let prop ← match assumePred? with | some P => `(∀ m, ($P) m → ($vPred) ($(spec.viewId) m) = true) | none => `(∀ m, ($vPred) ($(spec.viewId) m) = true)
      let rhs ← pf?.getDM `(by qedDischargeStyling $(spec.viewId) $invId $(Syntax.mkStrLit predStr))
      `(command| set_option linter.unusedSimpArgs false in theorem $invId:ident : $prop := $rhs)
    elabIsolatedTheorem cmd (some invStx) what
    let compFull := (← liftCoreM (resolveGlobalConstNoOverload spec.viewId)).getPrefix
    if (← getEnv).contains (compFull ++ `app_view_eq) then
      let saved ← get
      try elabIsolatedTheorem (← Lang.runPQ (mkViewAppInvCmdPure spec invId compFull vPred assumePred?)) (some invStx) what catch _ => set saved

def parseInvProve (optNode : Syntax) : CommandElabM (Option (Array (TSyntax ``Qed.qedProveCase)) × Option Term) := do
  if optNode.getNumArgs != 1 then return (none, none)
  let body := (optNode.getArg 0).getArg 2
  if body.getKind == `Qed.compInvProveCases then
    let cases ← Lang.runPQ do Lang.mapPQ (body.getArg 0).getArgs fun c => do
      let caseIds : Array Ident := (c.getArg 1).getSepArgs.map (⟨·⟩)
      let tacSeq : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨c.getArg 3⟩
      `(Qed.qedProveCase| $[$caseIds:ident],* => $tacSeq)
    return (some cases, none)
  else
    let tacSeq : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨body.getArg 0⟩
    return (none, some (← Lang.runPQ `(by $tacSeq)))

@[noinline] private def mkStateInlineInvCmdsPure (spec : ComponentSpec) (invId : Ident) (clauses : Array Term) (using? : Option (Array Term))
    (prove? : Option (Array (TSyntax ``Qed.qedProveCase))) (pf? : Option Term) : PureQuotM (Term × Array CmdStx) := do
  let conj ← mkConjBody clauses; let pred ← `(fun (s : $(spec.stateId)) => $(← bindMentionedFieldsPure spec (mentionsIdent conj.raw) conj))
  let usingL := using?.getD #[]
  let mkPresTac (updT : Term) (initT? : Option Term := none) : PureQuotM Term := match initT?, prove? with
    | some it, some pcs => `(by qedDischargePreserved [$[$usingL],*] $updT $invId ($pred) from $it _qedProve [$[$pcs],*])
    | some it, none     => `(by qedDischargePreserved [$[$usingL],*] $updT $invId ($pred) from $it)
    | none,    some pcs => `(by qedDischargePreserved [$[$usingL],*] $updT $invId ($pred) _qedProve [$[$pcs],*])
    | none,    none     => `(by qedDischargePreserved [$[$usingL],*] $updT $invId ($pred))
  if spec.hasProps then
    let c0 : Array CmdStx ← if spec.mountable then
        do pure #[← `(command| set_option linter.unusedVariables false in theorem $(mkIdentFrom invId (invId.getId.appendAfter "_init")):ident (p : $(spec.propsId)) : ($pred) $(spec.initId) := by qedDischargeInit [$[$usingL],*] $(spec.initId) $invId ($pred))]
      else pure #[]
    let rhs ← pf?.getDM (mkPresTac (← `(($(spec.updateId) p))))
    return (pred, c0.push (← `(command| set_option linter.unusedVariables false in theorem $invId:ident (p : $(spec.propsId)) : ∀ m msg, ($pred) m → ($pred) (InvTarget.proj ($(spec.updateId) p m msg)) := $rhs)))
  let presProp ← `(∀ m msg, ($pred) m → ($pred) (InvTarget.proj ($(spec.updateId) m msg)))
  let (prop, rhs) ← if spec.mountable then
      let r ← match pf? with
        | some pf => `(by exact ⟨by qedDischargeInit [$[$usingL],*] $(spec.initId) $invId ($pred), $pf⟩)
        | none    => mkPresTac spec.updateId (some spec.initId)
      pure (← `(($pred) ($(spec.initId)) ∧ $presProp), r)
    else pure (presProp, ← pf?.getDM (mkPresTac spec.updateId))
  return (pred, #[← `(command| theorem $invId:ident : $prop := $rhs)])

@[noinline] def elabInlineInvariantsPhase (spec : ComponentSpec) (wantView : Bool) : CommandElabM (Array (Term × Option Ident)) := do
  let rwCtx ← mkRewriteCtx spec false (allowHoist := false)
  let rwRawClause (c : Syntax) : CommandElabM Syntax := if spec.pureFns.isEmpty then pure c else rewriteIn rwCtx false c
  Lang.foldlCmd spec.invariants #[] fun statePreds invStx => do
    if invStx.getKind == ``compExampleClause then return statePreds
    let tail := invStx.getArg 3
    if tail.getKind == `Qed.compForEachTail then
      let isStyled ← isForEachStyled invStx tail
      if isStyled == wantView then
        if let some pred ← withRef invStx (elabForEachInlineInv spec invStx tail isStyled) then return statePreds.push (pred, none)
      return statePreds
    let rawClauses ← Lang.mapCmd (#[invStx.getArg 2] ++ (tail.getArg 0).getArgs.map (·.getArg 1)) rwRawClause
    let hasHoldsIn := (tail.getArg 1).getNumArgs > 0
    let assume? ← if hasHoldsIn && ((tail.getArg 1).getArg 2).getNumArgs == 2 then do some <$> lowerCompExpr .val (← rwRawClause (((tail.getArg 1).getArg 2).getArg 1)) else pure none
    let using? : Option (Array Term) := if (tail.getArg 2).getNumArgs == 4 then some (((tail.getArg 2).getArg 2).getSepArgs.map (⟨·⟩)) else none
    let (prove?, pf?) ← parseInvProve (tail.getArg 3)
    let valClauses? ← if hasHoldsIn then some <$> lowerCompExprs .val rawClauses
      else if using?.isSome || prove?.isSome || rawClauses.isEmpty then pure none else try some <$> lowerCompExprs .val rawClauses catch _ => pure none
    let autoView ← match valClauses? with
      | some vc => if !hasHoldsIn && !vc.any (fun c => spec.scopeNames.any (mentionsIdent c.raw)) then vc.allM (isViewPred spec.msgId) else pure false
      | none => pure false
    if (hasHoldsIn || autoView) != wantView then return statePreds
    let invId := resolveInvIdent invStx spec.t.getId
    if hasHoldsIn || autoView then
      if prove?.isSome then throwErrorAt (tail.getArg 3) "per-action `prove:` applies to state invariants, not `view` styling invariants"
      withRef invStx <| elabViewInlineInv spec invStx invId rawClauses (← valClauses?.getDM (lowerCompExprs .val rawClauses)) assume? pf?
      return statePreds
    let clauses ← lowerCompExprs .propInv rawClauses
    let (pred, cmds) ← withRef invStx <| Lang.runPQ (mkStateInlineInvCmdsPure spec invId clauses using? prove? pf?)
    withRef invStx <| Lang.foldlCmd cmds () fun _ c => elabIsolatedTheorem c (some invStx) s!"invariant `{invId.getId}` on component `{spec.t.getId}`"
    return statePreds.push (pred, if !spec.hasProps && spec.mountable then some invId else none)

private def lowerCompExRecOrExpr (node : Syntax) (validFields : Array Name) (kindLabel : String)
    (compId : Name) (tyId : Ident) (base? : Option Ident := none) : CommandElabM Term := do
  if node.getKind != `Qed.compExRecord then
    let v ← lowerCompExpr .val node; return ← Lang.runPQ `(($v : $tyId))
  let pairs ← Lang.mapCmd (node.getArg 1).getSepArgs fun item => do
    let fid : Ident := ⟨item.getArg 0⟩; let fn := fid.getId.eraseMacroScopes
    unless validFields.contains fn do
      throwErrorAt fid s!"unknown {kindLabel} `{fn}` on component `{compId}` (valid: {String.intercalate ", " (validFields.toList.map toString)})"
    return (mkIdentFrom fid fn, ← lowerCompExpr .val (item.getArg 2))
  let (fIds, fVals) := (pairs.map (·.1), pairs.map (·.2))
  Lang.runPQ <| match base? with
    | some b => `(({ $b with $[$fIds:ident := $fVals:term],* } : $tyId))
    | none   => `(({ $[$fIds:ident := $fVals:term],* } : $tyId))

@[noinline] private def lowerExampleRpcStep (spec : ComponentSpec) (st : Syntax) : CommandElabM Term := do
  if st.getKind != `Qed.compExOnReply then
    let v ← lowerCompExpr .val st; return ← Lang.runPQ `(Qed.TraceStep.msg ($v : $(spec.msgId)))
  let rpcId : Ident := ⟨st.getArg 1⟩
  let some (srvInfo, mInfo) := lookupServerMethod? (← getEnv) (← getCurrNamespace) (← getScope).openDecls rpcId.getId
    | throwErrorAt rpcId s!"unknown server RPC `{rpcId.getId}` in `on {rpcId.getId} => ...`"
  let urlLit := Syntax.mkStrLit s!"/_qed/rpc/{srvInfo.shortName}/{mInfo.name}"
  let rNode := st.getArg 3; let rk := rNode.getKind
  if rk == `Qed.compExReplyErr then
    let msgT ← lowerCompExpr .val (rNode.getArg 2); return ← Lang.runPQ `(Qed.TraceStep.rpcReply $urlLit (Except.error $msgT))
  let some (errTy?, payTy) ← extractRpcOutcomeTys? mInfo false false true | throwError s!"internal: unexpected RPC outcome type for `{mInfo.name}`"
  if rk == `Qed.compExReplyOk then
    let valT ← lowerCompExpr .val (rNode.getArg 2)
    return ← Lang.runPQ do match errTy? with
      | none     => `(Qed.TraceStep.rpcReply $urlLit (Except.ok (Qed.Proto.encode ($valT : $payTy))))
      | some eTy => `(Qed.TraceStep.rpcReply $urlLit (Except.ok (Qed.Proto.encode (Except.ok ($valT : $payTy) : Except (Qed.RpcDomainError $eTy) $payTy))))
  let some eTy := errTy? | throwErrorAt rNode s!"RPC `{rpcId.getId}` has no domain error tags; use `error(\"...\")` for transport errors"
  let tagId : Ident := ⟨rNode.getArg 3⟩
  let msgT ← if (rNode.getArg 4).getNumArgs == 2 then lowerCompExpr .val ((rNode.getArg 4).getArg 1) else Lang.runPQ `("")
  let tagDot := Syntax.node (.fromRef tagId) ``Lean.Parser.Term.dotIdent #[Syntax.atom (.fromRef tagId) ".", tagId.raw]
  Lang.runPQ `(Qed.TraceStep.rpcReply $urlLit (Except.ok (Qed.Proto.encode (Except.error ({ tag := $(⟨tagDot⟩), message := $msgT } : Qed.RpcDomainError $eTy) : Except (Qed.RpcDomainError $eTy) $payTy))))

@[noinline] private def mkCompExampleCmdPure (spec : ComponentSpec) (thmId : Ident) (parsedParams : Array (Ident × Term))
    (whereTerms : Array (Syntax × Term)) (propsTerm? : Option Term) (initTerm goalTerm : Term) (emitsRaw : Array Term)
    (hasRpcReplies : Bool) (stepTerms : Array Term) (lbl : StrLit) (manualTac? : Option (TSyntax `Lean.Parser.Tactic.tacticSeq)) : PureQuotM CmdStx := do
  let paramNames := parsedParams.map (·.1.getId.eraseMacroScopes)
  let paramBinders ← Lang.mapPQ parsedParams fun (pId, pTy) => `(bracketedBinder| ($pId:ident : $pTy:term))
  let whereBinders ← Lang.mapIdxPQ whereTerms fun (wStx, wT) idx => `(bracketedBinder| ($(mkIdentFrom wStx (Name.mkSimple s!"_hWhere{idx}")):ident : $wT:term))
  let predBody0 ← bindMentionedFieldsPure spec (mentionsIdent goalTerm.raw) goalTerm (exclude := paramNames.contains)
  let pred ← `(fun (s : $(spec.stateId)) => $(← match propsTerm? with | some pt => `(let p : $(spec.propsId) := $pt; $predBody0) | none => pure predBody0))
  let emitsTerms ← Lang.mapPQ emitsRaw fun evVal => do
    let ev0 ← bindMentionedFieldsPure spec (mentionsIdent evVal.raw) evVal (exclude := fun nm => paramNames.contains nm || spec.fieldNames.contains nm)
    let evBound ← Lang.foldrPQ spec.binds ev0 fun bd acc =>
      let sn := bindSetName bd.id.getId
      if mentionsIdent acc.raw sn then `(let $(mkIdent sn):ident := $(spec.outCtor sn); $acc) else pure acc
    let evFinal ← match propsTerm? with | some pt => `(let p : $(spec.propsId) := $pt; $evBound) | none => pure evBound
    `(($evFinal : $(spec.id `Out)))
  let updTerm ← match propsTerm? with | some pt => `(($(spec.updateId) $pt)) | none => pure spec.updateId
  let allBinders := paramBinders ++ whereBinders
  let pf ← match manualTac? with
    | some tacSeq => `(by qedWithFreshHeartbeats $tacSeq)
    | none        => `(by qedDischargeReachable $updTerm $initTerm $thmId $lbl)
  let mkEmitsConj : PureQuotM Term := do
    Qed.mkConjBody (← Lang.mapPQ emitsTerms fun evT => `($evT ∈ _tr.2)) (ascribeProp := false)
  let (propT, proofT) ← if hasRpcReplies then
      let stepsTerm ← `(([$[$stepTerms:term],*] : List (Qed.TraceStep $(spec.msgId))))
      if emitsTerms.isEmpty then pure (← `(Qed.optSat (Qed.runTraceAsync $updTerm $initTerm $stepsTerm) ($pred)), pf)
      else pure (← `(Qed.optSat (Qed.runTraceAsyncEmits $updTerm $initTerm $stepsTerm) (fun _tr => ($pred) _tr.1 ∧ $(← mkEmitsConj))), pf)
    else
      let traceTerm ← `(([$[$stepTerms:term],*] : List $(spec.msgId)))
      if emitsTerms.isEmpty then pure (← `(Qed.Reachable $updTerm $initTerm ($pred)), ← `(Qed.reachable_of_trace $updTerm $initTerm ($pred) $traceTerm $pf))
      else pure (← `(let _tr := Qed.runTraceEmits $updTerm $initTerm $traceTerm; ($pred) _tr.1 ∧ $(← mkEmitsConj)), pf)
  `(command| set_option linter.unusedVariables false in theorem $thmId:ident $[$allBinders:bracketedBinder]* : $propT := $proofT)

@[noinline] private def elabCompExampleClause (spec : ComponentSpec) (cl : Syntax) : CommandElabM Unit := do
  let nameIdent : Ident := ⟨cl.getArg 1⟩; let thmId := mkIdentFrom nameIdent (spec.t.getId ++ nameIdent.getId.eraseMacroScopes)
  let parsedParams ← parseParamList (cl.getArg 2)
  Lang.foldlCmd parsedParams () fun _ (pId, _) => do
    let pName := pId.getId.eraseMacroScopes
    if spec.scopeNames.contains pName then throwErrorAt pId s!"`example` parameter `{pName}` shadows a field or `let` binding of `{spec.t.getId}`; rename the parameter"
  let whereTerms ← if (cl.getArg 3).getNumArgs == 2 then Lang.mapCmd ((cl.getArg 3).getArg 1).getSepArgs fun w => return (w, ← lowerCompExpr .propInv w) else pure #[]
  let body := cl.getArg 5
  let (propsNode?, stateNode?, rawSteps, rawGoals, rawEmits) ←
    if body.getKind == `Qed.compExInline then
      let optEmits := body.getArg 3
      let ems := if optEmits.getNumArgs == 1 then #[((optEmits.getArg 0).getArg 1)] else #[]
      pure (none, none, (body.getArg 0).getSepArgs, #[body.getArg 2], ems)
    else
      let setWith (lbl : String) (steps : Array Syntax) (slot? : Option Syntax) (it : Syntax) : CommandElabM (Option Syntax) := do
        if !steps.isEmpty then throwErrorAt it s!"`{lbl} = ...` must appear before action steps in `example {nameIdent.getId}`"
        if slot?.isSome then throwErrorAt it s!"duplicate `{lbl}` in `example {nameIdent.getId}`"
        return some (it.getArg 3)
      Lang.foldlCmd (body.getArg 0).getArgs ((none : Option Syntax), (none : Option Syntax), #[], #[], #[]) fun (p?, s?, steps, goals, ems) it => do
        match it.getKind with
        | `Qed.compExWithProps   => return (← setWith "with props" steps p? it, s?, steps, goals, ems)
        | `Qed.compExWithState   => return (p?, ← setWith "with state" steps s? it, steps, goals, ems)
        | `Qed.compExExpect      =>
            if (it.getArg 1).getNumArgs == 1 then return (p?, s?, steps, goals, ems.push (it.getArg 2))
            else return (p?, s?, steps, goals.push (it.getArg 2), ems)
        | `Qed.compExStepItem    => return (p?, s?, steps ++ (it.getArg 0).getSepArgs, goals, ems)
        | _ => throwErrorAt it s!"unexpected item in `example {nameIdent.getId}`"
  if rawSteps.isEmpty then throwErrorAt cl s!"`example {nameIdent.getId}` must include at least one action step"
  if rawGoals.isEmpty && rawEmits.isEmpty then throwErrorAt cl s!"`example {nameIdent.getId}` must include at least one `expect` assertion"
  let propsTerm? : Option Term ← match propsNode? with
    | some pNode =>
        unless spec.hasProps do throwErrorAt pNode s!"`with props` cannot be used on component `{spec.t.getId}` which has no `prop` or `bind` fields"
        some <$> lowerCompExRecOrExpr pNode (spec.props.map (·.id.getId.eraseMacroScopes)) "prop" spec.t.getId spec.propsId
    | none =>
        if spec.hasProps then
          let reqProps := spec.props.filter (·.def?.isNone)
          if reqProps.isEmpty then some <$> Lang.runPQ `(({} : $(spec.propsId)))
          else throwErrorAt cl s!"`example {nameIdent.getId}` on prop-bearing component `{spec.t.getId}` requires `with props = \{ ... }` for required prop(s): {String.intercalate ", " (reqProps.toList.map (·.id.getId.toString))}"
        else pure none
  let initTerm : Term ← match stateNode? with
    | some sNode =>
        lowerCompExRecOrExpr sNode (spec.states.map (·.id.getId.eraseMacroScopes)) "state field" spec.t.getId spec.stateId (if spec.mountable then some spec.initId else none)
    | none =>
        unless spec.mountable do throwErrorAt cl s!"`example {nameIdent.getId}` on non-mountable component `{spec.t.getId}` requires `with state = \{ ... }` to specify initial state"
        pure spec.initId
  let hasRpcReplies := rawSteps.any (·.getKind == `Qed.compExOnReply)
  if hasRpcReplies && !spec.hasEffects then throwErrorAt cl s!"`on ... => ...` in `example {nameIdent.getId}` requires component `{spec.t.getId}` to have `await` / async effects"
  let stepTerms ← if hasRpcReplies then Lang.mapCmd rawSteps (lowerExampleRpcStep spec) else lowerCompExprs .val rawSteps
  let goalTerm : Term ← if rawGoals.isEmpty then pure (mkCIdent ``True) else do
    let gs ← Lang.mapCmd rawGoals (lowerCompExpr .propInv)
    Lang.runPQ (Qed.mkConjBody gs (ascribeProp := false))
  if !rawEmits.isEmpty && spec.outTy?.isNone then
    throwErrorAt rawEmits[0]! s!"`emits` requires component `{spec.t.getId}` to declare at least one `event` or `bind`"
  let emitsRaw ← Lang.mapCmd rawEmits (lowerCompExpr .val)
  let lblStr := String.intercalate " and " (rawGoals.toList.map stxSnippet |>.filter (!·.isEmpty))
  let lbl := Syntax.mkStrLit (if lblStr.isEmpty then "target" else lblStr)
  let manualTac? := parseOptTacSeq (cl.getArg 6)
  let exCmd ← withRef cl <| Lang.runPQ (mkCompExampleCmdPure spec thmId parsedParams whereTerms propsTerm? initTerm goalTerm emitsRaw hasRpcReplies stepTerms lbl manualTac?)
  elabIsolatedTheorem exCmd (some nameIdent.raw) s!"example `{nameIdent.getId}` on component `{spec.t.getId}`"

@[noinline] def elabCompReachableAndWitnesses (spec : ComponentSpec) : CommandElabM Unit :=
  Lang.foldlCmd spec.invariants () fun _ cl => if cl.getKind == ``compExampleClause then withRef cl (elabCompExampleClause spec cl) else pure ()

end CompElab
end Qed

end
