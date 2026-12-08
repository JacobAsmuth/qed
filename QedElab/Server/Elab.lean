module
public import QedElab.Server.FnElab
public import QedElab.Server.Invariant
public import Qed.Server.Eval
public import QedElab.Invariant.State
public import Qed.Runtime.Cmd
public import Qed.Resource.Basic
public import Qed.Ssr
public import QedElab.Component.Syntax

public section

namespace Qed.Server
open Qed.Lang

private structure ParsedChanHeader where
  (chIdent : Lean.Ident) (chName : Lean.Name) (chStr : String)
  (pIdents : Array Lean.Ident) (pTyTerms : Array Lean.Term) (paramNames : Array String) (paramTypeConsts : Array Lean.Name)
  (evTyTerm : Lean.Term) (reqs : LoweredRequires) (reqExprs : Array Lean.Syntax := #[]) (ensId? : Option Lean.Ident) (ensConst? : Option Lean.Name) (recPolicy : Qed.Reconnect)
  (onJoin? : Option (Option Lean.Syntax × Array Lean.Syntax))
  (onSend? : Option (Array Lean.Syntax × Array Lean.Syntax × Array Lean.Syntax))
  (onLeave? : Option (Array Lean.Syntax))
  (project? : Option (Lean.Ident × Lean.Term × Lean.Ident) := none) (sig : SrvChanSig)

private structure ParsedSrvEffContract where
  (ref : Lean.Syntax) (guards ensPreds : Array Lean.Syntax := #[]) (effTags : Array Lean.Name := #[])
  (fails? : Option (Option Nat) := none) (tac? : Option (Lean.TSyntax ``Lean.Parser.Tactic.tacticSeq) := none)

private structure ParsedSrvBlind where
  (ref : Lean.Syntax) (guards targets : Array Lean.Syntax := #[]) (tac? : Option (Lean.TSyntax ``Lean.Parser.Tactic.tacticSeq) := none)

private structure ParsedSrvContracts where
  (requires topEnsures : Array Lean.Syntax := #[]) (topEnsTac? : Option (Lean.TSyntax ``Lean.Parser.Tactic.tacticSeq) := none) (topEnsRef? : Option Lean.Syntax := none)
  (effSpecs : Array ParsedSrvEffContract := #[]) (blinds : Array ParsedSrvBlind := #[])

private def ParsedSrvContracts.allStx (cs : ParsedSrvContracts) : Array Lean.Syntax :=
  cs.requires ++ cs.topEnsures ++ cs.effSpecs.flatMap (fun ec => ec.guards ++ ec.ensPreds) ++ cs.blinds.flatMap (fun bl => bl.guards ++ bl.targets)

private structure SrvExCtx where
  (c : SrvElabCtx) (isService : Bool) (serviceMethods : Array ServiceMethodInfo)
  (rpcWireMap : Std.HashMap String (Lean.Term × Lean.Term × Option Lean.Ident × Lean.Term)) (jobMap : Std.HashMap String (Bool × Nat)) (stateTy : Lean.Term) (exNm : Lean.Name)

section ServerFullElab
open Lean Elab Command

@[noinline] private def withSrvNoInfo {α : Type} (k : SrvElabM α) : SrvElabM α :=
  fun ctx => Elab.withEnableInfoTree false (k ctx)

/-! ## WebSocket `channel` Header & Body Elaborators -/

@[noinline] private def elabChanProject (chIdent : Ident) (chStr : String) (pIdents : Array Ident) (pTyTerms : Array Term)
    (paramNames : Array String) (evTyTerm : Term) (reqs : LoweredRequires) (ensId? : Option Ident)
    (rawParamStx : Syntax) (optRet? : Option Syntax) (projContracts projStmts : Array Syntax) : SrvElabM (Option (Ident × Term × Ident)) := do
  let c ← read
  let (rIds, rTys, _) ← parseSrvParams s!"`channel {chStr}.project`" "`project` parameter" #[rawParamStx] (reserved := #["result"]) (extraShadow := paramNames)
  let (rawId, rawTyTerm, projFnId, ctxTy) := (rIds[0]!, rTys[0]!, c.fnSubId chIdent "_project", mkCIdent ``Qed.Server.RequestCtx)
  let projRetTy ← match optRet? with | some rt => pure (← liftSrvMacro (lowerSrvType rt false s!"return type of `channel {chStr}.project`")).term | none => pure evTyTerm
  let bodyTerm ← liftM <| Qed.lowerPureFnStmts s!"channel {chStr}.project" projStmts.toList
  elabSrvPure do noUnusedVarsPure (← `(command| def $projFnId ($(c.ctxId):ident : $ctxTy) $[($pIdents:ident : $pTyTerms:term)]* ($rawId:ident : $rawTyTerm) : $evTyTerm := ($bodyTerm : $projRetTy)))
  if (← hasSrvErrors) then return none
  let (allPIds, allPTys, preHyps) := (#[c.ctxId] ++ pIdents ++ #[rawId], #[ctxTy] ++ pTyTerms ++ #[rawTyTerm], reqs.reqHypIds.zip reqs.reqPropTerms)
  liftM <| Qed.elabPureFnContracts projFnId projFnId allPIds allPTys evTyTerm projContracts preHyps
  if let some eid := ensId? then
    let chEnsThmId := c.fnSubId chIdent "_project_channel_ensures"
    elabSrvPure do
      let (ensApp, callT, reqBs) := (← mkAppTerms eid (pIdents.map (⟨·.raw⟩)), ← mkAppTerms projFnId (allPIds.map (⟨·.raw⟩)), ← mkTypedBindersPure reqs.reqHypIds reqs.reqPropTerms)
      noUnusedVarsPure (← `(command| theorem $chEnsThmId ($(c.ctxId):ident : $ctxTy) $[($pIdents:ident : $pTyTerms:term)]* ($rawId:ident : $rawTyTerm) $[$reqBs:bracketedBinder]* : $ensApp ($callT) := by qedProveFnEnsures $projFnId $chEnsThmId))
  return if ← hasSrvErrors then none else some (rawId, rawTyTerm, projFnId)

private structure ChanSubAcc where
  (reqExprs ensExprs : Array Syntax := #[]) (recPolicy? : Option Qed.Reconnect := none)
  (onJoin? : Option (Option Syntax × Array Syntax) := none) (onSend? : Option (Array Syntax × Array Syntax × Array Syntax) := none)
  (onLeave? : Option (Array Syntax) := none) (rawProject? : Option (Syntax × Option Syntax × Array Syntax × Array Syntax) := none)

@[noinline] private def elabServerChannelHeader (existingChanNames : Array String) (chStx : Syntax) : SrvElabM (Option ParsedChanHeader) := do
  let c ← read; let chIdent : Ident := ⟨chStx.getArg 1⟩; let (chName, chStr) := (chIdent.getId, chIdent.getId.toString)
  if existingChanNames.contains chStr then srvErrAt chIdent s!"duplicate `channel {chStr}` in `server {c.srvName}`"
  let (pIdents, pTyTerms, paramNames) ← parseSrvParams s!"`channel {chStr}`" "channel parameter" (chStx.getArg 3).getSepArgs (reserved := #["event"])
  let evTyTerm := (← liftSrvMacro (lowerSrvType (chStx.getArg 6) false s!"event type of `channel {chStr}`")).term
  let acc ← foldlSrv (if (chStx.getArg 7).getNumArgs == 2 then ((chStx.getArg 7).getArg 1).getArgs else #[]) ({} : ChanSubAcc) fun acc sub => do
    let optArg (n : Nat) := let a := sub.getArg n; if a.getNumArgs == 2 then some (a.getArg 1) else none
    match sub.getKind with
    | ``srvRequiresLine => return { acc with reqExprs := acc.reqExprs ++ (sub.getArg 1).getSepArgs }
    | ``srvEnsuresLine  => return { acc with ensExprs := acc.ensExprs ++ (sub.getArg 1).getSepArgs }
    | ``srvChanReconnectClause => return { acc with recPolicy? := ← setOptOnce acc.recPolicy? sub s!"`reconnect` clause in `channel {chStr}`" (liftSrvMacro (Qed.parseReconnectExpr (sub.getArg 1))) }
    | ``srvChanOnJoinClause => return { acc with onJoin? := ← setOptOnce acc.onJoin? sub s!"`onJoin` in `channel {chStr}`" (pure (optArg 1, suiteStmts (sub.getArg 3))) }
    | ``srvChanOnSendClause => return { acc with onSend? := ← setOptOnce acc.onSend? sub s!"`onSend` in `channel {chStr}`" (pure ((sub.getArg 2).getSepArgs, (sub.getArg 5).getArgs.flatMap fun rl => (rl.getArg 1).getSepArgs, suiteStmts (sub.getArg 6))) }
    | ``srvChanOnLeaveClause => return { acc with onLeave? := ← setOptOnce acc.onLeave? sub s!"`onLeave` in `channel {chStr}`" (pure (suiteStmts (sub.getArg 2))) }
    | ``srvChanProjectClause => return { acc with rawProject? := ← setOptOnce acc.rawProject? sub s!"`project` in `channel {chStr}`" (pure (sub.getArg 2, optArg 4, (sub.getArg 6).getArgs, (sub.getArg 7).getArgs)) }
    | _ => srvErrAt sub s!"unexpected clause in `channel {chStr}`"
  let paramTypeConsts ← liftM <| elabParamTypeAbbrevs chIdent c.srvName c.fullSrvName chName "_Param_" pTyTerms
  let reqs ← elabRequiresClauses chIdent chName chStr "_hChReq" "_req" paramNames paramNames pIdents pTyTerms acc.reqExprs
  let some ensRes? ← elabEnsuresAbbrev chIdent chStr `event paramNames pIdents pTyTerms evTyTerm acc.ensExprs | return none
  let (ensId?, ensConst?) := (ensRes?.map (·.1), ensRes?.map (·.2.1))
  let projectInfo? ← match acc.rawProject? with
    | none => pure none | some (rp, oR, pC, pS) => match ← elabChanProject chIdent chStr pIdents pTyTerms paramNames evTyTerm reqs ensId? rp oR pC pS with | some p => pure (some p) | none => return none
  let (mkEmitId, (emitPayloadTy, needEmitEns)) := (c.fnSubId chIdent "_mkEmit", match projectInfo? with | some (_, rawTy, _) => (rawTy, false) | none => (evTyTerm, ensId?.isSome))
  elabSrvPureCmds do
    let (evVar, paramTupleVal) := (mkIdent `_ev, ← buildTupleVal (pIdents.map (⟨·.raw⟩)))
    let extraBs ← match ensId?, needEmitEns with
      | some eid, true => pure #[← `(bracketedBinder| (_hEns : $(← mkAppTerms eid ((pIdents.push evVar).map (⟨·.raw⟩)))))] | _, _ => pure #[]
    return #[← `(command| abbrev $(c.fnSubId chIdent "_Event") : Type := $evTyTerm),
      ← noUnusedVarsPure (← `(command| @[inline] def $mkEmitId $[($pIdents:ident : $pTyTerms:term)]* ($evVar:ident : $emitPayloadTy) $[$extraBs:bracketedBinder]* : Qed.Server.WsEmit :=
        { topic := Qed.wsTopicKey $(Syntax.mkStrLit chStr) $paramTupleVal, payload := Qed.Proto.encode $evVar }))]
  if (← hasSrvErrors) then return none
  return some { chIdent, chName, chStr, pIdents, pTyTerms, paramNames, paramTypeConsts, evTyTerm, reqs, reqExprs := acc.reqExprs, ensId?, ensConst?,
                recPolicy := acc.recPolicy?.getD .defaultPolicy, onJoin? := acc.onJoin?, onSend? := acc.onSend?, onLeave? := acc.onLeave?,
                project? := projectInfo?, sig := { name := chStr, mkEmitId, paramCount := pIdents.size, hasEnsures := needEmitEns } }

@[noinline] private def mkChanWsClientSpecPure (c : SrvElabCtx) (hdr : ParsedChanHeader) (hasJoinSnapshot hasSend : Bool)
    (joinTyTerm : Term) (spIdents : Array Ident) (spTyTerms : Array Term) (wsPathStr : String) : PureQuotM WsClientSpec := do
  let (pIdents, pTyTerms, chLit, paramTupleVal) := (hdr.pIdents, hdr.pTyTerms, Syntax.mkStrLit hdr.chStr, ← buildTupleVal (hdr.pIdents.map (⟨·.raw⟩)))
  let wireEvTy ← match hdr.ensId? with | some eid => `(Qed.Ensured $(hdr.evTyTerm) ($(← mkAppTerms eid (pIdents.map (⟨·.raw⟩))))) | none => pure hdr.evTyTerm
  let (slotId, recId, onJoinId, onMsgId, onStatusId) := (mkIdent `slot, mkIdent `rec, mkIdent `onJoin, mkIdent `onMsg, mkIdent `onStatus)
  let mkProtoCb (ty : Term) (onOk : Ident) := mkWsDecodeCb onOk onStatusId fun bs => `(Qed.Proto.decode (α := $ty) $bs)
  let onJoinDec ← if hasJoinSnapshot then mkProtoCb joinTyTerm onJoinId else `(fun _ => $onJoinId ())
  let sendSpec? ← if hasSend then pure (some (spIdents, spTyTerms, ← `(Qed.Cmd.wsMuxSend $slotId (Qed.Proto.encode $(← buildTupleVal (spIdents.map (⟨·.raw⟩))))))) else pure none
  return { refIdent := hdr.chIdent, ownerName := c.srvName, chName := hdr.chName, pIdents, pTyTerms, joinAbbrev? := some joinTyTerm, joinCbTy := joinTyTerm, wireEvTy,
           keyBody := ← `(Qed.wsTopicKey $chLit $paramTupleVal),
           subBody := ← `(Qed.Cmd.wsMuxSub $slotId $(Syntax.mkStrLit wsPathStr) $chLit (Qed.Proto.encode $paramTupleVal) $recId $onJoinDec $(← mkProtoCb wireEvTy onMsgId) $onStatusId),
           unsubBody := ← `(Qed.Cmd.wsMuxUnsub $slotId), sendSpec? }

@[noinline] private def wrapWithBeforePure (beforeRun? : Option Term) (body : Term) : PureQuotM Term :=
  match beforeRun? with | none => pure body | some br => `($br >>= fun | Except.error _beforeErr => Pure.pure (Except.error _beforeErr) | Except.ok () => $body)

/-! ## Shared Contract Parser, Extra Contracts & Unified Callable Pipeline -/

private structure ContractGrpAcc where
  (acc : ParsedSrvContracts) (ref? : Option Syntax := none) (tags : Array Name := #[])
  (ens : Array Syntax := #[]) (fails? : Option (Option Nat) := none) (tac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) := none)

private def ContractGrpAcc.flush (g : ContractGrpAcc) (guards : Array Syntax) : ContractGrpAcc :=
  if g.tags.isEmpty && g.ens.isEmpty && g.fails?.isNone then g
  else { acc := { g.acc with effSpecs := g.acc.effSpecs.push { ref := g.ref?.getD Syntax.missing, guards, effTags := g.tags, ensPreds := g.ens, fails? := g.fails?, tac? := g.tac? } } }

@[noinline] private def collectSrvContracts (kindLabel : String) (guards clauses : Array Syntax) (acc0 : ParsedSrvContracts) (fuel : Nat := 64) : CommandElabM ParsedSrvContracts :=
  match fuel with
  | 0 => errAt (clauses[0]?.getD Syntax.missing) s!"nested contract `if` depth limit exceeded in {kindLabel}"
  | fuel + 1 => do
      let gFinal ← foldlCmd clauses ({ acc := acc0 } : ContractGrpAcc) fun g cl => do
        let ref? := g.ref?.orElse fun _ => some cl
        match cl.getKind with
        | ``srvRequiresLine =>
            unless guards.isEmpty do errAt cl s!"`requires` must appear at the top level of {kindLabel}"
            return { g with acc := { g.acc with requires := g.acc.requires ++ (cl.getArg 1).getSepArgs } }
        | ``srvEnsuresLine =>
            let (ps, t?) := ((cl.getArg 1).getSepArgs, Qed.parseOptTacSeq (cl.getArg 2))
            if guards.isEmpty then
              if t?.isSome && g.acc.topEnsTac?.isSome then errAt cl s!"at most one `prove:` block is allowed per {kindLabel}"
              return { g with acc := { g.acc with topEnsures := g.acc.topEnsures ++ ps, topEnsTac? := g.acc.topEnsTac?.orElse fun _ => t?, topEnsRef? := g.acc.topEnsRef?.orElse fun _ => some cl } }
            return { g with ref?, ens := g.ens ++ ps, tac? := g.tac?.orElse fun _ => t? }
        | ``srvEnsuresFailsLine =>
            let cOpt := cl.getArg 1
            return { g with ref?, fails? := some (if cOpt.getNumArgs == 1 then some (⟨cOpt.getArg 0⟩ : TSyntax `num).getNat else none), tac? := g.tac?.orElse fun _ => Qed.parseOptTacSeq (cl.getArg 2) }
        | ``srvEffectLine =>
            let tags := (cl.getArg 0).getSepArgs.foldl (init := g.tags) fun ts tag => pushUnique ts (tag.getArg 0).getId.eraseMacroScopes
            return { g with ref?, tags, tac? := g.tac?.orElse fun _ => Qed.parseOptTacSeq (cl.getArg 1) }
        | ``srvBlindToLine => return { g with acc := { g.acc with blinds := g.acc.blinds.push { ref := cl, guards, targets := (cl.getArg 1).getSepArgs, tac? := Qed.parseOptTacSeq (cl.getArg 2) } } }
        | `Qed.Server.srvCIIf => return { acc := ← collectSrvContracts kindLabel (guards ++ (cl.getArg 1).getSepArgs) (cl.getArg 3).getArgs (g.flush guards).acc fuel }
        | _ => errAt cl s!"unexpected contract clause in {kindLabel}"
      return (gFinal.flush guards).acc

private structure EffContractCtx where
  (fnIdent targetId : Ident) (thmBaseLeaf : Name) (fnStr : String)
  (isMonadic isFallible hasState : Bool) (isStepPair hasEmit : Bool := false) (defer : Bool := true)
  (paramIds binderIds : Array Ident) (binderTys : Array Term)
  (callT payloadTerm errTyTerm : Term) (innerOpt? : Option Term) (unfoldIds : Array Ident := #[])

private def effTagField? : Name → Option Name
  | `noHttp => some `isHttp | `noDecrypt => some `isDecrypt | `noCrypto => some `isCrypto
  | `noDbWrite => some `isDbWrite | `noProc => some `isProc | `noFs => some `isFs | _ => none

@[noinline] private def mkGuardBindersPure (guardTerms : Array Term) : PureQuotM (Array (TSyntax `Lean.Parser.Term.bracketedBinder)) :=
  mapIdxPQ guardTerms fun g i => `(bracketedBinder| ($(mkIdent (Name.mkSimple s!"_hIf_{i}")):ident : $g))

@[noinline] private def mkEffPostBodyPure (outVar : Ident) (x : EffContractCtx) (ensTms : Array Term) (fails? : Option (Option Nat)) : PureQuotM (Bool × Term) := do
  let mut parts : Array Term := #[]
  if !ensTms.isEmpty then
    let resId := mkIdent `result; let pLam ← `(fun ($resId:ident : $(x.innerOpt?.getD x.payloadTerm)) => $(← Qed.mkConjBody ensTms (ascribeProp := false)))
    parts := parts.push (← if !x.isFallible then (if x.innerOpt?.isSome then `(∀ _r, $outVar = Option.some _r → $pLam _r) else `($pLam $outVar))
      else mkAppC (if x.innerOpt?.isSome then ``Qed.Server.srvEnsPostOpt else ``Qed.Server.srvEnsPost) #[pLam, outVar])
  if let some code? := fails? then
    parts := parts.push (← match code? with | none => mkAppC ``Qed.Server.srvEnsFails #[outVar] | some code => mkAppC ``Qed.Server.srvEnsFailsCode #[Syntax.mkNumLit (toString code), outVar])
  return (parts.isEmpty, ← if parts.isEmpty then pure (mkCIdent ``True : Term) else Qed.mkConjBody parts (ascribeProp := false))

@[noinline] private def mkEffContractCmdPure (c : SrvElabCtx) (x : EffContractCtx) (ec : ParsedSrvEffContract) (idx : Nat)
    (guardTms ensTms : Array Term) : PureQuotM (TSyntax `command) := do
  let (bBs, guardBs, effVar, outVar, fnLit) := (← mkTypedBindersPure x.binderIds x.binderTys, ← mkGuardBindersPure guardTms, mkIdent `_eff, mkIdent `_srvOut, Syntax.mkStrLit x.fnStr)
  let effPred ← if ec.effTags.isEmpty then pure (mkCIdent ``True : Term) else Qed.mkConjBody (← mapPQ ec.effTags fun tn => `(($effVar:ident).$(mkIdent (effTagField? tn |>.getD `isHttp)) = false)) (ascribeProp := false)
  let (noPost, postBody) ← mkEffPostBodyPure outVar x ensTms ec.fails?
  let lblStr := String.intercalate ", " (ec.effTags.map (·.toString) ++ (if ensTms.isEmpty then #[] else #["ensures"]) ++ (match ec.fails? with | some none => #["ensuresFails"] | some (some code) => #[s!"ensuresFails {code}"] | none => #[])).toList
  let (thmId, retTy) := (c.subId (x.thmBaseLeaf.appendAfter s!"_contract_{idx + 1}") x.fnIdent, ← if x.isFallible then mkAppC ``Except #[x.errTyTerm, x.payloadTerm] else pure x.payloadTerm)
  if x.isMonadic then
    let allUnfolds := x.unfoldIds ++ c.statefulHelperIds
    let tac ← match ec.tac? with
      | some ts => `(Lean.Parser.Tactic.tacticSeq| qedSrvPrepEffSpec $(x.targetId) [$[$allUnfolds],*]; first | done | ($ts))
      | none    => `(Lean.Parser.Tactic.tacticSeq| qedSrvProveEffSpec $(x.targetId) [$[$allUnfolds],*] $fnLit $(Syntax.mkStrLit lblStr))
    let (sigId, invId) := (mkIdent `_σ, mkIdent `_Inv)
    let (leadBs, invT, stT) ← if x.hasState then pure (#[], (c.stateInvId : Term), (c.stateId : Term))
      else pure (#[← `(bracketedBinder| {$sigId:ident : Type}), ← `(bracketedBinder| {$invId:ident : $sigId → Prop})], (invId : Term), (sigId : Term))
    let goal ← mkAppC ``Qed.Server.ProgEffSpec #[invT, mkCIdent ``True, ← `(fun _ _ => True), ← `(fun ($effVar:ident : Qed.Server.ServerEffect) => $effPred),
      ← `(fun ($outVar:ident : $retTy) => $postBody), ← mkAscribePure x.callT (← mkAppC ``Qed.Server.ThreadProg #[stT, ← `(_)])]
    mkSrvThmPure thmId (leadBs ++ bBs ++ guardBs) goal tac true
  else if noPost then noUnusedVarsPure (← `(command| theorem $thmId $[$bBs:bracketedBinder]* $[$guardBs:bracketedBinder]* : True := True.intro))
  else
    let targetOut ← if x.isStepPair then (if x.hasEmit then `(($(x.callT)).2.1) else `(($(x.callT)).2)) else pure x.callT
    let tac ← mkEnsProofTacPure none (#[x.targetId] ++ x.unfoldIds ++ (if x.hasState then #[c.stateInvId] else #[])) fnLit lblStr ec.tac?
    let (preBs, postBs) ← if x.isStepPair then let s0Id := mkIdent `_s0; pure (#[← `(bracketedBinder| ($s0Id:ident : $(c.stateId)))], #[← `(bracketedBinder| (_hInv : $(c.stateInvId) $s0Id))]) else pure (#[], #[])
    mkSrvThmPure thmId (preBs ++ bBs ++ postBs ++ guardBs) (← mkLetBindTerm outVar.raw (some retTy) targetOut postBody) tac true

@[noinline] private def elabSrvExtraContracts (x : EffContractCtx) (contracts : ParsedSrvContracts) : SrvElabM Unit := withSrvNoInfo do
  let c ← read; let emit (ref : Syntax) (what : String) (cmd : Command) := if x.defer then deferSrvCmd cmd (some ref) what else elabSrvCmdCtx ref what cmd
  let lowerG (s : Syntax) := liftMacroCmd (lowerSimpleQedExpr .propInv s)
  foldlSrv contracts.effSpecs.zipIdx () fun _ (ec, idx) => do
    if let some tn := ec.effTags.find? fun t => (effTagField? t).isNone then srvErrAt ec.ref s!"unknown effect constraint `{tn}`"
    if ec.fails?.isSome && !x.isFallible then srvErrAt ec.ref s!"`ensuresFails` requires a fallible (`T!`) {x.fnStr}"
    let ecRef := if ec.ref.getPos?.isSome then ec.ref else x.fnIdent.raw
    emit ecRef s!"contract in `{x.fnStr}`" (← withRef ecRef <| runSrvPQ (mkEffContractCmdPure c x ec idx (← liftM (mapCmd ec.guards lowerG)) (← liftM (mapCmd ec.ensPreds lowerG))))
  let paramNames := x.paramIds.map (·.getId.eraseMacroScopes)
  foldlSrv contracts.blinds.zipIdx () fun _ (bl, idx) => do
    let thmId := c.subId (x.thmBaseLeaf.appendAfter s!"_blindTo_{idx + 1}") x.fnIdent
    let (guardTms, parsedTgts) ← liftM do return (← mapCmd bl.guards lowerG, ← mapCmd bl.targets (Qed.Verify.Core.parseBlindTarget · (includeGot := false)))
    let (freshVars, lhsArgs, rhsArgs) ← liftM <| Qed.Verify.Core.buildBlindToArgs parsedTgts paramNames x.binderIds x.binderTys (some x.fnStr)
    let sigId := mkIdent `_σ
    let (lhsCall, rhsCall) ← runSrvPQ do
      let mkC (args : Array Term) := if x.isMonadic && !x.hasState then do mkAscribePure (← mkAppTermsPure x.targetId args) (← mkAppC ``Qed.Server.ThreadProg #[sigId, ← `(_)])
        else if x.isStepPair then `($(x.targetId) $(mkIdent `_s0) $args*) else mkAppTermsPure x.targetId args
      return (← mkC lhsArgs, ← mkC rhsArgs)
    let eqProp ← liftM <| Qed.Verify.Core.mkBlindToEqProp freshVars lhsCall rhsCall
    let blRef := if bl.ref.getPos?.isSome then bl.ref else x.fnIdent.raw
    emit blRef s!"`blindTo` in `{x.fnStr}`" (← withRef blRef <| runSrvPQ do
      let proofTac ← match bl.tac? with | some ts => pure ts | none => `(Lean.Parser.Tactic.tacticSeq| qedProveBlindTo $(x.targetId) $thmId $(Syntax.mkStrLit x.fnStr))
      let leadBs ← if x.isMonadic && !x.hasState then pure #[← `(bracketedBinder| {$sigId:ident : Type})]
        else if x.isStepPair then pure #[← `(bracketedBinder| ($(mkIdent `_s0):ident : $(c.stateId)))] else pure #[]
      mkSrvThmPure thmId (leadBs ++ (← mkTypedBindersPure x.binderIds x.binderTys) ++ (← mkGuardBindersPure guardTms)) eqProp proofTac true)

@[noinline] private def mkEnsPostGoalPure (ensId : Ident) (pTerms : Array Term) (outT : Term) (isFallible isOpt : Bool) : PureQuotM Term := do
  let a ← mkAppTermsPure ensId pTerms
  if isFallible then mkAppC (if isOpt then ``Qed.Server.srvEnsPostOpt else ``Qed.Server.srvEnsPost) #[a, outT]
  else if isOpt then `(∀ _r, $outT = Option.some _r → $a _r) else `($a ($outT))

private def mkFnEnsSpec? (ensRes? : Option (Ident × Name × String)) (pTerms : Array Term) (isOpt : Bool)
    (tac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) := none) (ref? : Option Syntax := none) : Option FnEnsSpec :=
  ensRes?.map fun (ensId, _, labelStr) => { ensId, labelStr, tac?, ref?, postFn := fun outT => mkEnsPostGoalPure ensId pTerms outT true isOpt }

@[noinline] private def checkReadOnlyDecl (ref : Ident) (kindLabel fnStr : String) (declaredReadOnly mutatesState dbWrite hasEmit hasCookieOp : Bool) : SrvElabM Unit := do
  if !declaredReadOnly then return
  let reasons := (#[(mutatesState, "mutates server state"), (dbWrite, "performs a database write"), (hasEmit, "emits on a WebSocket channel"), (hasCookieOp, "sets or clears cookies")].filter (·.1)).map (·.2)
  unless reasons.isEmpty do srvErrAt ref s!"`readOnly {kindLabel} {fnStr}` is not read-only: it {String.intercalate ", " reasons.toList}"

private structure CallableOpts where
  (thmBaseLeaf : Name := .anonymous) (errRef? : Option Syntax := none) (missingRetLabel : String := "")
  (isUnit normalizeAtomic isHttpRoute isStreamRoute declaredReadOnly : Bool := false)
  (allowUnwrap hasFallible includeDbs : Bool := true)
  (forceAsync? allowAwait? : Option Bool := none) (innerOpt? domainErrTy? ctxArg? : Option Term := none)
  (locals : Array String := #[]) (paramIds extraBinderIds : Array Ident := #[]) (extraBinderTys extraCallArgs : Array Term := #[])
  (reqs? : Option LoweredRequires := none) (ensSpec? : Option FnEnsSpec := none) (contracts? : Option ParsedSrvContracts := none)
  (roKindLabel : String := "rpc") (txParams : Array (Ident × DatabaseInfo) := #[]) (usedEnvs : Array ParsedEnvDecl := #[])

@[noinline] private def elabSrvCallable (fnIdent : Ident) (fnStr : String) (rawStmts : Array Syntax) (payloadTerm errTyTerm : Term) (o : CallableOpts := {}) : SrvElabM (Option ElabHandlerRes) := do
  let c ← read
  let hasMonRaw ← blockHasMonadicEffectM rawStmts
  let norm := if o.normalizeAtomic && !hasMonRaw && rawStmts.size == 1 && rawStmts[0]!.getKind == ``qedStmtAtomic then suiteStmts rawStmts[0]![2] else rawStmts
  let body := if o.isUnit then ensureUnitReturn fnIdent norm else norm
  if !o.isUnit && !blockAlwaysReturns body then srvErrAt (o.errRef?.getD fnIdent.raw) s!"missing `return` on fallthrough path of {if o.missingRetLabel.isEmpty then s!"`{fnStr}`" else o.missingRetLabel}"
  let isAsync := o.forceAsync?.getD hasMonRaw
  let (locs, bIds, bTys, cArgs) := match o.reqs? with
    | none => (o.locals, o.extraBinderIds, o.extraBinderTys, o.extraCallArgs)
    | some r => (o.locals ++ r.extraLocals, o.extraBinderIds ++ r.allBinderIds, o.extraBinderTys ++ r.allBinderTys, o.extraCallArgs ++ r.allBinderArgs)
  checkBareAuthHint (o.reqs?.bind (·.authBind?)) locs body (o.contracts?.map (·.allStx) |>.getD #[])
  let baseCtx ← mkBaseLowerCtx fnStr locs (o.allowAwait?.getD isAsync) o.allowUnwrap o.hasFallible o.innerOpt? o.domainErrTy? o.isHttpRoute o.isStreamRoute o.includeDbs (txParams := o.txParams)
  let some hRes ← elabServerHandler isAsync fnStr fnIdent bIds bTys cArgs payloadTerm errTyTerm baseCtx body o.ensSpec? o.ctxArg? o.usedEnvs | return none
  checkReadOnlyDecl fnIdent o.roKindLabel fnStr o.declaredReadOnly hRes.mutatesState hRes.dbWrite hRes.hasEmit hRes.hasCookieOp
  if let some cs := o.contracts? then
    let isStepPair := !hRes.isAsync && c.hasState
    let callT ← runSrvPQ do
      let head : Term ← if isStepPair then `($(hRes.targetId) $(mkIdent `_s0)) else pure (hRes.targetId : Term)
      mkAppTermsPure head (hRes.allBinderIds.map (⟨·.raw⟩))
    let ecCtx : EffContractCtx := {
      fnIdent, targetId := hRes.targetId, thmBaseLeaf := if o.thmBaseLeaf == .anonymous then fnIdent.getId else o.thmBaseLeaf, fnStr,
      isMonadic := hRes.isAsync, isFallible := true, hasState := c.hasState, isStepPair, hasEmit := hRes.hasEmit,
      paramIds := o.paramIds, binderIds := hRes.allBinderIds, binderTys := hRes.allBinderTys, callT, payloadTerm, errTyTerm, innerOpt? := o.innerOpt? }
    elabSrvExtraContracts ecCtx cs
  return some hRes

/-! ## Channel Body, RPC, HTTP Route, Job, Before & Auth Hook Elaborators -/

@[noinline] private def mkChanArmsPure (c : SrvElabCtx) (hdr : ParsedChanHeader) (paramTupleTy : Term) (pProjs : Array Term)
    (beforeRun? : Option Term) (joinEnvs : Array ParsedEnvDecl) (joinSpec : Option (ElabHandlerRes × Bool))
    (sendSpec? : Option (Ident × Term × Array Ident × Array Term × LoweredRequires × Array ParsedEnvDecl × ElabHandlerRes))
    (leaveEnvs : Array ParsedEnvDecl) (leaveRes? : Option ElabHandlerRes) : PureQuotM (Array (TSyntax ``Lean.Parser.Term.matchAltExpr) × Option (TSyntax ``Lean.Parser.Term.matchAltExpr)) := do
  let chLit := Syntax.mkStrLit hdr.chStr
  let mkArm (kindStr : String) (bodyInParams : Term) : PureQuotM (TSyntax ``Lean.Parser.Term.matchAltExpr) := do
    `(Lean.Parser.Term.matchAltExpr| | $(Syntax.mkNumLit kindStr):num, $chLit => $(← mkProtoDecodeBindPure (mkIdent `wsParams) (mkIdent `_chParams) paramTupleTy hdr.pIdents pProjs bodyInParams))
  let (emptyFn, okEmpty) := (← `(fun _ => ByteArray.empty), ← mkPureOk (mkCIdent ``ByteArray.empty))
  let joinRun ← match joinSpec with
    | some (hRes, true) => mapHandlerRunPure c hRes (mkCIdent ``Qed.Proto.encode)
    | some (hRes, false) => mapHandlerRunPure c hRes emptyFn
    | none => pure okEmpty
  let joinArm ← mkArm "1" (← wrapWithBeforePure beforeRun? (← wrapWithEnvDeclsPure joinEnvs (← wrapAuthAndReqsPure hdr.reqs joinRun)).1)
  let sendArms ← match sendSpec? with
    | none => pure #[]
    | some (sTupleVar, sendTupleTy, spIds, sProjs, sReqs, sendEnvs, sr) =>
        let sGuarded ← wrapWithBeforePure beforeRun? (← wrapWithEnvDeclsPure sendEnvs (← wrapAuthAndReqsPure hdr.reqs (← wrapReqsPure sReqs.reqPropTerms sReqs.reqHypIds sReqs.reqLabels (← mapHandlerRunPure c sr emptyFn)))).1
        pure #[← mkArm "2" (← mkProtoDecodeBindPure (mkIdent `wsPayload) sTupleVar sendTupleTy spIds sProjs sGuarded)]
  let leaveRun ← match leaveRes? with | some r => mapHandlerRunPure c r emptyFn | none => pure okEmpty
  let leaveArm ← mkArm "3" (← wrapWithEnvDeclsPure leaveEnvs (← wrapAuthAndReqsPure hdr.reqs leaveRun)).1
  let projArm? ← match hdr.project? with
    | none => pure none
    | some (_, rawTyTerm, projFnId) =>
        let (wsPId, wsPayId, chPId, rawVar) := (mkIdent `wsParams, mkIdent `wsPayload, mkIdent `_chParams, mkIdent `_rawVal)
        let sendOut ← `(Qed.Server.WsProjectOut.send (Qed.Proto.encode ($(← mkAppTermsPure projFnId (#[⟨c.ctxId.raw⟩] ++ pProjs ++ #[⟨rawVar.raw⟩])))))
        some <$> if hdr.pIdents.isEmpty then
          `(Lean.Parser.Term.matchAltExpr| | $chLit => match Qed.Proto.decode (α := $rawTyTerm) $wsPayId:ident with | Except.ok $rawVar:ident => $sendOut | _ => Qed.Server.WsProjectOut.drop)
        else
          `(Lean.Parser.Term.matchAltExpr| | $chLit => match Qed.Proto.decode (α := $paramTupleTy) $wsPId:ident, Qed.Proto.decode (α := $rawTyTerm) $wsPayId:ident with | Except.ok $chPId:ident, Except.ok $rawVar:ident => $sendOut | _, _ => Qed.Server.WsProjectOut.drop)
  return (#[joinArm] ++ sendArms ++ #[leaveArm], projArm?)

@[noinline] private def elabChanSub (hdr : ParsedChanHeader) (pProjs : Array Term) (suf : String) (retTy : Term) (isUnit : Bool) (usedEnvs : Array ParsedEnvDecl) (rawStmts : Array Syntax)
    (eIds : Array Ident := #[]) (eTys eProjs : Array Term := #[]) (eReqIds : Array Ident := #[]) (eReqTys : Array Term := #[]) : SrvElabM (Option ElabHandlerRes) := do
  checkBareAuthHint hdr.reqs.authBind? (hdr.paramNames ++ hdr.reqs.extraLocals ++ eIds.map (·.getId.toString)) rawStmts
  elabSrvCallable (mkIdentFrom hdr.chIdent (hdr.chName.appendAfter s!"_{suf}")) s!"{hdr.chStr}_{suf}" rawStmts retTy (mkCIdent ``Qed.Server.ApiError) {
    thmBaseLeaf := hdr.chName, errRef? := some hdr.chIdent.raw, missingRetLabel := s!"`{hdr.chStr}.{suf}`", isUnit, normalizeAtomic := true, includeDbs := false,
    locals := hdr.paramNames ++ hdr.reqs.extraLocals ++ eIds.map (·.getId.toString),
    extraBinderIds := hdr.pIdents ++ eIds ++ hdr.reqs.allBinderIds ++ eReqIds,
    extraBinderTys := hdr.pTyTerms ++ eTys ++ hdr.reqs.allBinderTys ++ eReqTys,
    extraCallArgs := pProjs ++ eProjs ++ hdr.reqs.allBinderArgs ++ eReqIds.map (⟨·.raw⟩), usedEnvs }

@[noinline] private def elabServerChannelBody (hdr : ParsedChanHeader) (beforeInfo? : Option (Term × Bool × Bool) := none) :
    SrvElabM (Option (Array (TSyntax ``Lean.Parser.Term.matchAltExpr) × Option (TSyntax ``Lean.Parser.Term.matchAltExpr) × Bool)) := do
  let c ← read; let (unitTy, beforeRun?, beforeBlocking) := (mkCIdent ``Unit, beforeInfo?.map Prod.fst, beforeInfo?.any (·.2.1))
  let paramTupleTy ← liftSrvMacro (buildProdType hdr.pTyTerms); let pProjs ← runSrvPQ (extractTupleProjectionsPure (mkIdent `_chParams) hdr.pTyTerms.size)
  let joinEnvs := c.usedEnvsFor (hdr.reqExprs ++ (hdr.onJoin?.map Prod.snd |>.getD #[])) (includeInvEnvs := c.hasState && hdr.onJoin?.isSome)
  let (hasJoinSnapshot, joinTyTerm, joinSpec) ← match hdr.onJoin? with
    | none => pure (false, (unitTy : Term), none)
    | some (snapTyStx?, stmts) =>
        let (hasSnap, jt) ← match snapTyStx? with | some stx => pure (true, (← liftSrvMacro (lowerSrvType stx false s!"`onJoin` return type of `channel {hdr.chStr}`")).term) | none => pure (false, unitTy)
        let some r ← elabChanSub hdr pProjs "onJoin" jt (!hasSnap) joinEnvs stmts | return none
        pure (hasSnap, jt, some (r, hasSnap))
  let (hasSend, spIds, spTys, sendParamTypeConsts, sendReqConst?, sendReqLabel, sendSpec?) ← match hdr.onSend? with
    | none => pure (false, #[], #[], #[], none, "", none)
    | some (rawSParams, rawSReqs, sBody) =>
        let (spIds, spTys, spNames) ← parseSrvParams s!"`channel {hdr.chStr}`" "`onSend` parameter" rawSParams (extraShadow := hdr.paramNames ++ hdr.reqs.extraLocals)
        let sptc ← liftM <| elabParamTypeAbbrevs hdr.chIdent c.srvName c.fullSrvName hdr.chName "_SendParam_" spTys
        let sReqs ← elabRequiresClauses hdr.chIdent hdr.chName s!"{hdr.chStr}.onSend" "_hSReq" "_send_req"
          (hdr.paramNames ++ hdr.reqs.extraLocals ++ spNames) spNames spIds spTys rawSReqs (excludedClientVars := hdr.paramNames ++ hdr.reqs.extraLocals) (trackAuth := false)
        let sendTupleTy ← liftSrvMacro (buildProdType spTys); let sTupleVar := mkIdent `_chSendVal; let sProjs ← runSrvPQ (extractTupleProjectionsPure sTupleVar spTys.size)
        let sendEnvs := c.usedEnvsFor (hdr.reqExprs ++ rawSReqs ++ sBody) (includeInvEnvs := c.hasState)
        let some sr ← elabChanSub hdr pProjs "onSend" unitTy true sendEnvs sBody spIds spTys sProjs sReqs.reqHypIds sReqs.reqPropTerms | return none
        pure (true, spIds, spTys, sptc, sReqs.clientReqConst?, sReqs.clientReqLabel, some (sTupleVar, sendTupleTy, spIds, sProjs, sReqs, sendEnvs, sr))
  let leaveEnvs := c.usedEnvsFor (hdr.reqExprs ++ (hdr.onLeave?.getD #[])) (includeInvEnvs := c.hasState && hdr.onLeave?.isSome)
  let leaveRes? ← match hdr.onLeave? with
    | none => pure none | some stmts => match ← elabChanSub hdr pProjs "onLeave" unitTy true leaveEnvs stmts with | some r => pure (some r) | none => return none
  let (wsArms, projArm?) ← runSrvPQ (mkChanArmsPure c hdr paramTupleTy pProjs beforeRun? joinEnvs joinSpec sendSpec? leaveEnvs leaveRes?)
  let chanBlocking := beforeBlocking || joinSpec.any (·.1.hasAsyncIo) || sendSpec?.any (·.2.2.2.2.2.2.hasAsyncIo) || leaveRes?.any (·.hasAsyncIo)
  let wsPathStr := s!"/_qed/ws/{c.srvName.toString}"
  liftM <| elabWsClientCommon (← runSrvPQ (mkChanWsClientSpecPure c hdr hasJoinSnapshot hasSend joinTyTerm spIds spTys wsPathStr))
  if (← hasSrvErrors) then return none
  modifyEnv fun env => Qed.channelRegistry.addEntry env {
    ChannelInfo.mkDefault c.fullSrvName c.srvName.toString hdr.chName (.fullstack c.fullSrvName c.srvName.toString wsPathStr) (hdr.pIdents.map (·.getId)) hdr.paramTypeConsts hdr.recPolicy with
    hasJoinSnapshot, joinTypeConst := c.fullSrvName ++ hdr.chName.appendAfter "_Join", hasSend, sendParamCount := spIds.size, sendParamTypeConsts,
    sendReqConst := sendReqConst?, sendReqLabel, requiresAuth := hdr.reqs.requiresAuth, clientReqConst := hdr.reqs.clientReqConst?,
    clientReqLabel := hdr.reqs.clientReqLabel, hasEnsures := hdr.ensConst?.isSome, ensPredConst := hdr.ensConst?,
    sendHelperConst := if hasSend then c.fullSrvName ++ hdr.chName.appendAfter "_send" else .anonymous }
  return some (wsArms, projArm?, chanBlocking)

@[noinline] private def mkWireRespTyPure (errTypeId? : Option Ident) (payloadTerm : Term) : PureQuotM Term :=
  match errTypeId? with | some e => do mkAppC ``Except #[← mkAppC ``Qed.RpcDomainError #[e], payloadTerm] | none => pure payloadTerm

@[noinline] private def elabFnClientStubs (fnIdent : Ident) (fnStr : String) (pIdents : Array Ident) (pTyTerms : Array Term)
    (reqTupleTy payloadTerm : Term) (innerOpt? : Option Term) (errTypeId? : Option Ident) (ensSpec? : Option FnEnsSpec)
    (reqs : LoweredRequires) (doc? : Option (TSyntax ``Lean.Parser.Command.docComment) := none) : SrvElabM (Array Name) := withSrvNoInfo do
  let c ← read; let paramTypeConsts ← liftM <| elabParamTypeAbbrevs fnIdent c.srvName c.fullSrvName fnIdent.getId "_Param_" pTyTerms
  elabSrvPureCmds do
    let (pTerms, pBs) := (pIdents.map (⟨·.raw⟩), ← mkTypedBindersPure pIdents pTyTerms)
    let ensPayload : Term ← match ensSpec? with
      | some ens => let a ← mkAppTermsPure ens.ensId pTerms; match innerOpt? with | some it => mkAppC ``Option #[← mkAppC ``Qed.Ensured #[it, a]] | none => mkAppC ``Qed.Ensured #[payloadTerm, a]
      | none => pure payloadTerm
    let wireRespT ← mkWireRespTyPure errTypeId? ensPayload
    let outcomeT : Term ← match errTypeId? with | some e => mkAppC ``Qed.RpcOutcome #[e, ensPayload] | none => mkAppC ``Qed.RpcSimpleOutcome #[ensPayload]
    let (rawRpcId, outcomeId, pubFnId) := (c.subId (Name.mkSimple s!"_rpc_{fnStr}") fnIdent, c.fnSubId fnIdent "_Outcome", c.subId fnIdent.getId fnIdent)
    let reqBs ← match reqs.clientReqId? with | some reqId => pure #[← `(bracketedBinder| (_hReq : $(← mkAppTermsPure reqId pTerms) := by qedProveRpcReq))] | none => pure #[]
    let (pTupleVal, rawCall) := (← buildTupleValPure pTerms, ← mkAppTermsPure rawRpcId pTerms)
    return #[
      ← noUnusedVarsPure (← `(command| abbrev $outcomeId $[$(if ensSpec?.isSome then pBs else #[]):bracketedBinder]* : Type := $outcomeT)),
      ← `(command| def $rawRpcId {msg cb : Type} $[$pBs:bracketedBinder]* (onDone : cb) [Qed.RpcCallback $wireRespT msg cb] : Qed.Cmd msg :=
          Qed.Cmd.rpc (req := $reqTupleTy) (resp := $wireRespT) $(Syntax.mkStrLit s!"/_qed/rpc/{c.srvName.toString}/{fnStr}") $pTupleVal (Qed.RpcCallback.adapt (α := $wireRespT) onDone)),
      ← noUnusedVarsPure (← `(command| $[$doc?:docComment]? def $pubFnId {msg cb : Type} $[$pBs:bracketedBinder]* (onDone : cb) [Qed.RpcCallback $wireRespT msg cb] $[$reqBs]* : Qed.Cmd msg := $rawCall onDone))]
  return paramTypeConsts

@[noinline] private def mkJobTermsPure (c : SrvElabCtx) (jobIdent : Ident) (jobStr : String) (intervalMs : Nat)
    (returnsBool isAsyncJob : Bool) (hJobPrinId : Ident) (hJobPrinTy : Term) (hRes : ElabHandlerRes) (jobEnvs : Array ParsedEnvDecl) (callArgs : Array Term) : PureQuotM (Term × Option Term) := do
  let (runExpr, isRO, hasEmit) := (hRes.runExpr, !hRes.mutatesState, hRes.hasEmit)
  let proofExpr? : Option Term ← if !c.hasState then pure none else do
    let invThmId := c.fnSubId jobIdent "_inv"
    if isAsyncJob then some <$> mkAppTermsPure invThmId callArgs
    else
      let (wild, emitCont) := (← `(_), ← `(fun _ => Qed.Server.ProgSpec.safeIO_bind _ fun _ => Qed.Server.ProgEffSpec.pure_class _ trivial))
      let presFn ← if isRO then `(fun _ _h => _h) else `(fun _s _h => $(← mkAppTermsPure (← `($invThmId _s)) callArgs) _h)
      let fnName := match isRO, hasEmit with
        | true, true => ``Qed.Server.ProgEffSpec.runAtomicRead_bind_val | true, false => ``Qed.Server.ProgEffSpec.runAtomicRead
        | false, true => ``Qed.Server.ProgEffSpec.runAtomic_bind_val | false, false => ``Qed.Server.ProgEffSpec.runAtomic
      some <$> if hasEmit then mkAppC fnName #[wild, emitCont, presFn] else do mkAppC fnName #[wild, presFn, ← `(fun _ _ => trivial)]
  let (unitRun, unitPf?) ← if returnsBool then
      pure (← `($runExpr >>= fun _r => Pure.pure (_r.map fun _ => ())),
            ← match proofExpr? with | some pf => some <$> mkAppC ``Qed.Server.ProgEffSpec.bind #[pf, ← `(fun _ _ => Qed.Server.ProgEffSpec.pure_class _ trivial)] | none => pure none)
    else pure (runExpr, proofExpr?)
  let (wrappedRun, wrappedPf?) ← wrapWithEnvDeclsPure jobEnvs unitRun unitPf?
  let stTy : Term := if c.hasState then (c.stateId : Term) else mkCIdent ``Unit
  let mkJobLam (body : Term) : PureQuotM Term :=
    `(fun {m} [Monad m] [Qed.Server.MonadServer m] [Qed.Server.MonadAtomic $stTy m] ($(c.ctxId):ident : Qed.Server.RequestCtx) ($hJobPrinId:ident : $hJobPrinTy) => $body)
  let (runLam, workOpt) := (← mkJobLam wrappedRun, ← mkOptTermPure (← if returnsBool then some <$> mkJobLam (← wrapWithEnvDeclsPure jobEnvs runExpr none).1 else pure none))
  let (srvLit, jobLit, intLit, posPf) := (Syntax.mkStrLit c.srvName.toString, Syntax.mkStrLit jobStr, Syntax.mkNumLit (toString intervalMs), ← mkAppC ``Nat.zero_lt_succ #[← `(_)])
  let jobTerm ← mkAscribePure (← mkAppC ``Qed.Server.ServerJob.mkSystem #[srvLit, jobLit, intLit, posPf, runLam, workOpt]) (← mkAppC ``Qed.Server.ServerJob #[stTy])
  let vJobTerm? ← match wrappedPf? with
    | some pf => some <$> `(Qed.Server.VerifiedJob.mkSystem (σ := $stTy) (Inv := $(c.stateInvId)) $srvLit $jobLit $intLit $posPf $runLam $workOpt (fun ($(c.ctxId):ident : Qed.Server.RequestCtx) ($hJobPrinId:ident : $hJobPrinTy) => $pf))
    | none => pure none
  return (jobTerm, vJobTerm?)

private def isUnitRet (rt : LoweredQedType) : Bool := (rt.mods.filter (· != .fallible)).isEmpty && rt.baseName == `Unit

@[noinline] private def elabOneServerJob (existingMethods : Array ServerMethodInfo) (errTyTerm : Term)
    (acc : Array String × Std.HashMap String (Bool × Nat) × Array Term × Array Term) (jc : Syntax) :
    SrvElabM (Option (Array String × Std.HashMap String (Bool × Nat) × Array Term × Array Term)) := do
  let (jobNames, jobMap, rtJobs, vJobs) := acc; let c ← read; let durStx := jc.getArg 1; let jobIdent : Ident := ⟨jc.getArg 2⟩; let jobStr := jobIdent.getId.toString
  if existingMethods.any (·.name == jobStr) || jobNames.contains jobStr then srvErrAt jobIdent s!"duplicate job or method name `{jobStr}` in `server {c.srvName}`"
  let (n, unitStr, intervalMs) ← match parseDurationLitMs? durStx with
    | .ok r => pure r | .error e => srvErrAt durStx s!"{e} in `every ... {jobStr}`"
  if intervalMs == 0 then srvErrAt durStx s!"background job `{jobStr}` interval must be positive (got `{n}{unitStr}`)"
  let returnsBool ← if (jc.getArg 3).getNumArgs == 2 then do
      let rt ← liftSrvMacro (lowerSrvType ((jc.getArg 3).getArg 1) true s!"return type of job `{jobStr}`")
      unless (rt.mods.filter (· != .fallible)).isEmpty && (rt.baseName == `Bool || rt.baseName == `Unit) do srvErrAt ((jc.getArg 3).getArg 1) s!"`every` job `{jobStr}` return type must be `Bool` (or omitted for `Unit`)"
      pure (rt.baseName == `Bool)
    else pure false
  let contracts ← liftM <| collectSrvContracts s!"job `{jobStr}`" #[] (jc.getArg 5).getArgs {}
  unless contracts.requires.isEmpty do srvErrAt jobIdent s!"`requires` is not supported on background job `{jobStr}`"
  unless contracts.blinds.isEmpty do srvErrAt jobIdent s!"`blindTo` is not supported on background job `{jobStr}`"
  let (rawBodyStmts, payloadTerm) := (suiteStmts (jc.getArg 6), (mkCIdent (if returnsBool then ``Bool else ``Unit) : Term))
  let some ensRes? ← elabEnsuresAbbrev jobIdent s!"job `{jobStr}`" `result #[] #[] #[] payloadTerm contracts.topEnsures | return none
  let isAsyncJob ← if !c.hasState || blockHasAtomic rawBodyStmts then pure true else blockHasMonadicEffectM rawBodyStmts
  let (hJobPrinId, hJobPrinTy) := (mkIdent `_hJobPrincipal, ← runSrvPQ do `(($(c.ctxId)).principal = $(← mkAppC ``Qed.Server.Principal.system #[Syntax.mkStrLit s!"{c.srvName}.{jobStr}"])))
  let jobEnvs := c.usedEnvsFor (rawBodyStmts ++ contracts.allStx) (includeInvEnvs := c.hasState)
  let some hRes ← elabSrvCallable jobIdent jobStr rawBodyStmts payloadTerm errTyTerm {
    missingRetLabel := s!"`-> Bool` job `{jobStr}`", isUnit := !returnsBool, forceAsync? := some isAsyncJob,
    extraBinderIds := #[hJobPrinId], extraBinderTys := #[hJobPrinTy], extraCallArgs := #[⟨hJobPrinId.raw⟩],
    ensSpec? := mkFnEnsSpec? ensRes? #[] false contracts.topEnsTac? contracts.topEnsRef?, contracts? := some contracts, usedEnvs := jobEnvs } | return none
  let (jt, vjt?) ← runSrvPQ (mkJobTermsPure c jobIdent jobStr intervalMs returnsBool isAsyncJob hJobPrinId hJobPrinTy hRes jobEnvs (jobEnvs.map (⟨·.ident.raw⟩) ++ #[⟨c.ctxId.raw⟩, ⟨hJobPrinId.raw⟩]))
  return some (jobNames.push jobStr, jobMap.insert jobStr (returnsBool, rtJobs.size), rtJobs.push jt, vjt?.elim vJobs vJobs.push)

@[noinline] private def elabServerJobs (existingMethods : Array ServerMethodInfo) (jobClauses : Array Syntax) :
    SrvElabM (Option (Array String × Std.HashMap String (Bool × Nat))) := do
  if jobClauses.isEmpty then return some (#[], {})
  let c ← read; let (errTyTerm, stTy) ← runSrvPQ do return (mkCIdent ``Qed.Server.ApiError, if c.hasState then (c.stateId : Term) else mkCIdent ``Unit)
  let some (jobNames, jobMap, rtJobs, vJobs) ← foldOptSrv jobClauses (#[], {}, #[], #[]) (elabOneServerJob existingMethods errTyTerm) | return none
  withSrvNoInfo do
    elabSrvPureCmds do return #[
      ← mkStrListDefPure (c.subId `jobNames) jobNames,
      ← mkDefValPure (c.subId `jobs) #[] (← mkAppC ``Array #[← mkAppC ``Qed.Server.ServerJob #[stTy]]) (← mkArrLitPure rtJobs)]
    if c.hasState then deferSrvPure do mkDefValPure (c.subId `verifiedJobs) #[] (← mkAppC ``Array #[← mkAppC ``Qed.Server.VerifiedJob #[c.stateId, c.stateInvId]]) (← mkArrLitPure vJobs)
  return some (jobNames, jobMap)

/-! ## Helper & Service `fn` Elaborator -/

private structure FnElabInfo where
  (isService declaredReadOnly isFallible takesCtx : Bool) (doc? : Option (TSyntax ``Lean.Parser.Command.docComment))
  (fnIdent : Ident) (defLeaf : Name) (pp : ParsedFnParams) (payloadTerm errTyTerm : Term) (innerOpt? : Option Term)
  (contracts : ParsedSrvContracts) (reqs : LoweredRequires) (ensRes? : Option (Ident × Name × String))
  (usedEnvs : Array ParsedEnvDecl) (thmBinderIds : Array Ident) (thmBinderTys : Array Term)
  (allDefBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (baseCtx : LowerCtx) (bodyStmts : Array Syntax)

private def FnElabInfo.fnStr (i : FnElabInfo) : String := i.fnIdent.getId.toString
private def FnElabInfo.defId (i : FnElabInfo) (c : SrvElabCtx) : Ident := c.subId i.defLeaf i.fnIdent
private def FnElabInfo.mkRes (i : FnElabInfo) (c : SrvElabCtx) (mon fal tAtom mutS dbW hasCk : Bool)
    (shIds : Array Ident := #[]) (isAsyncIo : Bool := false) (txUnsafeReason : String := "") :
    Option ServiceMethodInfo × SrvHelperSig × Array Ident :=
  let (n, fnStr) := (i.pp.idents.size, i.fnStr)
  (if !i.isService then none else some { name := fnStr, defConst := c.fullSrvName ++ i.defLeaf, minParamCount := i.pp.minParamCount, paramCount := n, isMonadic := mon, isFallible := fal, isAsyncIo, txUnsafeReason, takesCtx := i.takesCtx, dbWrite := dbW, hasCookieOp := hasCk, hasEnsures := i.ensRes?.isSome, requiresAuth := i.reqs.requiresAuth },
   { name := fnStr, defId := i.defId c, minParamCount := i.pp.minParamCount, paramCount := n, isMonadic := mon, isFallible := fal, isAsyncIo, txUnsafeReason, takesAtomic := tAtom, usedEnvs := if i.isService then #[] else i.usedEnvs.map (·.ident), takesCtx := i.takesCtx, mutatesState := mutS, dbWrite := dbW, hasCookieOp := hasCk }, shIds)

@[noinline] private def emitFnDefAndProofs (info : FnElabInfo) (isMonadic outIsFallible : Bool) (retTy bodyTerm : Term) : SrvElabM Bool := do
  let c ← read; let (doc?, defId, allBs, bIds, bTys) := (info.doc?, info.defId c, info.allDefBinders, info.thmBinderIds, info.thmBinderTys)
  let defCmd ← withRef info.fnIdent <| runSrvPQ do
    if isMonadic then let mId := mkIdent `m; noUnusedVarsPure (← `(command| $[$doc?:docComment]? @[noinline, specialize] def $defId {$mId:ident : Type → Type} [Monad $mId] [Qed.Server.MonadServer $mId] $[$allBs:bracketedBinder]* : $mId $retTy := $bodyTerm))
    else noUnusedVarsPure (← `(command| $[$doc?:docComment]? @[noinline] def $defId $[$allBs:bracketedBinder]* : $retTy := $bodyTerm))
  elabSrvCmdCtx info.fnIdent.raw s!"`fn {info.fnStr}` in `{c.srvName}`" defCmd
  if (← hasSrvErrors) then return false
  let ensRef := info.contracts.topEnsRef?.getD info.fnIdent.raw
  let (callT, immCmds, defCmd?) ← withRef info.fnIdent <| runSrvPQ do
    let (thmArgs, bBs, pTerms, ensThmId) := (bIds.map (⟨·.raw⟩), ← mkTypedBindersPure bIds bTys, info.pp.idents.map (⟨·.raw⟩), c.subId (info.defLeaf.appendAfter "_ensures") info.fnIdent)
    if !isMonadic then
      let callT ← mkAppTermsPure defId thmArgs
      let ensCmd? ← info.ensRes?.mapM fun (ensId, _, lbl) => withRef ensRef do
        mkSrvThmPure ensThmId bBs (← mkEnsPostGoalPure ensId pTerms callT outIsFallible info.innerOpt?.isSome) (← mkEnsProofTacPure none #[defId, ensId] (Syntax.mkStrLit info.fnStr) lbl info.contracts.topEnsTac?)
      return (callT, #[], ensCmd?)
    let (mId, outVar, sigId, invId, noAtomId) := (mkIdent `m, mkIdent `_srvOut, mkIdent `_σ, mkIdent `_Inv, c.subId (info.defLeaf.appendAfter "_noAtomic") info.fnIdent)
    let (callT, sigB, noAtomApp) := (← `($defId ($mId := Qed.Server.ThreadProg $sigId) $thmArgs*), ← `(bracketedBinder| {$sigId:ident : Type}), ← mkAppTermsPure noAtomId thmArgs)
    let ensCmds ← match info.ensRes? with
      | none => pure #[]
      | some (ensId, _, lbl) =>
          let (invB, postLam) := (← `(bracketedBinder| {$invId:ident : $sigId → Prop}), ← `(fun ($outVar:ident : $retTy) => $(← mkEnsPostGoalPure ensId pTerms outVar outIsFallible info.innerOpt?.isSome)))
          pure #[← withRef ensRef (mkSrvThmPure ensThmId (#[sigB, invB] ++ bBs) (← mkAppC ``Qed.Server.ProgEnsures #[invId, postLam, callT]) (← mkEnsProofTacPure (some defId) #[ensId] (Syntax.mkStrLit info.fnStr) lbl info.contracts.topEnsTac?) true),
                 ← noUnusedVarsPure (← `(command| instance $sigB:bracketedBinder $[$bBs:bracketedBinder]* : Qed.Server.SafeIOEnsures $callT $postLam := ⟨$noAtomApp, fun {$invId:ident} => $(← mkAppTermsPure ensThmId thmArgs)⟩))]
    return (callT, #[← mkSrvThmPure noAtomId (#[sigB] ++ bBs) (← mkAppC ``Qed.Server.NoAtomic #[callT]) (← `(Lean.Parser.Tactic.tacticSeq| qedSrvProveSafeIO $defId)) true,
                     ← noUnusedVarsPure (← `(command| instance $sigB:bracketedBinder $[$bBs:bracketedBinder]* : Qed.Server.SafeIO $callT := ⟨$noAtomApp⟩))] ++ ensCmds, none)
  if !immCmds.isEmpty then withSrvNoInfo (foldlSrv immCmds () fun _ ic => elabSrvCmdCtx info.fnIdent.raw s!"helper `{info.fnStr}`" ic)
  if let some ec := defCmd? then deferSrvCmd ec (some ensRef) s!"`ensures` in `{info.fnStr}`"
  elabSrvExtraContracts {
    fnIdent := info.fnIdent, targetId := defId, thmBaseLeaf := info.defLeaf, fnStr := info.fnStr, isMonadic, isFallible := outIsFallible, hasState := false,
    paramIds := info.pp.idents, binderIds := bIds, binderTys := bTys, callT, payloadTerm := info.payloadTerm, errTyTerm := info.errTyTerm, innerOpt? := info.innerOpt?
  } info.contracts
  return !(← hasSrvErrors)

@[noinline] private def elabFnMode (info : FnElabInfo) (isMonadic touchesState isPureSync hasAwait hasEmit callsMonadic : Bool) :
    SrvElabM (Option (Option ServiceMethodInfo × SrvHelperSig × Array Ident)) := do
  let c ← read; let defId := info.defId c
  if isPureSync then
    let pureCtx := { info.baseCtx with stateRule := .statelessServer, allowAwait := false, allowUnwrap := false, locals := if info.isService then info.baseCtx.locals else info.pp.names }
    let bodyTerm ← liftM <| Qed.lowerPureFnStmts (if info.isService then s!"service fn {info.fnStr}" else s!"fn {info.fnStr}") info.bodyStmts.toList
      (lowerWithLocals? := some fun extra mode s => do let (t, st) ← (lowerExpr { pureCtx with locals := pureCtx.locals ++ extra } mode s).run {}; (recordSrvLowerState st).run c; pure t)
    unless (← emitFnDefAndProofs info false false info.payloadTerm (← runSrvPQ `(srvAutoField($bodyTerm)))) do return none
    return some (info.mkRes c false false false false false false)
  if !isMonadic then
    let sUnitId := mkIdent `_sUnit
    let (pureBody, lSt) ← liftM <| (lowerPureBlock { info.baseCtx with stateRule := .statelessServer, allowAwait := false } false sUnitId sUnitId info.bodyStmts).run {}
    recordSrvLowerState lSt; checkReadOnlyDecl info.fnIdent "fn" info.fnStr info.declaredReadOnly false lSt.dbWrite false lSt.hasCookieOp
    let (retTy, wrapped) ← runSrvPQ do return (← mkAppC ``Except #[info.errTyTerm, info.payloadTerm], ← wrapAuthAndReqsPure info.reqs (← `(let $sUnitId:ident : Unit := (); (Qed.Server.srvFinish $sUnitId $pureBody).2)) (pureWrap := false))
    unless (← emitFnDefAndProofs info false true retTy wrapped) do return none
    return some (info.mkRes c false true false false lSt.dbWrite lSt.hasCookieOp)
  if touchesState then
    let (isAsync, fnInnerIdent, pTerms) := (hasAwait || blockHasAtomic info.bodyStmts || callsMonadic, mkIdentFrom info.fnIdent info.defLeaf, info.pp.idents.map (⟨·.raw⟩ : Ident → Term))
    let some hRes ← elabSrvCallable fnInnerIdent info.fnStr info.bodyStmts info.payloadTerm info.errTyTerm {
      thmBaseLeaf := info.defLeaf, errRef? := some info.fnIdent.raw, missingRetLabel := info.fnStr, forceAsync? := some isAsync,
      allowUnwrap := info.isFallible || info.innerOpt?.isSome, hasFallible := info.isFallible, innerOpt? := info.innerOpt?,
      locals := info.pp.names, paramIds := info.pp.idents, extraBinderIds := info.pp.idents, extraBinderTys := info.pp.tyTerms, extraCallArgs := pTerms, reqs? := some info.reqs,
      ensSpec? := mkFnEnsSpec? info.ensRes? pTerms info.innerOpt?.isSome info.contracts.topEnsTac? info.contracts.topEnsRef?, contracts? := some info.contracts,
      declaredReadOnly := info.declaredReadOnly, roKindLabel := "fn", txParams := info.pp.txParams, usedEnvs := info.usedEnvs } | return none
    elabSrvPure do
      let (guarded, atomicBs, doc?, allBs) := (← wrapAuthAndReqsPure info.reqs hRes.runExpr, ← c.atomicBindersPure, info.doc?, info.allDefBinders)
      noUnusedVarsPure (← `(command| $[$doc?:docComment]? @[noinline, specialize] def $defId {m : Type → Type} [Monad m] [Qed.Server.MonadServer m] $[$atomicBs:bracketedBinder]* $[$allBs:bracketedBinder]* : m (Except $(info.errTyTerm) $(info.payloadTerm)) := $guarded))
    if (← hasSrvErrors) then return none
    return some (info.mkRes c true true true hRes.mutatesState hRes.dbWrite hRes.hasCookieOp #[defId, c.fnSubId fnInnerIdent (if isAsync then "_handler" else "_step")] hRes.hasAsyncIo hRes.txUnsafeReason)
  let (outIsFallible, wrapEnvs) := (!info.isService || info.isFallible, if info.isService then info.usedEnvs else #[])
  let (fullBody, lSt, retTy) ← if !outIsFallible then
      let (infBody, st) ← liftM <| (lowerInfallibleAsyncBlock info.baseCtx info.bodyStmts).run {}
      pure ((← runSrvPQ (wrapWithEnvDeclsPure wrapEnvs infBody)).1, st, info.payloadTerm)
    else
      let (asyncBody, st) ← liftM <| (lowerAsyncBlock { info.baseCtx with stateFields := #[] } none info.bodyStmts).run {}
      let (fb, rt) ← runSrvPQ do return ((← wrapWithEnvDeclsPure wrapEnvs (← wrapAuthAndReqsPure info.reqs (← mkAppC ``Qed.Server.srvFinishM #[asyncBody]))).1, ← mkAppC ``Except #[info.errTyTerm, info.payloadTerm])
      pure (fb, st, rt)
  recordSrvLowerState lSt; checkReadOnlyDecl info.fnIdent "fn" info.fnStr info.declaredReadOnly false lSt.dbWrite hasEmit lSt.hasCookieOp
  unless (← emitFnDefAndProofs info true outIsFallible retTy fullBody) do return none
  return some (info.mkRes c true outIsFallible false false lSt.dbWrite lSt.hasCookieOp #[] lSt.hasAsyncIo lSt.txUnsafeReason)

@[noinline] private def elabStatelessOrHelperFn (isService : Bool) (rawHc : Syntax) : SrvElabM (Option (Option ServiceMethodInfo × SrvHelperSig × Array Ident)) := do
  let (doc?, hc) := unwrapDocClause rawHc; let c ← read; let declaredReadOnly := (hc.getArg 0).getNumArgs == 1
  let fnIdent : Ident := ⟨hc.getArg 2⟩; let fnStr := fnIdent.getId.toString; let kindDesc := if isService then "service" else "helper"
  if c.helpers.any (·.name == fnStr) then srvErrAt fnIdent (if isService then s!"duplicate `fn {fnStr}` in `service {c.srvName}`" else s!"duplicate helper `fn {fnStr}` in `server {c.srvName}`")
  let contracts ← liftM <| collectSrvContracts (if isService then "`service` `fn`" else "server `fn`") #[] (hc.getArg 8).getArgs {}
  let pp ← parseSrvFnParams (if isService then s!"service `fn {fnStr}`" else s!"server helper `fn {fnStr}`") "parameter" (hc.getArg 4).getSepArgs
    (reserved := if contracts.topEnsures.isEmpty then #[] else #["result"])
  let hasExplicitRet := (hc.getArg 6).getNumArgs == 2
  let (payloadTerm, innerOpt?, isFallible, isUnitPayload) ← if hasExplicitRet then
      let rt ← liftSrvMacro (lowerSrvType ((hc.getArg 6).getArg 1) true s!"return type of {kindDesc} `fn {fnStr}`"); pure (rt.term, rt.innerOpt?, rt.isFallible, isUnitRet rt)
    else pure (mkCIdent ``Unit, none, true, true)
  let bodyStmts := if isUnitPayload then ensureUnitReturn fnIdent (suiteStmts (hc.getArg 9)) else suiteStmts (hc.getArg 9)
  if !isUnitPayload && !blockAlwaysReturns bodyStmts then srvErrAt fnIdent s!"missing `return` on fallthrough path of {kindDesc} `fn {fnStr}`"
  let (domainTagIdents, hasPlainFail) := scanBodyFailTags bodyStmts
  if !domainTagIdents.isEmpty then srvErrAt fnIdent s!"typed `fail(.tag)` is only supported in `rpc` endpoints; use `fail(code, msg)` or `fail(msg)` in {if isService then "`service`" else "private helper"} `fn {fnStr}`"
  if hasPlainFail && !isFallible then srvErrAt fnIdent s!"`fail(...)` can only be returned from a fallible `T!` {if isService then "function" else "helper"} (`fn {fnStr}` is not declared `-> ...!`)"
  let defLeaf := if isService then fnIdent.getId else Name.mkSimple s!"_fn_{fnStr}"
  let touchesState := !isService && c.hasState && (blockHasAtomic bodyStmts || c.stateFieldNames.any (fun sf => bodyStmts.any (stxMentionsVar sf)) || c.helpers.any (fun h => h.takesAtomic && bodyStmts.any (stxMentionsVar h.name)))
  let allStx := bodyStmts ++ contracts.allStx ++ pp.defaultExprs
  let usedEnvs := if isService then c.envDecls.filter fun e => allStx.any (stxMentionsVar e.ident.getId.toString) else c.usedEnvsFor allStx (includeInvEnvs := touchesState)
  let reqs ← elabRequiresClauses fnIdent defLeaf fnStr (if isService then "_hSvcReq" else "_hFnReq") "_req" pp.names pp.names pp.idents pp.tyTerms contracts.requires (trackAuth := isService)
  let callsCtxSvc := isService && c.serviceDecls.any fun (al, si) => let alStr := al.getId.toString
    si.methods.any fun m => m.takesCtx && bodyStmts.any (stxMentionsVar alStr) && bodyStmts.any (stxAny fun s => (extractDottedChain? s).any (· == [alStr, m.name]))
  let needsCtx := isService && (allStx.any (stxMentionsVar "ctx") || reqs.authBind?.isSome || !pp.txParams.isEmpty ||
    c.dbDecls.any (fun (al, _) => bodyStmts.any (stxMentionsVar al.getId.toString)) || c.helpers.any (fun h => h.takesCtx && bodyStmts.any (stxMentionsVar h.name)) || callsCtxSvc)
  let (errTyTerm, ctxTerm?, thmBinderIds, thmBinderTys, allDefBinders) ← runSrvPQ do
    let (errTy, ctxTy) : Term × Term := (mkCIdent ``Qed.Server.ApiError, mkCIdent ``Qed.Server.RequestCtx)
    let (preIds, preTys) : Array Ident × Array Term ← if isService then pure (if needsCtx then (#[c.ctxId], #[ctxTy]) else (#[], #[]))
      else do pure ((usedEnvs.map (·.ident)).push c.ctxId, (← SrvElabCtx.envBinderTysOfPure usedEnvs).push ctxTy)
    let ctxT? ← if isService && !needsCtx then some <$> `(({} : Qed.Server.RequestCtx)) else pure none
    return (errTy, ctxT?, preIds ++ pp.idents, preTys ++ pp.tyTerms, (← mkTypedBindersPure preIds preTys) ++ pp.defBinders)
  let (hasAwait, hasEmit) := (← blockHasMonadicEffectM bodyStmts, !isService && blockHasEmit bodyStmts)
  let callsMonadic := c.helpers.any fun h => h.isMonadic && bodyStmts.any (stxMentionsVar h.name)
  let isMonadic := hasAwait || hasEmit || touchesState || callsMonadic || (isService && !usedEnvs.isEmpty)
  let bodyHasUnwrap ← liftM <| stmtsHaveUnwrapM (pp.names ++ c.stateFieldNames ++ c.envVarNames) bodyStmts
  if isService && !isFallible && (usedEnvs.any (·.isSecret) || !contracts.requires.isEmpty || bodyStmts.any (stxAny (·.getKind == ``qedStmtDbTransaction)) || hasPlainFail || (bodyHasUnwrap && innerOpt?.isNone)) then
    srvErrAt fnIdent s!"service `fn {fnStr}` can fail (uses `secret`, `requires`, `transaction`, `fail`, or `?`); declare its return type as `-> ...!`"
  checkBareAuthHint reqs.authBind? (pp.names ++ reqs.extraLocals) bodyStmts contracts.allStx
  let some ensRes? ← elabEnsuresAbbrev (mkIdentFrom fnIdent defLeaf) fnStr `result pp.names pp.idents pp.tyTerms (innerOpt?.getD payloadTerm) contracts.topEnsures | return none
  let baseCtx ← mkBaseLowerCtx fnStr (pp.names ++ reqs.extraLocals) isMonadic (isFallible || (innerOpt?.isSome && (!isService || isMonadic))) isFallible innerOpt? (includeDbs := isService || isMonadic) (ctxTerm? := ctxTerm?) (txParams := pp.txParams)
  let bodyHasCatch := !isService && bodyStmts.any (stxAny fun s => s.getKind == ``qedStmtLet && (s.getArg 5).getNumArgs > 0)
  let isPureSync := !isMonadic && !isFallible && (isService || (contracts.requires.isEmpty && !bodyHasUnwrap && !bodyHasCatch && !hasPlainFail && hasExplicitRet))
  elabFnMode { isService, doc?, declaredReadOnly, fnIdent, defLeaf, pp, payloadTerm, innerOpt?, isFallible, errTyTerm, contracts, reqs, ensRes?, usedEnvs, takesCtx := if isService then needsCtx else true, thmBinderIds, thmBinderTys, allDefBinders, baseCtx, bodyStmts }
    isMonadic touchesState isPureSync hasAwait hasEmit callsMonadic

@[noinline] private def elabUnitSrvHook (hookLabel : String) (hookLeaf : Name) (ref : Syntax) (rawStmts : Array Syntax)
    (locals : Array String := #[]) (extraBinderIds : Array Ident := #[]) (extraBinderTys extraCallArgs : Array Term := #[]) : SrvElabM (Option (Term × Bool × Bool)) := do
  let c ← read; let hasAw ← blockHasMonadicEffectM rawStmts; let isAsync := hasAw || (c.hasState && blockHasAtomic rawStmts)
  let usedEnvs := c.usedEnvsFor rawStmts (includeInvEnvs := c.hasState)
  let some hRes ← elabSrvCallable (mkIdentFrom ref hookLeaf) hookLabel rawStmts (mkCIdent ``Unit) (mkCIdent ``Qed.Server.ApiError) {
    thmBaseLeaf := hookLeaf, errRef? := some ref, missingRetLabel := hookLabel, isUnit := true, forceAsync? := some isAsync,
    allowAwait? := some isAsync, locals, extraBinderIds, extraBinderTys, extraCallArgs, usedEnvs } | return none
  return some ((← runSrvPQ (wrapWithEnvDeclsPure usedEnvs hRes.runExpr)).1, hRes.hasAsyncIo, hRes.hasCookieOp)

@[noinline] private def elabServerFnClause (existingMethods : Array ServerMethodInfo) (rawFc : Syntax)
    (beforeInfo? : Option (Term × Bool × Bool) := none) (emitDirectExec : Bool := false) :
    SrvElabM (Option (ServerMethodInfo × (Term × Term × Option Ident × Term) × TSyntax ``Lean.Parser.Term.matchAltExpr)) := do
  let ((doc?, fc), c) := (unwrapDocClause rawFc, ← read); let (declaredReadOnly, fnIdent) := ((fc.getArg 0).getNumArgs == 1, (⟨fc.getArg 2⟩ : Ident))
  let fnStr := fnIdent.getId.toString
  if existingMethods.any (·.name == fnStr) || c.helpers.any (·.name == fnStr) then srvErrAt fnIdent s!"duplicate function `{fnStr}` in `server {c.srvName}`"
  let contracts ← liftM <| collectSrvContracts "`rpc`" #[] (fc.getArg 9).getArgs {}
  let (pIdents, pTyTerms, paramNames) ← parseSrvParams s!"server RPC `{fnStr}`" "parameter" (fc.getArg 4).getSepArgs (reserved := if contracts.topEnsures.isEmpty then #[] else #["result"])
  let retTy ← liftSrvMacro (lowerSrvType (fc.getArg 7) true s!"return type of `{fnStr}`")
  let (payloadTerm, innerOpt?, isUnitPayload, rawStmts) := (retTy.term, retTy.innerOpt?, isUnitRet retTy, suiteStmts (fc.getArg 10))
  let (domainTagIdents, hasPlainFail) := scanBodyFailTags rawStmts
  if !domainTagIdents.isEmpty && hasPlainFail then srvErrAt fnIdent s!"cannot mix typed `fail(.tag)` and untyped `fail(\"...\")` inside `{fnStr}`; use `fail(.tag, msg)` for all domain failures"
  if !domainTagIdents.isEmpty && !retTy.isFallible then srvErrAt fnIdent s!"`fail(.tag)` can only be returned from a fallible `T!` function (`{fnStr}` is not declared `-> ...!`)"
  let errTypeId? ← if domainTagIdents.isEmpty then pure none else some <$> elabDomainErrorType fnIdent domainTagIdents
  if (← hasSrvErrors) then return none
  let domainErrTyTerm? : Option Term := errTypeId?.map (⟨·.raw⟩)
  let errTyTerm ← runSrvPQ do match domainErrTyTerm? with | some et => mkAppC ``Qed.Server.SrvFailure #[et] | none => pure (mkCIdent ``Qed.Server.ApiError)
  let reqs ← elabRequiresClauses fnIdent fnIdent.getId fnStr "_hReq" "_req" paramNames paramNames pIdents pTyTerms contracts.requires
  let some ensRes? ← elabEnsuresAbbrev fnIdent fnStr `result paramNames pIdents pTyTerms (innerOpt?.getD payloadTerm) contracts.topEnsures | return none
  let (ensSpec?, reqTupleTy, reqVar) := (mkFnEnsSpec? ensRes? (pIdents.map (⟨·.raw⟩)) innerOpt?.isSome contracts.topEnsTac? contracts.topEnsRef?, ← liftSrvMacro (buildProdType pTyTerms), mkIdent `_reqVal)
  let (projs, rpcEnvs) := (← runSrvPQ (extractTupleProjectionsPure reqVar pTyTerms.size), c.usedEnvsFor (rawStmts ++ contracts.allStx) (includeInvEnvs := c.hasState))
  let synthPIds := pIdents.map fun pid => mkIdentFrom pid pid.getId
  let some hRes ← elabSrvCallable fnIdent fnStr rawStmts payloadTerm errTyTerm {
    isUnit := isUnitPayload, allowUnwrap := retTy.isFallible || innerOpt?.isSome, hasFallible := retTy.isFallible, innerOpt?, domainErrTy? := domainErrTyTerm?,
    locals := paramNames, paramIds := pIdents, extraBinderIds := synthPIds, extraBinderTys := pTyTerms, extraCallArgs := projs, reqs? := some reqs, ensSpec?, contracts? := some contracts, declaredReadOnly, usedEnvs := rpcEnvs } | return none
  let (arm, wireRespTy, directExecCmd?, directExecRef) ← runSrvPQ do
    let guarded := (← wrapWithEnvDeclsPure hRes.usedEnvs (← wrapAuthAndReqsPure reqs (← mapHandlerRunPure c hRes (mkCIdent ``Qed.Proto.encode) (isDomainErr := errTypeId?.isSome)))).1
    let dec ← mkProtoDecodeBindPure (mkIdent `reqBytes) reqVar reqTupleTy pIdents projs guarded
    let wrt ← mkWireRespTyPure errTypeId? payloadTerm
    let (execCmd?, execRef) : Option (TSyntax `command) × Term ← if !emitDirectExec then pure (none, mkCIdent ``Unit.unit) else do
      let stTy : Term := if c.hasState then (c.stateId : Term) else mkCIdent ``Unit
      let directGuarded := (← wrapWithEnvDeclsPure hRes.usedEnvs (← wrapAuthAndReqsPure reqs (← mapHandlerRunPure c hRes (mkCIdent ``id) (isDomainErr := errTypeId?.isSome)))).1
      let boundBody ← if pIdents.isEmpty then pure directGuarded else foldrPQ (pIdents.zip projs) directGuarded fun (pid, prj) acc => `(let $pid:ident := $prj; $acc)
      let execBody ← wrapWithBeforePure (beforeInfo?.map Prod.fst) boundBody
      let execId := c.subId (Name.mkSimple s!"_rpc_{fnStr}_exec") fnIdent
      let cmd ← `(command| private def $execId:ident ($(c.ctxId):ident : Qed.Server.RequestCtx) ($reqVar:ident : $reqTupleTy) : Qed.Server.ThreadProg $stTy (Except Qed.Server.ApiError $wrt) := $execBody)
      pure (some cmd, ⟨execId.raw⟩)
    return (← `(Lean.Parser.Term.matchAltExpr| | $(Syntax.mkStrLit fnStr) => $(← wrapWithBeforePure (beforeInfo?.map Prod.fst) dec)), wrt, execCmd?, execRef)
  if let some cmd := directExecCmd? then withSrvNoInfo (elabSrvCmd cmd)
  let paramTypeConsts ← elabFnClientStubs fnIdent fnStr pIdents pTyTerms reqTupleTy payloadTerm innerOpt? errTypeId? ensSpec? reqs doc?
  return some ({
    name := fnStr, paramNames := pIdents.map (·.getId), paramCount := pIdents.size, isReadOnly := hRes.isReadOnly,
    isAsync := hRes.hasAsyncIo || beforeInfo?.any (·.2.1), isFallible := retTy.isFallible, isOption := innerOpt?.isSome,
    hasClientReq := reqs.clientReqId?.isSome, requiresAuth := reqs.requiresAuth, hasCookieOp := hRes.hasCookieOp || beforeInfo?.any (·.2.2),
    clientReqConst := reqs.clientReqConst?, clientReqLabel := reqs.clientReqLabel, hasEnsures := ensSpec?.isSome, ensPredConst := ensRes?.map (·.2.1),
    domainErrTags := domainTagIdents.map (·.getId.toString), rawRpcConst := c.fullSrvName ++ Name.mkSimple s!"_rpc_{fnStr}",
    outcomeConst := c.fullSrvName ++ fnIdent.getId.appendAfter "_Outcome", paramTypeConsts }, (reqTupleTy, wireRespTy, errTypeId?, directExecRef), arm)

@[noinline] private def elabServerHttpRouteClause (routeIdx : Nat) (existingRoutes : Array Qed.Server.RouteMeta) (hc : Syntax) (beforeInfo? : Option (Term × Bool × Bool) := none) :
    SrvElabM (Option (Qed.Server.RouteMeta × TSyntax ``Lean.Parser.Term.matchAltExpr × Bool × Bool × Bool × Bool)) := do
  let c ← read; let isStream := hc.getKind == ``srvStreamClause
  let methodStr := if isStream then "GET" else (hc.getArg 0).getId.toString.toUpper; let pathStx := hc.getArg 1; let pathStr := (⟨pathStx⟩ : TSyntax `str).getString
  if !pathStr.startsWith "/" then srvErrAt pathStx s!"custom HTTP route path `{pathStr}` must start with `/`"
  if pathStr.startsWith "/_qed/" then srvErrAt pathStx s!"custom HTTP route path `{pathStr}` cannot use reserved `/_qed/` prefix"
  if existingRoutes.any fun r => r.method == methodStr && r.path == pathStr then srvErrAt pathStx s!"duplicate custom HTTP route `{methodStr} {pathStr}` in `server {c.srvName}`"
  let (routeLeaf, routeLabel) := (Name.mkSimple s!"_http_{routeIdx}", if isStream then s!"stream {pathStr}" else s!"{methodStr} {pathStr}")
  let routeIdent := mkIdentFrom pathStx routeLeaf
  let contracts ← liftM <| collectSrvContracts s!"HTTP route `{routeLabel}`" #[] (hc.getArg 3).getArgs {}
  let reqs ← elabRequiresClauses routeIdent routeLeaf routeLabel "_hHttpReq" "_req" #[] #[] #[] #[] contracts.requires (trackAuth := true) (allowPrincipalGuard := true)
  let payloadTerm : Term := mkCIdent (if isStream then ``Unit else ``Qed.Server.HttpResponse)
  let some ensRes? ← elabEnsuresAbbrev routeIdent routeLabel `result #[] #[] #[] payloadTerm contracts.topEnsures | return none
  let rawBodyStmts := suiteStmts (hc.getArg 4)
  let httpEnvs := c.usedEnvsFor (rawBodyStmts ++ contracts.allStx) (includeInvEnvs := c.hasState)
  let some hRes ← elabSrvCallable routeIdent routeLabel rawBodyStmts payloadTerm (mkCIdent ``Qed.Server.ApiError) {
    thmBaseLeaf := routeLeaf, errRef? := some pathStx, isUnit := isStream, isHttpRoute := !isStream, isStreamRoute := isStream,
    reqs? := some reqs, ensSpec? := mkFnEnsSpec? ensRes? #[] false contracts.topEnsTac? contracts.topEnsRef?, contracts? := some contracts, usedEnvs := httpEnvs } | return none
  let arm ← runSrvPQ do
    let mapFn ← if isStream then `(fun _ => Option.some (Qed.Server.HttpResponse.sse [])) else pure (mkCIdent ``Option.some)
    let guarded := (← wrapWithEnvDeclsPure httpEnvs (← wrapAuthAndReqsPure reqs (← mapHandlerRunPure c hRes mapFn))).1
    `(Lean.Parser.Term.matchAltExpr| | $(Syntax.mkStrLit methodStr), $(Syntax.mkStrLit pathStr) => $(← wrapWithBeforePure (beforeInfo?.map Prod.fst) guarded))
  let acceptsCookie := reqs.principalGuard?.isNone; let isOidcGuard := reqs.principalGuard?.any (·.isOidc)
  let routeMeta : Qed.Server.RouteMeta := { method := methodStr, path := pathStr, requiresAuth := reqs.requiresAuth, acceptsCookieSession := acceptsCookie, csrfProtected := acceptsCookie && Qed.Server.isMutatingHttpMethod methodStr }
  return some (routeMeta, arm, hRes.hasAsyncIo || isOidcGuard || beforeInfo?.any (·.2.1), hRes.hasCookieOp || beforeInfo?.any (·.2.2), isStream || hRes.hasSseOp, isOidcGuard)

@[noinline] private def elabServerAuthHook (hookLabel : String) (hookLeaf : Name) (authInfo : AuthInfo) (hc : Syntax) : SrvElabM (Option Term) := do
  let c ← read; let paramIdent : Ident := ⟨hc.getArg 2⟩; let paramStr ← checkSrvParamName s!"`{hookLabel}`" paramIdent
  let (authUserVar, hAuthEqId, hAuthId) := (mkIdent `_authUser, mkIdent `_hAuthEq, mkIdent `_hAuth)
  Option.map Prod.fst <$> elabUnitSrvHook hookLabel hookLeaf hc (suiteStmts (hc.getArg 5)) #[paramStr] #[paramIdent, hAuthEqId, hAuthId]
    (← runSrvPQ (mkAuthExtraTysPure c.ctxId paramIdent (some authInfo) false)) #[⟨authUserVar.raw⟩, ⟨hAuthEqId.raw⟩, ⟨hAuthId.raw⟩]

/-! ## Server / Service `example` Elaborator (Pure-AST -> Single `PureQuotM` Pass) -/

@[noinline] private def resolveSrvExDbTable (c : SrvElabCtx) (tblRef : Ident) : CommandElabM (Ident × String) := do
  match tblRef.getId.eraseMacroScopes with
  | .str (.str .anonymous aliasStr) tblStr =>
      if let some (_, dbInfo) := c.dbDecls.find? (·.1.getId.toString == aliasStr) then
        if dbInfo.tables.any (·.tableName == tblStr) then return (mkIdentFrom tblRef (dbInfo.dbName ++ Name.mkSimple tblStr), tblStr)
        errAt tblRef s!"unknown table `{tblStr}` in database `{aliasStr}`"
      return (tblRef, tblStr)
  | .str .anonymous tblStr =>
      let matchesDb := c.dbDecls.filter fun (_, dbInfo) => dbInfo.tables.any (·.tableName == tblStr)
      if matchesDb.size == 1 then return (mkIdentFrom tblRef (matchesDb[0]!.2.dbName ++ Name.mkSimple tblStr), tblStr)
      if matchesDb.size > 1 then errAt tblRef s!"ambiguous table `{tblStr}` in `with db`; qualify it as `<db>.{tblStr}`"
      errAt tblRef s!"unknown table `{tblStr}` in `with db`; expected `<db>.<table>` from a `use <db> : ...` database"
  | .str _ tblStr => return (tblRef, tblStr)
  | _ => errAt tblRef s!"`with db` expects `<db>.<table>` (e.g. `db.items`), got `{tblRef.getId}`"

@[noinline] private def srvExBangIdx : Syntax → Term → Term → ExprMode → MacroM Term := fun _ arr idx _ => `($arr[$idx]!)
@[noinline] private def lowerSrvExVal (s : Syntax) : CommandElabM Term := liftMacroCmd (lowerSimpleQedExpr .val s (lowerIndex? := some srvExBangIdx))
@[noinline] private def lowerSrvExProp (s : Syntax) : CommandElabM Term := liftMacroCmd (lowerSimpleQedExpr .propInv s (lowerIndex? := some srvExBangIdx))
private def termMentionsRoot (v : String) (t : Term) : Bool :=
  stxAny (fun s => s.isIdent && match s.getId.eraseMacroScopes.components with | root :: _ => root.toString == v | [] => false) t.raw

private inductive SrvExResKind where
  | apiFallible | httpRoute | pureVal | domainRpc (errTy : Ident)
private inductive SrvExCheck where
  | ok (rk : SrvExResKind) (val? : Option Term)
  | errAny (rk : SrvExResKind)
  | errCode (code : TSyntax `num)
  | errTag (errTy : Ident) (tag : Ident) (msg? : Option Term)
  | errMsg (rk : SrvExResKind) (msg : Term)
  | status (val : Term)
  | prop (p : Term)
private inductive SrvExStep where
  | withEq (kw : Name) (val : Term) | withStrEq (kw : Name) (key : String) (val : Term)
  | withHttp (isOk : Bool) (method url : String) (code : TSyntax `num) (payload? : Option Term)
  | withProc (cmd : String) (polls? : Option (TSyntax `num)) (code : TSyntax `num) (stdout? : Option Term)
  | withOidc (stub : Term) | seedDb (tblRowId : Ident) (tblStr : String) (rows : Sum (Array Term) Term)
  | callRpc (execLam : Term) (fnStr : String) (reqTy respTy : Term) (args : Array Term)
  | callHelper (defId : Ident) (usedEnvs : Array Ident) (takesCtx isMonadic isFallible : Bool) (args : Array Term)
  | callJob (jobsId : Ident) (idx : Nat) (returnsBool : Bool)
  | reqHttp (dispId : Ident) (methodStr pathStr : String) | check (chk : SrvExCheck)

@[noinline] private def parseSrvExOutcome (ctx : SrvExCtx) (rk : SrvExResKind) (out : Syntax) : CommandElabM SrvExCheck := do
  let forbidPure : CommandElabM Unit := do
    if rk matches .pureVal then errAt out s!"`expect error` cannot be used after a pure (non-fallible) call in `example {ctx.exNm}`"
  match out.getKind with
  | `Qed.Server.srvExOutcomeOk =>
      let val? ← if (out.getArg 1).getNumArgs == 3 then some <$> lowerSrvExVal ((out.getArg 1).getArg 1) else pure none
      return .ok rk val?
  | `Qed.Server.srvExOutcomeErr =>
      let opt := out.getArg 1
      if opt.getNumArgs == 0 then forbidPure; return .errAny rk
      let pay := opt.getArg 1
      match pay.getKind with
      | `Qed.Server.srvExErrTag =>
          let .domainRpc errTy := rk
            | errAt out s!"`expect error(.tag)` in `example {ctx.exNm}` requires the preceding `call` to be an `rpc` with typed domain `fail(.tag)` errors"
          let msg? ← if (pay.getArg 2).getNumArgs == 2 then some <$> lowerSrvExVal ((pay.getArg 2).getArg 1) else pure none
          return .errTag errTy ⟨pay.getArg 1⟩ msg?
      | `Qed.Server.srvExErrNum => forbidPure; return .errCode ⟨pay.getArg 0⟩
      | _ => forbidPure; return .errMsg rk (← lowerSrvExVal (pay.getArg 0))
  | `Qed.Server.srvExOutcomeStatus => return .status (← lowerSrvExVal (out.getArg 2))
  | `Qed.Server.srvExOutcomeExpr   => return .prop (← lowerSrvExProp (out.getArg 0))
  | _ => errAt out s!"unexpected `expect` clause in `example {ctx.exNm}`"

@[noinline] private def parseOneSrvExStep (ctx : SrvExCtx) (acc : Array SrvExStep × SrvExResKind) (it : Syntax) : CommandElabM (Array SrvExStep × SrvExResKind) := do
  let (steps, rk) := acc; let c := ctx.c; let push (s : SrvExStep) (nk : SrvExResKind := rk) := pure (steps.push s, nk)
  match it.getKind with
  | `Qed.Server.srvExWith =>
      let sub := it.getArg 1
      match sub.getKind with
      | `Qed.Server.srvExWithEq =>
          let (kw, vStx) := ((sub.getArg 0).getId.eraseMacroScopes, sub.getArg 2)
          if kw == `user then
            let uu := unwrapParens1 vStx
            let isSomeCall := uu.getKind == ``qedCall && (uu.getArg 0).getKind == ``qedIdent && ((uu.getArg 0).getArg 0).getId.eraseMacroScopes == `some
            let uTerm ← if uu.getKind == ``qedIdent && (uu.getArg 0).getId.eraseMacroScopes == `none then runPQ (mkOptTermPure none)
              else if isSomeCall then lowerSrvExVal vStx
              else do let v ← lowerSrvExVal vStx; runPQ (mkOptTermPure (some v))
            push (.withEq `user uTerm)
          else push (.withEq kw (← lowerSrvExVal vStx))
      | `Qed.Server.srvExWithStrEq =>
          let (kw, keyStx) := ((sub.getArg 0).getId.eraseMacroScopes, sub.getArg 1)
          let key := (⟨keyStx⟩ : TSyntax `str).getString
          let trimmed := key.trimAscii.toString
          if kw == `header && Qed.Server.Net.eqCI trimmed "cookie" then
            errAt keyStx s!"`with header \"{key}\"` in `example {ctx.exNm}` does not populate `ctx.cookie(...)`; use `with cookie \"name\" = \"value\"` instead"
          if kw == `cookie && trimmed.isEmpty then
            errAt keyStx s!"`with cookie` in `example {ctx.exNm}` requires a non-empty cookie name"
          push (.withStrEq kw key (← lowerSrvExVal (sub.getArg 3)))
      | `Qed.Server.srvExWithHttp =>
          let (meth, url, rhs) := ((sub.getArg 1).getId.eraseMacroScopes.toString.toUpper, (⟨sub.getArg 2⟩ : TSyntax `str).getString, sub.getArg 4)
          if rhs.getKind == `Qed.Server.srvExHttpErr then
            let msg? ← if (rhs.getArg 3).getNumArgs == 2 then some <$> lowerSrvExVal ((rhs.getArg 3).getArg 1) else pure none
            push (.withHttp false meth url ⟨rhs.getArg 2⟩ msg?)
          else
            let body? ← if (rhs.getArg 1).getNumArgs == 1 then some <$> lowerSrvExVal ((rhs.getArg 1).getArg 0) else pure none
            push (.withHttp true meth url ⟨rhs.getArg 0⟩ body?)
      | `Qed.Server.srvExWithProc =>
          let pollsOpt := sub.getArg 2
          let polls? : Option (TSyntax `num) := if pollsOpt.getNumArgs == 2 then some ⟨pollsOpt.getArg 1⟩ else none
          let out? ← if (sub.getArg 5).getNumArgs == 1 then some <$> lowerSrvExVal ((sub.getArg 5).getArg 0) else pure none
          push (.withProc (⟨sub.getArg 1⟩ : TSyntax `str).getString polls? ⟨sub.getArg 4⟩ out?)
      | `Qed.Server.srvExWithOidc => push (.withOidc (← parseSrvExOidcStub ctx.exNm lowerSrvExVal sub))
      | `Qed.Server.srvExDb =>
          let ((tblRowId, tblStr), rawRows) := (← resolveSrvExDbTable c ⟨sub.getArg 1⟩, sub.getArg 3)
          push (.seedDb tblRowId tblStr (← if rawRows.getKind == ``qedArrLit then Sum.inl <$> mapCmd (rawRows.getArg 1).getSepArgs lowerSrvExVal else Sum.inr <$> lowerSrvExVal rawRows))
      | _ => errAt it s!"unexpected `with` clause in `example {ctx.exNm}`"
  | `Qed.Server.srvExCall =>
      let fnId : Ident := ⟨it.getArg 1⟩; let fnStr := fnId.getId.eraseMacroScopes.toString; let args ← mapCmd (it.getArg 3).getSepArgs lowerSrvExVal
      if ctx.isService then
        let some mi := ctx.serviceMethods.find? (·.name == fnStr) | errAt fnId s!"unknown service function `{fnStr}` in `example {ctx.exNm}`"
        push (.callHelper (c.subId (Name.mkSimple fnStr) fnId) #[] mi.takesCtx mi.isMonadic mi.isFallible args) (if mi.isMonadic || mi.isFallible then .apiFallible else .pureVal)
      else if let some (reqTy, respTy, errTy?, execLam) := ctx.rpcWireMap[fnStr]? then
        push (.callRpc execLam fnStr reqTy respTy args) (match errTy? with | some et => .domainRpc et | none => .apiFallible)
      else if let some hs := c.helpers.find? (·.name == fnStr) then
        push (.callHelper hs.defId hs.usedEnvs hs.takesCtx hs.isMonadic hs.isFallible args) (if hs.isMonadic || !hs.usedEnvs.isEmpty || hs.isFallible then .apiFallible else .pureVal)
      else if let some (retBool, jIdx) := ctx.jobMap[fnStr]? then
        if !args.isEmpty then errAt fnId s!"background job `{fnStr}` takes no arguments in `example {ctx.exNm}`"
        push (.callJob (c.subId `jobs fnId) jIdx retBool) .apiFallible
      else errAt fnId s!"unknown RPC, helper `fn`, or `every` job `{fnStr}` in `example {ctx.exNm}`"
  | `Qed.Server.srvExReq =>
      if ctx.isService then errAt it s!"HTTP requests are only available in `server` examples, not `service {c.srvName}`"
      push (.reqHttp (c.subId `httpDispatchM ⟨it.getArg 0⟩) (it.getArg 0).getId.eraseMacroScopes.toString.toUpper (⟨it.getArg 1⟩ : TSyntax `str).getString) .httpRoute
  | `Qed.Server.srvExExpect => push (.check (← parseSrvExOutcome ctx rk (it.getArg 1)))
  | _ => errAt it s!"unexpected item in `example {ctx.exNm}`"

private def srvExTraceSpecs : Array (Name × List Name) := #[
  (`httpCalls, [`trace, `httpCalls, `length]), (`http, [`trace, `httpCalls, `toArray]),
  (`decryptCalls, [`trace, `decryptCount]), (`encryptCalls, [`trace, `encryptCount]),
  (`dbQueries, [`trace, `dbQueries, `length]), (`cookies, [`trace, `cookies, `toArray]),
  (`sleptMs, [`trace, `sleptMs]), (`procCalls, [`trace, `procCalls, `length]), (`procKills, [`trace, `procKills]),
  (`dbCount, [`db, `countRows]), (`state, [`shared])]

private def srvExEqSpecs : Array (Name × Bool × Name × Option Name) := #[
  (`now, false, ``Qed.Server.Eval.setNow, some ``UInt64), (`session, true, ``Qed.Server.Eval.setSession, none),
  (`query, true, ``Qed.Server.Eval.setQuery, none), (`body, true, ``Qed.Server.Eval.setBody, none),
  (`principal, true, ``Qed.Server.Eval.setPrincipal, some ``Qed.Server.Principal),
  (`role, true, ``Qed.Server.Eval.setRole, none), (`user, true, ``Qed.Server.Eval.setUser, none)]

@[noinline] private def compileOneSrvExStepPure (ctx : SrvExCtx) (envId stId ctxId : Ident) (step : SrvExStep) (rest : Term) : PureQuotM Term := do
  let (resId, statusId, bodyId, evId, c) := (mkIdent `result, mkIdent `status, mkIdent `body, mkIdent `_ev, ctx.c)
  let letR (id : Ident) (rhs : Term) : PureQuotM Term := mkLetBindTerm id.raw none rhs rest
  let mkEvalStep (progT : Term) (resBind : Term → PureQuotM Term) : PureQuotM Term := do
    let evCall ← mkAppC ``Qed.Server.Eval.evalProg #[envId, stId, ← mkAscribePure progT (← mkAppC ``Qed.Server.ThreadProg #[ctx.stateTy, ← `(_)])]
    mkLetBindTerm evId.raw none evCall (← mkLetBindTerm stId.raw none (← `(($evId).state)) (← resBind (← `(($evId).value))))
  let mkEval (progT : Term) := mkEvalStep progT (mkLetBindTerm resId.raw none · rest)
  match step with
  | .withEq kw vT =>
      if let some (_, isCtx, fn, ty?) := srvExEqSpecs.find? (·.1 == kw) then
        let tgt := if isCtx then ctxId else envId
        letR tgt (← mkAppC fn #[tgt, ← ty?.elim (pure vT) fun tn => mkAscribePure vT (mkCIdent tn)])
      else if kw == `ctx then letR ctxId (← mkAscribePure vT (mkCIdent ``Qed.Server.RequestCtx))
      else letR stId (← mkAppC ``Qed.Server.Eval.setShared #[stId, ← mkAscribePure vT ctx.stateTy])
  | .withStrEq kw k vT =>
      let (tgt, fn) := match kw with
        | `env => (envId, ``Qed.Server.Eval.setEnvVar)
        | `file => (stId, ``Qed.Server.Eval.seedMemFile)
        | `cookie => (ctxId, ``Qed.Server.Eval.setCookie)
        | _ => (ctxId, ``Qed.Server.Eval.setHeader)
      letR tgt (← mkAppC fn #[tgt, Syntax.mkStrLit k, vT])
  | .withHttp isOk m u code p? =>
      let codeT ← if isOk then mkAscribePure ⟨code.raw⟩ (mkCIdent ``UInt32) else pure ⟨code.raw⟩
      letR stId (← mkAppC ``Qed.Server.Eval.pushHttpStub #[stId, ← mkAppC (if isOk then ``Qed.Server.Eval.HttpStub.ok else ``Qed.Server.Eval.HttpStub.err) #[Syntax.mkStrLit m, Syntax.mkStrLit u, codeT, p?.getD (Syntax.mkStrLit (if isOk then "" else "upstream error"))]])
  | .withProc cmd polls? code out? =>
      let pollsT : Term := polls?.elim (Syntax.mkNumLit "0") (⟨·.raw⟩)
      letR stId (← mkAppC ``Qed.Server.Eval.pushProcStub #[stId, ← `(Qed.Server.Eval.ProcStub.mk $(Syntax.mkStrLit cmd) [] (Except.ok { exitCode := $(← mkAscribePure ⟨code.raw⟩ (mkCIdent ``UInt32)), stdout := $(out?.getD (Syntax.mkStrLit "")), stderr := "" }) false $pollsT)])
  | .withOidc stubT => letR envId (← mkAppC ``Qed.Server.Eval.pushOidcStub #[envId, stubT])
  | .seedDb tblRowId tblStr rows =>
      let rowsT ← match rows with | .inl elems => mkListLitPure (← mapPQ elems (mkAscribePure · tblRowId)) | .inr v => mkAscribePure v (← mkAppC ``List #[tblRowId])
      letR stId (← mkAppC ``Qed.Server.Eval.seedDbRows #[stId, Syntax.mkStrLit tblStr, mkIdentFrom tblRowId (tblRowId.getId ++ `schema), mkIdentFrom tblRowId (tblRowId.getId ++ `encodeRow), rowsT])
  | .callRpc execLam _ reqTy respTy args =>
      mkEvalStep (← mkAppTermsPure execLam #[ctxId, ← mkAscribePure (← buildTupleValPure args) reqTy]) fun evVal => do
        mkLetBindTerm resId.raw (some (← mkAppC ``Except #[mkCIdent ``Qed.Server.ApiError, respTy])) evVal rest
  | .callHelper defId usedEnvs takesCtx isMonadic isFallible args =>
      let (callE, envDecls) := (← mkAppTermsPure defId (usedEnvs.map (⟨·.raw⟩) ++ (if takesCtx then #[⟨ctxId.raw⟩] else #[]) ++ args), c.envDecls.filter fun e => usedEnvs.any (·.getId == e.ident.getId))
      if isMonadic || !envDecls.isEmpty then
        let monE ← if isMonadic then pure callE else if isFallible then mkAppC ``Pure.pure #[callE] else `(Pure.pure (Except.ok (α := Qed.Server.ApiError) $callE))
        mkEval (← wrapWithEnvDeclsPure envDecls monE none).1
      else letR resId callE
  | .callJob jobsId idx retBool =>
      let someBody ← if retBool then `(match _j.runWorkM? with | Option.some _f => _f (m := Qed.Server.ThreadProg $(ctx.stateTy)) | Option.none => Pure.pure (Except.ok false))
        else `(_j.runM (m := Qed.Server.ThreadProg $(ctx.stateTy)))
      mkEval (← `(match ($jobsId)[$(Syntax.mkNumLit (toString idx))]? with | Option.some _j => $someBody | Option.none => Pure.pure (Except.error (Qed.Server.ApiError.internal "missing job"))))
  | .reqHttp dispId mStr pStr =>
      mkEvalStep (← mkAppTermsPure dispId #[ctxId, Syntax.mkStrLit mStr, Syntax.mkStrLit pStr]) fun evVal => do
        mkLetBindTerm resId.raw none evVal (← mkLetBindTerm statusId.raw (some (mkCIdent ``Nat)) (← mkAppC ``Qed.Server.Eval.httpStatus #[resId])
          (← mkLetBindTerm bodyId.raw (some (mkCIdent ``String)) (← mkAppC ``Qed.Server.Eval.httpBody #[resId]) rest))
  | .check chk =>
      let eqP (fn : Name) (args : Array Term := #[]) := do mkPropEqTrue (← mkAppC fn (args.push resId))
      let chkT ← match chk with
        | .ok .pureVal (some vT) => `($resId:ident = $vT)
        | .ok .pureVal none      => pure (mkCIdent ``True)
        | .ok .httpRoute v?      => eqP (if v?.isSome then ``Qed.Server.Eval.isHttpOkEq else ``Qed.Server.Eval.isHttpOk) (v?.elim #[] (#[·]))
        | .ok (.domainRpc _) v?  => eqP (if v?.isSome then ``Qed.Server.Eval.isDomainOkEq else ``Qed.Server.Eval.isDomainOk) (v?.elim #[] (#[·]))
        | .ok .apiFallible v?    => eqP (if v?.isSome then ``Qed.Server.Eval.isOkEq else ``Qed.Server.Eval.isOk) (v?.elim #[] (#[·]))
        | .errAny (.domainRpc _) => eqP ``Qed.Server.Eval.isDomainErr
        | .errAny _              => eqP ``Qed.Server.Eval.isErr
        | .errCode cNum          => eqP ``Qed.Server.Eval.isErrCode #[⟨cNum.raw⟩]
        | .errTag errTy tagId msg? =>
            let tagDot : Term := ⟨Syntax.node (.fromRef tagId) ``Lean.Parser.Term.dotIdent #[Syntax.atom (.fromRef tagId) ".", tagId.raw]⟩
            let tagT ← mkAscribePure tagDot ⟨errTy.raw⟩
            let msgOptT ← mkOptTermPure msg?
            eqP ``Qed.Server.Eval.isDomainErrTag #[tagT, msgOptT]
        | .errMsg (.domainRpc _) mT => eqP ``Qed.Server.Eval.isDomainErrMsg #[mT]
        | .errMsg _ mT              => eqP ``Qed.Server.Eval.isErrMsg #[mT]
        | .status vT => `($statusId = $vT) | .prop p => pure p
      foldrPQ srvExTraceSpecs (← `(($chkT) ∧ ($rest))) fun (nm, path) body => do
        if !termMentionsRoot nm.toString chkT then return body
        mkLetBindTerm (mkIdent nm).raw none (← foldProjTermsPure stId.raw ⟨stId.raw⟩ path) body

@[noinline] private def elabSrvExamples (isService : Bool) (exampleClauses : Array Syntax)
    (serviceMethods : Array ServiceMethodInfo := #[]) (rpcWireMap : Std.HashMap String (Term × Term × Option Ident × Term) := {})
    (jobMap : Std.HashMap String (Bool × Nat) := {}) : SrvElabM Unit := do
  if exampleClauses.isEmpty then return
  let c ← read
  let (stateTy, initShared) ← runSrvPQ do
    if c.hasState then return (⟨c.stateId.raw⟩, ⟨(c.subId `initState).raw⟩) else return (← `(Unit), ← `(()))
  let (envId, stId, ctxId) := (mkIdent `_env, mkIdent `_st, mkIdent `_ctx)
  let (savedLog0, savedTasks0) := ((← get).messages, (← get).snapshotTasks)
  let (_, launched) ← foldlSrv exampleClauses (({} : Std.HashSet Name), (#[] : Array (Ident × Nat × Nat × Nat × Nat × Nat × Nat × Term))) fun (seen, acc) rawExStx => do
    let (doc?, exStx) := unwrapDocClause rawExStx; let exId : Ident := ⟨exStx.getArg 1⟩; let exNm := exId.getId.eraseMacroScopes
    if seen.contains exNm then srvErrAt exId s!"duplicate `example {exNm}` in `{c.srvName}`"
    let exCtx : SrvExCtx := { c, isService, serviceMethods, rpcWireMap, jobMap, stateTy, exNm }
    let body := exStx.getArg 3
    let rawItems := if body.getKind == `Qed.Server.srvExInline then
        #[body.getArg 0, Syntax.node (.fromRef body) `Qed.Server.srvExExpect #[Syntax.atom (.fromRef body) "expect", body.getArg 2]]
      else (body.getArg 0).getArgs
    let (steps, _) ← liftM <| foldlCmd rawItems (#[], .apiFallible) (parseOneSrvExStep exCtx)
    let thmId := c.subId (Name.mkSimple s!"example_{exNm}") exId
    let (fullProp, cmdFast) ← withRef exId <| runSrvPQ do
      let bodyProp ← foldrPQ steps (← `(True)) (compileOneSrvExStepPure exCtx envId stId ctxId)
      let fp ← if termMentionsRoot "_ctx" bodyProp then `(let $ctxId:ident : Qed.Server.RequestCtx := {}; $bodyProp) else pure bodyProp
      let fp ← if termMentionsRoot "_st" fp then `(let $stId:ident : Qed.Server.Eval.EvalState $stateTy := { shared := $initShared }; $fp) else pure fp
      let fp ← if termMentionsRoot "_env" fp then `(let $envId:ident : Qed.Server.Eval.EvalEnv := {}; $fp) else pure fp
      return (fp, ← noUnusedVarsPure (← `(command| $[$doc?:docComment]? private theorem $thmId:ident : $fp:term := by qedCloseServerExample)))
    let stBefore ← get; withSrvNoInfo (elabSrvCmd cmdFast); liftM (liftTermElabM Meta.resetCache); let stAfter ← get
    let ((r0, u0), (r1, u1)) := (Qed.Diag.msgLogMark stBefore.messages, Qed.Diag.msgLogMark stAfter.messages)
    return (seen.insert exNm, acc.push (exId, r0, r1, u0, u1, stBefore.snapshotTasks.size, stAfter.snapshotTasks.size, fullProp))
  deferSrvProof do
    let cur ← get
    let failed := launched.filter fun (_, r0, r1, u0, u1, t0, t1, _) =>
      Qed.Diag.hasSliceErr cur.messages.reported r0 r1 || Qed.Diag.hasSliceErr cur.messages.unreported u0 u1 ||
      (cur.snapshotTasks.extract t0 t1).any (Qed.Diag.snapshotTreeHasErrors 64 ·.get)
    if failed.isEmpty then return true
    modify fun s => { s with messages := savedLog0, snapshotTasks := savedTasks0 }
    foldlCmd failed () fun _ (exId, r0, r1, u0, u1, _, _, fp) => do
      let (beforeR, beforeU) := Qed.Diag.msgLogMark (← get).messages
      elabPureCmd (what := s!"example `{exId.getId}`") (ref? := some exId.raw) `(command| example : $fp:term := by qedDiagnoseServerExample)
      if !Qed.Diag.hasNewLogErrors (← get).messages beforeR beforeU then
        let mut replayed := false
        for i in [r0:min r1 cur.messages.reported.size] do
          let m := cur.messages.reported[i]!
          if m.severity == .error then logErrorAt exId m.data; replayed := true
        for i in [u0:min u1 cur.messages.unreported.size] do
          let m := cur.messages.unreported[i]!
          if m.severity == .error then logErrorAt exId m.data; replayed := true
        if !replayed then logErrorAt exId m!"example proof failed kernel verification; check for opaque primitives or private constructors"
    return false

/-! ## Unified `server` & `service` Command Elaborator -/

@[noinline] private def withCmdRollback (failedReg : SimplePersistentEnvExtension Name (NameMap Name)) (fullName : Name) (run : Nat → Nat → CommandElabM Unit) : CommandElabM Unit := do
  let (savedEnv, priorLog, priorTasks) := (← getEnv, (← get).messages, (← get).snapshotTasks.size)
  let ((priorRep, priorUnrep), priorKinds) := (Qed.Diag.msgLogMark priorLog, priorLog.loggedKinds)
  let rollback : CommandElabM Unit := do
    setEnv (failedReg.addEntry savedEnv fullName)
    modify fun s => let m := s.messages; { s with messages := { reported := Qed.Diag.filterNewWarnings m.reported priorRep, unreported := Qed.Diag.filterNewWarnings m.unreported priorUnrep, loggedKinds := priorKinds } }
  try run priorRep priorUnrep catch ex => rollback; throw ex
  let asyncErr := ((← get).snapshotTasks.extract priorTasks (← get).snapshotTasks.size).any fun t => Qed.Diag.snapshotTreeHasErrors 64 t.get
  if Qed.Diag.hasNewLogErrors (← get).messages priorRep priorUnrep || asyncErr then rollback

@[noinline] private def elabHelpersLoop (isService : Bool) (helperClauses : Array Syntax) : SrvElabM (Option (Array ServiceMethodInfo × Array SrvHelperSig × Array Ident)) :=
  foldOptSrv helperClauses (#[], #[], #[]) fun (mInfos, hSigs, shIds) hlc => do
    let some (mi?, hs, sh) ← withReader (fun (c : SrvElabCtx) => { c with helpers := hSigs, statefulHelperIds := shIds }) (elabStatelessOrHelperFn isService hlc) | return none
    return some (mi?.elim mInfos mInfos.push, hSigs.push hs, shIds ++ sh)

@[noinline] private def elabMetaInvs (metaInvs : Array (Ident × Array Syntax)) (leaves : Array (String × Name)) : SrvElabM Unit := do
  let c ← read
  let aliases : Array (String × Term) := leaves.map fun (s, l) => (s, c.subId l)
  let unfolds : Array Name := leaves.map fun (_, l) => c.fullSrvName ++ l
  foldlSrv metaInvs () fun _ (invId, exprs) =>
    liftM <| Qed.Verify.Core.elabStaticMetaInv c.srvName.toString (c.fullSrvName ++ invId.getId.eraseMacroScopes) aliases unfolds invId exprs

@[noinline] private def elabServerBody (b : ParsedServerBlock) (isStateless : Bool) : SrvElabM Bool := do
  let c ← read
  if c.hasState then unless (← elabServerStateCmds b.stateDecls) do return false
  if isStateless then withSrvNoInfo <| elabSrvPure (mkMarkerThmPure (c.subId `is_stateless))
  let some chanHeaders ← foldOptSrv b.chanClauses #[] (fun hs cc => Option.map hs.push <$> elabServerChannelHeader (hs.map (·.chStr)) cc) | return false
  withReader (fun (c : SrvElabCtx) => { c with chanSigs := chanHeaders.map (·.sig) }) do
    let some (_, helperSigs, statefulHelperIds) ← elabHelpersLoop false b.helperClauses | return false
    withReader (fun (c : SrvElabCtx) => { c with helpers := helperSigs, statefulHelperIds }) do
      let beforeInfo? ← match b.beforeClause? with | none => pure none | some bc => match ← elabUnitSrvHook "before" `_before bc (suiteStmts (bc.getArg 2)) with | some br => pure (some br) | none => return false
      let emitDirect := !b.exampleClauses.isEmpty
      let some (methodInfos, rpcWireMap, dispatchArms) ← foldOptSrv b.fnClauses (#[], {}, #[]) (fun (ms, wm, arms) fc => do
        let some (info, wireTys, arm) ← elabServerFnClause ms fc beforeInfo? emitDirect | return none
        return some (ms.push info, wm.insert info.name wireTys, arms.push arm)) | return false
      let some (wsDispatchArms, wsProjectArms, wsHasBlocking) ← foldOptSrv chanHeaders (#[], #[], false) (fun (da, pa, blk) hdr => do
        let some (cArms, pArm?, cBlk) ← elabServerChannelBody hdr beforeInfo? | return none
        return some (da ++ cArms, pArm?.elim pa pa.push, blk || cBlk)) | return false
      let some (httpRoutes, httpDispatchArms, blockingHttpRoutes, cookieHttpRoutes, sseHttpRoutes, nonCookieHttpRoutes, hasOidcRoute) ← foldOptSrv b.httpClauses.zipIdx (#[], #[], #[], #[], #[], #[], false) (fun (rts, arms, bhs, cks, sses, ncs, oidc) (hc, idx) => do
        let some (rt, arm, isBlk, hasCk, hasSse, isOidc) ← elabServerHttpRouteClause idx rts hc beforeInfo? | return none
        let pair := (rt.method, rt.path)
        return some (rts.push rt, arms.push arm, if isBlk then bhs.push pair else bhs, if hasCk then cks.push pair else cks, if hasSse then sses.push pair else sses, if !rt.acceptsCookieSession then ncs.push pair else ncs, oidc || isOidc)) | return false
      let some (jobNames, jobMap) ← elabServerJobs methodInfos b.jobClauses | return false
      let elabHook? (lbl : String) (leaf : Name) (c? : Option Syntax) := match b.authDecl?, c? with | some (_, ai), some hc => Option.map some <$> elabServerAuthHook lbl leaf ai hc | _, _ => pure (some none)
      let some onCreateRun? ← elabHook? "onCreateAccount" `_onCreateAccount b.onCreateAccountClause? | return false
      let some onSignInRun? ← elabHook? "onSignIn" `_onSignIn b.onSignInClause? | return false
      if ← hasSrvAnyErrors then return false
      withSrvNoInfo do
        let (origs, devLb) := b.origins?.getD (Qed.Cloud.EnvMap.ofDefault #[], false)
        elabServerDispatchCmds methodInfos dispatchArms (chanHeaders.map (·.chStr)) wsDispatchArms wsProjectArms httpDispatchArms httpRoutes blockingHttpRoutes cookieHttpRoutes sseHttpRoutes nonCookieHttpRoutes wsHasBlocking jobNames onCreateRun? onSignInRun? origs devLb b.csp? (b.rateLimits?.getD #[]) b.proxyHops? b.clientOut? b.staticDir? hasOidcRoute
        elabMetaInvs b.metaInvs #[("secrets", `secrets), ("rpcs", `rpcs), ("routes", `routes)]
      elabSrvExamples false b.exampleClauses #[] rpcWireMap jobMap
      return true

@[noinline] private def elabServerOrServiceCore (isService : Bool) (priorRep priorUnrep : Nat) (stx : Syntax) : CommandElabM Unit := do
  let priorTasks := (← get).snapshotTasks.size
  let (isStateless, srvIdent, clausesStx) := if isService then (false, (⟨stx.getArg 2⟩ : Ident), stx.getArg 4) else ((stx.getArg 2).getNumArgs == 1, (⟨stx.getArg 3⟩ : Ident), stx.getArg 5)
  let srvName := srvIdent.getId; let b ← parseServerClauses srvIdent srvName clausesStx.getArgs (isService := isService)
  if isStateless then if let some (stId, _, _, _) := b.stateDecls[0]? then
    errAt stId s!"`server stateless {srvName}` forbids in-memory `state` field `{stId.getId}`; persist state in a `database` (`use db : ...`) or remove `stateless`"
  let initCtx : SrvElabCtx := {
    priorRep, priorUnrep, priorTasks, srvIdent, srvName, fullSrvName := (← getCurrNamespace) ++ srvName, hasState := !b.stateDecls.isEmpty,
    dbDecls := b.dbDecls, serviceDecls := b.serviceDecls, authDecl? := b.authDecl?, envDecls := b.envDecls,
    stateFieldNames := b.stateDecls.map (·.1.getId.toString), envVarNames := b.envDecls.map (·.ident.getId.toString),
    invs := b.invs, mutInvs := b.mutInvs, deferredProofs := ← IO.mkRef #[], extRootsRef := ← IO.mkRef #[] }
  let bodyOk ← (if isService then do
      let some (methodInfos, _, _) ← elabHelpersLoop true b.helperClauses | return false
      if ← hasSrvAnyErrors then return false
      let (reqSecrets, ownSecrets, usedExts, allDbs, allEnvs) ← collectServerSecretsAndExts
      withSrvNoInfo do
        elabSrvPureCmds do
          let fnMetaTs ← mapPQ methodInfos fun m => mkAppC ``Qed.Server.RpcMeta.mk #[Syntax.mkStrLit m.name, quote m.requiresAuth, quote (!m.dbWrite)]
          return #[← mkStrArrDefPure (initCtx.subId `secrets) reqSecrets,
            ← `(command| def $(initCtx.subId `fns) : Array Qed.Server.RpcMeta := #[$[$fnMetaTs:term],*]),
            ← mkMarkerThmPure (initCtx.subId `_qed_service_marker)]
        elabMetaInvs b.metaInvs #[("secrets", `secrets), ("fns", `fns)]
      elabSrvExamples true b.exampleClauses methodInfos
      modifyEnv fun env => serviceRegistry.addEntry env { serviceName := initCtx.fullSrvName, shortName := srvName.toString, secrets := reqSecrets, ownSecrets, envVars := allEnvs, externalServices := usedExts, databases := allDbs, methods := methodInfos }
      return true
    else elabServerBody b isStateless).run initCtx
  if !bodyOk then return
  discard <| foldlCmd (← initCtx.deferredProofs.get) true fun ok runProof =>
    if ok then do let r ← Elab.withEnableInfoTree false runProof; liftTermElabM Meta.resetCache; return r else pure false

@[noinline] def elabServerCmd : CommandElab := fun stx => do
  withCmdRollback Qed.failedServerRegistry ((← getCurrNamespace) ++ (stx.getArg 3).getId) (fun r b => Qed.Lang.withQedPublicScope false stx (elabServerOrServiceCore false r b stx))
@[noinline] def elabServiceCmd : CommandElab := fun stx => do
  withCmdRollback Qed.Server.failedServiceRegistry ((← getCurrNamespace) ++ (stx.getArg 2).getId) (fun r b => Qed.Lang.withQedPublicScope false stx (elabServerOrServiceCore true r b stx))

/-! ## `fullstack` Command Elaborator & `qedServerMain` -/

private def collectReachableDefns (env : Environment) : Nat → List Name → Std.HashSet Name → Except Name (Std.HashSet Name)
  | _, [], seen => .ok seen | 0, n :: _, _ => .error n
  | fuel + 1, n :: rest, seen =>
      if seen.contains n then collectReachableDefns env fuel rest seen
      else let seen' := seen.insert n
           if Qed.Diag.isToolchainRoot (Qed.Diag.modRootOf env n) then collectReachableDefns env fuel rest seen'
           else match env.find? n with
             | some (.defnInfo d) => collectReachableDefns env fuel (d.value.getUsedConstants.toList ++ rest) seen'
             | some (.opaqueInfo o) => collectReachableDefns env fuel (o.value.getUsedConstants.toList ++ rest) seen'
             | _ => collectReachableDefns env fuel rest seen'

private def peelLams : Nat → Expr → Nat → (Nat × Expr)
  | 0, e, n => (n, e) | f + 1, .lam _ _ b _, n => peelLams f b (n + 1) | _, e, n => (n, e)

private def extractMsgCasesArms? (env : Environment) (msgName : Name) (indVal : InductiveVal) (reconcileName fnName : Name) : Option (Array Expr) := do
  let some (.defnInfo d) := env.find? fnName | none
  let (nCtors, casesOnName, branchStart) := (indVal.ctors.length, msgName ++ `casesOn, indVal.numParams + 2)
  let lamFuel := max 1024 (nCtors + 64)
  let body0 := (peelLams lamFuel d.value 0).2
  if body0.isLambda then none
  let body := if body0.getAppFn.isConstOf reconcileName then (body0.getAppArgs.back?.map fun inner => (peelLams lamFuel inner 0).2).getD body0 else body0
  if body.isLambda then none
  let checkCases (e : Expr) : Option (Array Expr) :=
    let e' := (peelLams lamFuel e 0).2
    if !e'.isLambda && e'.getAppFn.isConstOf casesOnName && e'.getAppArgs.size >= branchStart + nCtors then some (e'.getAppArgs.extract branchStart (branchStart + nCtors)) else none
  (checkCases body).orElse fun _ => do
    let .const matchFn _ := body.getAppFn | none
    let some (.defnInfo md) := env.find? matchFn | none
    let (nLam, mBody) := peelLams lamFuel md.value 0
    if mBody.isLambda || body.getAppArgs.size < nLam then none else checkCases (mBody.instantiateRev (body.getAppArgs.extract 0 nLam))

private def findRpcUrlLit? (srvInfo : ServerInfo) : Nat → Expr → Option (Bool × String)
  | 0, _ => some (true, "")
  | fuel + 1, e => match e with
      | .lit (.strVal s) =>
          if !s.startsWith "/_qed/rpc/" then none
          else match (s.drop 10).toString.splitOn "/" with
            | [sp, mp] => match srvInfo.methods.find? (·.name == mp) with
                | some m => if sp != srvInfo.shortName then some (false, s) else if m.isAsync then some (true, s) else none
                | none => some (false, s)
            | _ => some (false, s)
      | .app f a | .letE _ _ f a _ => match findRpcUrlLit? srvInfo fuel f with | some (false, u) => some (false, u) | r1 => match findRpcUrlLit? srvInfo fuel a with | some (false, u) => some (false, u) | r2 => r1.orElse fun _ => r2
      | .lam _ _ b _ | .forallE _ _ b _ | .mdata _ b | .proj _ _ b => findRpcUrlLit? srvInfo fuel b | _ => none

private def computeSsrHasBlocking (env : Environment) (srvInfo : ServerInfo) (cliCompName : Name)
    (rpcMap : NameMap (ServerInfo × ServerMethodInfo)) (allHasBlocking : Bool) : Bool :=
  if !allHasBlocking || !srvInfo.methods.any (·.isAsync) then false
  else match env.find? (cliCompName ++ `Msg) with
    | some (.inductInfo indVal) =>
        let (msgName, updName, stepOwnName, recName) := (cliCompName ++ `Msg, cliCompName ++ `update, cliCompName ++ Qed.compStepOwnSub, cliCompName ++ Qed.compReconcileSub)
        match extractMsgCasesArms? env msgName indVal recName updName with
        | none => true
        | some updArms =>
            let stepOwnArms? := if env.contains stepOwnName then extractMsgCasesArms? env msgName indVal recName stepOwnName else none
            let ctorIdxMap : NameMap Nat := indVal.ctors.zipIdx.foldl (init := {}) fun m (c, i) => m.insert c i
            let armExprsFor (idx : Nat) : List Expr := updArms[idx]?.toList ++ (stepOwnArms?.bind (·[idx]?) |>.toList)
            let isBlk (cn : Name) : Bool := (rpcMap.find? cn).any fun (s, m) => s.serverName == srvInfo.serverName && m.isAsync
            let initCtors := [msgName ++ `_onRoute, msgName ++ `_onSession].filter env.contains
            let rec walk : Nat → List Name → List Expr → Std.HashSet Name → NameSet → Bool
              | 0, _, _, _, _ => true | _ + 1, [], [], _, _ => false
              | fuel + 1, wn0, e :: we0, seenN, sc0 =>
                  if (findRpcUrlLit? srvInfo 512 e).any (·.1) then true
                  else
                    let (hit, wn, we, sc) := e.getUsedConstants.foldl (init := (false, wn0, we0, sc0)) fun (blk, wn, we, sc) cn =>
                      if blk || isBlk cn || cn == updName then (true, wn, we, sc)
                      else if let some idx := ctorIdxMap.find? cn then if sc.contains cn then (false, wn, we, sc) else (false, wn, armExprsFor idx ++ we, sc.insert cn)
                      else if cn == stepOwnName && stepOwnArms?.isSome then (false, wn, we, sc) else (false, cn :: wn, we, sc)
                    if hit then true else walk fuel wn we seenN sc
              | fuel + 1, n :: wn, [], seenN, sc =>
                  if isBlk n then true else if seenN.contains n then walk fuel wn [] seenN sc
                  else let seenN' := seenN.insert n
                    if Qed.Diag.isToolchainRoot (Qed.Diag.modRootOf env n) then walk fuel wn [] seenN' sc
                    else walk fuel wn (match env.find? n with | some (.defnInfo d) => [d.value] | some (.opaqueInfo o) => [o.value] | _ => []) seenN' sc
            walk 200000 ([cliCompName ++ `startCmd, cliCompName ++ `queries, recName, cliCompName ++ `_specClassify].filter env.contains)
              (initCtors.flatMap fun c => (ctorIdxMap.find? c).elim [] armExprsFor) {} (initCtors.foldl (·.insert ·) {})
    | _ => true

@[noinline] private def verifyFullstackRpcClosure (env : Environment) (fsName : Name) (srvInfo : ServerInfo) (cliIdent : Ident) (resolvedCli cliCompName : Name) : CommandElabM Bool := do
  let rpcMap := (serverRegistry.getState env).foldl (init := ({} : NameMap (ServerInfo × ServerMethodInfo))) fun acc _ s =>
    s.methods.foldl (init := acc) fun a m => (if m.rawRpcConst != .anonymous then a.insert m.rawRpcConst (s, m) else a).insert (s.serverName ++ Name.mkSimple m.name) (s, m)
  let fsChanMap := (Qed.channelRegistry.getState env).foldl (init := ({} : NameMap Qed.ChannelInfo)) fun acc _ ch =>
    match ch.kind with | .fullstack .. => let a := if ch.subHelperConst != .anonymous then acc.insert ch.subHelperConst ch else acc; if ch.sendHelperConst != .anonymous then a.insert ch.sendHelperConst ch else a | _ => acc
  let visited ← match collectReachableDefns env 300000 [resolvedCli] {} with
    | .ok s => pure s | .error p => errAt cliIdent s!"`fullstack {fsName}`: RPC endpoint closure analysis exceeded fuel limit while inspecting `{p}`"
  let allHasBlocking ← foldlCmd visited.toArray false fun blk n => do
    if let some ch := fsChanMap.find? n then
      if ch.ownerName != srvInfo.serverName then errAt cliIdent s!"`fullstack {fsName}` mounts `server {srvInfo.shortName}`, but client `{cliIdent.getId}` subscribes to WebSocket channel `{ch.ownerShort}.{ch.channelName}` on unmounted server `{ch.ownerShort}`"
    let mut blk := blk
    if let some (otherSrv, mInfo) := rpcMap.find? n then
      if otherSrv.serverName != srvInfo.serverName then errAt cliIdent s!"`fullstack {fsName}` mounts `server {srvInfo.shortName}`, but client `{cliIdent.getId}` calls RPC `{otherSrv.shortName}.{mInfo.name}` on unmounted server `{otherSrv.shortName}`"
      else if mInfo.isAsync then blk := true
    let root := Qed.Diag.modRootOf env n
    if root != `Qed && root != `Js && root != `Cli then if let some (.defnInfo d) := env.find? n then
      match findRpcUrlLit? srvInfo 2048 d.value with
      | some (false, url) => errAt cliIdent s!"`fullstack {fsName}` mounts `server {srvInfo.shortName}` (methods: [{String.intercalate ", " (srvInfo.methods.toList.map (·.name))}]), but client `{cliIdent.getId}` targets invalid RPC endpoint `{url}`"
      | some (true, _) => blk := true | none => pure ()
    return blk
  return computeSsrHasBlocking env srvInfo cliCompName rpcMap allHasBlocking

@[noinline] def elabFullstackCmd : CommandElab := fun stx => Qed.Lang.withQedPublicScope false stx do
  let doc? := extractOptDoc (stx.getArg 0)
  let fsIdent : Ident := ⟨stx.getArg 2⟩; let (fsName, currNs) := (fsIdent.getId, ← getCurrNamespace)
  let (srvIdent?, cliIdent?, title?) ← foldlCmd (stx.getArg 4).getArgs ((none : Option Ident), (none : Option Ident), (none : Option String)) fun (s?, c?, t?) cl => do
    match cl.getKind with
    | `Qed.Server.fsServerClause => return (← setOptOnce s? cl "`server` clause in `fullstack`" (pure ⟨cl.getArg 1⟩), c?, t?)
    | `Qed.Server.fsClientClause => return (s?, ← setOptOnce c? cl "`client` clause in `fullstack`" (pure ⟨cl.getArg 1⟩), t?)
    | `Qed.Server.fsTitleClause  => return (s?, c?, ← setOptOnce t? cl "`title` clause in `fullstack`" (pure (⟨cl.getArg 1⟩ : TSyntax `str).getString))
    | _ => errAt cl "unexpected clause in `fullstack` block"
  let some srvIdent := srvIdent? | errAt fsIdent s!"`fullstack {fsName}` must specify `server <ServerName>`"
  let some cliIdent := cliIdent? | errAt fsIdent s!"`fullstack {fsName}` must specify `client <AppName>`"
  let (env, openDecls) := (← getEnv, ← getOpenDecls)
  let some srvInfo := Qed.Diag.lookupNameMapExt? serverRegistry env currNs openDecls srvIdent.getId
    | if (Qed.Diag.lookupNameMapExt? Qed.failedServerRegistry env currNs openDecls srvIdent.getId).isSome then return
      errAt srvIdent s!"unknown `server` `{srvIdent.getId}` in `fullstack {fsName}`"
  if srvInfo.staticDir?.isSome then
    errAt srvIdent s!"`fullstack {fsName}` cannot mount `server {srvInfo.shortName}` because it declares `static`; remove `static` or build `{srvInfo.shortName}` standalone"
  let cliTarget := resolveAppTargetIdent env currNs cliIdent
  let resolvedCli ← try liftCoreM <| realizeGlobalConstNoOverloadWithInfo cliTarget catch _ =>
    if ← liftCoreM (Qed.isFailedComponent cliIdent.getId) then return
    if (← liftCoreM (Qed.lookupComponent? cliIdent.getId)).isSome then errAt cliIdent s!"component `{cliIdent.getId}` in `fullstack {fsName}` is not a top-level mountable app (remove `prop`, `bind`, `children`, `event`, and uninitialized `state` fields)"
    else errAt cliIdent s!"unknown `client` `{cliIdent.getId}` in `fullstack {fsName}`; specify a top-level `component` or `Qed.App` value"
  let fsLbl := s!"fullstack `{fsName}`"
  elabPureCmd `(command| $[$doc?:docComment]? abbrev $(mkIdentFrom fsIdent (fsName ++ `clientApp)) := $cliTarget) (what := fsLbl) (ref? := some fsIdent.raw)
  let cliCompName := if resolvedCli.getString! == "app" then resolvedCli.getPrefix else resolvedCli
  let ssrHasBlocking ← verifyFullstackRpcClosure env fsName srvInfo cliIdent resolvedCli cliCompName
  let pageTitle := title?.getD fsName.toString; let srvShortLit := Syntax.mkStrLit srvInfo.shortName
  elabPureCmds (what := fsLbl) (ref? := some fsIdent.raw) do
    let mut cmds : Array (TSyntax `command) := #[]
    if env.contains (cliCompName ++ `usedRpcs) then
      let (usedRpcsId, srvMethodsId, epThmId) := (mkIdentFrom cliIdent (cliCompName ++ `usedRpcs), mkIdentFrom srvIdent (srvInfo.serverName ++ `methods), mkIdentFrom fsIdent (fsName ++ `rpc_endpoints_valid))
      cmds := cmds ++ #[
        ← `(command| theorem $epThmId : ∀ ep ∈ $usedRpcsId, ep.1 = $srvShortLit ∧ ep.2 ∈ $srvMethodsId := by first | qedCloseGroundKernel | decide),
        ← `(command| theorem $(mkIdentFrom fsIdent (fsName ++ `ssr_rpc_closure_complete)) (dispatchMethod : String → ByteArray → Except String ByteArray) (ep : String × String) (hep : ep ∈ $usedRpcsId) (reqBody : ByteArray) :
            Qed.ssrDispatchRpc $srvShortLit $srvMethodsId dispatchMethod "POST" ("/_qed/rpc/" ++ ep.1 ++ "/" ++ ep.2) reqBody = dispatchMethod ep.2 reqBody :=
          Qed.ssr_rpc_closure_complete $srvShortLit $srvMethodsId $usedRpcsId $epThmId dispatchMethod (by decide) (by decide) ep hep reqBody)]
    if env.contains (cliCompName ++ `usedChannels) then
      cmds := cmds.push (← `(command| theorem $(mkIdentFrom fsIdent (fsName ++ `ws_endpoints_valid)) : ∀ ch ∈ $(mkIdentFrom cliIdent (cliCompName ++ `usedChannels)), ch.1 = $srvShortLit ∧ ch.2 ∈ $(mkIdentFrom srvIdent (srvInfo.serverName ++ `channels)) := by first | qedCloseGroundKernel | decide))
    return cmds ++ #[
      ← `(command| def $(mkIdentFrom fsIdent (fsName ++ `title)) : String := $(Syntax.mkStrLit pageTitle)),
      ← `(command| def $(mkIdentFrom fsIdent (fsName ++ `ssrHasBlocking)) : Bool := $(quote ssrHasBlocking))]
  modifyEnv fun e => fullstackRegistry.addEntry e { fullstackName := currNs ++ fsName, serverName := srvInfo.serverName, title := pageTitle, ssrHasBlocking }

@[noinline] private def mkRouteArrPure (routes : Array (String × String)) : PureQuotM Term := do
  mkArrLitPure (← mapPQ routes fun (m, p) => mkPairPure (Syntax.mkStrLit m) (Syntax.mkStrLit p))

private def dbEffectConsts : Array Name := #[
  ``Qed.Server.ServerEffect.dbExec, ``Qed.Server.ServerEffect.dbExecDdl, ``Qed.Server.ServerEffect.dbTxBegin,
  ``Qed.Server.ServerEffect.dbTxExec, ``Qed.Server.ServerEffect.dbTxCommit, ``Qed.Server.ServerEffect.dbTxRollback,
  ``Qed.Server.MonadServer.dbExec, ``Qed.Server.MonadServer.dbExecDdl, ``Qed.Server.MonadServer.dbTxBegin,
  ``Qed.Server.MonadServer.dbTxExec, ``Qed.Server.MonadServer.dbTxCommit, ``Qed.Server.MonadServer.dbTxRollback]
private def outboundEffectConsts : Array Name := #[``Qed.Server.ServerEffect.httpCall, ``Qed.Server.MonadServer.httpCall]
private def computeServerCaps (env : Environment) (srvInfo : ServerInfo) : Bool × Bool :=
  let (baseDb, baseOut) := (!srvInfo.databases.isEmpty, !srvInfo.externalServices.isEmpty)
  let roots := [srvInfo.serverName ++ `dispatchM, srvInfo.serverName ++ `httpDispatchM, srvInfo.serverName ++ `wsDispatchM, srvInfo.serverName ++ `authHookM, srvInfo.serverName ++ `jobs].filter env.contains
  match collectReachableDefns env 300000 roots {} with
  | .error _ => (true, true)
  | .ok seen => (baseDb || dbEffectConsts.any seen.contains, baseOut || outboundEffectConsts.any seen.contains)

@[noinline] private def mkServerMainCmdPure (targetIdent : Ident) (fsInfo? : Option FullstackInfo) (srvInfo : ServerInfo)
    (authOrigins : Qed.Cloud.EnvMap (Option String)) (devExtDefaults : Array (String × String)) (usesDb usesOutbound isDevBuild : Bool) : PureQuotM (TSyntax `command) := do
  let srvId (leaf : Name) : Ident := mkIdentFrom targetIdent (srvInfo.serverName ++ leaf)
  let dbCfgIds : Array Term := srvInfo.databases.map (mkIdentFrom targetIdent ·)
  let (argsId, boxId, atomicId, envId, plainSrvId, stDirId, portId, devId, wrkId, extId) := (mkIdent `args, mkIdent `_stateBox, mkIdent `_atomicInst, mkIdent `_srvEnv, mkIdent `_plainSrv, mkIdent `staticDir, mkIdent `port, mkIdent `devMode, mkIdent `numWorkers, mkIdent `_devExts)
  let (ctxV, mV, reqV, pV, kV, chV, parV, payV, blkV, srvV) := (mkIdent `_ctx, mkIdent `_m, mkIdent `_req, mkIdent `_p, mkIdent `_k, mkIdent `_ch, mkIdent `_par, mkIdent `_pay, mkIdent `_blk?, mkIdent `_srv)
  let (initDbCheck, primaryDbOpt) := (← if dbCfgIds.isEmpty then mkAppC ``Pure.pure #[mkCIdent ``Bool.true] else mkAppC `Qed.Server.Native.initDatabases #[← mkArrLitPure dbCfgIds], ← mkOptTermPure dbCfgIds[0]?)
  let capsTerm ← mkAppC `Qed.Server.Native.NativeCapabilities.mk #[
    ← mkOptTermPure (if usesDb then some (mkCIdent `Qed.Server.Native.NativeDbHooks.live) else none),
    ← mkOptTermPure (if srvInfo.authConfig?.isSome || srvInfo.usesSystemOidc then some (mkCIdent `Qed.Server.Native.NativeOidcHooks.live) else none),
    ← mkOptTermPure (if usesOutbound then some (mkCIdent `Qed.Server.Native.NativeOutboundHooks.live) else none)]
  let callPoly (fnId : Ident) (srvInst : Term) (extraArgs : Array Term) : PureQuotM Term := do
    if srvInfo.hasState then `(@$fnId IO _ $srvInst $atomicId $extraArgs*) else `(@$fnId IO _ $srvInst $extraArgs*)
  let mkSinkRun (fnId : Ident) (args : Array Term) (ck sse : Bool) : PureQuotM Term := do
    if !ck && !sse then mkAppC `Qed.Server.Native.runPlain #[← callPoly fnId plainSrvId args]
    else let c ← callPoly fnId srvV args
         mkAppC (if ck && sse then `Qed.Server.Native.runCookieSse else if ck then `Qed.Server.Native.runCookie else `Qed.Server.Native.runSse) #[envId, ← `(fun $srvV:ident => $c)]
  let ioJobsTerm ← if srvInfo.jobs.isEmpty then mkArrLitPure #[] else `(($(srvId `jobs)).map (·.toIoJob $plainSrvId $atomicId))
  let initSt ← if srvInfo.hasState then pure (srvId `initState : Term) else mkAscribePure (mkCIdent ``Unit.unit) (mkCIdent ``Unit)
  let mkBoxT ← mkAppC `Qed.Server.Prim.mkStateBox #[initSt]
  let (originsT, devLbT, cspT, rlT, phT, authOrigT, devExtDefsT) ← mkServerPolicyTermsPure srvInfo authOrigins devExtDefaults isDevBuild
  let isJobsOnly := fsInfo?.isNone && srvInfo.methods.isEmpty && srvInfo.channels.isEmpty && !srvInfo.hasHttpRoutes && !srvInfo.hasOnCreateAccount && !srvInfo.hasOnSignIn
  let devExpr : Term := if isDevBuild then (devId : Term) else mkCIdent ``Bool.false
  let devExtsExpr : Term ← if isDevBuild then `($extId ++ $devExtDefsT) else mkListLitPure #[]
  let (parseCli?, runnerCall) ← if isJobsOnly then
      let jobsCall ← mkAppC `Qed.Server.Native.runConcreteJobsOnly #[quote srvInfo.shortName, ioJobsTerm, argsId, quote isDevBuild]
      let p? ← if isDevBuild then some <$> mkAppC `Qed.Server.Native.parseDevJobsCliArgs #[argsId] else pure none
      pure (p?, jobsCall)
    else
      let (rpcArgs, rpcPlain) := ((#[ctxV, mV, reqV] : Array Term), ← mkSinkRun (srvId `dispatchM) #[ctxV, mV, reqV] false false)
      let rpcDispatchFn ← if srvInfo.cookieRpcMethods.isEmpty then `(fun $ctxV:ident $mV:ident $reqV:ident => $rpcPlain)
        else do let (ckA, rpcCk) := (← mkArrLitPure (srvInfo.cookieRpcMethods.map (Syntax.mkStrLit · : String → Term)), ← mkSinkRun (srvId `dispatchM) rpcArgs true false)
                `(fun $ctxV:ident $mV:ident $reqV:ident => if ($ckA).contains $mV then $rpcCk else $rpcPlain)
      let wsDispatchOpt ← mkOptTermPure (← if srvInfo.channels.isEmpty then pure none else do
        let wsPlain ← callPoly (srvId `wsDispatchM) plainSrvId #[ctxV, kV, chV, parV, payV]
        if !srvInfo.wsHasBlocking then some <$> `(fun _ $ctxV:ident $kV:ident $chV:ident $parV:ident $payV:ident => $wsPlain)
        else do let wsBlk ← callPoly (srvId `wsDispatchM) (← mkAppC `Qed.Server.Native.mkWsBlkSrvInst #[envId, mkIdent `_br]) #[ctxV, kV, chV, parV, payV]
                some <$> `(fun $blkV:ident $ctxV:ident $kV:ident $chV:ident $parV:ident $payV:ident => match $blkV:ident with | some _br => $wsBlk | none => $wsPlain))
      let httpDispatchOpt ← mkOptTermPure (← if !srvInfo.hasHttpRoutes then pure none else do
        let (isIn, runH) := (mkCIdent `Qed.Server.Native.isRouteIn, mkSinkRun (srvId `httpDispatchM) #[ctxV, mV, pV])
        let guardR (rs : Array (String × String)) (tM eM : PureQuotM Term) :=
          if rs.isEmpty then eM else do let (a, t, e) := (← mkRouteArrPure rs, ← tM, ← eM); `(if $isIn $a $mV $pV then $t else $e)
        let body ← guardR srvInfo.cookieHttpRoutes (guardR srvInfo.sseHttpRoutes (runH true true) (runH true false)) (guardR srvInfo.sseHttpRoutes (runH false true) (runH false false))
        some <$> `(fun $ctxV:ident $mV:ident $pV:ident => $body))
      let authHookOpt ← mkOptTermPure (← if !(srvInfo.hasOnCreateAccount || srvInfo.hasOnSignIn) then pure none else some <$> `(fun $ctxV:ident $kV:ident => $(← mkSinkRun (srvId `authHookM) #[ctxV, kV] true false)))
      let metaTerm ← mkAppC `Qed.Server.Native.FullstackMeta.mk #[
        quote (fsInfo?.map (·.title) |>.getD srvInfo.shortName), quote srvInfo.shortName, srvId `secrets, portId, stDirId, devExpr, wrkId,
        ← mkOptTermPure (some (← mkArrLitPure (srvInfo.methods.filterMap fun m => if m.isAsync then some (Syntax.mkStrLit m.name) else none))),
        ← mkOptTermPure (srvInfo.authConfig?.map (mkIdentFrom targetIdent ·)), ← mkPairPure (quote srvInfo.hasOnCreateAccount) (quote srvInfo.hasOnSignIn),
        primaryDbOpt, ← mkOptTermPure (if srvInfo.hasWsProject then some (srvId `wsProject) else none),
        ← mkOptTermPure (some (← mkRouteArrPure srvInfo.blockingHttpRoutes)), ← mkOptTermPure (some (quote (fsInfo?.map (·.ssrHasBlocking) |>.getD false))), ← mkOptTermPure (some (quote srvInfo.wsHasBlocking)),
        ← mkOptTermPure (some (← mkRouteArrPure srvInfo.nonCookieHttpRoutes)), originsT, devLbT, cspT, rlT, phT, authOrigT]
      let commonArgs := #[metaTerm, rpcDispatchFn, wsDispatchOpt, httpDispatchOpt, ioJobsTerm, authHookOpt]
      let runner ← match fsInfo? with
        | some fsInfo => mkAppC `Qed.Server.Native.runConcreteFullstack (#[capsTerm, (mkIdentFrom targetIdent (fsInfo.fullstackName ++ `clientApp) : Term)] ++ commonArgs)
        | none => mkAppC `Qed.Server.Native.runConcreteServer (#[capsTerm] ++ commonArgs)
      let parseFn := if isDevBuild then `Qed.Server.Native.parseDevServerCliArgs else `Qed.Server.Native.parseProdServerCliArgs
      pure (some (← mkAppC parseFn #[argsId, Syntax.mkStrLit (srvInfo.staticDir?.getD "dist")]), runner)
  let (mkEnvT, mkPlainT, mkAtomicT) := (← mkAppC `Qed.Server.Native.mkNativeSrvEnv #[capsTerm, primaryDbOpt, devExpr, devExtsExpr], ← mkAppC `Qed.Server.Native.mkPlainSrvInst #[envId], ← mkAppC `Qed.Server.Native.withStateBox #[boxId])
  let bodyCore ← `(do if !(← $initDbCheck:term) then return 1
                      let $boxId:ident ← $mkBoxT:term; let $atomicId:ident := $mkAtomicT:term; let $envId:ident ← $mkEnvT:term; let $plainSrvId:ident := $mkPlainT:term; $runnerCall:term)
  match isJobsOnly, isDevBuild, parseCli? with
  | true, false, _ => `(command| def $(mkIdent `main):ident ($argsId:ident : List String) : IO UInt32 := $bodyCore:term)
  | true, true, some p => `(command| def $(mkIdent `main):ident ($argsId:ident : List String) : IO UInt32 := do match ← $p:term with | Except.error _ => return 1 | Except.ok ($devId:ident, $extId:ident) => $bodyCore:term)
  | false, false, some p => `(command| def $(mkIdent `main):ident ($argsId:ident : List String) : IO UInt32 := do match ← $p:term with | Except.error _ => return 1 | Except.ok ($stDirId:ident, $portId:ident, $wrkId:ident) => $bodyCore:term)
  | _, _, some p => `(command| def $(mkIdent `main):ident ($argsId:ident : List String) : IO UInt32 := do match ← $p:term with | Except.error _ => return 1 | Except.ok ($stDirId:ident, $portId:ident, $devId:ident, $wrkId:ident, $extId:ident) => $bodyCore:term)
  | _, _, none => `(command| def $(mkIdent `main):ident ($argsId:ident : List String) : IO UInt32 := $bodyCore:term)

@[noinline] def elabQedServerMain : CommandElab := fun stx => Qed.Lang.withQedPublicScope false stx do
  let isDevBuild := stx.getKind == ``qedServerMainDevCmd
  let targetIdent : Ident := ⟨stx[1]⟩; let (env, currNs, openDecls) := (← getEnv, ← getCurrNamespace, ← getOpenDecls)
  let lookupShort {α : Type} [Inhabited α] (ext : SimplePersistentEnvExtension α (NameMap α)) (shortOf : α → String) : Option α :=
    (Qed.Diag.lookupNameMapExt? ext env currNs openDecls targetIdent.getId).orElse fun _ => (ext.getState env).toList.findSome? fun (_, v) => if shortOf v == targetIdent.getId.toString then some v else none
  let (fsInfo?, srvInfo) ← match lookupShort fullstackRegistry (·.fullstackName.getString!) with
    | some fsInfo => match (serverRegistry.getState env).find? fsInfo.serverName with | some s => pure (some fsInfo, s) | none => errAt targetIdent s!"internal error: `server` `{fsInfo.serverName}` not found in registry"
    | none => match lookupShort serverRegistry (·.shortName) with | some s => pure (none, s) | none => errAt targetIdent s!"unknown `fullstack` or `server` declaration `{targetIdent.getId}`"
  let (usesDb, usesOutbound) := computeServerCaps env srvInfo
  let authOrigins : Qed.Cloud.EnvMap (Option String) := match srvInfo.authName?.bind (authRegistry.getState env).find? with
    | some ai => { dev := ai.spec.originDev?, preview := ai.spec.originPreview?, staging := ai.spec.originStaging?, prod := ai.spec.originProd? }
    | none => Qed.Cloud.EnvMap.ofDefault none
  let devExtDefaults : Array (String × String) := if !isDevBuild then #[] else
    (externalRegistry.getState env).toList.toArray.filterMap fun (_, ei) =>
      ei.devBaseOrigin?.bind fun db =>
        let sh := ei.serviceName.getString!
        if srvInfo.externalServices.any fun (s, _) => s == sh || s == ei.serviceName.toString then some (sh, db) else none
  elabPureCmd (mkServerMainCmdPure targetIdent fsInfo? srvInfo authOrigins devExtDefaults usesDb usesOutbound isDevBuild) (what := s!"`qedServerMain {targetIdent.getId}`") (ref? := some targetIdent.raw)

end ServerFullElab

initialize do
  Lean.Elab.Command.commandElabAttribute.addBuiltin ``serverCmd ``elabServerCmd elabServerCmd
  Lean.Elab.Command.commandElabAttribute.addBuiltin ``serviceCmd ``elabServiceCmd elabServiceCmd
  Lean.Elab.Command.commandElabAttribute.addBuiltin ``fullstackCmd ``elabFullstackCmd elabFullstackCmd
  Lean.Elab.Command.commandElabAttribute.addBuiltin ``qedServerMainCmd ``elabQedServerMain elabQedServerMain
  Lean.Elab.Command.commandElabAttribute.addBuiltin ``qedServerMainDevCmd ``elabQedServerMain elabQedServerMain

end Qed.Server

end
