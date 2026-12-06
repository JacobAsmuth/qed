module
public import QedElab.Component.Syntax
public import Qed.Resource.Basic
public import Qed.Socket.Basic
public import QedElab.Server.Registry
public import QedElab.Schema.Registry

public section

namespace Qed
section CompElab
open Lean Elab Command Qed.Lang

/-! ## Component Spec Structures & Rewriting -/

structure FieldDecl where mk :: (id : Ident) (ty? def? : Option Term := none) (ty : Term := ⟨.missing⟩) (rawTy? : Option Syntax := none)
structure CompLetDecl where mk :: (binder : Syntax) (names : Array Name) (ty? : Option Term := none) (rawExpr : Syntax) (expr : Term := ⟨.missing⟩)
structure EventDecl where mk :: (id : Ident) (params : Array (Ident × Term))
structure SlotDecl  where mk :: (id : Ident) (def? : Option Term)
structure RouteDecl where mk :: (field : Ident) (ty init : Term) (alts : Array Syntax)
structure CompFnDecl where mk ::
  (id : Ident) (params : Array (Ident × Term)) (retTy? : Option Term := none) (isMutFlag : Bool := false)
  (stmts : Array Syntax := #[]) (capturedFields : Array Name := #[]) (rawParamTys : Array Syntax := #[])
def CompFnDecl.isPure (f : CompFnDecl) : Bool := !f.isMutFlag
def CompFnDecl.isMut  (f : CompFnDecl) : Bool := f.isMutFlag

inductive ViewGuard where
  | ifCond (cond : Syntax) (isThen : Bool)
  | ifLet (pat scrut : Syntax) (isThen : Bool)
  | matchArm (scruts : Array Syntax) (allArmPats : Array (Array (Array Syntax))) (activeIdx : Nat)

structure HoistedSub where mk ::
  (fieldId : Ident) (ctorName : Name) (info : ComponentInfo) (dataProps : Array (Ident × Term))
  (outArms : Array OutArm) (keyExpr? : Option Term := none) (guards : Array ViewGuard := #[])
def HoistedSub.hasLifecycle (h : HoistedSub) : Bool := h.keyExpr?.isSome || !h.guards.isEmpty
structure ResetFormSub where mk :: (ctorName : Name) (draftField : Ident) (schemaName : Name) (parseCall resetCond handler : Term)
structure SiteAssign where mk :: (field : Name) (path : Array Name := #[]) (val? : Option Term := none) deriving Inhabited
structure SetSite where mk ::
  (key : String) (ctor : Name) (params : Array (Ident × Term) := #[]) (assigns : Array SiteAssign := #[])
  (send? : Option Term := none) (stmts? : Option (Array Syntax) := none)
  (isInline : Bool := false) (viewFrames : Array ViewBinderFrame := #[])
structure PortOutDecl where mk :: (id : Ident) (ty : Term)
structure PortInDecl  where mk :: (id argId : Ident) (argTy : Term) (body : Syntax)

structure RpcQuerySpec where mk ::
  (rpcRef : Ident) (srvInfo : ServerInfo) (mInfo : ServerMethodInfo) (args : Array Term)
  (whenPat? : Option (Term × Term × Array Name)) (whenGuards : Array Term) (hasMsgEnsured : Bool)
deriving Inhabited

structure QueryDecl where mk :: (id : Ident) (ty msgTy : Term) (rpc : RpcQuerySpec) deriving Inhabited
def QueryDecl.ctorName (q : QueryDecl) : Name := Name.mkSimple s!"_query_{q.id.getId}"

structure SubDecl where mk ::
  (id chanRef : Ident) (chInfo : Qed.ChannelInfo) (args : Array Term)
  (whenPat? : Option (Term × Term × Array Name) := none) (whenGuards : Array Term := #[]) (reconnect : Qed.Reconnect)
  (onJoin? : Option (Option Syntax × Array Syntax) := none) (onMsg? onStatus? : Option (Syntax × Array Syntax) := none)
  (msgEvTy : Term) (hasMsgEnsured : Bool := false)

def SubDecl.ctor (s : SubDecl) (k : String) : Name := Name.mkSimple s!"_ws{k}_{s.id.getId}"

inductive PredictBody where | expr (stx : Syntax) | block (stmts : Array Syntax) deriving Inhabited
inductive EnsuredWrapKind | plain | ensured | optEnsured deriving DecidableEq

def ensuredWrapKind (mInfo : ServerMethodInfo) (catchHasNone : Bool) : EnsuredWrapKind :=
  if !mInfo.hasEnsures then .plain else if mInfo.isOption && !catchHasNone then .optEnsured else .ensured

structure SpecResolveSite where mk ::
  (resCtor : Name) (txIdParam : Ident) (capturedParams : Array (Ident × Term)) (predParam outParam : Ident)
  (mInfo : ServerMethodInfo) (catchHasNone : Bool) (contCtor : Name)
  (confirmCtor? rollbackCtor? catchCtor? : Option Name := none) (callRef : Syntax)

structure SpecDispatchNode where mk ::
  (ref : Syntax) (preCtor? : Option Name := none) (preArgs capturedArgs rpcArgs : Array Term := #[])
  (hoistDefs : Array (Ident × Term × Term) := #[]) (srvInfo : ServerInfo) (mInfo : ServerMethodInfo)
  (catchHasNone : Bool) (predValTy : Term) (innerEnsTy? : Option Term := none) (predBody : PredictBody) (contCtor resCtor : Name)
deriving Inhabited

structure SpecDispatchArm where mk :: (ctor : Name) (params : Array (Ident × Term) := #[]) (stmts : Array Syntax)

structure ComponentSpec where mk ::
  (doc? : Option (TSyntax ``Lean.Parser.Command.docComment) := none) (t : Ident)
  (collections : Array (Ident × Ident) := #[]) (states props binds : Array FieldDecl := #[])
  (lets : Array CompLetDecl := #[])
  (ephemeralFields : Array Ident := #[]) (slots : Array SlotDecl := #[]) (hasChildren : Bool := false)
  (events : Array EventDecl := #[]) (keyF? sessionField? : Option Ident := none) (outTy? : Option Term := none)
  (route? : Option RouteDecl := none) (starts actions invariants styles : Array Syntax := #[])
  (fns : Array CompFnDecl := #[]) (portOuts : Array PortOutDecl := #[]) (portIns : Array PortInDecl := #[])
  (queries : Array QueryDecl := #[]) (subscriptions : Array SubDecl := #[])
  (body : Syntax := .missing) (hoisted : Array HoistedSub := #[]) (resetForms : Array ResetFormSub := #[])
  (hasEffects : Bool := false) (usedRpcs usedChannels : Array (String × String) := #[])
  (stylesheets : Array String := #[]) (headClause? : Option Syntax := none)
  (specDispatches : Array SpecDispatchArm := #[]) (specNodes : Array SpecDispatchNode := #[]) (specResolves : Array SpecResolveSite := #[])

def ComponentSpec.hasProps            (s : ComponentSpec) : Bool := !s.props.isEmpty || !s.binds.isEmpty
def ComponentSpec.hasSpeculative      (s : ComponentSpec) : Bool := !s.specResolves.isEmpty
def ComponentSpec.hasAnyQueries       (s : ComponentSpec) : Bool := !s.queries.isEmpty || s.hoisted.any (·.info.hasQueries)
def ComponentSpec.hasAnySubscriptions (s : ComponentSpec) : Bool := !s.subscriptions.isEmpty || s.hoisted.any (·.info.hasSubscriptions)
def ComponentSpec.hasAnySession       (s : ComponentSpec) : Bool := s.sessionField?.isSome || s.hoisted.any (·.info.hasSession)
def ComponentSpec.effectiveSessionField? (s : ComponentSpec) : Option Ident :=
  s.sessionField?.orElse fun _ => if s.hoisted.any (·.info.hasSession) then some (mkIdent `_qed_session) else none
def ComponentSpec.pureFns             (s : ComponentSpec) : Array CompFnDecl := s.fns.filter CompFnDecl.isPure
def ComponentSpec.mutFns              (s : ComponentSpec) : Array CompFnDecl := s.fns.filter CompFnDecl.isMut
def ComponentSpec.pureMutFnNames      (s : ComponentSpec) : Array Name :=
  let evNames := s.events.map (·.id.getId)
  s.mutFns.foldl (init := #[]) fun acc f =>
    if f.stmts.any (hasEffectStmt evNames · acc) then acc else acc.push f.id.getId.eraseMacroScopes
def ComponentSpec.fieldNames     (s : ComponentSpec) : Array Name := s.states.map (·.id.getId)
def ComponentSpec.propNames      (s : ComponentSpec) : Array Name := s.props.map (·.id.getId)
def ComponentSpec.bindNames      (s : ComponentSpec) : Array Name := s.binds.map (·.id.getId)
def ComponentSpec.letNames       (s : ComponentSpec) : Array Name := s.lets.flatMap (·.names)
def ComponentSpec.allNames       (s : ComponentSpec) : Array Name := (s.fieldNames ++ s.propNames ++ s.bindNames).toList.eraseDups.toArray
def ComponentSpec.scopeNames     (s : ComponentSpec) : Array Name := (s.allNames ++ s.letNames).toList.eraseDups.toArray
def ComponentSpec.mountable      (s : ComponentSpec) : Bool := s.states.all (·.def?.isSome)
def ComponentSpec.hasSlotsOrKids (s : ComponentSpec) : Bool := !s.slots.isEmpty || s.hasChildren
def ComponentSpec.id       (s : ComponentSpec) (sub : Name) : Ident := mkIdent (s.t.getId ++ sub)
def ComponentSpec.msgCtor  (s : ComponentSpec) (c : Name)   : Ident := mkIdent (s.t.getId ++ `Msg ++ c)
def ComponentSpec.outCtor  (s : ComponentSpec) (c : Name)   : Ident := mkIdent (s.t.getId ++ `Out ++ c)
def ComponentSpec.stateId  (s : ComponentSpec) : Ident := s.id `State
def ComponentSpec.msgId    (s : ComponentSpec) : Ident := s.id `Msg
def ComponentSpec.propsId  (s : ComponentSpec) : Ident := s.id `Props
def ComponentSpec.initId   (s : ComponentSpec) : Ident := s.id `init
def ComponentSpec.updateId (s : ComponentSpec) : Ident := s.id `update
def ComponentSpec.viewId   (s : ComponentSpec) : Ident := s.id `view

/-! ## Unified Control-Flow & Suite Walkers -/

@[noinline] def mapControlSubSuites (st : Syntax) (synthEmptyElse : Bool := false)
    (f : Array Name → Array Syntax → CommandElabM (Array Syntax × Option (Array Syntax))) :
    CommandElabM (Option (Syntax × Option Syntax)) := do
  let info := SourceInfo.fromRef st
  let packOptElse : Option (Array Syntax) → Syntax
    | some cs => Syntax.node info nullKind #[Syntax.atom info "else", Syntax.atom info ":", packSuite st cs]
    | none => Syntax.node info nullKind #[]
  let mapNode (node : Syntax) (bodyIdx : Nat) (extra : Array Name := #[]) := do
    let (bL, bC?) ← f extra (suiteStmts (node.getArg bodyIdx))
    pure (setStxArg node bodyIdx (packSuite st bL), setStxArg node bodyIdx (packSuite st (bC?.getD #[])), bC?.isSome)
  let mapOptElse (eNode : Syntax) : CommandElabM (Syntax × Option (Array Syntax)) := do
    if eNode.getNumArgs == 3 then let (eL, eC?) ← f #[] (suiteStmts (eNode.getArg 2)); pure (setStxArg eNode 2 (packSuite st eL), eC?)
    else if synthEmptyElse then let (eL, eC?) ← f #[] #[]; pure (packOptElse (some eL), eC?)
    else pure (eNode, none)
  let mapElif (node : Syntax) := mapNode node 3 (ifCondIds (node.getArg 1))
  match st.getKind with
  | ``qedStmtIf =>
      let (tL, tC?) ← f (ifCondIds (st.getArg 1)) (suiteStmts (st.getArg 3))
      let elRes ← Lang.mapCmd (st.getArg 4).getArgs mapElif
      let (eOpt, eC?) ← mapOptElse (st.getArg 5)
      let mkIf (t els : Array Syntax) (e : Syntax) :=
        setStxArg (setStxArg (setStxArg st 3 (packSuite st t)) 4 (Syntax.node info nullKind els)) 5 e
      return some (mkIf tL (elRes.map (·.1)) eOpt, if tC?.isNone && !elRes.any (·.2.2) && eC?.isNone then none else some (mkIf (tC?.getD #[]) (elRes.map (·.2.1)) (packOptElse eC?)))
  | ``qedStmtMatch =>
      let cRes ← Lang.mapCmd (st.getArg 3).getArgs fun c => mapNode c 3 (collectCasePatIds (extractCasePatAlts (c.getArg 1)))
      let mkM (cs : Array Syntax) := setStxArg st 3 (Syntax.node (st.getArg 3).getHeadInfo (st.getArg 3).getKind cs)
      return some (mkM (cRes.map (·.1)), if !cRes.any (·.2.2) then none else some (mkM (cRes.map (·.2.1))))
  | ``qedStmtLetElse =>
      let (eL, eC?) ← f #[] (extractLetElseStmts st)
      let mkLE (es : Array Syntax) := setStxArg st 5 (Syntax.node info `Qed.Lang.letElseBlock #[Syntax.atom info ":", packSuite st es])
      return some (mkLE eL, eC?.map mkLE)
  | ``qedStmtFor =>
      let (bL, bC?) ← f (collectLetBinderIds (st.getArg 1)) (suiteStmts (st.getArg 5))
      let mkF (bs : Array Syntax) :=
        let fs := st.getArg 5
        let packed := if fs.getKind == `Qed.Lang.forSuite && fs.getNumArgs == 2 then setStxArg fs 1 (Syntax.node info nullKind bs) else packSuite st bs
        setStxArg st 5 packed
      return some (mkF bL, bC?.map mkF)
  | _ => return none

abbrev compStmtAlwaysTerminates  := Qed.qedStmtAlwaysTerminates
abbrev compBlockAlwaysTerminates := Qed.qedBlockAlwaysTerminates
abbrev compBlockAlwaysReturns    := Qed.qedBlockAlwaysTerminates false

def forEachControlSubSuite (st : Syntax) (f : Array Syntax → CommandElabM Unit) : CommandElabM Unit :=
  discard <| mapControlSubSuites st false fun _ ss => do f ss; pure (ss, none)

def lowerCompExpr (mode : Qed.Lang.ExprMode) (stx : Syntax) : CommandElabM Term :=
  if mode == .val then do return (← liftMacroM (Qed.Jsx.expandJsxExpr "" none (`(())) stx)).1
  else liftMacroM (Qed.Lang.lowerSimpleQedExpr mode stx)

def lowerPosCallArgs (ref : Syntax) (callDesc : String) (expectedArity? : Option Nat)
    (rawArgs : Array Syntax) (lowerArg : Syntax → CommandElabM Term := lowerCompExpr .val) : CommandElabM (Array Term) := do
  if let some n := expectedArity? then
    if rawArgs.size != n then throwErrorAt ref s!"`{callDesc}` expects {n} argument(s), got {rawArgs.size}"
  Lang.mapCmd rawArgs fun ra => do
    unless ra.getKind == ``qedCallArgPos do throwErrorAt ra s!"named arguments are not supported in `{callDesc}`"
    lowerArg (ra.getArg 0)

def mkPortSendTerm (compName : Name) (exprStx : Syntax) (targetId : Ident) (portName : Name)
    (rawArgs : Array Syntax) (lowerArg : Syntax → CommandElabM Term := lowerCompExpr .val) : CommandElabM Term := do
  let argTs ← lowerPosCallArgs exprStx s!"{portName}.send(...)" (some 1) rawArgs lowerArg
  Lang.runPQ `($(mkIdentFrom targetId (compName ++ portName)) $(argTs[0]!))

def parseCompIfCond (optCond : Syntax) : Option (Syntax × Syntax) × Array Syntax :=
  if optCond.getNumArgs != 1 then (none, #[]) else
  let cBody := (optCond.getArg 0).getArg 1
  if cBody.getKind == ``compIfLet then
    (some (cBody.getArg 1, cBody.getArg 3), if (cBody.getArg 4).getNumArgs == 2 then ((cBody.getArg 4).getArg 1).getSepArgs else #[])
  else (none, cBody.getSepArgs)

@[noinline] def extractRpcOutcomeTys? (mInfo : ServerMethodInfo) (unwrapField unwrapOpt requireOutcome : Bool) :
    CommandElabM (Option (Option Term × Term)) := do
  if mInfo.outcomeConst == .anonymous then return none
  let savedMsgs := (← get).messages
  try liftTermElabM do
    let some (.defnInfo dinfo) := (← getEnv).find? mInfo.outcomeConst | return none
    Meta.lambdaTelescope dinfo.value fun _ body => do
      let ty ← Meta.whnf body
      let (errExpr?, payRaw) ←
        if ty.isAppOfArity ``Qed.RpcOutcome 2 then pure (some ty.appFn!.appArg!, ty.appArg!)
        else if ty.isAppOfArity ``Qed.RpcSimpleOutcome 1 then pure (none, ty.appArg!)
        else if requireOutcome then return none else pure (none, ty)
      let unwrap (e : Expr) := if e.isAppOfArity ``Qed.Ensured 2 || (unwrapField && e.isAppOfArity ``Qed.Field 2) then e.appFn!.appArg! else e
      let mut pay ← Meta.whnf payRaw
      if pay.isAppOfArity ``Option 1 && (!unwrapField || mInfo.isOption) then
        let u := unwrap (← Meta.whnf pay.appArg!); pay ← if unwrapOpt then pure u else Meta.mkAppM ``Option #[u]
      else pay := unwrap pay
      if pay.hasLooseBVars || errExpr?.any (·.hasLooseBVars) then return none
      return some (← errExpr?.mapM (fun e => liftM (PrettyPrinter.delab e)), ← PrettyPrinter.delab pay)
  catch _ => modify fun s => { s with messages := savedMsgs }; return none

def inferAwaitBinderTy? (mInfo : ServerMethodInfo) (hasCatchNone : Bool) : CommandElabM (Option Term) :=
  return (← extractRpcOutcomeTys? mInfo true (mInfo.isOption && hasCatchNone) false).map Prod.snd

def resolveServerRpc (rpcId : Ident) (argCount : Nat) (ctxDesc : String) : CommandElabM (ServerInfo × ServerMethodInfo) := do
  let some (srvInfo, mInfo) := lookupServerMethod? (← getEnv) (← getCurrNamespace) (← getScope).openDecls rpcId.getId
    | throwErrorAt rpcId s!"unknown server RPC `{rpcId.getId}` in `{ctxDesc}`"
  if argCount != mInfo.paramCount then throwErrorAt rpcId s!"`{rpcId.getId}` expects {mInfo.paramCount} argument(s), got {argCount}"
  return (srvInfo, mInfo)

def mkBaseCompInfo (spec : ComponentSpec) (kind : CompMountKind) (hasProps : Bool) : CommandElabM ComponentInfo := do
  return {
    fullName := (← getCurrNamespace) ++ spec.t.getId, kind, hasProps,
    propNames := spec.propNames, slotNames := spec.slots.map (·.id.getId), bindNames := spec.bindNames,
    hasChildren := spec.hasChildren, events := spec.events.map fun e => .mk e.id.getId e.params.size,
    rootTag? := staticRootTag? spec.body }

def splitDottedFieldName (fId : Syntax) : Name × Array Name :=
  match fId.getId.eraseMacroScopes.components with | [] => (.anonymous, #[]) | root :: rest => (root, rest.toArray)

partial def parseCompLVal? (stx : Syntax) : Option (Syntax × Name × Array Name) :=
  match stx.getKind with
  | ``qedIdent => let (root, rest) := splitDottedFieldName (stx.getArg 0); if root.isAnonymous then none else some (stx.getArg 0, root, rest)
  | ``qedProj  => if (stx.getArg 2).isIdent then (parseCompLVal? (stx.getArg 0)).map fun (ref, root, path) => (ref, root, path.push (stx.getArg 2).getId.eraseMacroScopes) else none
  | _ => none

@[noinline] partial def buildRecordUpdateFromPure (cur : Term) (path : Array Name) (mkLeaf : Term → PureQuotM Term) (idx : Nat := 0) : PureQuotM Term := do
  if h : idx < path.size then
    let fId := mkIdent path[idx]
    let inner ← buildRecordUpdateFromPure (← `(($cur).$fId:ident)) path mkLeaf (idx + 1)
    `(qedRecUpd($cur with [$fId:ident][qedAutoField($inner)]))
  else mkLeaf cur

@[noinline] def desugarAssignPath (fname : Name) (path : Array Name) (op : String) (rhs : Term) : CommandElabM Term := do
  if op == "=" then return rhs
  let qctx ← Lang.getPureQuotCtxCmd
  let cur := qctx.runPure (Qed.Server.foldProjTerms rhs.raw ⟨(mkIdent fname).raw⟩ path.toList)
  match applyAssignOpPure qctx rhs.raw op cur rhs with
  | .ok t => return t
  | .error (ref, msg) => throwErrorAt ref msg

/-! ## Unified Single-Ref Rewrite Accumulator & Context -/

structure RewriteAccum where mk ::
  (sites : Array SetSite := #[]) (hoisted : Array HoistedSub := #[]) (formDrafts : Array FieldDecl := #[])
  (resetForms : Array ResetFormSub := #[]) (usedRpcs : Array (String × String) := #[]) (contCounter : Nat := 0)
  (specDispatches : Array SpecDispatchArm := #[]) (specNodes : Array SpecDispatchNode := #[]) (specResolves : Array SpecResolveSite := #[])

structure RewriteCtx where mk ::
  (spec : ComponentSpec) (isPureComp : Bool) (inPerform : Bool := false) (allowHoist : Bool := false)
  (wrapMsg? : Option Ident := none) (guards : Array ViewGuard := #[]) (viewFrames : Array ViewBinderFrame := #[]) (accum : IO.Ref RewriteAccum)

def RewriteCtx.stateFields (c : RewriteCtx) : Array Name := if c.isPureComp then #[] else c.spec.fieldNames
private def RewriteCtx.hasEv      (c : RewriteCtx) (n : Name) : Bool := !c.isPureComp && c.spec.events.any (·.id.getId == n)
private def RewriteCtx.hasSub     (c : RewriteCtx) (n : Name) : Bool := !c.isPureComp && c.spec.subscriptions.any (·.id.getId == n)
private def RewriteCtx.hasQuery   (c : RewriteCtx) (n : Name) : Bool := !c.isPureComp && c.spec.queries.any (·.id.getId == n)
private def RewriteCtx.hasPortOut (c : RewriteCtx) (n : Name) : Bool := !c.isPureComp && c.spec.portOuts.any (·.id.getId == n)
private def RewriteCtx.hasAct     (c : RewriteCtx) (n : Name) : Bool := !c.isPureComp && (c.spec.actions.any (·[1].getId == n) || c.spec.portIns.any (·.id.getId == n))

def mkRewriteCtx (spec : ComponentSpec) (isPureComp : Bool) (allowHoist : Bool := false) : CommandElabM RewriteCtx := do
  return .mk spec isPureComp false allowHoist none #[] #[] (← IO.mkRef {})

private def registerKeyedSite (accum : IO.Ref RewriteAccum) (key base : String) (mkSite : Name → SetSite) : CommandElabM Name := do
  let cur := (← accum.get).sites
  if let some site := cur.find? (·.key == key) then return site.ctor
  let rec freshName (i : Nat) : Nat → Name
    | 0 => Name.mkSimple s!"{base}_{i}"
    | fuel + 1 =>
        let cand := if i == 1 then Name.mkSimple base else Name.mkSimple s!"{base}_{i}"
        if cur.any (·.ctor == cand) then freshName (i + 1) fuel else cand
  let name := freshName 1 (cur.size + 1)
  accum.modify fun a => { a with sites := a.sites.push (mkSite name) }
  return name

def registerSite (accum : IO.Ref RewriteAccum) (assigns : Array SiteAssign) (send? : Option Term) : CommandElabM Name := do
  let pp : Option Term → String := fun | some e => e.raw.reprint.getD (toString e.raw) | none => "_"
  let fmtPath (a : SiteAssign) := if a.path.isEmpty then toString a.field else String.intercalate "." (toString a.field :: a.path.toList.map toString)
  let key := String.intercalate "|" (assigns.toList.map fun a => s!"{fmtPath a}={pp a.val?}") ++ s!"|{pp send?}"
  let base := if assigns.isEmpty then "send" else "set_" ++ String.intercalate "_" (assigns.toList.map fun a => String.intercalate "_" (toString a.field :: a.path.toList.map toString))
  registerKeyedSite accum key base fun ctor => { key, assigns, ctor, send? }

def recordUsedRpc (accum : IO.Ref RewriteAccum) (srv m : String) : IO Unit :=
  accum.modify fun a => { a with usedRpcs := pushUnique a.usedRpcs (srv, m) }

def lowerLetStmt (st : Syntax) (lowerVal : Syntax → CommandElabM Term) (cont : Term) : CommandElabM Term := do
  let (rhsT, ty?) := (← lowerVal (st.getArg 4), ← lowerOptType (st.getArg 2))
  Lang.runPQ (mkLetBindTerm (st.getArg 1) ty? rhsT cont)

@[noinline] def lowerControlFlowStmt (st : Syntax) (lowerVal : Syntax → CommandElabM Term)
    (lowerBranch : Array Name → Array Syntax → CommandElabM Term) : CommandElabM Term := do
  match st.getKind with
  | ``qedStmtIf =>
      match matchIfCondLet? (st.getArg 1) with
      | some (patStx, scrStx) =>
          let (pat, scrut, tT, eT) := (← liftMacroM (lowerQedPat patStx), ← lowerVal scrStx, ← lowerBranch (collectQedPatIds patStx) (suiteStmts (st.getArg 3)), ← lowerBranch #[] ((desugarElifs (st.getArg 4).getArgs (st.getArg 5)).getD #[]))
          Lang.runPQ `(match $(mkIdent `_qedIfLet):ident : $scrut:term with | $pat:term => $tT | _ => $eT)
      | none =>
          let (cond, tT, eT) := (← lowerCompExpr .propGuard (st.getArg 1), ← lowerBranch #[] (suiteStmts (st.getArg 3)), ← lowerBranch #[] ((desugarElifs (st.getArg 4).getArgs (st.getArg 5)).getD #[]))
          Lang.runPQ `(if $(mkIdent `_qedIf):ident : $cond then $tT else $eT)
  | _ =>
      let scruts ← Lang.mapCmd (st.getArg 1).getSepArgs lowerVal
      let altPairs ← Lang.mapCmd (st.getArg 3).getArgs fun alt =>
        return (← liftMacroM (lowerCasePatAlts (alt.getArg 1)), ← lowerBranch (collectCasePatIds (extractCasePatAlts (alt.getArg 1))) (suiteStmts (alt.getArg 3)))
      Lang.runPQ do let alts ← Lang.mapPQ altPairs fun (ps, b) => mkMatchAltFromAlts ps b; `(match $[$scruts:term],* with $[$alts:matchAlt]*)

@[noinline] private def wrapEnsuredMsgTyPure (valTy : Term) (ensConst? : Option Name) (paramCount : Nat)
    (paramTypeConsts : Array Name) (valVar : Name) (paramPfx : String) : PureQuotM (Term × Bool) := do
  let some ensConst := ensConst? | return (valTy, false)
  let vId := mkIdent valVar; let pIds := (Array.range paramCount).map fun i => mkIdent (.mkSimple s!"{paramPfx}{i}")
  let ensApp ← mkAppTermsPure (mkIdent ensConst) ((pIds.push vId).map (⟨·.raw⟩))
  let exBody ← Lang.foldrPQ (pIds.zip paramTypeConsts) ensApp fun (pId, pTy) acc => `(∃ ($pId:ident : $(mkIdent pTy)), $acc)
  return (← `(Qed.Ensured $valTy (fun ($vId:ident : $valTy) => $exBody)), true)

private def checkRecordRpcIdent (ctx : RewriteCtx) (id : Name) : CommandElabM Unit := do
  if ctx.inPerform || (match id.eraseMacroScopes with | .str p _ => !p.isAnonymous | _ => false) then
    if let some (srvInfo, mInfo) := lookupServerMethod? (← getEnv) (← getCurrNamespace) (← getScope).openDecls id then
      recordUsedRpc ctx.accum srvInfo.shortName mInfo.name

private def wrapMsgArityPure (wrap? : Option Ident) (arity : Nat) (fn : Term) : PureQuotM Term := do
  let some w := wrap? | return fn
  if arity == 0 then return ← `($w $fn)
  let argIds := (Array.range arity).map fun i => mkIdent (Name.mkSimple s!"_ea{i}")
  let wrapped ← `($w $(← mkAppTermsPure fn (argIds.map (⟨·.raw⟩))))
  Lang.foldrPQ argIds wrapped fun arg acc => `(fun $arg => $acc)

private def expandAttrValM (valNode : Syntax) (emptyBool := false) : CommandElabM Term := do
  if valNode.getNumArgs == 0 then Lang.runPQ `(Bool.true)
  else
    let fb ← Lang.runPQ (if emptyBool then `(Bool.true) else `(""))
    liftMacroM <| Qed.Jsx.expandAttrVal valNode (pure fb)

@[noinline] def mkSetterHandler (ctx : RewriteCtx) (fname : Name) (path : Array Name := #[]) : CommandElabM Term := do
  if ctx.spec.bindNames.contains fname then
    return ← Lang.runPQ do
      let sf := mkIdent (bindSetName fname)
      if path.isEmpty && ctx.isPureComp then return ← `(p.$sf:ident)
      let valT ← if path.isEmpty then `(v) else buildRecordUpdateFromPure ⟨(mkIdent fname).raw⟩ path (fun _ => `(v))
      if ctx.isPureComp then return ← `(fun v => p.$sf:ident $valT)
      `(fun v => $(← wrapMsgArityPure ctx.wrapMsg? 0 (← `($(ctx.spec.msgCtor `_emit) ($(ctx.spec.outCtor (bindSetName fname)) $valT)))))
  let ctor ← registerSite ctx.accum #[.mk fname path none] none
  Lang.runPQ (wrapMsgArityPure ctx.wrapMsg? 1 ⟨ctx.spec.msgCtor ctor⟩)

private def wrapSiteValPure (a : SiteAssign) (v : Term) : PureQuotM Term :=
  if a.path.isEmpty then pure v else buildRecordUpdateFromPure ⟨(mkIdent a.field).raw⟩ a.path (fun _ => pure v)

@[noinline] def mkSiteExpr (ctx : RewriteCtx) (assigns : Array SiteAssign) (send? : Option Term) : CommandElabM Term := do
  if ctx.isPureComp then
    if let #[a] := assigns then
      if ctx.spec.bindNames.contains a.field && send?.isNone then
        return ← match a.val? with
          | none => mkSetterHandler ctx a.field a.path
          | some v => Lang.runPQ do `(p.$(mkIdent (bindSetName a.field)):ident $(← wrapSiteValPure a v))
  let (stAssigns, bindSend?, bindDot?) ← Lang.runPQ do
    Lang.foldlPQ assigns (#[], send?, none) fun (stA, bS, bD) a => do
      if ctx.spec.bindNames.contains a.field then
        match a.val? with
        | some v => return (stA, some (← `($(ctx.spec.outCtor (bindSetName a.field)) $(← wrapSiteValPure a v))), bD)
        | none   => return (stA, bS, some (a.field, a.path))
      else return (stA.push a, bS, bD)
  if let some (bfn, bpath) := bindDot? then if stAssigns.isEmpty && bindSend?.isNone then return ← mkSetterHandler ctx bfn bpath
  let cid : Term := ⟨ctx.spec.msgCtor (← registerSite ctx.accum stAssigns bindSend?)⟩
  Lang.runPQ (wrapMsgArityPure ctx.wrapMsg? (if stAssigns.any (·.val?.isNone) then 1 else 0) cid)

def formatStateFieldList (fields : Array Name) : String :=
  if fields.isEmpty then "this component has no `state` fields"
  else s!"`state` fields: {String.intercalate ", " (fields.toList.map fun n => s!"`{n}`")}"

def throwNotMutableStateField (ref : Syntax) (prefixMsg : String) (fname : Name) (stateFields propNames : Array Name) (letNames : Array Name := #[]) : CommandElabM Unit := do
  let lead := if prefixMsg == s!"`{fname}`" then s!"`{fname}`" else s!"{prefixMsg}: `{fname}`"
  if propNames.contains fname then throwErrorAt ref s!"{lead} is a read-only `prop` and cannot be assigned ({formatStateFieldList stateFields})"
  else if letNames.contains fname then throwErrorAt ref s!"{lead} is a derived `let` binding and cannot be assigned ({formatStateFieldList stateFields})"
  else throwErrorAt ref s!"{lead} is not a `state` field of this component{Qed.Diag.didYouMean fname.toString (stateFields.toList.map toString)} ({formatStateFieldList stateFields})"

def checkMutableField (ctx : RewriteCtx) (ref : Syntax) (prefixMsg : String) (fname : Name) : CommandElabM Unit := do
  unless ctx.stateFields.contains fname || ctx.spec.bindNames.contains fname do
    throwNotMutableStateField ref prefixMsg fname ctx.stateFields ctx.spec.propNames ctx.spec.letNames

def pushHandlerAssign (ctx : RewriteCtx) (assigns : Array SiteAssign) (fId : Syntax) (expr? : Option Term) : CommandElabM (Array SiteAssign) := do
  let (fname, path) := splitDottedFieldName fId; checkMutableField ctx fId s!"`{fname}`" fname
  if assigns.any (fun a => a.field == fname && a.path == path) then throwErrorAt fId s!"`{fId.getId.eraseMacroScopes}`: this handler already updates `{fId.getId.eraseMacroScopes}`"
  if expr?.isNone && assigns.any (·.val?.isNone) then throwErrorAt fId s!"`{fId.getId.eraseMacroScopes} = _`: only one `_` placeholder per handler"
  return assigns.push (.mk fname path expr?)

def noEmitsErr (ref : Syntax) : CommandElabM Unit :=
  throwErrorAt ref "`.emit(...)` bubbles an output, but this component declares no output event; add `event name` between the `state` fields and the `view`"

private def unitEvents : List String := [
  "onClick", "onSubmit", "onBlur", "onFocus", "onDoubleClick",
  "onMouseDown", "onMouseUp", "onMouseOver", "onMouseOut", "onMouseEnter", "onMouseLeave",
  "onPointerOver", "onPointerOut", "onPointerEnter", "onPointerLeave", "onEscape", "onClose", "onCancel", "onToggle"
]
private def strEvents  : List String := ["onInput", "onChange", "onKeyDown", "onKeyUp"]

@[noinline] private def wrapEventAttrs (pairs : Array (Bool × Syntax)) (msgTy : Ident) (wrapMsg? : Option Ident)
    (lookupArgTys : String → Option (Array Name)) : CommandElabM (Array Syntax) :=
  Lang.mapCmd pairs fun (wasAssign, a') => do
    if !wasAssign then
      if let some (_, aname, valNode) := matchAttrValExpr? a' then
        if let some argTyNames := lookupArgTys aname then
          let expanded ← expandAttrValM valNode
          return mkJsxAttrExpr aname (← Lang.runPQ do
            let evTy ← Lang.foldrPQ argTyNames (msgTy : Term) fun n acc => do
              let aTy ← if n.isAnonymous then `(_) else pure (mkIdent n : Term)
              `($aTy → $acc)
            wrapMsgArityPure wrapMsg? argTyNames.size (← `(($expanded : $evTy))))
    return a'

private def injectAutoKey (bodyStx : Syntax) (compFullName : Name) (bindId : Ident) : CommandElabM Syntax := do
  if bodyStx.getKind == ``Qed.Jsx.qedExprJsx then
    let el := bodyStx.getArg 0
    if el.getKind == ``Qed.Jsx.jsxTag then
      let attrs := (el.getArg 2).getArgs
      if !attrs.any (attrNamed "key") then
        return Syntax.node .none ``Qed.Jsx.qedExprJsx #[rebuildJsxEl el (attrs.push (mkJsxAttrExpr "key" (← Lang.runPQ `($(mkIdent (compFullName ++ `keyOf)) $bindId)))) none]
  return bodyStx

private def isSomePlaceholder (stx : Syntax) : Bool :=
  let u := unwrapParens1 stx
  u.getKind == ``qedCall && (u.getArg 0).getKind == ``qedIdent && ((u.getArg 0).getArg 0).getId.eraseMacroScopes == `some &&
  (u.getArg 2).getSepArgs.size == 1 && (u.getArg 2).getSepArgs[0]!.getKind == ``qedCallArgPos && isPlaceholder (u.getArg 2).getSepArgs[0]![0]

@[noinline] def partitionBindPropsPure (props : Array (Syntax × String × Term)) (evSigs : Array CompEventSig) (bindAsEvent : Bool)
    (info? : Option ComponentInfo := none) : PureQuotM (Array (Ident × Term) × Array OutArm) :=
  Lang.foldlPQ props (#[], #[]) fun (dataPairs, evArms) (ref, nm, v) => do
    match ← classifyCompPropPure evSigs nm v with
    | .bindProp bNm v1 v2 =>
        let setNm := resolveBindSetterName info? bNm; let dp := dataPairs.push (mkIdentFrom ref bNm, v1)
        return if bindAsEvent then (dp, evArms.push (.mk setNm 1 v2)) else (dp.push (mkIdentFrom ref setNm, v2), evArms)
    | .eventProp arm  => return (dataPairs, evArms.push arm)
    | .dataProp pNm v => return (dataPairs.push (mkIdentFrom ref pNm, v), evArms)

@[noinline] private def rewriteHoistedChild (ctx : RewriteCtx) (inLambda : Bool) (stx : Syntax) (tag : String)
    (cInfo : ComponentInfo) (attrNames : Array String) (rewrittenAttrs : Array Syntax) (kids? : Option Syntax) : CommandElabM (Option Syntax) := do
  let mustHoist := !cInfo.hasLocalDef || cInfo.hasSession || attrNames.any (·.startsWith "bind:") || cInfo.hasChildren || !cInfo.slotNames.isEmpty
  unless cInfo.kind == .stateful && cInfo.mountable && (mustHoist || (!inLambda && !attrNames.contains "key" && !attrNames.contains "initial")) do return none
  if inLambda && mustHoist then
    throwErrorAt stx s!"<{tag}> uses effects, `Html` props, `children`, or `bind:` and cannot be dynamically mounted inside a loop lambda; hoist its state into the parent or use `collection`"
  let subName := Name.mkSimple s!"_sub_{(← ctx.accum.get).hoisted.size}"; let subFieldId := mkIdentFrom stx subName
  let (namedProps, keptAttrs, keyExpr?) ← Lang.foldlCmd rewrittenAttrs (#[], #[], none) fun (nps, kept, key?) a => do
    let some (nameRef, aname, valNode) := matchNamedAttr? a | return (nps, kept.push a, key?)
    let vT ← if aname == "style" && valNode.getNumArgs == 2 then liftMacroM (Qed.Jsx.expandStylePropVal valNode) else expandAttrValM valNode
    if aname == "key" then return (nps, kept.push a, some vT)
    let kept' ←
      if aname == "bind" || aname.startsWith "bind:" then
        if let some (bStr, v1, _) ← Lang.runPQ (unpackBindProp aname vT) then pure (kept.push (mkJsxAttrExpr bStr v1)) else pure kept
      else pure (if cInfo.events.any (·.name.toString == aname) then kept else kept.push a)
    return (nps.push (nameRef, aname, vT), kept', key?)
  let (allData, outArms, hoistVal) ← Lang.runPQ do
    let (ad, oa) ← partitionBindPropsPure namedProps cInfo.events true (some cInfo)
    return (ad, oa, ← `(($(← wrapMsgArityPure ctx.wrapMsg? 1 ⟨ctx.spec.msgCtor subName⟩), $subFieldId)))
  ctx.accum.modify fun a => { a with hoisted := a.hoisted.push (.mk subFieldId subName cInfo (allData.filter fun (id, _) => cInfo.propNames.contains id.getId) outArms keyExpr? ctx.guards) }
  return some (rebuildJsxEl stx (keptAttrs.push (mkJsxAttrExpr "_hoist" hoistVal)) kids?)

@[noinline] private def rewriteSchemaFormElement (ctx : RewriteCtx) (inLambda : Bool) (stx : Syntax) (tag : String) (sInfo : SchemaFormInfo)
    (attrNames : Array String) (rewrittenPairs : Array (Bool × Syntax)) (kids? : Option Syntax) (origBindField? : Option Ident) :
    CommandElabM (Sum Syntax (Array (Bool × Syntax))) := do
  let (schemaFull, hasBind) := (sInfo.fullName.getPrefix, attrNames.contains "bind")
  let (pairs, draftField?) ← if hasBind then pure (rewrittenPairs, origBindField?) else do
    unless ctx.allowHoist do throwErrorAt stx s!"<{tag}> requires `bind=\{draft}` here"
    if inLambda then throwErrorAt stx s!"<{tag}> without `bind=` hoists internal draft state and cannot be mounted inside a loop lambda; declare `state draft = ...` and pass `bind=\{draft}`"
    let fName := Name.mkSimple s!"_form_{(← ctx.accum.get).formDrafts.size}"; let fId := mkIdentFrom stx fName
    let draftTy := mkIdentFrom stx (`_root_ ++ schemaFull ++ `Draft)
    ctx.accum.modify fun a => { a with formDrafts := a.formDrafts.push (.mk fId (some draftTy) (some (mkIdentFrom stx (`_root_ ++ schemaFull ++ `Draft ++ `empty))) draftTy none) }
    let editCtor ← registerSite ctx.accum #[.mk fName #[] none] none
    let bindExpr ← Lang.runPQ do `(($fId, $(← wrapMsgArityPure ctx.wrapMsg? 1 ⟨ctx.spec.msgCtor editCtor⟩)))
    pure (rewrittenPairs.push (false, mkJsxAttrExpr "bind" bindExpr), some fId)
  let some (_, resetAttr) := pairs.find? (attrNamed "reset" ·.2) | return .inr pairs
  unless ctx.allowHoist do throwErrorAt resetAttr s!"<{tag}>: `reset` is only supported inside a `component` view"
  if inLambda then throwErrorAt stx s!"<{tag}> with `reset` cannot be mounted inside a loop lambda"
  let some dfId := draftField? | throwErrorAt stx s!"<{tag} reset>: `reset` requires either omitted `bind` or `bind=\{stateField}`"
  if hasBind && !ctx.stateFields.contains dfId.getId.eraseMacroScopes then throwErrorAt stx s!"<{tag} reset>: `reset` requires `bind=\{stateField}` to refer to a `state` field"
  let resetCond ← expandAttrValM (resetAttr.getArg 1) true
  let some (_, subAttr) := pairs.find? (attrNamed "onSubmit" ·.2) | throwErrorAt stx s!"<{tag}> requires `onSubmit=\{...}`"
  unless (subAttr.getArg 1).getNumArgs == 2 do throwErrorAt subAttr s!"<{tag}>: `onSubmit` requires a value"
  let expandedSub ← expandAttrValM (subAttr.getArg 1)
  let ctxProps ← Lang.foldlCmd pairs #[] fun acc (_, a) => do
    let some (ref, nm, vn) := matchNamedAttr? a | return acc
    if vn.getNumArgs == 2 && !["key", "bind", "reset", "onSubmit", "style"].contains nm then return acc.push (ref, nm, ← expandAttrValM vn) else return acc
  let ctxArgs ← liftMacroM <| resolveSchemaCtxArgs stx tag sInfo.ctxBinders ctxProps (checkUnknown := false)
  let ctorName := Name.mkSimple s!"_form_reset_{(← ctx.accum.get).resetForms.size}"
  let (handler, parseCall, resetSub) ← Lang.runPQ do
    return (← `(($expandedSub : _ → $(ctx.spec.msgId))), ← mkAppTermsPure (mkIdent (`_root_ ++ schemaFull ++ `parse)) ctxArgs,
            ← `(fun _ => $(← wrapMsgArityPure ctx.wrapMsg? 0 ⟨ctx.spec.msgCtor ctorName⟩)))
  ctx.accum.modify fun a => { a with resetForms := a.resetForms.push (.mk ctorName dfId schemaFull parseCall resetCond handler) }
  let finalAttrs := pairs.filterMap fun (_, a) => match matchNamedAttr? a with
    | some (_, "reset", _) => none | some (_, "onSubmit", _) => some (mkJsxAttrExpr "onSubmit" resetSub) | _ => some a
  return .inl (rebuildJsxEl stx finalAttrs kids?)

@[noinline] private def rewriteUpperElement (ctx : RewriteCtx) (inLambda : Bool) (stx : Syntax) (tag : String)
    (cInfo? : Option ComponentInfo) (sInfo? : Option SchemaFormInfo)
    (rewrittenPairs : Array (Bool × Syntax)) (kids? : Option Syntax) (origBindField? : Option Ident := none) : CommandElabM Syntax := do
  let rewrittenAttrs := rewrittenPairs.map (·.2)
  if tag == "Await" then return rebuildJsxEl stx rewrittenAttrs kids?
  let attrNames := rewrittenAttrs.filterMap fun a => (matchNamedAttr? a).map (·.2.1)
  let (hasState, cName) := (attrNames.contains "state", tag.toName)
  if !ctx.isPureComp && hasState && !attrNames.contains "onMsg" then
    let matching := ctx.spec.collections.filter fun (_, colChild) => colChild.getId == cName || colChild.getId.getString! == cName.getString!
    if matching.size == 1 then
      return rebuildJsxEl stx (rewrittenAttrs.push (mkJsxAttrExpr "onMsg" (← Lang.runPQ (wrapMsgArityPure ctx.wrapMsg? 2 ⟨ctx.spec.msgCtor matching[0]!.1.getId⟩)))) kids?
  if ctx.allowHoist && !hasState then
    if let some cInfo := cInfo? then
      if let some hoistedStx ← rewriteHoistedChild ctx inLambda stx tag cInfo attrNames rewrittenAttrs kids? then return hoistedStx
  let pairs ← match sInfo? with
    | none => pure rewrittenPairs
    | some sInfo => match ← rewriteSchemaFormElement ctx inLambda stx tag sInfo attrNames rewrittenPairs kids? origBindField? with
        | .inl doneStx => return doneStx | .inr p => pure p
  if !ctx.isPureComp then
    let evList : Array (String × Nat) :=
      if let some cInfo := cInfo? then cInfo.events.map fun sig => (sig.name.toString, sig.arity)
      else if sInfo?.isSome && ctx.wrapMsg?.isSome then #[("onSubmit", 1)] else #[]
    if !evList.isEmpty then
      let attrs' ← wrapEventAttrs pairs ctx.spec.msgId ctx.wrapMsg? fun aname =>
        (evList.find? (·.1 == aname)).map fun (_, arity) => Array.replicate arity .anonymous
      return rebuildJsxEl stx attrs' kids?
  return rebuildJsxEl stx (pairs.map (·.2)) kids?

private def lowerEmitCallWith (ctx : RewriteCtx) (lowerE : Syntax → CommandElabM Term) (ref : Syntax) (evId : Ident) (rawArgs : Array Syntax) : CommandElabM Term := do
  let evName := evId.getId.eraseMacroScopes
  unless ctx.hasEv evName do
    unless !ctx.isPureComp && ctx.spec.outTy?.isSome do noEmitsErr ref
    throwErrorAt evId s!"unknown `event` `{evName}` in `{evName}.emit(...)`"
  let argTerms ← lowerPosCallArgs ref s!"{evName}.emit(...)" none rawArgs lowerE
  Lang.runPQ (mkAppTermsPure (mkIdentFrom evId (ctx.spec.t.getId ++ `Out ++ evName)) argTerms)

@[noinline] private def rewriteCallNode (ctx : RewriteCtx) (inLambda : Bool)
    (rwWith : RewriteCtx → Bool → Syntax → CommandElabM Syntax) (stx : Syntax) : CommandElabM Syntax := do
  let rw := rwWith ctx inLambda
  let lowerE (e : Syntax) : CommandElabM Term := do lowerCompExpr .val (← rw e)
  let regQueryCtrl (key base : String) : CommandElabM Syntax := do
    let ctor ← registerKeyedSite ctx.accum key base fun ctor => { key, ctor, stmts? := some #[Syntax.node stx.getHeadInfo ``qedStmtExpr #[stx]] }
    return mkRawExpr (← Lang.runPQ (wrapMsgArityPure ctx.wrapMsg? 0 ⟨ctx.spec.msgCtor ctor⟩))
  match matchIdentMethodCall? stx with
  | some (poId, "send", rawArgs) =>
      if ctx.inPerform && ctx.hasPortOut poId.getId.eraseMacroScopes then
        return mkRawExpr (← mkPortSendTerm ctx.spec.t.getId stx poId poId.getId.eraseMacroScopes rawArgs lowerE)
  | some (evId, "emit", rawArgs) =>
      let evName := evId.getId.eraseMacroScopes
      if ctx.allowHoist && ctx.spec.events.any (·.id.getId == evName) then
        if ctx.isPureComp then
          let some ev := ctx.spec.events.find? (·.id.getId == evName) | unreachable!
          let argTerms ← lowerPosCallArgs stx s!"{evName}.emit(...)" (some ev.params.size) rawArgs lowerE
          return mkRawExpr (← Lang.runPQ (mkAppTermsPure (mkIdentFrom evId evName) argTerms))
        else
          return mkRawExpr (← mkSiteExpr ctx #[] (some (← lowerEmitCallWith ctx lowerE stx evId rawArgs)))
  | some (qId, qMeth, rawArgs) =>
      if ctx.allowHoist && (qMeth == "refetch" || qMeth == "invalidate") && rawArgs.isEmpty && ctx.hasQuery qId.getId.eraseMacroScopes then
        let qNm := qId.getId.eraseMacroScopes; return ← regQueryCtrl s!"qctrl:{qNm}.{qMeth}" s!"q_{qNm}_{qMeth}"
  | _ =>
      if ctx.allowHoist && !ctx.spec.queries.isEmpty then
        if let some rawArgs := matchInvalidateCall? stx then
          let qNames := rawArgs.filterMap fun ra =>
            if ra.getKind == ``qedCallArgPos && (unwrapParens1 (ra.getArg 0)).getKind == ``qedIdent then
              let nm := ((unwrapParens1 (ra.getArg 0)).getArg 0).getId.eraseMacroScopes; if ctx.hasQuery nm then some nm else none
            else none
          if !qNames.isEmpty && qNames.size == rawArgs.size then
            let joined := String.intercalate "_" (qNames.toList.map toString)
            return ← regQueryCtrl s!"qctrl:inv:{joined}" s!"q_inv_{joined}"
  if (stx.getArg 0).getKind == ``qedIdent then
    let calleeId : Ident := ⟨(stx.getArg 0).getArg 0⟩; let cn := calleeId.getId.eraseMacroScopes
    if let some pfn := ctx.spec.pureFns.find? (·.id.getId.eraseMacroScopes == cn) then
      let argTs ← lowerPosCallArgs stx s!"{cn}(...)" (some pfn.params.size) (stx.getArg 2).getSepArgs lowerE
      let capTs : Array Term := pfn.capturedFields.map fun fn => ⟨(mkIdentFrom calleeId fn).raw⟩
      return mkRawExpr (← Lang.runPQ (mkAppTermsPure (mkIdentFrom calleeId (ctx.spec.t.getId ++ pfn.id.getId)) (capTs ++ argTs)))
  let callee' ← rw (stx.getArg 0)
  let argsNode := stx.getArg 2; let rawSep := argsNode.getArgs
  let isPosLam (a : Syntax) : Bool :=
    a.getKind == ``qedCallArgPos && let u := a.getArg 0; u.getKind == ``qedLam1 || u.getKind == ``qedLamN
  let hasLamArg := ctx.allowHoist && rawSep.any isPosLam
  if !hasLamArg then
    let args' ← Lang.mapCmd rawSep fun ch => if ch.isAtom then pure ch else rw ch
    return setStxArg (setStxArg stx 0 callee') 2 (Syntax.node argsNode.getHeadInfo argsNode.getKind args')
  let preArgs ← Lang.mapCmd rawSep fun ch => if ch.isAtom || isPosLam ch then pure ch else rw ch
  let baseCall := setStxArg (setStxArg stx 0 callee') 2 (Syntax.node argsNode.getHeadInfo argsNode.getKind preArgs)
  let finalArgs ← Lang.mapCmd preArgs.zipIdx fun (ch, rawIdx) => do
    if !isPosLam ch then return ch
    let lam := ch.getArg 0; let ps := extractLamParamList lam
    let bodyIdx := if lam.getKind == ``qedLam1 then 2 else 4
    let bNames := ps.flatMap fun (b, _) => collectLetBinderIds b
    let fr := ViewBinderFrame.lamInCall baseCall (rawIdx / 2) ps bNames
    let body' ← rwWith { ctx with viewFrames := ctx.viewFrames.push fr } true (lam.getArg bodyIdx)
    return setStxArg ch 0 (setStxArg lam bodyIdx body')
  return setStxArg (setStxArg stx 0 callee') 2 (Syntax.node argsNode.getHeadInfo argsNode.getKind finalArgs)

private partial def isStatefulHandlerExpr (ctx : RewriteCtx) (inCtrl : Bool) (e : Syntax) : Bool :=
  if ctx.isPureComp then false else
  let u := unwrapParens1 e
  let isCmdChain (s : Syntax) : Bool := match extractDottedChain? s with
    | some ("Cmd" :: _) | some ("Qed" :: "Cmd" :: _) => true | _ => false
  let isBase : Bool :=
    isCollMutExpr u || isPlainCallTo (ctx.spec.mutFns.map (·.id.getId.eraseMacroScopes)) u ||
    (!ctx.spec.queries.isEmpty && (matchInvalidateCall? u).isSome) ||
    isCmdChain u || (u.getKind == ``qedCall && isCmdChain (u.getArg 0)) ||
    match matchIdentMethodCall? u with
    | some (id, "send", _) => let nm := id.getId.eraseMacroScopes; ctx.hasSub nm || ctx.hasPortOut nm
    | some (id, m, _) => ["refetch", "invalidate", "update", "set"].contains m && ctx.hasQuery id.getId.eraseMacroScopes
    | _ => false
  if isBase then true
  else if inCtrl && (match matchIdentMethodCall? u with | some (id, "emit", _) => ctx.hasEv id.getId.eraseMacroScopes | _ => false) then true
  else match u.getKind with
  | ``qedExprIf =>
      let hasElse := (u.getArg 5).getNumArgs == 3; let ce := !hasElse
      isStatefulHandlerExpr ctx ce (u.getArg 3) ||
      (u.getArg 4).getArgs.any (fun el => isStatefulHandlerExpr ctx ce (el.getArg 3)) ||
      (hasElse && isStatefulHandlerExpr ctx false ((u.getArg 5).getArg 2))
  | ``qedExprMatch => (u.getArg 3).getArgs.any fun c => isStatefulHandlerExpr ctx false (c.getArg 3)
  | ``qedExprLet   => isStatefulHandlerExpr ctx inCtrl (u.getArg 6)
  | ``qedExprFor   => (patToLetBinder? true (u.getArg 1)).isSome && isStatefulHandlerExpr ctx false (u.getArg 5)
  | _ => false

@[noinline] private def eventParamTysForAttr (tag aname : String) (cInfo? : Option ComponentInfo) (sInfo? : Option SchemaFormInfo) : CommandElabM (Option (Array Term)) := do
  if tag.isEmpty || !tag.front.isUpper then
    if unitEvents.contains aname then return some #[]
    if strEvents.contains aname then return some #[← Lang.runPQ `(String)]
    if aname == "onCheck" then return some #[← Lang.runPQ `(Bool)]
    return none
  if let some sInfo := sInfo? then
    if aname == "onSubmit" && sInfo.ctxBinders.isEmpty then
      return some #[mkIdent (`_root_ ++ sInfo.fullName.getPrefix)]
  if let some cInfo := cInfo? then
    if let some sig := cInfo.events.find? (·.name.toString == aname) then
      if sig.arity == 0 then return some #[]
      let ctorNm := cInfo.fullName ++ (if cInfo.kind == .pureView then `Props else `Out) ++ sig.name
      if let some ci := (← getEnv).find? ctorNm then
        let skip := if cInfo.kind == .pureView then 2 else 0
        return some (← liftTermElabM <| Meta.forallTelescope ci.type fun fvars _ =>
          (fvars.extract skip (skip + sig.arity)).mapM fun fv => do PrettyPrinter.delab (← Meta.inferType fv))
  return none

@[noinline] private partial def lowerPureHandlerStmts (ctx : RewriteCtx) (rw : Syntax → CommandElabM Syntax)
    (lamParams : Array (Syntax × Option Syntax)) (stmts : List Syntax) : CommandElabM Term := do
  let lowerE (e : Syntax) : CommandElabM Term := do lowerCompExpr .val (← rw e)
  let isEvEmit (s : Syntax) : Bool :=
    s.getKind == ``qedStmtExpr && (match matchIdentMethodCall? (s.getArg 0) with | some (id, "emit", _) => ctx.spec.events.any (·.id.getId == id.getId.eraseMacroScopes) | _ => false)
  let isBindAsgn (s : Syntax) : Bool :=
    s.getKind == ``qedStmtAssign && (parseCompLVal? (s.getArg 0)).any fun (_, fn, _) => ctx.spec.bindNames.contains fn
  match stmts with
  | [] => throwError "empty inline handler in pure component"
  | s :: rest => withRef s do
      match s.getKind with
      | ``qedStmtLet =>
          if !rest.isEmpty then lowerLetStmt s lowerE (← lowerPureHandlerStmts ctx rw lamParams rest)
          else throwErrorAt s "pure component handler must produce a `bind` update or `.emit(...)` after `let`"
      | ``qedStmtIf =>
          if !rest.isEmpty then throwErrorAt rest.head! "statements after `if` are not supported in pure component handlers (declare `state` for multi-statement handlers)"
          if (s.getArg 5).getNumArgs != 3 then throwErrorAt s "inline `if` handler in a pure component requires an `else:` branch (each DOM event must produce one message)"
          lowerControlFlowStmt s lowerE fun _ seq => lowerPureHandlerStmts ctx rw lamParams seq.toList
      | ``qedStmtMatch =>
          if !rest.isEmpty then throwErrorAt rest.head! "statements after `match` are not supported in pure component handlers (declare `state` for multi-statement handlers)"
          lowerControlFlowStmt s lowerE fun _ seq => lowerPureHandlerStmts ctx rw lamParams seq.toList
      | ``qedStmtAssign =>
          let (lhs, op, rhsRaw) := (s.getArg 0, atomStr (s.getArg 1), s.getArg 2)
          let some (fRef, fname, path) := parseCompLVal? lhs | throwErrorAt s "unsupported assignment target in pure component handler"
          checkMutableField ctx fRef s!"`{fname}`" fname
          if rest.any isEvEmit then
            throwErrorAt rest.head! "pure components cannot combine a `bind` assignment and `.emit(...)` in one handler (each DOM event produces one message)"
          if !rest.isEmpty then
            throwErrorAt rest.head! "inline handler in a pure component can update a single `bind` field (or call an `event` directly)"
          if lamParams.isEmpty && op == "=" && isSomePlaceholder rhsRaw then
            let siteE ← mkSetterHandler ctx fname path
            return ← Lang.runPQ `(fun _v => $siteE (some _v))
          if lamParams.isEmpty && op == "=" && isPlaceholder rhsRaw then
            return ← mkSetterHandler ctx fname path
          let v ← desugarAssignPath fname path op (← lowerE rhsRaw)
          Lang.runPQ do `(p.$(mkIdent (bindSetName fname)):ident $(← wrapSiteValPure (.mk fname path (some v)) v))
      | ``qedStmtExpr =>
          if rest.any isBindAsgn then
            throwErrorAt rest.head! "pure components cannot combine a `bind` assignment and `.emit(...)` in one handler (each DOM event produces one message)"
          if !rest.isEmpty then
            throwErrorAt rest.head! "inline handler in a pure component can produce only one message per DOM event"
          lowerE (s.getArg 0)
      | _ => throwErrorAt s "this statement requires mutable component state; declare `state` on this component"

@[noinline] private def rewriteStmtHandler (ctx : RewriteCtx) (inLambda : Bool)
    (rwWith : RewriteCtx → Bool → Syntax → CommandElabM Syntax)
    (attrRef : Syntax) (attrName : String) (evParamTys? : Option (Array Term))
    (lamParams : Array (Syntax × Option Syntax)) (stmts : Array Syntax) : CommandElabM Syntax := do
  if ctx.isPureComp then
    let body ← lowerPureHandlerStmts ctx (rwWith ctx inLambda) lamParams stmts.toList
    if lamParams.isEmpty then return mkJsxAttrValNode body
    let entries ← Lang.mapCmd lamParams fun (b, ty?) => return (b, ← ty?.mapM lowerTypeStx)
    return mkJsxAttrValNode (← Lang.runPQ (Qed.Lang.mkLamPure entries body))
  if lamParams.isEmpty && stmts.size == 1 && stmts[0]!.getKind == ``qedStmtAssign then
    let (lhs, op, rhs) := (stmts[0]!.getArg 0, atomStr (stmts[0]!.getArg 1), stmts[0]!.getArg 2)
    if op == "=" then
      if let some (fRef, fname, path) := parseCompLVal? lhs then
        if isSomePlaceholder rhs then
          checkMutableField ctx fRef s!"`{fname}`" fname
          let siteE ← mkSiteExpr ctx #[.mk fname path none] none
          return mkJsxAttrValNode (← Lang.runPQ `(fun _v => $siteE (some _v)))
        if isPlaceholder rhs then
          checkMutableField ctx fRef s!"`{fname}`" fname
          return mkJsxAttrValNode (← mkSiteExpr ctx #[.mk fname path none] none)
  let evTys := evParamTys?.getD #[]
  if evParamTys?.isSome && lamParams.size > evTys.size then
    throwErrorAt attrRef s!"`{attrName}` provides {if evTys.isEmpty then "no event arguments" else s!"at most {evTys.size} event argument(s)"}, but this handler declares {lamParams.size}"
  let mut evSiteParams : Array (Ident × Term) := #[]
  let mut evCallArgs : Array Term := #[]
  let mut outerBinders : Array (Syntax × Option Term) := #[]
  let mut preludeStmts : Array Syntax := #[]
  let mut evParamNames : Array Name := #[]
  for ((bStx, optTyStx), i) in lamParams.zipIdx do
    let pTy? ← match optTyStx with | some ts => some <$> lowerTypeStx ts | none => pure evTys[i]?
    let bNames := collectLetBinderIds bStx
    evParamNames := evParamNames ++ bNames
    if bStx.isIdent then
      let nm := bStx.getId.eraseMacroScopes
      outerBinders := outerBinders.push (bStx, none)
      if nm != `_ && stmts.any (mentionsIdent · nm) then
        if ctx.spec.scopeNames.contains nm then
          throwErrorAt bStx s!"handler parameter `{nm}` shadows a component field; rename the parameter"
        let some pTy := pTy? | throwErrorAt bStx s!"cannot infer type of handler parameter `{nm}` on `{attrName}`; annotate it as `({nm} : Type) => ...`"
        evSiteParams := evSiteParams.push (⟨bStx⟩, pTy)
        evCallArgs := evCallArgs.push ⟨bStx⟩
    else if bStx.getKind == ``qedLetPatTuple then
      let tmpId := mkIdentFrom bStx (Name.mkSimple s!"_ev{i}")
      outerBinders := outerBinders.push (tmpId.raw, none)
      if bNames.any fun nm => stmts.any (mentionsIdent · nm) then
        let some pTy := pTy? | throwErrorAt bStx s!"cannot infer type of tuple handler parameter on `{attrName}`; add a type annotation"
        evSiteParams := evSiteParams.push (tmpId, pTy)
        evCallArgs := evCallArgs.push ⟨tmpId.raw⟩
        let info := SourceInfo.fromRef bStx
        preludeStmts := preludeStmts.push (Syntax.node info ``qedStmtLet #[Syntax.atom info "let", bStx, Syntax.node info nullKind #[], Syntax.atom info "=", Syntax.node info ``qedIdent #[tmpId.raw], Syntax.node info nullKind #[]])
    else
      outerBinders := outerBinders.push (bStx, none)
  if lamParams.isEmpty && evTys.size > 0 then
    let info := SourceInfo.fromRef attrRef
    for _ in Array.range evTys.size do
      outerBinders := outerBinders.push (Syntax.atom info "_", none)
  let allStmts := preludeStmts ++ stmts
  let viewBoundNames : Array Name := ctx.viewFrames.foldl (init := #[]) fun acc fr =>
    fr.boundNames.foldl (init := acc) fun a nm => if nm == `_ || evParamNames.contains nm then a else pushUnique a nm
  let capturedNames := viewBoundNames.filter fun nm => allStmts.any (mentionsIdent · nm)
  let findOrigId (nm : Name) : Syntax :=
    match allStmts.findSome? fun s => s.find? (fun | .ident _ _ n _ => nm.isPrefixOf n.eraseMacroScopes | _ => false) with
    | some (Syntax.ident info rv _ _) => .ident info rv nm []
    | _ => (mkIdentFrom attrRef nm (canonical := true)).raw
  let capSiteParams : Array (Ident × Term) := capturedNames.map fun nm => (mkIdentFrom attrRef nm, mkIdent pendingCapTyName)
  let capCallArgs : Array Term := capturedNames.map fun nm => ⟨findOrigId nm⟩
  let stmtCtx : RewriteCtx := { ctx with allowHoist := false, wrapMsg? := none, inPerform := false, guards := #[], viewFrames := #[] }
  let rwStmts ← Lang.mapCmd allStmts (rwWith stmtCtx false)
  let siteParams := capSiteParams ++ evSiteParams
  let callArgs := capCallArgs ++ evCallArgs
  let key := s!"inline:{(← ctx.accum.get).sites.size}"
  let ctor ← registerKeyedSite ctx.accum key "_inline" fun ctor =>
    { key, ctor, params := siteParams, stmts? := some rwStmts, isInline := true, viewFrames := if capturedNames.isEmpty then #[] else ctx.viewFrames }
  let body ← Lang.runPQ do
    let appT ← mkAppTermsPure ⟨ctx.spec.msgCtor ctor⟩ callArgs
    let wrapped ← wrapMsgArityPure ctx.wrapMsg? 0 appT
    Qed.Lang.mkLamPure outerBinders wrapped
  return mkJsxAttrValNode body

@[noinline] partial def rewriteIn (ctx : RewriteCtx) (inLambda : Bool) (stx : Syntax) : CommandElabM Syntax := do
  let rwIfCond (curCtx : RewriteCtx) (condNode : Syntax) : CommandElabM (Syntax × (Bool → ViewGuard) × Option ViewBinderFrame) := do
    match matchIfCondLet? condNode with
    | some (patStx, scrutStx) =>
        let s' ← rewriteIn curCtx inLambda scrutStx
        return (setStxArg condNode 3 s', .ifLet patStx s', some (.ifLet patStx s' (collectQedPatIds patStx)))
    | none =>
        let c' ← rewriteIn curCtx inLambda condNode
        return (c', .ifCond c', none)
  let addOptFrame (c : RewriteCtx) : Option ViewBinderFrame → RewriteCtx | some fr => { c with viewFrames := c.viewFrames.push fr } | none => c
  match stx.getKind with
  | ``qedRawTerm => return stx
  | ``qedLam1 | ``qedLamN =>
      let ps := extractLamParamList stx; let bodyIdx := if stx.getKind == ``qedLam1 then 2 else 4
      let fr := ViewBinderFrame.lamBind ps (ps.flatMap fun (b, _) => collectLetBinderIds b)
      return setStxArg stx bodyIdx (← rewriteIn { ctx with viewFrames := ctx.viewFrames.push fr } true (stx.getArg bodyIdx))
  | ``qedExprLet =>
      let bStx := stx.getArg 1; let optTy := stx.getArg 2
      let ty? := if optTy.getNumArgs == 2 then some (optTy.getArg 1) else none
      let val' ← rewriteIn ctx inLambda (stx.getArg 4)
      let fr := ViewBinderFrame.letBind bStx ty? val' (collectLetBinderIds bStx)
      return setStxArg (setStxArg stx 4 val') 6 (← rewriteIn { ctx with viewFrames := ctx.viewFrames.push fr } inLambda (stx.getArg 6))
  | ``qedExprFor =>
      let (patStx, collRaw) := (stx.getArg 1, stx.getArg 3)
      let collRewritten ← rewriteIn ctx inLambda collRaw
      let fr := ViewBinderFrame.forIter patStx collRewritten (collectQedPatIds patStx)
      let mut bodyRewritten ← rewriteIn { ctx with viewFrames := ctx.viewFrames.push fr } true (stx.getArg 5)
      if !ctx.isPureComp && collRaw.getKind == ``qedIdent && patStx.getKind == ``qedPatIdent && (patStx.getArg 1).getNumArgs == 0 then
        if let some (_, childCompId) := ctx.spec.collections.find? (·.1.getId == (collRaw.getArg 0).getId.eraseMacroScopes) then
          if let some cInfo ← liftCoreM (lookupComponent? childCompId.getId) then
            if (← liftCoreM getEnv).contains (cInfo.fullName ++ `keyOf) then bodyRewritten ← injectAutoKey bodyRewritten cInfo.fullName ⟨patStx.getArg 0⟩
      return Syntax.node stx.getHeadInfo ``qedExprFor #[stx.getArg 0, patStx, stx.getArg 2, collRewritten, stx.getArg 4, bodyRewritten]
  | ``qedExprIf =>
      let (cond', mkGuard, ifLetFr?) ← rwIfCond ctx (stx.getArg 1)
      let then' ← rewriteIn (addOptFrame { ctx with guards := ctx.guards.push (mkGuard true) } ifLetFr?) inLambda (stx.getArg 3)
      let elifsNode := stx.getArg 4
      let (elifs', negCtx) ← Lang.foldlCmd elifsNode.getArgs (#[], { ctx with guards := ctx.guards.push (mkGuard false) }) fun (acc, curCtx) el => do
        let (ec', mkG, elFr?) ← rwIfCond curCtx (el.getArg 1)
        let b' ← rewriteIn (addOptFrame { curCtx with guards := curCtx.guards.push (mkG true) } elFr?) inLambda (el.getArg 3)
        return (acc.push (setStxArg (setStxArg el 1 ec') 3 b'), { curCtx with guards := curCtx.guards.push (mkG false) })
      let optE := stx.getArg 5
      let optE' ← if optE.getNumArgs == 3 then setStxArg optE 2 <$> rewriteIn negCtx inLambda (optE.getArg 2) else pure optE
      return setStxArg (setStxArg (setStxArg (setStxArg stx 1 cond') 3 then') 4 (Syntax.node elifsNode.getHeadInfo elifsNode.getKind elifs')) 5 optE'
  | ``qedTernary =>
      let c' ← rewriteIn ctx inLambda (stx.getArg 2); let base := setStxArg stx 2 c'
      let then' ← rewriteIn { ctx with guards := ctx.guards.push (.ifCond c' true) } inLambda (base.getArg 0)
      let optE := base.getArg 3
      let optE' ← if optE.getNumArgs == 2 then setStxArg optE 1 <$> rewriteIn { ctx with guards := ctx.guards.push (.ifCond c' false) } inLambda (optE.getArg 1) else pure optE
      return setStxArg (setStxArg base 0 then') 3 optE'
  | ``qedExprMatch =>
      let scrutsNode' ← rewriteIn ctx inLambda (stx.getArg 1); let scrutsRewritten := scrutsNode'.getSepArgs
      let casesNode := stx.getArg 3; let rawCases := casesNode.getArgs
      let allArmPats := rawCases.map fun c => extractCasePatAlts (c.getArg 1)
      let cases' ← Lang.mapCmd rawCases.zipIdx fun (c, idx) =>
        let fr := ViewBinderFrame.matchArm scrutsRewritten allArmPats idx (collectCasePatIds allArmPats[idx]!)
        setStxArg c 3 <$> rewriteIn { ctx with guards := ctx.guards.push (.matchArm scrutsRewritten allArmPats idx), viewFrames := ctx.viewFrames.push fr } inLambda (c.getArg 3)
      return Syntax.node stx.getHeadInfo ``qedExprMatch #[stx.getArg 0, scrutsNode', stx.getArg 2, Syntax.node casesNode.getHeadInfo casesNode.getKind cases']
  | ``qedStmtExpr =>
      let e := stx.getArg 0
      let isHandleOrPush := isCollMutExpr e || isPlainCallTo (ctx.spec.mutFns.map (·.id.getId.eraseMacroScopes)) e ||
        (!ctx.spec.queries.isEmpty && (matchInvalidateCall? e).isSome) || match matchIdentMethodCall? e with
        | some (id, "emit", _) => ctx.hasEv id.getId.eraseMacroScopes
        | some (id, "send", _) => let nm := id.getId.eraseMacroScopes; ctx.hasSub nm || ctx.hasPortOut nm
        | some (id, m, _) => ["refetch", "invalidate", "update", "set"].contains m && ctx.hasQuery id.getId.eraseMacroScopes
        | _ => false
      return Syntax.node stx.getHeadInfo ``qedStmtExpr #[← rewriteIn (if isHandleOrPush then ctx else { ctx with inPerform := true }) inLambda e]
  | ``qedDotIdent =>
      if ctx.inPerform then
        let actId := (stx.getArg 1).getId.eraseMacroScopes
        return if ctx.hasAct actId then mkRawExpr (mkIdentFrom stx (ctx.spec.t.getId ++ `Msg ++ actId)) else stx
      return stx
  | ``qedFieldSetter =>
      let (fname, path) := splitDottedFieldName (stx.getArg 1)
      checkMutableField ctx (stx.getArg 1) s!"`({(stx.getArg 1).getId.eraseMacroScopes} = _)`" fname
      return mkRawExpr (← mkSetterHandler ctx fname path)
  | ``qedCall => rewriteCallNode ctx inLambda rewriteIn stx
  | ``Qed.Jsx.attrValStmts =>
      let stmts := (stx.getArg 2).getArgs.flatMap fun r => (r.getArg 0).getSepArgs
      rewriteStmtHandler ctx inLambda rewriteIn stx "" none (extractJsxLamParams (stx.getArg 1)) stmts
  | ``Qed.Jsx.attrNamed =>
      if let some (_, attrName, valNode) := matchAttrValExpr? stx then
        if attrName == "bind" || attrName.startsWith "bind:" then
          let inner := valNode.getArg 1
          if let some (fRef, fname, path) := parseCompLVal? (inner.getArg 1) then
            checkMutableField ctx fRef s!"`{attrName}=\{{stxSnippet (inner.getArg 1)}}`" fname
            let setter ← mkSetterHandler ctx fname path
            let pair ← Lang.runPQ do `(($(← Qed.Server.foldProjTerms fRef ⟨(mkIdentFrom fRef fname).raw⟩ path.toList), $setter))
            return Syntax.node stx.getHeadInfo stx.getKind #[stx.getArg 0, Syntax.node valNode.getHeadInfo valNode.getKind #[valNode.getArg 0, mkJsxAttrValNode pair]]
      return Syntax.node stx.getHeadInfo stx.getKind (← Lang.mapCmd stx.getArgs (rewriteIn ctx inLambda))
  | ``Qed.Jsx.jsxTag =>
      let tag := atomStr (stx.getArg 1); let tail := stx.getArg 3; let rawAttrs := (stx.getArg 2).getArgs
      let isUpper := !tag.isEmpty && tag.front.isUpper
      if tag == "Await" then
        let parseAwaitVar (vn : Syntax) : Option Ident :=
          if vn.getNumArgs != 2 then none else let inn := vn.getArg 1
          if inn.getKind == ``Qed.Jsx.attrValStr then some (mkIdentFrom inn (Name.mkSimple (⟨inn.getArg 0⟩ : TSyntax `str).getString))
          else if inn.getKind == ``Qed.Jsx.attrValExpr && (inn.getArg 1).getKind == ``qedIdent then some ⟨(inn.getArg 1).getArg 0⟩ else none
        let mut ofExpr? : Option Syntax := none; let mut asId? : Option Ident := none; let mut errId? : Option Ident := none
        for a in rawAttrs do
          if let some (_, anm, vn) := matchNamedAttr? a then
            if anm == "of" && vn.getNumArgs == 2 && (vn.getArg 1).getKind == ``Qed.Jsx.attrValExpr then ofExpr? := some (← rewriteIn ctx inLambda ((vn.getArg 1).getArg 1))
            else if anm == "as" then asId? := parseAwaitVar vn else if anm == "err" then errId? := parseAwaitVar vn
        let attrs' ← Lang.mapCmd rawAttrs fun a => do
          let some (_, anm, vn) := matchNamedAttr? a | return ← rewriteIn ctx inLambda a
          if anm == "failed" then
            if let some eId := errId? then return ← rewriteIn { ctx with viewFrames := ctx.viewFrames.push (.awaitErr eId) } inLambda a
            if vn.getNumArgs == 2 && (vn.getArg 1).getKind == ``Qed.Jsx.attrValExpr then
              let inner := (vn.getArg 1).getArg 1
              if inner.getKind == ``qedLam1 && (inner.getArg 0).isIdent then
                let b' ← rewriteIn { ctx with viewFrames := ctx.viewFrames.push (.awaitErr ⟨inner.getArg 0⟩) } true (inner.getArg 2)
                return setStxArg a 1 (setStxArg vn 1 (setStxArg (vn.getArg 1) 1 (setStxArg inner 2 b')))
          rewriteIn ctx inLambda a
        let kids? ← if tail.getKind != `Qed.Jsx.tagChildren then pure none else
          match ofExpr?, asId? with
          | some ofE, some aId => some <$> rewriteIn { ctx with viewFrames := ctx.viewFrames.push (.awaitAs ofE aId) } true (tail.getArg 1)
          | some ofE, none =>
              let kn := tail.getArg 1
              let ks' ← Lang.mapCmd kn.getArgs fun k => do
                let inner := k.getArg 0
                if inner.getKind != `Qed.Jsx.jsxText && inner.getKind != `Qed.Jsx.jsxComment && inner.getKind != ``Qed.Jsx.jsxTag && inner.getKind != ``Qed.Jsx.jsxFragment && inner.getNumArgs == 3 then
                  let e := inner.getArg 1
                  if e.getKind == ``qedLam1 && (e.getArg 0).isIdent then
                    let b' ← rewriteIn { ctx with viewFrames := ctx.viewFrames.push (.awaitAs ofE ⟨e.getArg 0⟩) } true (e.getArg 2)
                    return setStxArg k 0 (setStxArg inner 1 (setStxArg e 2 b'))
                rewriteIn ctx inLambda k
              pure (some (Syntax.node kn.getHeadInfo kn.getKind ks'))
          | _, _ => some <$> rewriteIn ctx inLambda (tail.getArg 1)
        return rebuildJsxEl stx attrs' kids?
      let kids? ← if tail.getKind == `Qed.Jsx.tagChildren then some <$> rewriteIn ctx inLambda (tail.getArg 1) else pure none
      let cName := tag.toName
      let cInfo? ← if isUpper then liftCoreM (lookupComponent? cName) else pure none
      let sInfo? ← if isUpper && tag.endsWith ".Form" then liftCoreM (lookupSchemaForm? cName) else pure none
      let hasReset := sInfo?.isSome && rawAttrs.any (attrNamed "reset")
      let origBindField? : Option Ident := if sInfo?.isNone then none else rawAttrs.findSome? fun a => do
        let (_, "bind", valNode) ← matchAttrValExpr? a | none
        let inner := (valNode.getArg 1).getArg 1; if inner.getKind == ``qedIdent then some ⟨inner.getArg 0⟩ else none
      let rewrittenPairs ← Lang.mapCmd rawAttrs fun a => do
        let aCtx := if hasReset && attrNamed "onSubmit" a then { ctx with wrapMsg? := none } else ctx
        if let some (nameRef, aname, valNode) := matchNamedAttr? a then
          if valNode.getNumArgs == 2 then
            let inner := valNode.getArg 1
            if inner.getKind == ``Qed.Jsx.attrValStmts then
              let evTys? ← eventParamTysForAttr tag aname cInfo? sInfo?
              let stmts := (inner.getArg 2).getArgs.flatMap fun r => (r.getArg 0).getSepArgs
              let v' ← rewriteStmtHandler aCtx inLambda rewriteIn nameRef aname evTys? (extractJsxLamParams (inner.getArg 1)) stmts
              return (true, setStxArg a 1 (setStxArg valNode 1 v'))
            if inner.getKind == ``Qed.Jsx.attrValExpr then
              let evTys? ← eventParamTysForAttr tag aname cInfo? sInfo?
              if evTys?.isSome then
                let (lps, bodyExpr) := stripExprLam (inner.getArg 1)
                if isStatefulHandlerExpr aCtx false bodyExpr then
                  let v' ← rewriteStmtHandler aCtx inLambda rewriteIn nameRef aname evTys? lps (exprToHandlerStmts bodyExpr)
                  return (true, setStxArg a 1 (setStxArg valNode 1 v'))
        return (false, ← rewriteIn aCtx inLambda a)
      if !isUpper then
        let some _ := ctx.wrapMsg? | return rebuildJsxEl stx (rewrittenPairs.map (·.2)) kids?
        let newAttrs ← wrapEventAttrs rewrittenPairs ctx.spec.msgId ctx.wrapMsg? fun aname =>
          if unitEvents.contains aname then some #[] else if strEvents.contains aname then some #[``String]
          else if aname == "onCheck" then some #[``Bool] else none
        return rebuildJsxEl stx newAttrs kids?
      rewriteUpperElement ctx inLambda stx tag cInfo? sInfo? rewrittenPairs kids? origBindField?
  | ``qedIdent => checkRecordRpcIdent ctx (stx.getArg 0).getId; return stx
  | _ => match stx with | .node info kind args => return .node info kind (← Lang.mapCmd args (rewriteIn ctx inLambda)) | _ => return stx

/-! ## Component Specification Parsing -/

private def rejectDup (ref : Syntax) (isDup : Bool) (msg : String) : CommandElabM Unit := if isDup then throwErrorAt ref msg else pure ()
private def requireTyOrDef (role : Name) (fId : Ident) (ty? d? : Option Term) : CommandElabM Unit :=
  if ty?.isNone && d?.isNone then throwErrorAt fId s!"`{role} {fId.getId}` needs a type (`: Type`), a default (`= value`), or both" else pure ()

private def parseCallArgsAndCond (argsStx condStx : Syntax) : CommandElabM (Array Term × Option (Term × Term × Array Name) × Array Term) := do
  let rawArgs ← Lang.mapCmd argsStx.getSepArgs (lowerCompExpr .val); let (rawPat?, rawGuards) := parseCompIfCond condStx
  let whenPat? ← rawPat?.mapM fun (p, s) => return (← liftMacroM (lowerQedPat p), ← lowerCompExpr .val s, collectQedPatIds p)
  return (rawArgs, whenPat?, ← Lang.mapCmd rawGuards (lowerCompExpr .propGuard))

@[noinline] private def parseRpcQueryClause (acc : ComponentSpec) (cl : Syntax) : CommandElabM ComponentSpec := do
  let (qId, explicitTy?, rpcId) := ((⟨cl.getArg 1⟩ : Ident), ← lowerOptType (cl.getArg 2), (⟨cl.getArg 4⟩ : Ident))
  let (rawArgs, whenPat?, whenGuards) ← parseCallArgsAndCond (cl.getArg 6) (cl.getArg 8)
  let (srvInfo, mInfo) ← resolveServerRpc rpcId rawArgs.size "query"
  unless mInfo.isReadOnly do throwErrorAt rpcId s!"reactive `query {qId.getId}` cannot call mutating server RPC `{srvInfo.shortName}.{mInfo.name}`; `query` only permits read-only server functions"
  let qTy ← explicitTy?.getDM do
    let some ty ← inferAwaitBinderTy? mInfo true | throwErrorAt qId s!"cannot infer type for `query {qId.getId}`; annotate it as `query {qId.getId} : Type = ...`"
    pure ty
  let (msgTy, hasMsgEnsured, cachedTy, emptyDef) ← Lang.runPQ do
    let (mt, he) ← wrapEnsuredMsgTyPure qTy (if explicitTy?.isNone then mInfo.ensPredConst else none) mInfo.paramCount mInfo.paramTypeConsts `_qr_v "_qp_"
    return (mt, he, ← `(Cached $qTy), ← `({}))
  return { acc with
    states  := acc.states.push { id := qId, ty? := some cachedTy, def? := some emptyDef }
    queries := acc.queries.push (.mk qId qTy msgTy (.mk rpcId srvInfo mInfo rawArgs whenPat? whenGuards hasMsgEnsured)) }

@[noinline] private def parseSubscribeClause (acc : ComponentSpec) (cl : Syntax) : CommandElabM ComponentSpec := do
  let (subId, chanId) : Ident × Ident := (⟨cl.getArg 1⟩, ⟨cl.getArg 3⟩)
  let (rawArgs, whenPat?, whenGuards) ← parseCallArgsAndCond (cl.getArg 5) (cl.getArg 7)
  let some chInfo := Qed.lookupChannel? (← getEnv) (← getCurrNamespace) (← getScope).openDecls chanId.getId
    | throwErrorAt chanId s!"unknown WebSocket channel `{chanId.getId}` in `subscribe`"
  if rawArgs.size != chInfo.paramCount then throwErrorAt chanId s!"channel `{chanId.getId}` expects {chInfo.paramCount} argument(s), got {rawArgs.size}"
  let handlers := if (cl.getArg 8).getNumArgs == 2 then ((cl.getArg 8).getArg 1).getArgs else #[]
  let (recPolicy, _, onJoin?, onMsg?, onStatus?) ← Lang.foldlCmd handlers (chInfo.defaultReconnect, false, none, none, none) fun (recP, hasRec, oj, om, os) h => do
    match h.getKind with
    | `Qed.compSubReconnect => rejectDup h hasRec s!"duplicate `reconnect` in `subscribe {subId.getId}`"; return (← liftMacroM (Qed.parseReconnectExpr (h.getArg 1)), true, oj, om, os)
    | `Qed.compSubOnJoin =>
        rejectDup h oj.isSome s!"duplicate `onJoin` in `subscribe {subId.getId}`"
        let binder? := if (h.getArg 1).getNumArgs == 3 then some ((h.getArg 1).getArg 1) else none
        if binder?.isSome && !chInfo.hasJoinSnapshot then throwErrorAt h s!"channel `{chanId.getId}` does not return an `onJoin` snapshot; write `onJoin:` without a parameter"
        return (recP, hasRec, some (binder?, suiteStmts (h.getArg 3)), om, os)
    | `Qed.compSubOnMsg    => rejectDup h om.isSome s!"duplicate `onMessage` in `subscribe {subId.getId}`"; return (recP, hasRec, oj, some (h.getArg 2, suiteStmts (h.getArg 5)), os)
    | `Qed.compSubOnStatus => rejectDup h os.isSome s!"duplicate `onStatus` in `subscribe {subId.getId}`"; return (recP, hasRec, oj, om, some (h.getArg 2, suiteStmts (h.getArg 5)))
    | _ => throwErrorAt h s!"unexpected handler in `subscribe {subId.getId}`"
  let (msgEvTy, hasMsgEnsured, stTy, stDef) ← Lang.runPQ do
    let (mt, he) ← wrapEnsuredMsgTyPure (mkIdentFrom chanId chInfo.eventTypeConst) chInfo.ensPredConst chInfo.paramCount chInfo.paramTypeConsts `_ws_ev "_wp_"
    return (mt, he, ← `(Qed.SocketStatus), ← `(Qed.SocketStatus.disconnected))
  return { acc with
    states := acc.states.push { id := subId, ty? := some stTy, def? := some stDef }
    subscriptions := acc.subscriptions.push (.mk subId chanId chInfo rawArgs whenPat? whenGuards recPolicy onJoin? onMsg? onStatus? msgEvTy hasMsgEnsured) }

@[noinline] private def parseFieldClause (acc : ComponentSpec) (cl : Syntax) : CommandElabM ComponentSpec := do
  let (role, fId) := ((cl.getArg 0).getId, (⟨cl.getArg 1⟩ : Ident))
  let rawTy? := if (cl.getArg 2).getNumArgs == 2 then some ((cl.getArg 2).getArg 1) else none
  let isHtmlProp := role == `prop && rawTy?.any fun rt => rt.getKind == ``qedTypeAtom && [`Html, `Qed.Html].contains ((rt.getArg 0).getId.eraseMacroScopes)
  let ty? ← if isHtmlProp then pure none else rawTy?.mapM lowerTypeStx
  let d?  ← if (cl.getArg 3).getNumArgs == 2 then some <$> lowerCompExpr .val ((cl.getArg 3).getArg 1) else pure none
  if isHtmlProp then
    if fId.getId.eraseMacroScopes == `children then throwErrorAt fId "`children` is implicitly available whenever `view:` references `\{children}`; remove `prop children : Html`"
    return { acc with slots := acc.slots.push (.mk fId d?) }
  if role == `collection then
    let some colTy := ty? | throwErrorAt fId s!"`collection {fId.getId}` requires `: ChildComponent`"
    unless colTy.raw.isIdent do throwErrorAt colTy "`collection` target must be a child component name"
    let childId : Ident := ⟨colTy.raw⟩
    let (arrTy, emptyDef) ← Lang.runPQ do return (← `(Array $(mkIdent (childId.getId ++ `State))), ← d?.getDM `(#[]))
    return { acc with collections := acc.collections.push (fId, childId), states := acc.states.push { id := fId, ty? := some arrTy, def? := some emptyDef } }
  requireTyOrDef role fId ty? d?
  let fd : FieldDecl := { id := fId, ty?, def? := d?, rawTy? := if role == `prop || role == `bind then none else rawTy? }
  match role with
  | `prop => return { acc with props := acc.props.push fd }
  | `bind => return { acc with binds := acc.binds.push fd }
  | _ => return { acc with states := acc.states.push fd, ephemeralFields := if role == `ephemeral then acc.ephemeralFields.push fId else acc.ephemeralFields }

@[noinline] private def parseCompClause (acc : ComponentSpec) (cl : Syntax) : CommandElabM ComponentSpec := do
  match cl.getKind with
  | `Qed.compSessionClause =>
      rejectDup cl acc.sessionField?.isSome "duplicate `session` clause in component"
      let sfId : Ident := ⟨cl.getArg 1⟩; let optTy? ← lowerOptType (cl.getArg 2)
      let (sfTy, defT) ← Lang.runPQ do return (← optTy?.getDM `(Option String), ← `(none))
      return { acc with sessionField? := some sfId, states := acc.states.push { id := sfId, ty? := some sfTy, def? := some defT } }
  | `Qed.compFieldClause => parseFieldClause acc cl
  | `Qed.compLetClause =>
      if (cl.getArg 1).getNumArgs > 0 then
        throwErrorAt (cl.getArg 1) "component-level `let` bindings are derived values and cannot be `mut`; declare `state ...` for mutable state"
      let bStx := cl.getArg 2; let ty? ← lowerOptType (cl.getArg 3); let rawExpr := cl.getArg 5
      return { acc with lets := acc.lets.push { binder := bStx, names := collectLetBinderIds bStx, ty?, rawExpr } }
  | `Qed.compKeyClause   => rejectDup cl acc.keyF?.isSome "duplicate `key` clause in component"; return { acc with keyF? := some ⟨cl.getArg 1⟩ }
  | `Qed.compEventClause => return { acc with events := acc.events.push (.mk ⟨cl.getArg 1⟩ (← parseParamList (cl.getArg 2))) }
  | `Qed.compStartClause => return { acc with starts := acc.starts.push (cl.getArg 1) }
  | `Qed.compRouteClause =>
      rejectDup cl acc.route?.isSome "duplicate `route` clause in component"
      let rField : Ident := if (cl.getArg 1).getNumArgs == 1 then ⟨(cl.getArg 1).getArg 0⟩ else mkIdentFrom cl `route
      let rInit ← lowerCompExpr .val (cl.getArg 4)
      let rTy ← match ← lowerOptType (cl.getArg 2) with
        | some ty => pure ty
        | none =>
            try liftTermElabM do
              let e ← Term.withoutErrToSorry <| Term.elabTerm rInit none
              Term.synthesizeSyntheticMVarsNoPostponing
              let ty ← instantiateMVars (← Meta.inferType e)
              if ty.hasMVar then throwError "mvar"
              PrettyPrinter.delab ty
            catch _ => throwErrorAt (cl.getArg 4) "could not infer `route` type from initializer; add an explicit `: RouteType` (for example `route : MyRoute = .home`)"
      let rAlts := if (cl.getArg 5).getNumArgs == 2 then ((cl.getArg 5).getArg 1).getArgs else #[]
      return { acc with route? := some (.mk rField rTy rInit rAlts), states := acc.states.push { id := rField, ty? := some rTy, def? := some rInit } }
  | `Qed.compPortClause =>
      let pId : Ident := ⟨cl.getArg 1⟩; let tail := cl.getArg 2
      if pId.getId.toString.startsWith "__" then throwErrorAt pId s!"port name '{pId.getId}' is reserved (names starting with `__`)"
      if tail.getKind == `Qed.compPortOutTail then let ty ← lowerTypeStx (tail.getArg 1); return { acc with portOuts := acc.portOuts.push (.mk pId ty) }
      else let ty ← lowerTypeStx (tail.getArg 3); return { acc with portIns := acc.portIns.push (.mk pId ⟨tail.getArg 1⟩ ty (tail.getArg 6)) }
  | `Qed.compRpcQueryClause => parseRpcQueryClause acc cl
  | `Qed.compSubscribeClause => parseSubscribeClause acc cl
  | `Qed.compStyleClause => return { acc with styles := acc.styles.push cl }
  | `Qed.compStylesheetClause =>
      let rawPath := (⟨cl.getArg 1⟩ : TSyntax `str).getString
      let normPath := if rawPath.startsWith "/" || rawPath.startsWith "http://" || rawPath.startsWith "https://" then rawPath else "/" ++ rawPath
      unless isSafeUrl normPath do throwErrorAt (cl.getArg 1) s!"unsafe stylesheet URL `{rawPath}`: must be a root-relative path (e.g. `\"/app.css\"` or `\"app.css\"`) or `https://`/`http://` URL"
      return { acc with stylesheets := acc.stylesheets.push normPath }
  | `Qed.compHeadClause  => rejectDup cl acc.headClause?.isSome "duplicate `head:` clause in component"; return { acc with headClause? := some cl }
  | `Qed.compFnClause =>
      let isMut := (cl.getArg 0).getNumArgs == 1
      let (fnId, params) := ((⟨cl.getArg 2⟩ : Ident), ← parseParamList (cl.getArg 3))
      let rawParamTys := if (cl.getArg 3).getNumArgs == 3 then ((cl.getArg 3).getArg 1).getSepArgs.map (·.getArg 2) else #[]
      let rawRetTy? ← if (cl.getArg 4).getNumArgs == 2 then some <$> lowerTypeStx ((cl.getArg 4).getArg 1) else pure none
      if isMut && rawRetTy?.isSome then
        throwErrorAt (cl.getArg 4) s!"`mut fn {fnId.getId}` mutates component state and cannot declare `-> ReturnType`; remove `mut` for a pure value-returning helper, or omit `-> ReturnType`"
      let retTy? ← if isMut then pure none else match rawRetTy? with
        | some rt => pure (some rt)
        | none => some <$> Lang.runPQ `(Unit)
      return { acc with fns := acc.fns.push (.mk fnId params retTy? isMut (suiteStmts (cl.getArg 6)) #[] rawParamTys) }
  | `Qed.compActionClause => return { acc with actions := acc.actions.push cl }
  | `Qed.compInvariantClause | `Qed.compExampleClause => return { acc with invariants := acc.invariants.push cl }
  | _ => return acc

def checkTopLevelMountable (spec : ComponentSpec) (ref : Syntax) (featureDesc : String) : CommandElabM Unit := do
  let uninit := spec.states.filter (·.def?.isNone)
  let blockers := #[
    (!spec.props.isEmpty || !spec.slots.isEmpty, "`prop`"), (!spec.binds.isEmpty, "`bind`"),
    (spec.hasChildren, "`children`"), (!spec.events.isEmpty, "`event`"),
    (!uninit.isEmpty, s!"uninitialized `state` ({String.intercalate ", " (uninit.toList.map fun f => s!"`{f.id.getId}`")})")
  ].filterMap fun (c, s) => if c then some s else none
  if !blockers.isEmpty then
    throwErrorAt ref s!"{featureDesc} is only supported on top-level mountable components, but `{spec.t.getId}` declares {String.intercalate ", " blockers.toList}"

@[noinline] def parseComponentSpec (stx : Syntax) : CommandElabM ComponentSpec := do
  let doc? := if (stx.getArg 0).getNumArgs == 1 then some ⟨(stx.getArg 0).getArg 0⟩ else none
  let (t, bodyStx) := ((⟨stx.getArg 2⟩ : Ident), stx.getArg 7)
  let acc ← Lang.foldlCmd (stx.getArg 4).getArgs { doc?, t, body := bodyStx } parseCompClause
  let keyName? := acc.keyF?.map (·.getId.eraseMacroScopes)
  let resolvedStates ← Lang.mapCmd acc.states fun f => do
    let def? ← match f.def?, f.rawTy? with
      | none, some rty => if keyName? == some f.id.getId.eraseMacroScopes then pure none else liftMacroM (inferQedTypeDefault? rty)
      | d, _ => pure d
    return { f with def? }
  let fieldNames := resolvedStates.map (·.id.getId)
  let letNames := acc.lets.flatMap (·.names)
  let allDeclNames := fieldNames ++ acc.props.map (·.id.getId) ++ acc.binds.map (·.id.getId) ++ letNames ++
    acc.slots.map (·.id.getId) ++ acc.events.map (·.id.getId) ++ acc.portOuts.map (·.id.getId) ++ acc.fns.map (·.id.getId)
  discard <| Lang.foldlCmd allDeclNames (#[] : Array Name) fun seen dn => do
    if seen.contains dn then throwErrorAt t s!"duplicate declaration name `{dn}` in component `{t.getId}`; state fields, props, binds, `let` bindings, events, ports, and `fn` helpers must have distinct names"
    return seen.push dn
  let actionNames := acc.actions.map (·[1].getId) ++ acc.portIns.map (·.id.getId)
  for f in acc.fns do
    if actionNames.contains f.id.getId then throwErrorAt f.id s!"`fn {f.id.getId}` conflicts with action/port `{f.id.getId}` in component `{t.getId}`"
  for ld in acc.lets do
    for ln in ld.names do
      if actionNames.contains ln then throwErrorAt ld.binder s!"`let {ln}` conflicts with action/port `{ln}` in component `{t.getId}`"
  let outTy? : Option Term := if !acc.events.isEmpty || !acc.binds.isEmpty then some (mkIdent (t.getId ++ `Out)) else none
  if let some kf := acc.keyF? then
    unless fieldNames.contains kf.getId.eraseMacroScopes do throwErrorAt kf s!"`key {kf.getId}`: `{kf.getId}` is not a `state` field of `{t.getId}` ({formatStateFieldList fieldNames})"
    if outTy?.isSome then throwErrorAt kf "`key` marks the row identity for parent-owned use, and a parent-owned child's `event` output would have no receiver; drop one of the two"
  let baseAllNames := (fieldNames ++ acc.props.map (·.id.getId) ++ acc.binds.map (·.id.getId)).toList.eraseDups.toArray
  let resolveOnce (fnCaps : Array (Name × Array Name)) : Array (Array Name × Array Name) × Array CompFnDecl :=
    let letCaps := acc.lets.foldl (init := #[]) fun resolved ld =>
      let direct := baseAllNames.filter (mentionsIdent ld.rawExpr ·)
      let withLets := resolved.foldl (init := direct) fun cs (prevNms, prevCaps) =>
        if prevNms.any (mentionsIdent ld.rawExpr ·) then prevCaps.foldl pushUnique cs else cs
      let withFns := fnCaps.foldl (init := withLets) fun cs (fnNm, fCaps) =>
        if mentionsIdent ld.rawExpr fnNm then fCaps.foldl pushUnique cs else cs
      resolved.push (ld.names, withFns)
    let fns := acc.fns.foldl (init := #[]) fun resolved f =>
      if !f.isPure then resolved.push f else
      let pNames := f.params.map (·.1.getId.eraseMacroScopes)
      let addCaps (cs src : Array Name) := src.foldl (init := cs) fun cs' c => if !pNames.contains c then pushUnique cs' c else cs'
      let caps0 := baseAllNames.filter fun n => !pNames.contains n && f.stmts.any (mentionsIdent · n)
      let caps1 := letCaps.foldl (init := caps0) fun cs (lNms, lCaps) =>
        if lNms.any fun ln => !pNames.contains ln && f.stmts.any (mentionsIdent · ln) then addCaps cs lCaps else cs
      let caps := resolved.foldl (init := caps1) fun cs prev =>
        if prev.isPure && f.stmts.any (mentionsIdent · prev.id.getId.eraseMacroScopes) then addCaps cs prev.capturedFields else cs
      resolved.push { f with capturedFields := caps }
    (letCaps, fns)
  let (_, fns1) := resolveOnce #[]
  let (_, resolvedFns) := if acc.lets.isEmpty then (#[], fns1) else resolveOnce (fns1.filterMap fun f => if f.isPure then some (f.id.getId.eraseMacroScopes, f.capturedFields) else none)
  let spec : ComponentSpec := { acc with
    states := resolvedStates, fns := resolvedFns,
    hasChildren := !allDeclNames.contains `children && hasFreeIdent `children bodyStx,
    outTy?, invariants := acc.invariants ++ (stx.getArg 8).getArgs }
  if spec.states.any (·.def?.isNone) then
    if let some q0 := spec.queries[0]? then throwErrorAt q0.id s!"reactive `query {q0.id.getId}` requires all `state` fields on `{spec.t.getId}` to have default values"
    else if let some s0 := spec.subscriptions[0]? then throwErrorAt s0.id s!"reactive `subscribe {s0.id.getId}` requires all `state` fields on `{spec.t.getId}` to have default values"
  return spec

@[noinline] def bindMentionedLetsPure (lets : Array CompLetDecl) (body : Term)
    (shouldBind : Name → Bool := fun _ => false) (exclude : Name → Bool := fun _ => false) : PureQuotM Term :=
  Lang.foldrPQ lets body fun ld acc =>
    if ld.names.any fun n => !exclude n && (shouldBind n || mentionsIdent acc.raw n) then mkLetBindTerm ld.binder ld.ty? ld.expr acc else pure acc

@[noinline] def bindMentionedFieldsPure (spec : ComponentSpec) (shouldBind : Name → Bool) (body : Term)
    (exclude : Name → Bool := fun _ => false) : PureQuotM Term := do
  let b0 ← bindMentionedLetsPure spec.lets body shouldBind exclude
  let check (acc : Term) (g : Name) : Bool :=
    !exclude g && (if spec.lets.isEmpty then shouldBind g else shouldBind g || mentionsIdent acc.raw g)
  let b1 ← Lang.foldrPQ spec.portOuts b0 fun po acc => if check acc po.id.getId then `(let $(mkIdent po.id.getId):ident := $(spec.id po.id.getId); $acc) else pure acc
  let b2 ← Lang.foldrPQ spec.events b1 fun ev acc => if check acc ev.id.getId then `(let $(mkIdent ev.id.getId):ident := $(spec.outCtor ev.id.getId); $acc) else pure acc
  Lang.foldrPQ spec.allNames b2 fun g acc => do
    if !check acc g then return acc
    let gId := mkIdent g
    if spec.fieldNames.contains g then `(let $gId:ident := (s.$gId:ident); $acc) else `(let $gId:ident := (p.$gId:ident); $acc)

@[noinline] def lowerCompMutAct (act : LocalMutAction) (rhsT : Term) : CommandElabM Term := do
  let termSteps ← Lang.mapCmd act.path fun
    | .field fid => pure (LValTermStep.field fid)
    | .index idxStx => LValTermStep.index <$> lowerCompExpr .val idxStx
  let qctx ← Lang.getPureQuotCtxCmd
  match applyLocalMutTermPathPure qctx act termSteps rhsT with
  | .ok t => pure t | .error (ref, msg) => throwErrorAt ref msg

@[noinline] def lowerMutStmt? (spec : ComponentSpec) (s : Syntax) (strict : Bool) : CommandElabM (Option (Name × (Term → CommandElabM Term))) := do
  let checkField (ref : Syntax) (fname : Name) : CommandElabM Name := do
    if strict && !spec.fieldNames.contains fname then throwNotMutableStateField ref s!"`{fname}`" fname spec.fieldNames spec.propNames spec.letNames
    pure fname
  let mkBind (fname : Name) (rhs : Term) : Option (Name × (Term → CommandElabM Term)) :=
    some (fname, fun cont => Lang.runPQ `(let $(mkIdent fname):ident := $rhs; $cont))
  match s.getKind with
  | ``qedStmtAssign =>
      let (lhs, op, rhsRaw) := (s.getArg 0, atomStr (s.getArg 1), s.getArg 2)
      if let some (rootId, path) := parseLValStx? lhs then
        let fname ← checkField rootId rootId.getId.eraseMacroScopes
        let rhsT ← if strict && op == "=" && isPlaceholder rhsRaw then Lang.runPQ `(v) else lowerCompExpr .val rhsRaw
        return mkBind fname (← lowerCompMutAct (.assign (mkIdentFrom rootId fname) path op rhsRaw) rhsT)
      else if strict then
        let lhsStr := stxSnippet lhs
        throwErrorAt s s!"unsupported assignment{if lhsStr.isEmpty then "" else s!" `{lhsStr} {op} ...`"} in component action; expected `field = val`, `field.sub = val`, compound assignment (`+=`, `-=`, `*=`, ...), or `arr[i] = val`"
      else return none
  | ``qedStmtExpr =>
      let e := s.getArg 0
      let mutCall? := (matchPushCall? e).map (fun (t, a) => (t, a, true, "push", "array", "items.push(x)")) <|>
                      (matchRemoveCall? e).map (fun (t, a) => (t, a, false, "remove", "dictionary", "scores.remove(k)"))
      let some (targetStx, argStx, isPush, meth, kindLabel, exStr) := mutCall? | return none
      let some (rootId, path) := parseLValStx? targetStx | do
        if strict then
          let tgtStr := stxSnippet targetStx
          throwErrorAt targetStx s!"{kindLabel} `.{meth}(...)` in component actions requires a `state` field path (e.g. `{exStr}`){if tgtStr.isEmpty then "" else s!", got `{tgtStr}.{meth}(...)`"}"
        return none
      let fname ← checkField rootId rootId.getId.eraseMacroScopes
      let act := if isPush then LocalMutAction.push (mkIdentFrom rootId fname) path argStx else LocalMutAction.remove (mkIdentFrom rootId fname) path argStx
      return mkBind fname (← lowerCompMutAct act (← lowerCompExpr .val argStx))
  | _ => return none

end CompElab
end Qed

end
