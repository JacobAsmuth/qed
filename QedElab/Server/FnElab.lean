module
public import QedElab.Server.Lower
public import Qed.Schema.Codec
public import QedElab.Schema.Registry

public section

namespace Qed.Server
open Qed.Lang

/-! ## `server` Command Elaborator: Context & Shared Builders (`SrvElabCtx` / `SrvElabM`) -/

structure ParsedEnvDecl where
  (ident : Lean.Ident) (osKey : String) (default? : Option String := none) (isSecret : Bool := false)

abbrev ParsedStateDecl := Lean.Ident × Option Lean.Term × Option Lean.Syntax × Option Lean.Term
abbrev ParsedMutInv    := Lean.Ident × Lean.Syntax × String
abbrev ParsedInv       := Lean.Syntax × Bool × String

structure ParsedServerBlock where
  (dbDecls : Array (Lean.Ident × DatabaseInfo) := #[]) (serviceDecls : Array (Lean.Ident × ServiceInfo) := #[])
  (authDecl? : Option (Lean.Ident × AuthInfo) := none) (envDecls : Array ParsedEnvDecl := #[])
  (stateDecls : Array ParsedStateDecl := #[]) (mutInvs : Array ParsedMutInv := #[]) (invs : Array ParsedInv := #[])
  (rawInvs : Array (Lean.Ident × Array Lean.Syntax) := #[]) (metaInvs : Array (Lean.Ident × Array Lean.Syntax) := #[])
  (helperClauses fnClauses chanClauses httpClauses jobClauses exampleClauses : Array Lean.Syntax := #[])
  (beforeClause? onCreateAccountClause? onSignInClause? : Option Lean.Syntax := none)
  (origins? : Option (Qed.Cloud.EnvMap (Array String) × Bool) := none)
  (csp? : Option String := none) (rateLimits? : Option (Array Qed.Cloud.RateLimitSpec) := none) (proxyHops? : Option Nat := none)
  (clientOut? staticDir? : Option String := none)

structure SrvElabCtx where
  (priorRep priorUnrep priorTasks : Nat) (srvIdent : Lean.Ident) (srvName fullSrvName : Lean.Name) (hasState : Bool)
  (dbDecls : Array (Lean.Ident × DatabaseInfo)) (serviceDecls : Array (Lean.Ident × ServiceInfo) := #[])
  (authDecl? : Option (Lean.Ident × AuthInfo)) (envDecls : Array ParsedEnvDecl)
  (stateFieldNames envVarNames : Array String) (invs : Array ParsedInv) (mutInvs : Array ParsedMutInv)
  (chanSigs : Array SrvChanSig := #[]) (helpers : Array SrvHelperSig := #[]) (statefulHelperIds : Array Lean.Ident := #[])
  (deferredProofs : IO.Ref (Array (Lean.Elab.Command.CommandElabM Bool))) (extRootsRef : IO.Ref (Array Lean.Name))

abbrev SrvElabM := ReaderT SrvElabCtx Lean.Elab.Command.CommandElabM

structure ParsedFnParams where
  (idents : Array Lean.Ident := #[]) (tyTerms : Array Lean.Term := #[])
  (defBinders : Array (Lean.TSyntax `Lean.Parser.Term.bracketedBinder) := #[]) (names : Array String := #[])
  (minParamCount : Nat := 0)
  (defaultExprs : Array Lean.Syntax := #[]) (txParams : Array (Lean.Ident × DatabaseInfo) := #[])

structure LoweredAuthBind where
  (binderId : Lean.Ident) (binderName : String) (isExplicit : Bool := true) (extraIds : Array Lean.Ident) (extraTys : Array Lean.Term) (authInfo? : Option AuthInfo)

structure LoweredPrincipalGuard where
  (hypId : Lean.Ident) (principalTerm : Lean.Term) (specTerm : Lean.Term) (hypTy : Lean.Term) (isOidc : Bool := false)

structure LoweredRequires where
  (authBind? : Option LoweredAuthBind := none) (principalGuard? : Option LoweredPrincipalGuard := none)
  (reqPropTerms : Array Lean.Term) (reqHypIds : Array Lean.Ident)
  (reqLabels : Array String) (requiresAuth : Bool) (clientReqId? : Option Lean.Ident)
  (clientReqConst? : Option Lean.Name) (clientReqLabel : String)

structure FnEnsSpec where
  (ensId : Lean.Ident) (postFn : Lean.Term → PureQuotM Lean.Term) (labelStr : String)
  (tac? : Option (Lean.TSyntax ``Lean.Parser.Tactic.tacticSeq) := none) (ref? : Option Lean.Syntax := none)

inductive PureRunKind where
  | monadic
  | statelessPure (callExpr : Lean.Term)
  | statefulReadOnly (callExpr : Lean.Term)

structure ElabHandlerRes where
  (runExpr : Lean.Term) (targetId : Lean.Ident) (isAsync : Bool)
  (allBinderIds : Array Lean.Ident) (allBinderTys : Array Lean.Term)
  (mutatesState dbWrite hasEmit : Bool) (hasCookieOp hasSseOp hasAsyncIo : Bool := false)
  (txUnsafeReason : String := "") (pureRunKind : PureRunKind := .monadic) (usedEnvs : Array ParsedEnvDecl := #[])

private def singleInvLabelStr (invs : Array ParsedInv) : String :=
  let ss := ((invs.filter (!·.2.1)).toList.map (·.2.2)).eraseDups
  if ss.isEmpty then "StateInv" else String.intercalate ", " ss

section SrvHelpers
open Lean Elab Command

def SrvElabCtx.subId (c : SrvElabCtx) (s : Name) (ref : Ident := c.srvIdent) : Ident := mkIdentFrom ref (c.srvName ++ s)
def SrvElabCtx.fnSubId (c : SrvElabCtx) (id : Ident) (suf : String) : Ident := mkIdentFrom id (c.srvName ++ id.getId.appendAfter suf)
def SrvElabCtx.stateId (c : SrvElabCtx) : Ident := c.subId `State
def SrvElabCtx.stateInvId (c : SrvElabCtx) : Ident := c.subId `StateInv
def SrvElabCtx.ctxId (_ : SrvElabCtx) : Ident := mkIdent `ctx
def SrvElabCtx.envIdents (c : SrvElabCtx) : Array Ident := c.envDecls.map (·.ident)
@[noinline] def SrvElabCtx.usedEnvsFor (c : SrvElabCtx) (stxs : Array Syntax) (includeInvEnvs : Bool := false) : Array ParsedEnvDecl :=
  if c.envDecls.isEmpty then #[] else
    let allStxs := if includeInvEnvs then stxs ++ (c.invs.filter (·.2.1)).map (·.1) ++ c.mutInvs.map (·.2.1) else stxs
    let helperEnvNames := c.helpers.foldl (init := (#[] : Array String)) fun acc h =>
      if !h.usedEnvs.isEmpty && allStxs.any (stxMentionsVar h.name) then h.usedEnvs.foldl (fun a id => pushUnique a id.getId.eraseMacroScopes.toString) acc else acc
    c.envDecls.filter fun e => let nm := e.ident.getId.eraseMacroScopes.toString; helperEnvNames.contains nm || allStxs.any (stxMentionsVar nm)
@[noinline] def SrvElabCtx.envBinderTysOfPure (envs : Array ParsedEnvDecl) : PureQuotM (Array Term) := pure <| envs.map fun e => mkCIdent (if e.isSecret then ``Qed.Secret else ``String)
@[noinline] def SrvElabCtx.atomicBindersPure (c : SrvElabCtx) : PureQuotM (Array (TSyntax `Lean.Parser.Term.bracketedBinder)) := do
  if c.hasState then pure #[← `(bracketedBinder| [Qed.Server.MonadAtomic $(c.stateId) m])] else pure #[]
@[noinline] def mkStrListDefPure (id : Ident) (xs : Array String) : PureQuotM (TSyntax `command) := do
  mkDefValPure id #[] (← mkAppC ``List #[mkCIdent ``String]) (← mkListLitPure (xs.map (Syntax.mkStrLit ·)))
@[noinline] def mapHandlerRunPure (c : SrvElabCtx) (hRes : ElabHandlerRes) (mapFn : Term) (isDomainErr : Bool := false) : PureQuotM Term := do
  let applyMap (r : Term) := if isDomainErr then `((Qed.Server.SrvFailure.toWire $r).map $mapFn) else `(($r).map $mapFn)
  match hRes.pureRunKind with
  | .statelessPure callExpr => mkAppC ``Pure.pure #[← applyMap callExpr]
  | .statefulReadOnly callExpr => `(Qed.Server.MonadAtomic.runAtomicRead (fun ($(mkIdent `_sSnap):ident : $(c.stateId)) => $(← applyMap (← `(($callExpr).2)))))
  | .monadic => mkAppC (if isDomainErr then ``Qed.Server.srvMapWire else ``Qed.Server.srvMapOk) #[hRes.runExpr, mapFn]

@[noinline, nospecialize] def srvErrAt {α : Type} (ref : Syntax) (msg : String) : SrvElabM α := liftM <| errAt ref msg
@[noinline, nospecialize] def runSrvPQ {α : Type} (k : PureQuotM α) : SrvElabM α := liftM <| runPQ k
@[noinline, nospecialize] def liftSrvMacro {α : Type} (m : MacroM α) : SrvElabM α := liftM <| liftMacroCmd m
@[noinline, nospecialize] def foldlSrv {α β : Type} (xs : Array α) (init : β) (f : β → α → SrvElabM β) : SrvElabM β := xs.foldlM f init
@[noinline, nospecialize] def mapSrv {α β : Type} (xs : Array α) (f : α → SrvElabM β) : SrvElabM (Array β) := xs.mapM f
@[noinline, nospecialize] def foldOptSrv {α β : Type} (xs : Array α) (init : β) (f : β → α → SrvElabM (Option β)) : SrvElabM (Option β) :=
  xs.foldlM (init := some init) fun acc? x => match acc? with | some acc => f acc x | none => pure none
@[noinline] def elabSrvCmdCtx (ref : Syntax) (what : String) (cmd : TSyntax `command) : SrvElabM Unit :=
  liftM <| Qed.Diag.elabCmdWithContext ref what cmd
@[noinline] def elabSrvCmd (cmd : TSyntax `command) : SrvElabM Unit := do
  let c ← read; elabSrvCmdCtx c.srvIdent.raw s!"server `{c.srvName}`" cmd
@[noinline] def elabSrvPure (k : PureQuotM (TSyntax `command)) : SrvElabM Unit := do
  elabSrvCmd (← runSrvPQ k)
@[noinline] def elabSrvPureCmds (k : PureQuotM (Array (TSyntax `command))) : SrvElabM Unit := do
  foldlSrv (← runSrvPQ k) () fun _ cmd => elabSrvCmd cmd

@[noinline] def hasSrvErrors : SrvElabM Bool := do let c ← read; return Qed.Diag.hasNewLogErrors (← get).messages c.priorRep c.priorUnrep
@[noinline] def hasSrvAnyErrors : SrvElabM Bool := do
  if ← hasSrvErrors then return true
  let c ← read; return Qed.Diag.hasNewSnapshotErrors (← get).snapshotTasks c.priorTasks
@[noinline] def recordSrvExtRoots (roots : Array Name) : SrvElabM Unit := do (← read).extRootsRef.modify fun acc => roots.foldl pushUnique acc
@[noinline] def recordSrvLowerState (lSt : LowerState) : SrvElabM Unit := recordSrvExtRoots lSt.extRoots
@[noinline] def deferSrvProof (act : CommandElabM Bool) : SrvElabM Unit := do (← read).deferredProofs.modify (·.push act)
@[noinline] def deferSrvCmd (cmd : TSyntax `command) (ref? : Option Syntax := none) (what : String := "") : SrvElabM Unit := do
  let c ← read; let ref := ref?.getD c.srvIdent.raw
  let lbl := if what.isEmpty then s!"server `{c.srvName}`" else what
  deferSrvProof do Qed.Diag.elabCmdWithContext ref lbl cmd; return !Qed.Diag.hasNewLogErrors (← get).messages c.priorRep c.priorUnrep
@[noinline] def deferSrvPure (k : PureQuotM (TSyntax `command)) (ref? : Option Syntax := none) (what : String := "") : SrvElabM Unit := do
  let cmd ← match ref? with | some r => withRef r (runSrvPQ k) | none => runSrvPQ k
  deferSrvCmd cmd ref? what

@[noinline] def blockHasMonadicEffectM (stmts : Array Syntax) : SrvElabM Bool := do
  let c ← read
  return blockHasMonadicEffect (← getEnv) (← getCurrNamespace) (← getOpenDecls) c.helpers (c.serviceDecls.map fun (a, i) => (a.getId.toString, i)) stmts

@[noinline] def mkBaseLowerCtx (fnName : String) (locals : Array String) (allowAwait allowUnwrap hasFallible : Bool)
    (innerOptTy? : Option Term := none) (domainErrTy? : Option Term := none) (isHttpRoute := false) (isStreamRoute := false)
    (includeDbs := true) (ctxTerm? : Option Term := none) (txParams : Array (Ident × DatabaseInfo) := #[]) : SrvElabM LowerCtx := do
  let c ← read
  let txDbAliases ← if txParams.isEmpty then pure #[] else runSrvPQ <| mapPQ txParams fun (pid, dbi) => do return (pid.getId.eraseMacroScopes.toString, dbi, ← `(($pid).id))
  return { fnName, stateFields := c.stateFieldNames, envVars := c.envVarNames, envIdents := c.envIdents, locals,
           stateRule := if c.hasState then .pureStep (mkIdent `_s0) else .statelessServer, allowAwait, allowUnwrap, hasFallible,
           innerOptTy?, domainErrTy?, channels := c.chanSigs, helpers := c.helpers,
           dbs := if includeDbs then c.dbDecls.map fun (a, i) => (a.getId.toString, i) else #[],
           services := c.serviceDecls.map fun (a, i) => (a.getId.toString, i), ctxTerm?, txDbAliases,
           txScopeLabel? := if txParams.isEmpty then none else some s!"transactional `fn {fnName}`",
           isHttpRoute, isStreamRoute }

@[noinline] def mkProtoDecodeBindPure (bytesVar tupleVar : Ident) (tupleTy : Term) (pIdents : Array Ident) (projs : Array Term) (body : Term) : PureQuotM Term := do
  if pIdents.isEmpty then return body
  let bound ← foldrPQ (pIdents.zip projs) body fun (pid, prj) acc => `(let $pid:ident := $prj; $acc)
  `(match Qed.Proto.decode (α := $tupleTy) $bytesVar with
    | Except.error _decErr => Pure.pure (Except.error (Qed.Server.ApiError.badRequest _decErr))
    | Except.ok $tupleVar:ident => $bound)

@[noinline] def checkSrvParamName (ctxLabel : String) (pid : Ident) (reserved seen extraShadow : Array String := #[]) : SrvElabM String := do
  let c ← read; let pstr := pid.getId.toString
  if let some (_, msg) := #[
      (pstr == "ctx", s!"`ctx` is already implicitly available as `RequestCtx` in {ctxLabel}"),
      (reserved.contains pstr, s!"`{pstr}` is reserved inside {ctxLabel}; rename this parameter"),
      (seen.contains pstr, s!"duplicate parameter `{pstr}` in {ctxLabel}"),
      (extraShadow.contains pstr, s!"parameter `{pstr}` shadows an existing binding in {ctxLabel}; rename the parameter"),
      (c.envVarNames.contains pstr, s!"parameter `{pstr}` in {ctxLabel} shadows `env`/`secret` binding `{pstr}`; rename the parameter"),
      (c.stateFieldNames.contains pstr, s!"parameter `{pstr}` in {ctxLabel} shadows server `state` field `{pstr}`; rename the parameter")].find? (·.1) then
    srvErrAt pid msg
  return pstr

@[noinline] private def mkFnParamBinderPure (pid : Ident) (baseTy : Term) (txDbName? : Option String) (defT? : Option Term) :
    PureQuotM (Term × TSyntax `Lean.Parser.Term.bracketedBinder) := do
  let tyTerm ← match txDbName? with | some dn => `(Qed.Server.Db.DbTx $(Syntax.mkStrLit dn)) | none => pure baseTy
  return (tyTerm, ← match defT? with | some dt => `(bracketedBinder| ($pid:ident : $tyTerm := srvAutoField($dt))) | none => `(bracketedBinder| ($pid:ident : $tyTerm)))

@[noinline] private def parseOneFnParam (ctxLabel tyDescPrefix : String) (reserved extraShadow : Array String) (allowDefaults : Bool)
    (acc : ParsedFnParams × Bool) (rp : Syntax) : SrvElabM (ParsedFnParams × Bool) := do
  let (pp, seenDefault) := acc; let c ← read; let pid : Ident := ⟨rp.getArg 0⟩
  let pstr ← checkSrvParamName ctxLabel pid reserved pp.names extraShadow
  let optDef := rp.getArg 3
  if !allowDefaults && optDef.getNumArgs == 2 then srvErrAt optDef s!"default parameter values are only supported on `fn` declarations, not in {ctxLabel}"
  let pty ← liftSrvMacro (lowerSrvType (rp.getArg 2) false s!"{tyDescPrefix} `{pstr}`")
  if !allowDefaults then return ({ pp with idents := pp.idents.push pid, tyTerms := pp.tyTerms.push pty.term, names := pp.names.push pstr, minParamCount := pp.minParamCount + 1 }, false)
  let txDb? ← match pty.mods.isEmpty && !pty.isProto && !pty.isForm, pty.baseName with
    | true, .str pre "Tx" => match (c.dbDecls.find? (·.1.getId.eraseMacroScopes == pre)).map Prod.snd with
        | some d => pure (some d) | none => pure (lookupDatabase? (← getEnv) (← getCurrNamespace) (← getOpenDecls) pre)
    | _, _ => pure none
  let (seenDef', minPC, defExprs, defT?) ← if optDef.getNumArgs == 2 then
      let dExpr := optDef.getArg 1
      let (defT, dSt) ← liftM <| (lowerExpr { fnName := ctxLabel, envVars := c.envVarNames, locals := pp.names, stateRule := .statelessServer } .val dExpr).run {}
      recordSrvExtRoots dSt.extRoots; pure (true, pp.minParamCount, pp.defaultExprs.push dExpr, some defT)
    else if seenDefault then srvErrAt pid s!"non-default parameter `{pstr}` cannot follow a parameter with a default value in {ctxLabel}"
    else pure (false, pp.minParamCount + 1, pp.defaultExprs, none)
  let (tyTerm, binder) ← runSrvPQ (mkFnParamBinderPure pid pty.term (txDb?.map (·.dbName.toString)) defT?)
  return ({ idents := pp.idents.push pid, tyTerms := pp.tyTerms.push tyTerm, defBinders := pp.defBinders.push binder, names := pp.names.push pstr,
            minParamCount := minPC, defaultExprs := defExprs, txParams := txDb?.elim pp.txParams (pp.txParams.push ⟨pid, ·⟩) }, seenDef')

@[noinline] def parseSrvFnParams (ctxLabel tyDescPrefix : String) (rawParams : Array Syntax) (reserved extraShadow : Array String := #[]) : SrvElabM ParsedFnParams :=
  Prod.fst <$> foldlSrv rawParams ({}, false) (parseOneFnParam ctxLabel tyDescPrefix reserved extraShadow true)
@[noinline] def parseSrvParams (ctxLabel tyDescPrefix : String) (rawParams : Array Syntax) (reserved extraShadow : Array String := #[]) : SrvElabM (Array Ident × Array Term × Array String) := do
  let pp := (← foldlSrv rawParams ({}, false) (parseOneFnParam ctxLabel tyDescPrefix reserved extraShadow false)).1
  return (pp.idents, pp.tyTerms, pp.names)

@[noinline] def lowerSrvExpr (ctx : LowerCtx) (mode : ExprMode) (stx : Syntax) : SrvElabM Term := return (← liftM <| (lowerExpr ctx mode stx).run {}).1

@[noinline] def elabServerStateCmds (stateDecls : Array ParsedStateDecl) : SrvElabM Bool := do
  let c ← read; let stFieldIds := stateDecls.map (·.1)
  let stInitRaw ← mapSrv stateDecls fun (_, _, initStx?, defT?) =>
    match initStx?, defT? with | some stx, _ => lowerSrvExpr { fnName := "initState" } .val stx | none, some dt => pure dt | none, none => unreachable!
  let (initId, invInitId) := (c.subId `initState, c.subId `inv_init)
  elabSrvPureCmds do
    let stInitVals ← mapPQ stInitRaw fun t => `(srvAutoField($t))
    let stBinders ← mapPQ (stateDecls.zip stInitRaw) fun ((fId, ty?, _, _), rawInit) => match ty? with
      | some ty => `(Lean.Parser.Command.structExplicitBinder| ($fId:ident : $ty))
      | none    => `(Lean.Parser.Command.structExplicitBinder| ($fId:ident := $rawInit))
    return #[← `(command| structure $(c.stateId) where $[$stBinders:structExplicitBinder]*),
             ← `(command| @[noinline] def $initId : $(c.stateId) := { $[$stFieldIds:ident := $stInitVals:term],* })]
  if (← hasSrvErrors) then return false
  let sParam := mkIdent `_s
  let invTerms ← mapSrv (c.invs.filter (!·.2.1)) fun (e, _, _) =>
    lowerSrvExpr { fnName := "invariant", stateFields := c.stateFieldNames, envVars := c.envVarNames, stateRule := .invariantProp sParam (mkIdent `_sOld) false } .propInv e
  let invRef := (c.invs.find? (!·.2.1)).map (·.1) |>.getD c.srvIdent.raw
  let (invDefCmd, invInitCmd) ← runSrvPQ do
    let invBody ← Qed.mkConjBody invTerms (ascribeProp := false)
    let defC ← `(command| def $(c.stateInvId) ($sParam:ident : $(c.stateId)) : Prop := $invBody)
    let initC ← withRef invRef `(command| theorem $invInitId : $(c.stateInvId) $initId := by qedSrvProveStep [$(c.stateInvId), $initId] "initState" $(Syntax.mkStrLit ("init: " ++ singleInvLabelStr c.invs)))
    return (defC, initC)
  elabSrvCmd invDefCmd
  elabSrvCmdCtx invRef s!"initial state invariant in server `{c.srvName}`" invInitCmd
  return !(← hasSrvErrors)

def unwrapDocClause (c : Syntax) (fuel : Nat := 16) : Option (TSyntax ``Lean.Parser.Command.docComment) × Syntax :=
  match fuel with
  | 0 => (none, c)
  | fuel + 1 => if c.getKind == ``srvDocClause then let (inner?, body) := unwrapDocClause (c.getArg 1) fuel; (inner?.orElse fun _ => some ⟨c.getArg 0⟩, body) else (none, c)

@[noinline] private def checkUniqueDecl (b : ParsedServerBlock) (blockKind : String) (srvName : Name) (id : Ident) : CommandElabM Unit := do
  let nm := id.getId
  if b.dbDecls.any (·.1.getId == nm) || b.serviceDecls.any (·.1.getId == nm) || b.authDecl?.any (·.1.getId == nm) ||
     b.envDecls.any (·.ident.getId == nm) || b.stateDecls.any (·.1.getId == nm) then
    errAt id s!"duplicate declaration `{nm}` in `{blockKind} {srvName}`"

@[noinline] private def checkUniqueInv (seen : Array Name) (blockKind : String) (srvName : Name) (nameId : Ident) : CommandElabM (Array Name) := do
  if seen.contains nameId.getId then errAt nameId s!"duplicate invariant `{nameId.getId}` in `{blockKind} {srvName}`"
  return seen.push nameId.getId

@[noinline] private def parseUseClause (srvName : Name) (isService : Bool) (b : ParsedServerBlock) (c : Syntax) : CommandElabM ParsedServerBlock := do
  let aliasRaw := c.getArg 1; let aliasId : Ident := if aliasRaw.isIdent then ⟨aliasRaw⟩ else mkIdentFrom aliasRaw `auth
  let refId : Ident := ⟨c.getArg 3⟩; checkUniqueDecl b (if isService then "service" else "server") srvName aliasId
  let (env, currNs, openDecls) := (← getEnv, ← getCurrNamespace, ← getOpenDecls)
  if let some dbInfo := Qed.Server.lookupDatabase? env currNs openDecls refId.getId then return { b with dbDecls := b.dbDecls.push (aliasId, dbInfo) }
  if let some svcInfo := Qed.Server.lookupService? env currNs openDecls refId.getId then return { b with serviceDecls := b.serviceDecls.push (aliasId, svcInfo) }
  if !isService then if let some authInfo := Qed.Server.lookupAuth? env currNs openDecls refId.getId then
    if b.authDecl?.isSome then errAt refId s!"`server {srvName}` can declare at most one `use ... : <auth>` provider"
    return { b with authDecl? := some (aliasId, authInfo) }
  if (Qed.Diag.lookupNameMapExt? Qed.Server.failedServiceRegistry env currNs openDecls refId.getId).isSome then
    errAt refId s!"referenced `service {refId.getId}` failed to elaborate earlier"
  if (Qed.Diag.lookupNameMapExt? Qed.Server.externalRegistry env currNs openDecls refId.getId).isSome then
    errAt refId s!"`external` service `{refId.getId}` does not need a `use` declaration; call `{refId.getId}.<endpoint>(...)` directly in `{if isService then "service" else "server"} {srvName}`"
  errAt refId (if isService then s!"unknown `database` or `service` `{refId.getId}` in `use {aliasId.getId} : {refId.getId}` (`service` blocks cannot bind `auth` directly; pass `ctx` or user values instead)"
    else s!"unknown `database`, `service`, or `auth` `{refId.getId}` in `use {aliasId.getId} : {refId.getId}`")

@[noinline] private def parseOriginStrs (srvName : Name) (env : Qed.Cloud.DeployEnv) (envLabel : String) (strs : Array Syntax) : CommandElabM (Array String) :=
  foldlCmd strs #[] fun acc s => do
    let raw := (⟨s⟩ : TSyntax `str).getString
    unless Qed.Cloud.isValidCorsOrigin env raw do
      let hint := if env != .dev && Qed.Cloud.isValidCorsOrigin .dev raw then
          " (loopback/local origins are only allowed under `dev [...]` inside `origins:`)"
        else if env == .dev then
          " (expected `http://localhost[:port]`, `http://127.0.0.1[:port]`, `http://[::1][:port]`, or `https://<host>[:port]` with no path, trailing slash, or wildcard)"
        else
          " (expected `https://<host>[:port]` with a non-local hostname and no path, trailing slash, or wildcard)"
      errAt s s!"invalid `{envLabel}` origin `{raw}` in `server {srvName}`{hint}"
    return pushUnique acc raw

@[noinline] private def parseSrvOriginsClause (srvName : Name) (c : Syntax) : CommandElabM (Qed.Cloud.EnvMap (Array String) × Bool) := do
  let body := c.getArg 1
  if body.getKind == `Qed.Server.srvOriginsList then
    return (Qed.Cloud.EnvMap.ofDefault (← parseOriginStrs srvName .prod "origins" (body.getArg 1).getSepArgs), false)
  else
    let (mp, devLb, _) ← foldlCmd (body.getArg 1).getArgs (Qed.Cloud.EnvMap.ofDefault #[], false, (#[] : Array Qed.Cloud.DeployEnv)) fun (acc, lb, seen) ent => do
      let envId := ent.getArg 0; let envStr := envId.getId.eraseMacroScopes.toString
      let some e := Qed.Cloud.DeployEnv.parse? envStr | errAt envId s!"unknown environment `{envStr}` in `origins:` (expected `prod`, `staging`, `preview`, or `dev`)"
      if seen.contains e then errAt envId s!"duplicate `{envStr}` entry in `origins:` of `server {srvName}`"
      let body := ent.getArg 1
      if body.getKind == `Qed.Server.srvOriginsLoopback then
        if e != .dev then errAt ent s!"`loopback` origins in `server {srvName}` are only allowed under `dev loopback` (not `{envStr}`)"
        return (acc, true, seen.push e)
      return (acc.set e (← parseOriginStrs srvName e envStr (body.getArg 1).getSepArgs), lb, seen.push e)
    return (mp, devLb)

@[noinline] private def parseServerOnlyClause (srvName : Name) (b : ParsedServerBlock) (seenInv : Array Name) (rawC c : Syntax) : CommandElabM (ParsedServerBlock × Array Name) := do
  match c.getKind with
  | ``srvOriginsClause =>
      return ({ b with origins? := ← setOptOnce b.origins? c s!"`origins` clause in `server {srvName}`" (parseSrvOriginsClause srvName c) }, seenInv)
  | ``srvStrClause =>
      let (kw, raw) := ((c.getArg 0).getId.eraseMacroScopes, (⟨c.getArg 1⟩ : TSyntax `str).getString)
      match kw with
      | `csp =>
          unless Qed.Cloud.isValidCsp raw do
            errAt (c.getArg 1) s!"invalid `csp` policy in `server {srvName}`: must be non-empty, <= 4096 chars, have no control chars, and forbid `'unsafe-eval'`, `http:` sources, and wildcard `*` in `default-src`/`script-src`/`object-src`/`base-uri`"
          return ({ b with csp? := ← setOptOnce b.csp? c s!"`csp` clause in `server {srvName}`" (pure raw) }, seenInv)
      | `client =>
          unless Qed.Cloud.isValidTsClientPath raw do
            errAt (c.getArg 1) s!"invalid `client` path `{raw}` in `server {srvName}`: expected a safe project-relative `.ts` path (e.g. `client \"web/src/api.ts\"`)"
          return ({ b with clientOut? := ← setOptOnce b.clientOut? c s!"`client` clause in `server {srvName}`" (pure raw) }, seenInv)
      | _ =>
          unless Qed.Cloud.isValidRelProjectPath raw do
            errAt (c.getArg 1) s!"invalid `static` directory `{raw}` in `server {srvName}`: expected a safe project-relative path (e.g. `static \"web/dist\"`)"
          return ({ b with staticDir? := ← setOptOnce b.staticDir? c s!"`static` clause in `server {srvName}`" (pure raw) }, seenInv)
  | ``srvRateLimitClause =>
      let parseRules : CommandElabM (Array Qed.Cloud.RateLimitSpec) :=
        foldlCmd (c.getArg 2).getArgs #[] fun acc item => do
          let requests := (⟨item.getArg 0⟩ : TSyntax `num).getNat
          let winStx := item.getArg 2
          let (windowMs, winLabel) ←
            if winStx.getKind == `Qed.Lang.qedDurationLit then
              match Qed.Lang.parseDurationLitMs? winStx with
              | .ok (n, u, ms) => pure (ms, s!"{n}{u}")
              | .error e => errAt winStx e
            else
              let u := winStx.getId.eraseMacroScopes.toString
              match Qed.Lang.durationUnitMs? u with
              | some ms => pure (ms, u)
              | none => errAt winStx s!"unknown duration unit `{u}` in `rateLimit` (expected `ms`, `s`, `m`, `h`, or `d`, e.g. `60/s`, `100/m`, `1000/h`, `10/30s`)"
          let optBurst := item.getArg 3
          let burst := if optBurst.getNumArgs == 2 then (⟨optBurst.getArg 1⟩ : TSyntax `num).getNat else requests
          let rl : Qed.Cloud.RateLimitSpec := { requests, windowMs, burst }
          unless Qed.Cloud.isValidRateLimit rl do
            errAt item s!"invalid `rateLimit` ({requests}/{winLabel} burst {burst}) in `server {srvName}`: expected `1 <= requests <= 1000000`, `1ms <= window <= 30d`, and `1 <= burst <= 10000000`"
          if acc.any (·.windowMs == rl.windowMs) then
            errAt item s!"duplicate window `{winLabel}` in `rateLimit` of `server {srvName}` (each time scale must have a distinct duration window)"
          if acc.size >= Qed.Cloud.maxRateLimitRules then
            errAt item s!"too many `rateLimit` rules in `server {srvName}` (at most {Qed.Cloud.maxRateLimitRules} time scales allowed)"
          return acc.push rl
      return ({ b with rateLimits? := ← setOptOnce b.rateLimits? c s!"`rateLimit` clause in `server {srvName}`" parseRules }, seenInv)
  | ``srvProxyHopsClause =>
      let hops := (⟨c.getArg 1⟩ : TSyntax `num).getNat
      unless Qed.Cloud.isValidProxyHops hops do
        errAt (c.getArg 1) s!"invalid `proxyHops {hops}` in `server {srvName}`: expected `0 <= proxyHops <= {Qed.Cloud.maxTrustedProxyHops}`"
      return ({ b with proxyHops? := ← setOptOnce b.proxyHops? c s!"`proxyHops` clause in `server {srvName}`" (pure hops) }, seenInv)
  | ``srvStateClause =>
      let id : Ident := ⟨c.getArg 1⟩; checkUniqueDecl b "server" srvName id
      let optTy := c.getArg 2; let optInit := c.getArg 3
      let tyStx? := if optTy.getNumArgs == 2 then some (optTy.getArg 1) else none
      let initStx? := if optInit.getNumArgs == 2 then some (optInit.getArg 1) else none
      let tyTerm? ← tyStx?.mapM fun ts => return (← liftMacroCmd (lowerSrvType ts false s!"state field `{id.getId}`")).term
      let defT? ← match initStx?, tyStx? with
        | some _, _ => pure none
        | none, some ts => match ← liftMacroCmd (inferQedTypeDefault? ts) with | some dt => pure (some dt) | none => errAt id s!"state field `{id.getId}` requires an initial value `= ...`"
        | none, none => errAt id s!"`state {id.getId}` needs a type (`: Type`), an initial value (`= value`), or both"
      return ({ b with stateDecls := b.stateDecls.push (id, tyTerm?, initStx?, defT?) }, seenInv)
  | ``srvBeforeClause => return ({ b with beforeClause? := ← setOptOnce b.beforeClause? c s!"`before` middleware in `server {srvName}`" (pure c) }, seenInv)
  | ``srvOnCreateAccountClause => return ({ b with onCreateAccountClause? := ← setOptOnce b.onCreateAccountClause? c s!"`onCreateAccount` hook in `server {srvName}`" (pure c) }, seenInv)
  | ``srvOnSignInClause => return ({ b with onSignInClause? := ← setOptOnce b.onSignInClause? c s!"`onSignIn` hook in `server {srvName}`" (pure c) }, seenInv)
  | ``srvFnClause => return ({ b with fnClauses := b.fnClauses.push rawC }, seenInv)
  | ``srvChannelClause => return ({ b with chanClauses := b.chanClauses.push c }, seenInv)
  | ``srvHttpRouteClause | ``srvStreamClause => return ({ b with httpClauses := b.httpClauses.push c }, seenInv)
  | ``srvJobClause => return ({ b with jobClauses := b.jobClauses.push c }, seenInv)
  | _ => errAt c "unexpected clause in `server` block"

@[noinline] def parseServerClauses (srvIdent : Ident) (srvName : Name) (clauses : Array Syntax) (isService : Bool := false) : CommandElabM ParsedServerBlock := do
  let blockKind := if isService then "service" else "server"
  let (b0, _) ← foldlCmd clauses (({} : ParsedServerBlock), (#[] : Array Name)) fun (b, seenInv) rawC => do
    let (_, c) := unwrapDocClause rawC
    match c.getKind with
    | ``srvDbClause => return (← parseUseClause srvName isService b c, seenInv)
    | ``srvEnvBindingClause =>
        let id : Ident := ⟨c.getArg 1⟩
        let er ← parseQedEnvRef s!"`{blockKind} {srvName}`" (c.getArg 3)
        if er.isSecret then unless isValidEnvVarName er.envKey do
          errAt (c.getArg 3) s!"invalid secret environment variable name `{er.envKey}`: must be non-empty and contain only ASCII letters, digits, or `_`"
        checkUniqueDecl b blockKind srvName id
        return ({ b with envDecls := b.envDecls.push { ident := id, osKey := er.envKey, default? := er.default?, isSecret := er.isSecret } }, seenInv)
    | ``srvHelperFnClause => return ({ b with helperClauses := b.helperClauses.push rawC }, seenInv)
    | ``srvInvClause =>
        let (id, body) : Ident × Syntax := (⟨c.getArg 1⟩, c.getArg 3)
        if body.getKind == `Qed.Server.srvInvMutBody then
          if isService then errAt c s!"only `use`, `let ... = env(...)/secret(...)`, `fn`, `example`, and `invariant` declarations are allowed in stateless `service {srvName}`"
          else return ({ b with mutInvs := b.mutInvs.push (⟨body.getArg 1⟩, body.getArg 3, s!"mutating:{id.getId}") }, ← checkUniqueInv seenInv "server" srvName id)
        else return ({ b with rawInvs := b.rawInvs.push (id, (body.getArg 0).getSepArgs) }, ← checkUniqueInv seenInv blockKind srvName id)
    | ``srvExampleClause => return ({ b with exampleClauses := b.exampleClauses.push rawC }, seenInv)
    | _ => if isService then errAt c s!"only `use`, `let ... = env(...)/secret(...)`, `fn`, `example`, and `invariant` declarations are allowed in stateless `service {srvName}`" else parseServerOnlyClause srvName b seenInv rawC c
  if isService then
    if b0.helperClauses.isEmpty then errAt srvIdent s!"`service {srvName}` must declare at least one `fn`"
    return { b0 with metaInvs := b0.rawInvs }
  let (stateNames, metaNames) := (b0.stateDecls.map (·.1.getId.toString), (#["secrets", "rpcs", "routes"] : Array String))
  let b := b0.rawInvs.foldl (init := b0) fun acc (invId, exprs) =>
    if exprs.all fun e => !exprCallsOld e && !exprMentionsAnyIdent stateNames e && exprMentionsAnyIdent metaNames e then { acc with metaInvs := acc.metaInvs.push (invId, exprs) }
    else { acc with invs := acc.invs ++ exprs.map fun e => (e, exprCallsOld e, invId.getId.toString) }
  if b.authDecl?.isNone then
    if let some c := b.onCreateAccountClause? then errAt c s!"`onCreateAccount` in `server {srvName}` requires `use auth : <Auth>`"
    if let some c := b.onSignInClause? then errAt c s!"`onSignIn` in `server {srvName}` requires `use auth : <Auth>`"
  if b.fnClauses.isEmpty && b.chanClauses.isEmpty && b.httpClauses.isEmpty && b.jobClauses.isEmpty && b.onCreateAccountClause?.isNone && b.onSignInClause?.isNone then
    errAt srvIdent s!"`server {srvName}` must declare at least one `rpc`, `channel`, `http`, `stream`, `every` job, or auth hook"
  if b.stateDecls.isEmpty && (!b.invs.isEmpty || !b.mutInvs.isEmpty) then errAt srvIdent s!"`server {srvName}` declares `invariant`s but has no `state` fields"
  if let some (fldId, _, _) := b.mutInvs.find? fun (f, _, _) => !b.stateDecls.any (·.1.getId == f.getId) then
    errAt fldId s!"`invariant mutating {fldId.getId}` does not match any `state` field of `{srvName}` (`state` fields: {String.intercalate ", " (b.stateDecls.toList.map fun s => s!"`{s.1.getId}`")})"
  return b

def scanCtxEnv (envVars locals : Array String) (stx : Syntax) (fuel : Nat := 1024) : Bool × Bool :=
  match fuel with
  | 0 => (false, false)
  | fuel + 1 =>
      match stx.getKind with
      | ``qedIdent => match (stx.getArg 0).getId.components with
          | root :: _ => let r := root.toString; if locals.contains r then (false, false) else (r == "ctx", envVars.contains r) | [] => (false, false)
      | ``qedProj => scanCtxEnv envVars locals (stx.getArg 0) fuel
      | ``qedLam1 => scanCtxEnv envVars (locals ++ if (stx.getArg 0).isIdent then #[(stx.getArg 0).getId.toString] else #[]) (stx.getArg 2) fuel
      | ``qedLamN => scanCtxEnv envVars (locals ++ (stx.getArg 1).getSepArgs.flatMap fun p => (collectLetBinderIds (p.getArg 0)).map (·.toString)) (stx.getArg 4) fuel
      | `Qed.Lang.qedQuantIn =>
          let (c1, e1) := scanCtxEnv envVars locals (stx.getArg 3) fuel
          let (c2, e2) := scanCtxEnv envVars (locals ++ (collectLetBinderIds (stx.getArg 1)).map (·.toString)) (stx.getArg 5) fuel
          (c1 || c2, e1 || e2)
      | `Qed.Lang.qedQuantVars => scanCtxEnv envVars (locals ++ (stx.getArg 1).getSepArgs.map fun b => (qedAllVarIdent b).getId.toString) (stx.getArg 3) fuel
      | _ => stx.getArgs.foldl (fun (ac, ae) ch => let (c, e) := scanCtxEnv envVars locals ch fuel; (ac || c, ae || e)) (false, false)

def isAuthReqLabel (s : String) : Bool := s.contains "ctx.userId" || s.contains "ctx.isAuthenticated" || s.contains "ctx.bearerToken"

@[noinline] def wrapReqsPure (reqProps : Array Term) (reqHIds : Array Ident) (reqLbls : Array String) (inner : Term) (pureWrap : Bool := true) : PureQuotM Term :=
  foldrPQ (reqProps.zip (reqHIds.zip reqLbls)) inner fun (prop, hid, rLbl) g => do
    let ctor := if isAuthReqLabel rLbl then ``Qed.Server.ApiError.unauthorized
      else if ["ctx.hasClaim", "ctx.claim", "ctx.isSession", "ctx.authMethod", "ctx.principal", "emailVerified"].any (rLbl.contains ·) then ``Qed.Server.ApiError.forbidden
      else ``Qed.Server.ApiError.badRequest
    let errT ← mkPureErr ctor (Syntax.mkStrLit s!"precondition failed: {rLbl}") pureWrap
    `(if $hid:ident : $prop then $g else $errT)

def LoweredRequires.allBinderIds (r : LoweredRequires) : Array Ident :=
  (r.authBind?.map (·.extraIds) |>.getD #[]) ++ (r.principalGuard?.map (fun pg => #[pg.hypId]) |>.getD #[]) ++ r.reqHypIds
def LoweredRequires.allBinderTys (r : LoweredRequires) : Array Term :=
  (r.authBind?.map (·.extraTys) |>.getD #[]) ++ (r.principalGuard?.map (fun pg => #[pg.hypTy]) |>.getD #[]) ++ r.reqPropTerms
def LoweredRequires.allBinderArgs (r : LoweredRequires) : Array Term := r.allBinderIds.map (⟨·.raw⟩)
def LoweredRequires.extraLocals (r : LoweredRequires) : Array String :=
  match r.authBind? with | some ab => if ab.isExplicit then #[ab.binderName] else #[] | none => #[]

@[noinline] def wrapAuthUserPure (ctxId uId hEq hNe : Ident) (authInfo? : Option AuthInfo)
    (unauthMsg : String) (pureWrap : Bool) (body : Term) (hLen? : Option Ident := none) : PureQuotM Term := do
  let unauthErr ← mkPureErr ``Qed.Server.ApiError.unauthorized (Syntax.mkStrLit unauthMsg) pureWrap
  let uidExpr ← if authInfo?.isSome then `(($uId).id) else pure ⟨uId.raw⟩
  let inner ← match hLen? with
    | none => pure body
    | some hLen => do
      let lenErr ← mkPureErr ``Qed.Server.ApiError.unauthorized (Syntax.mkStrLit "invalid user id length") pureWrap
      `(if $hLen:ident : 1 ≤ Qed.Str.charLen ($uidExpr) ∧ Qed.Str.charLen ($uidExpr) ≤ 128 then
          have $hLen:ident : 1 ≤ ($uidExpr).length ∧ ($uidExpr).length ≤ 128 := Qed.Str.charLen_eq_length ($uidExpr) ▸ $hLen:ident
          $body else $lenErr)
  match authInfo? with
  | some ai =>
    let hFrom := mkIdent `_hFromCtx
    `(Qed.Server.matchOptEq ($(mkIdentFrom uId (ai.authName ++ `fromCtx)) $ctxId) $unauthErr
      (fun $uId:ident $hFrom:ident => have $hEq:ident : Option.some (($uId).id) = ($ctxId).userId := $(mkIdentFrom uId (ai.authName ++ `fromCtx_userId)) $ctxId $uId $hFrom; have $hNe:ident : ($ctxId).userId ≠ Option.none := (by intro _hN; rw [_hN] at $hEq:ident; cases $hEq:ident); $inner))
  | none =>
    let hUid := mkIdent `_hUidCtx
    `(Qed.Server.matchOptEq (($ctxId).userId) $unauthErr
      (fun $uId:ident $hUid:ident => have $hEq:ident : Option.some $uId = ($ctxId).userId := ($hUid).symm; have $hNe:ident : ($ctxId).userId ≠ Option.none := (by rw [$hUid:ident]; simp); $inner))

@[noinline] def wrapAuthAndReqsPure (reqs : LoweredRequires) (inner : Term) (pureWrap : Bool := true) : PureQuotM Term := do
  let body ← wrapReqsPure reqs.reqPropTerms reqs.reqHypIds reqs.reqLabels inner pureWrap
  if let some pg := reqs.principalGuard? then
    let (ctxId, resId, errId) := (mkIdent `ctx, mkIdent `_authPrinRes, mkIdent `_authPrinErr)
    return ← `(Qed.Server.verifyRouteAuth $(pg.principalTerm) $(pg.specTerm) $ctxId >>= fun $resId:ident => match $resId:ident with | Except.error $errId:ident => Pure.pure (Except.error $errId:ident) | Except.ok ⟨$ctxId:ident, $(pg.hypId):ident⟩ => $body)
  let some ab := reqs.authBind? | return body
  wrapAuthUserPure (mkIdent `ctx) ab.binderId ab.extraIds[1]! ab.extraIds[2]! ab.authInfo? "authentication required" pureWrap body (some ab.extraIds[3]!)

@[noinline] private def matchAuthRequireExpr? (stx : Syntax) : CommandElabM (Option (Option Ident)) := do
  let u := unwrapParens1 stx
  if u.getKind == ``qedIdent && (u.getArg 0).getId.eraseMacroScopes == `auth then return some none
  if u.getKind == ``qedCall && (u.getArg 0).getKind == ``qedIdent && ((u.getArg 0).getArg 0).getId.eraseMacroScopes == `auth then
    let args := (u.getArg 2).getSepArgs
    if args.size == 1 && args[0]!.getKind == ``qedCallArgPos then
      let a := unwrapParens1 (args[0]!.getArg 0)
      if a.getKind == ``qedIdent && (a.getArg 0).getId.eraseMacroScopes.isAtomic then return some (some ⟨a.getArg 0⟩)
    errAt stx "`requires auth(...)` expects a single identifier binder (e.g. `requires auth(user)`)"
  return none

@[noinline] def checkBareAuthHint (authBind? : Option LoweredAuthBind) (locals : Array String) (stmts : Array Syntax) (exprs : Array Syntax := #[]) : SrvElabM Unit := do
  let some ab := authBind? | return
  if ab.isExplicit then return
  let c ← read
  let bound : Std.HashSet String :=
    (locals ++ c.stateFieldNames ++ c.envVarNames ++ c.dbDecls.map (·.1.getId.toString) ++
     c.serviceDecls.map (·.1.getId.toString) ++ c.helpers.map (·.name) ++ c.chanSigs.map (·.name)).foldl (·.insert ·) {}
  let targets : Array String := #["user", "uid"]
  let hit? := (exprs.findSome? (findFreeVarInStx? targets bound)).orElse fun _ => findFreeVarInStmts? targets bound stmts 0
  if let some (ref, v) := hit? then
    srvErrAt ref s!"`{v}` is not in scope: bare `requires auth` only enforces authentication without binding a variable; write `requires auth({v})` to bind `{v}`"

@[noinline] private def parsePrincipalGuardExpr? (fnLabel hypPrefix : String) (allowPrincipalGuard : Bool) (rExpr : Syntax) :
    SrvElabM (Option LoweredPrincipalGuard) := do
  let u := unwrapParens1 rExpr
  if u.getKind != ``qedCall || (u.getArg 0).getKind != ``qedIdent || ((u.getArg 0).getArg 0).getId.eraseMacroScopes != `system then return none
  let c ← read
  unless allowPrincipalGuard do srvErrAt rExpr s!"`requires system(...)` is only supported on HTTP routes; in `{fnLabel}`, use `requires ctx.principal == .system(\"...\")`"
  let rawArgs := (u.getArg 2).getSepArgs
  if rawArgs.isEmpty || rawArgs[0]!.getKind != ``qedCallArgPos then srvErrAt rExpr "`requires system(...)` expects a non-empty principal name string as its first argument (e.g. `requires system(\"stripe\", stripe = stripeSecret)`)"
  let nameStx := unwrapParens1 (rawArgs[0]!.getArg 0)
  if nameStx.getKind != ``qedLitStr then srvErrAt nameStx "`requires system(...)` expects a string literal principal name as its first argument"
  let pName := (⟨nameStx.getArg 0⟩ : TSyntax `str).getString; let sysDesc := s!"`requires system(\"{pName}\", ...)`"
  if pName.isEmpty || pName.any (· == '\x00') then srvErrAt nameStx "`requires system(...)` principal name must be a non-empty string without null bytes"
  let parseEnvId (k : String) (v : Syntax) : SrvElabM Ident := do
    unless v.getKind == ``qedIdent && (v.getArg 0).getId.eraseMacroScopes.isAtomic do srvErrAt v s!"`requires system(\"{pName}\", {k} = ...)` expects a `secret` or `env` variable declared on `server {c.srvName}`"
    let secId : Ident := ⟨v.getArg 0⟩; let secNm := secId.getId.eraseMacroScopes.toString
    unless c.envVarNames.contains secNm do srvErrAt secId s!"unknown `secret` or `env` variable `{secNm}` in `requires system(\"{pName}\", {k} = {secNm})`; declare it on `server {c.srvName}`"
    pure (mkIdentFrom secId (Name.mkSimple secNm))
  let parseStrOrEnv (k : String) (v : Syntax) : SrvElabM (Sum String Ident) := do
    if v.getKind == ``qedLitStr then
      let s := ((⟨v.getArg 0⟩ : TSyntax `str).getString).trimAscii.toString
      if s.isEmpty then srvErrAt v s!"`{k}` in {sysDesc} must be non-empty"
      if k == "oidc" then
        let isLb := ["http://127.0.0.1", "http://localhost"].any fun p => s == p || s.startsWith (p ++ ":") || s.startsWith (p ++ "/")
        let okIss := (s.startsWith "https://" || isLb) && !s.any fun ch => ch <= ' ' || ch == '\x7f' || ch == '?' || ch == '#' || ch == '\\' || ch == '@'
        unless okIss do srvErrAt v s!"`oidc` issuer URL in {sysDesc} must start with `https://` (or loopback `http://127.0.0.1` / `http://localhost` for local dev)"
      return .inl s
    else if v.getKind == ``qedIdent && (v.getArg 0).getId.eraseMacroScopes.isAtomic then return .inr (← parseEnvId k v)
    else srvErrAt v s!"`{k}` in {sysDesc} expects a string literal or an `env`/`secret` variable declared on `server {c.srvName}`"
  let initAcc : Option (String × Sum String Ident) × Option String × Option String × Option Nat × Option (Sum String Ident) × Option (Sum String Ident) × Option (Sum String Ident) :=
    (none, none, none, none, none, none, none)
  let (mode?, hdr?, pfx?, tol?, aud?, email?, sub?) ← foldlSrv (rawArgs.extract 1 rawArgs.size) initAcc fun (m?, h?, p?, t?, a?, e?, sb?) arg => do
    unless arg.getKind == ``qedCallArgNamed do srvErrAt arg s!"{sysDesc} expects named options (`stripe = ...`, `hmacSha256 = ...`, `secret = ...`, `bearer = ...`, `oidc = ...`, `header = \"...\"`, `prefix = \"...\"`, `tolerance = ...`, `audience = ...`, `email = ...`, `sub = ...`)"
    let (k, v) := ((arg.getArg 0).getId.eraseMacroScopes.toString, unwrapParens1 (arg.getArg 2))
    let setOpt {α : Type} (cur : Option α) (lbl : String) (val : α) : SrvElabM (Option α) := if cur.isSome then srvErrAt arg s!"duplicate {lbl} in {sysDesc}" else pure (some val)
    match k with
    | "stripe" | "hmacSha256" | "secret" | "bearer" =>
        if v.getKind == ``qedLitStr then srvErrAt v s!"`requires system(\"{pName}\", {k} = ...)` forbids hardcoded string literals; declare a `secret` or `env` variable on `server {c.srvName}`"
        return (← setOpt m? s!"verification mode `{k}`" (k, .inr (← parseEnvId k v)), h?, p?, t?, a?, e?, sb?)
    | "oidc" => return (← setOpt m? "verification mode `oidc`" ("oidc", ← parseStrOrEnv k v), h?, p?, t?, a?, e?, sb?)
    | "audience" => return (m?, h?, p?, t?, ← setOpt a? "`audience` option" (← parseStrOrEnv k v), e?, sb?)
    | "email" => return (m?, h?, p?, t?, a?, ← setOpt e? "`email` option" (← parseStrOrEnv k v), sb?)
    | "sub" => return (m?, h?, p?, t?, a?, e?, ← setOpt sb? "`sub` option" (← parseStrOrEnv k v))
    | "header" | "prefix" =>
        unless v.getKind == ``qedLitStr do srvErrAt v s!"`{k}` in {sysDesc} must be a string literal"
        let s := (⟨v.getArg 0⟩ : TSyntax `str).getString
        if k == "header" && (s.isEmpty || s.any fun ch => ch <= ' ' || ch == ':' || ch == '\x7f') then srvErrAt v s!"`header` in {sysDesc} must be a non-empty HTTP header name"
        if k == "header" then return (m?, ← setOpt h? "`header` option" s, p?, t?, a?, e?, sb?) else return (m?, h?, ← setOpt p? "`prefix` option" s, t?, a?, e?, sb?)
    | "tolerance" =>
        let sec ← match parseDurationExprSec? v s!"`tolerance` in {sysDesc}" with
          | .ok (some s) => pure s
          | .ok none => srvErrAt v s!"`tolerance` in {sysDesc} must be a duration literal (e.g. `5m`, `300s`)"
          | .error e => srvErrAt v e
        return (m?, h?, p?, ← setOpt t? "`tolerance` option" sec, a?, e?, sb?)
    | _ => srvErrAt arg s!"unknown option `{k}` in {sysDesc}; expected `stripe`, `hmacSha256`, `secret`, `bearer`, `oidc`, `header`, `prefix`, `tolerance`, `audience`, `email`, or `sub`"
  let some (mode, modeVal) := mode? | srvErrAt rExpr s!"{sysDesc} must specify one of `stripe = ...`, `hmacSha256 = ...`, `secret = ...`, `bearer = ...`, or `oidc = ...`"
  let toStrT : Sum String Ident → PureQuotM Term | .inl s => pure (Syntax.mkStrLit s) | .inr id => mkAppC ``Qed.Server.ToSecretStr.toSecretStr #[id]
  let isOidc := mode == "oidc"
  let (specTerm, principalTerm, hypTy) ← if isOidc then do
      if pfx?.isSome || tol?.isSome then srvErrAt rExpr s!"`prefix`/`tolerance` are not valid with `oidc = ...` in {sysDesc}"
      let some audVal := aud? | srvErrAt rExpr s!"`oidc = ...` in {sysDesc} requires `audience = ...`"
      if email?.isNone && sub?.isNone then srvErrAt rExpr s!"`oidc = ...` in {sysDesc} requires `email = ...` or `sub = ...` (or both) to pin the caller identity"
      runSrvPQ do
        let pt ← mkAppC ``Qed.Server.Principal.system #[Syntax.mkStrLit pName]
        let emT ← mkOptTermPure (← email?.mapM toStrT); let sbT ← mkOptTermPure (← sub?.mapM toStrT)
        let sp ← mkAppC ``Qed.Server.RouteAuthSpec.oidc #[Syntax.mkStrLit (hdr?.getD "authorization"), ← toStrT modeVal, ← toStrT audVal, emT, sbT]
        return (sp, pt, ← `(($(c.ctxId)).principal = $pt))
    else do
      if aud?.isSome || email?.isSome || sub?.isSome then srvErrAt rExpr s!"`audience`/`email`/`sub` are only valid with `oidc = ...` in {sysDesc}"
      let reqHdr := match hdr? with | some hs => pure hs | none => srvErrAt rExpr s!"`{mode} = ...` in {sysDesc} requires `header = \"...\"`"
      let (ctor, args) : Name × Array Term ← match mode with
        | "stripe" => if pfx?.isSome then srvErrAt rExpr s!"`prefix` is not valid with `stripe = ...` in {sysDesc}" else pure (``Qed.Server.RouteAuthSpec.stripe, #[Syntax.mkStrLit (hdr?.getD "stripe-signature"), quote (tol?.getD 300)])
        | "hmacSha256" => let hs ← reqHdr; if tol?.isSome then srvErrAt rExpr s!"`tolerance` is only valid with `stripe = ...` in {sysDesc}" else pure (``Qed.Server.RouteAuthSpec.hmacSha256, #[Syntax.mkStrLit hs, Syntax.mkStrLit (pfx?.getD "")])
        | "secret" => let hs ← reqHdr; if pfx?.isSome || tol?.isSome then srvErrAt rExpr s!"`prefix`/`tolerance` are not valid with `secret = ...` in {sysDesc}" else pure (``Qed.Server.RouteAuthSpec.headerSecret, #[Syntax.mkStrLit hs])
        | _ => if hdr?.isSome || pfx?.isSome || tol?.isSome then srvErrAt rExpr s!"`header`/`prefix`/`tolerance` are not valid with `bearer = ...` in {sysDesc}" else pure (``Qed.Server.RouteAuthSpec.bearerSecret, #[])
      runSrvPQ do
        let pt ← mkAppC ``Qed.Server.Principal.system #[Syntax.mkStrLit pName]
        return (← mkAppC ctor (args.push (← toStrT modeVal)), pt, ← `(($(c.ctxId)).principal = $pt))
  return some { hypId := mkIdent (.mkSimple s!"{hypPrefix}_principal"), principalTerm, specTerm, hypTy, isOidc }

@[noinline] def mkAuthExtraTysPure (ctxId uId : Ident) (authInfo? : Option AuthInfo) (includeLen : Bool := true) : PureQuotM (Array Term) := do
  let (uTy, uidExpr) : Term × Term ← match authInfo? with | some ai => pure (mkIdentFrom uId (ai.authName ++ `User), ← `(($uId).id)) | none => pure (mkCIdent ``String, ⟨uId.raw⟩)
  let base := #[uTy, ← `(Option.some $uidExpr = ($ctxId).userId), ← `(($ctxId).userId ≠ Option.none)]
  if includeLen then return base.push (← `(1 ≤ ($uidExpr).length ∧ ($uidExpr).length ≤ 128)) else return base

private abbrev ReqFoldAcc := Array Term × Array Ident × Array String × Array Term × Array String × Bool

@[noinline] private def lowerOneReqExpr (fnLabel hypPrefix : String) (serverLocals clientLocals excludedClientVars : Array String)
    (authBind? : Option LoweredAuthBind) (trackAuth : Bool) (acc : ReqFoldAcc) (rExprIdx : Syntax × Nat) : SrvElabM ReqFoldAcc := do
  let ((rExpr, idx), (props, hIds, labels, cliProps, cliLabels, reqAuth)) := (rExprIdx, acc); let c ← read
  if exprHasAwait rExpr then srvErrAt rExpr "`requires` precondition cannot contain `await`"
  let (pTerm, rSt) ← liftM <| (lowerExpr { fnName := fnLabel, stateFields := c.stateFieldNames, envVars := c.envVarNames, envIdents := c.envIdents, locals := serverLocals, stateRule := .forbidInRequires } .propGuard rExpr).run {}
  recordSrvExtRoots rSt.extRoots
  let acc0 : ReqFoldAcc := (props.push pTerm, hIds.push (mkIdent (Name.mkSimple s!"{hypPrefix}{idx}")), labels.push ((rExpr.reprint.getD "requires").trimAscii.toString), cliProps, cliLabels, reqAuth)
  foldlSrv (splitAndStx rExpr) acc0 fun (ps, hs, ls, cps, cls, ra) conj => do
    let (mCtx, mEnv) := scanCtxEnv c.envVarNames serverLocals conj
    let mAuth := authBind?.any fun ab => (scanCtxEnv #[ab.binderName] clientLocals conj).2
    let rep := conj.reprint.getD ""
    if trackAuth && (mCtx || mAuth) && !mEnv && (isAuthReqLabel rep || rep.contains "ctx.isSession" || rep.contains "ctx.principal") then return (ps, hs, ls, cps, cls, true)
    if !mCtx && !mEnv && !mAuth && (excludedClientVars.isEmpty || !(scanCtxEnv excludedClientVars clientLocals conj).2) then
      let cp ← lowerSrvExpr { fnName := fnLabel, stateFields := c.stateFieldNames, locals := clientLocals, stateRule := .forbidInRequires, forbidCtxEnv := true } .propInv conj
      return (ps, hs, ls, cps.push cp, cls.push (if rep.isEmpty then "requires" else rep.trimAscii.toString), ra)
    return (ps, hs, ls, cps, cls, ra)

@[noinline] def elabRequiresClauses (refIdent : Ident) (itemName : Name) (fnLabel hypPrefix reqSuffix : String)
    (serverLocals clientLocals : Array String) (clientBindIds : Array Ident) (clientBindTys : Array Term)
    (reqExprs : Array Syntax) (excludedClientVars : Array String := #[]) (trackAuth : Bool := true) (allowPrincipalGuard : Bool := false) : SrvElabM LoweredRequires := do
  let c ← read
  let (authBind?, principalGuard?, filteredReqs) ← foldlSrv reqExprs (none, none, #[]) fun (ab?, pg?, fs) rExpr => do
    if let some optId ← liftM <| matchAuthRequireExpr? rExpr then
      if ab?.isSome then srvErrAt rExpr s!"duplicate `requires auth` in `{fnLabel}`"
      if pg?.isSome then srvErrAt rExpr s!"cannot combine `requires auth` with `requires system(...)` in `{fnLabel}`"
      let (uId, uStr, isExplicit) ← match optId with
        | some id => pure (id, ← checkSrvParamName s!"`requires auth` in `{fnLabel}`" id (extraShadow := serverLocals), true)
        | none    => pure (mkIdentFrom rExpr `_qedAuthUser, "_qedAuthUser", false)
      let extraIds := #[uId, mkIdent (Name.mkSimple s!"{hypPrefix}_authEq"), mkIdent (Name.mkSimple s!"{hypPrefix}_authNe"), mkIdent (Name.mkSimple s!"{hypPrefix}_authLen")]
      let ai? := c.authDecl?.map Prod.snd
      return (some { binderId := uId, binderName := uStr, isExplicit, extraIds, extraTys := ← runSrvPQ (mkAuthExtraTysPure c.ctxId uId ai?), authInfo? := ai? }, pg?, fs)
    if let some pg ← parsePrincipalGuardExpr? fnLabel hypPrefix allowPrincipalGuard rExpr then
      if pg?.isSome then srvErrAt rExpr s!"duplicate `requires system(...)` in `{fnLabel}`"
      if ab?.isSome then srvErrAt rExpr s!"cannot combine `requires auth` with `requires system(...)` in `{fnLabel}`"
      return (ab?, some pg, fs)
    return (ab?, pg?, fs.push rExpr)
  let authLoc : Array String := match authBind? with | some ab => if ab.isExplicit then #[ab.binderName] else #[] | none => #[]
  let sLocs := serverLocals ++ authLoc
  let exVars := excludedClientVars ++ authLoc
  checkBareAuthHint authBind? serverLocals #[] filteredReqs
  let (props, hIds, labels, cliProps, cliLabels, reqAuth) ←
    foldlSrv filteredReqs.zipIdx (#[], #[], #[], #[], #[], authBind?.isSome || principalGuard?.isSome) (lowerOneReqExpr fnLabel hypPrefix sLocs clientLocals exVars (authBind?.filter (·.isExplicit)) trackAuth)
  let (clientReqId?, clientReqConst?) ← if cliProps.isEmpty then pure (none, none) else do
    let leaf := itemName.appendAfter reqSuffix; let cid := c.subId leaf refIdent
    elabSrvPure do noUnusedVarsPure (← `(command| @[simp] abbrev $cid $[($clientBindIds:ident : $clientBindTys:term)]* : Prop := $(← Qed.mkConjBody cliProps (ascribeProp := false))))
    pure (some cid, some (c.fullSrvName ++ leaf))
  return { authBind?, principalGuard?, reqPropTerms := props, reqHypIds := hIds, reqLabels := labels, requiresAuth := reqAuth,
           clientReqId?, clientReqConst?, clientReqLabel := String.intercalate " && " cliLabels.toList }

@[noinline] def elabEnsuresAbbrev (ownerIdent : Ident) (fnLabel : String) (binderName : Name)
    (paramNames : Array String) (pIdents : Array Ident) (pTyTerms : Array Term) (resTyTerm : Term) (ensExprs : Array Syntax) :
    SrvElabM (Option (Option (Ident × Name × String))) := do
  if ensExprs.isEmpty then return some none
  let c ← read
  let ensCtx : LowerCtx := { fnName := fnLabel, stateFields := c.stateFieldNames, envVars := c.envVarNames, locals := paramNames.push binderName.toString, stateRule := .forbidInEnsures, forbidCtxEnv := true }
  let ensProps ← mapSrv ensExprs fun e => do
    if exprHasAwait e then srvErrAt e "`ensures` postcondition cannot contain `await`"
    lowerSrvExpr ensCtx .propInv e
  let leaf := ownerIdent.getId.appendAfter "_ens"; let ensId := c.subId leaf ownerIdent
  elabSrvPure do noUnusedVarsPure (← `(command| @[simp] abbrev $ensId $[($pIdents:ident : $pTyTerms:term)]* ($(mkIdent binderName):ident : $resTyTerm) : Prop := $(← Qed.mkConjBody ensProps (ascribeProp := false))))
  if (← hasSrvErrors) then return none
  return some (some (ensId, c.fullSrvName ++ leaf, String.intercalate " && " (ensExprs.toList.map fun e => (e.reprint.getD "ensures").trimAscii.toString)))

private def scanFailCallsAux (stx : Syntax) (tags : Array Ident) (hasPlain : Bool) (fuel : Nat := 1024) : Array Ident × Bool :=
  match fuel with
  | 0 => (tags, hasPlain)
  | fuel + 1 =>
      if stx.getKind == ``qedCall && (stx.getArg 0).getKind == ``qedIdent && ((stx.getArg 0).getArg 0).getId == `fail then
        let rawArgs := (stx.getArg 2).getSepArgs
        if (rawArgs.size == 1 || rawArgs.size == 2) && (unwrapParens1 rawArgs[0]![0]).getKind == ``qedDotIdent then
          let tagId : Ident := ⟨(unwrapParens1 rawArgs[0]![0])[1]⟩
          let tags' := if tags.any (·.getId == tagId.getId) then tags else tags.push tagId
          if rawArgs.size == 2 then scanFailCallsAux rawArgs[1]! tags' hasPlain fuel else (tags', hasPlain)
        else rawArgs.foldl (init := (tags, true)) fun (t, p) a => scanFailCallsAux a t p fuel
      else stx.getArgs.foldl (init := (tags, hasPlain)) fun (t, p) ch => scanFailCallsAux ch t p fuel

def scanBodyFailTags (stmts : Array Syntax) : Array Ident × Bool := stmts.foldl (init := (#[], false)) fun (t, p) st => scanFailCallsAux st t p

@[noinline] def elabDomainErrorType (fnIdent : Ident) (tagIdents : Array Ident) : SrvElabM Ident := do
  let c ← read; let errTypeId := c.subId (fnIdent.getId ++ `Error) fnIdent
  elabSrvPure do
    let ctors ← mapPQ tagIdents fun tid => `(Lean.Parser.Command.ctor| | $tid:ident)
    `(command| inductive $errTypeId where $[$ctors:ctor]* deriving Inhabited, DecidableEq, Repr)
  elabSrvPureCmds (Qed.mkUnitEnumCodecCmdsPure errTypeId (tagIdents.map fun tid => (tid.getId, tid.getId.toString)))
  return errTypeId

abbrev SecExtAcc := Array String × Array String × Array (String × String) × Array Name × Array (String × String × Option String)

private def mergeSvcIntoAcc (acc : SecExtAcc) (si : ServiceInfo) : SecExtAcc :=
  let (rS, oS, ex, dbs, envs) := acc
  (si.secrets.foldl pushUnique rS, si.ownSecrets.foldl pushUnique oS,
   si.externalServices.foldl (fun a x => if a.any (·.1 == x.1) then a else a.push x) ex,
   si.databases.foldl pushUnique dbs, si.envVars.foldl (fun a x => if a.any (·.2.1 == x.2.1) then a else a.push x) envs)

@[noinline] def collectServerSecretsAndExts : SrvElabM SecExtAcc := do
  let c ← read; let (env, currNs, openDecls) := (← getEnv, ← getCurrNamespace, ← getOpenDecls)
  let mut acc : SecExtAcc := (#[], #[], #[], c.dbDecls.map (·.2.configConst), c.envDecls.map fun e => (e.ident.getId.toString, e.osKey, e.default?))
  acc := c.dbDecls.foldl (init := acc) fun (r, o, ex, d, en) (_, dbi) =>
    let es := dbi.envSpecs; if !dbi.hasDevFallback && es.prod == es.staging && es.prod == es.preview then (dbi.secrets.foldl pushUnique r, o, ex, d, en) else (r, o, ex, d, en)
  acc := c.envDecls.foldl (init := acc) fun (r, o, ex, d, en) e => if e.isSecret then (pushUnique r e.osKey, pushUnique o e.osKey, ex, d, en) else (r, o, ex, d, en)
  if let some (_, ai) := c.authDecl? then if !ai.spec.isManaged then acc := (ai.secrets.foldl pushUnique acc.1, acc.2)
  acc := c.serviceDecls.foldl (init := acc) fun a (_, si) => mergeSvcIntoAcc a si
  return (← c.extRootsRef.get).foldl (init := acc) fun a root =>
    if let some ei := Qed.Diag.lookupNameMapExt? externalRegistry env currNs openDecls root then
      let sStr := root.toString; let (r, o, ex, d, en) := a
      (ei.secrets.foldl pushUnique r, ei.secrets.foldl pushUnique o, if ex.any (·.1 == sStr) then ex else ex.push (sStr, ei.baseOrigin), d, en)
    else if let some si := lookupService? env currNs openDecls root then mergeSvcIntoAcc a si else a

@[noinline] private def wrapOneEnvDeclPure (e : ParsedEnvDecl) (acc : Term × Option Term) : PureQuotM (Term × Option Term) := do
  let (accRun, accPf?) := acc; let (eid, keyLit, useBeta) := (e.ident, Syntax.mkStrLit e.osKey, accPf?.isSome)
  let bindVal (ty rhs body : Term) : PureQuotM Term := if useBeta then `((fun ($eid:ident : $ty) => $body) $rhs) else mkLetBindTerm eid.raw (some ty) rhs body
  let mkBr (isPf : Bool) (body : Term) : PureQuotM Term := do
    let errOrTriv (msg : String) := if isPf then `(Qed.Server.ProgEffSpec.pure_class _ trivial) else mkPureErr ``Qed.Server.ApiError.internal (Syntax.mkStrLit msg)
    if e.isSecret then
      let secRawId := mkIdent `_secRaw; let fb ← errOrTriv s!"missing required secret `{e.osKey}`"
      let ok ← bindVal (mkCIdent ``Qed.Secret) (← mkAppC ``Qed.Secret.ofString #[secRawId]) body
      `(match _envOpt with | some $secRawId:ident => if ($secRawId).isEmpty then $fb else $ok | none => $fb)
    else bindVal (mkCIdent ``String) (← `(_envOpt.getD $(Syntax.mkStrLit (e.default?.getD "")))) body
  let readCall ← mkAppC ``Qed.Server.MonadServer.readEnv #[keyLit]
  let pf? ← accPf?.mapM fun pf => do let br ← mkBr true pf; `(Qed.Server.ProgSpec.safeIO_bind $readCall fun _envOpt => $br)
  let runBr ← mkBr false accRun; return (← `($readCall >>= fun _envOpt => $runBr), pf?)

@[noinline] def wrapWithEnvDeclsPure (envDecls : Array ParsedEnvDecl) (innerRun : Term) (innerProof? : Option Term := none) : PureQuotM (Term × Option Term) :=
  foldrPQ envDecls (innerRun, innerProof?) wrapOneEnvDeclPure

@[noinline] private def mkDispatchDefPure (c : SrvElabCtx) (defLeaf : Name) (atomicBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder))
    (paramIds : Array Ident) (paramTys : Array Term) (retTy bodyTerm : Term) : PureQuotM (TSyntax `command) := do
  let pBs ← mkTypedBindersPure (#[c.ctxId] ++ paramIds) (#[mkCIdent ``Qed.Server.RequestCtx] ++ paramTys)
  noUnusedVarsPure (← `(command| @[noinline, specialize] def $(c.subId defLeaf) {m : Type → Type} [Monad m] [Qed.Server.MonadServer m] $[$atomicBinders:bracketedBinder]* $[$pBs:bracketedBinder]* :
    m (Except Qed.Server.ApiError $retTy) := $bodyTerm))

@[noinline] private def mkServerDispatchCmdsPure (c : SrvElabCtx) (methodInfos : Array ServerMethodInfo) (reqSecrets : Array String)
    (dispatchArms : Array (TSyntax ``Lean.Parser.Term.matchAltExpr)) (chanNames : Array String)
    (wsDispatchArms wsProjectArms httpDispatchArms : Array (TSyntax ``Lean.Parser.Term.matchAltExpr))
    (httpRoutes : Array Qed.Server.RouteMeta) (blockingHttpRoutes : Array (String × String)) (wsHasBlocking : Bool)
    (onCreateRun? onSignInRun? : Option Term) : PureQuotM (Array (TSyntax `command)) := do
  let (atomicBs, strTy, bytesTy, u8Ty) := (← c.atomicBindersPure, mkCIdent ``String, mkCIdent ``ByteArray, mkCIdent ``UInt8)
  let (mVar, wsKVar, wsCVar, wsPVar, wsPayVar, hMVar, hPVar) := (mkIdent `method, mkIdent `wsKind, mkIdent `wsChannel, mkIdent `wsParams, mkIdent `wsPayload, mkIdent `httpMethod, mkIdent `httpPath)
  let rpcMetaTs ← mapPQ methodInfos fun m => mkAppC ``Qed.Server.RpcMeta.mk #[Syntax.mkStrLit m.name, quote m.requiresAuth, quote m.isReadOnly]
  let routeMetaTs ← mapPQ httpRoutes fun r => mkAppC ``Qed.Server.RouteMeta.mk #[Syntax.mkStrLit r.method, Syntax.mkStrLit r.path, quote r.requiresAuth, quote r.acceptsCookieSession, quote r.csrfProtected]
  let mkFb1 (s : Ident) (as : Array (TSyntax ``Lean.Parser.Term.matchAltExpr)) (fb : Term) := do `(match $s:ident with $[$(as.push (← `(Lean.Parser.Term.matchAltExpr| | _ => $fb))):matchAlt]*)
  let mkFb2 (s1 s2 : Ident) (as : Array (TSyntax ``Lean.Parser.Term.matchAltExpr)) (fb : Term) := do `(match $s1:ident, $s2:ident with $[$(as.push (← `(Lean.Parser.Term.matchAltExpr| | _, _ => $fb))):matchAlt]*)
  let mut cmds : Array (TSyntax `command) ← if !c.hasState then pure #[] else pure #[← `(command|
    theorem $(c.subId `concurrent_linearizable) {Out : Type} (st : Qed.Server.MultiCoreState $(c.stateId) Out) (hsched : Qed.Server.MultiCoreSchedule $(c.stateInvId) ⟨$(c.subId `initState), []⟩ st) :
        $(c.stateInvId) st.shared := Qed.Server.concurrent_schedule_preserves_inv $(c.stateInvId) $(c.subId `initState) st $(c.subId `inv_init) hsched)]
  cmds := cmds ++ #[← mkStrArrDefPure (c.subId `secrets) reqSecrets, ← mkMarkerThmPure (c.subId `_qed_server_marker),
    ← mkStrArrDefPure (c.subId `readOnlyMethods) ((methodInfos.filter (·.isReadOnly)).map (·.name)),
    ← mkStrArrDefPure (c.subId `blockingHttpRoutes) (blockingHttpRoutes.map fun (m, p) => s!"{m} {p}"),
    ← mkDefValPure (c.subId `wsHasBlocking) #[] (mkCIdent ``Bool) (quote wsHasBlocking),
    ← `(command| def $(c.subId `rpcs) : Array Qed.Server.RpcMeta := #[$[$rpcMetaTs:term],*]),
    ← `(command| def $(c.subId `routes) : Array Qed.Server.RouteMeta := #[$[$routeMetaTs:term],*]),
    ← mkStrListDefPure (c.subId `methods) (methodInfos.map (·.name)), ← mkStrListDefPure (c.subId `channels) chanNames,
    ← mkDispatchDefPure c `dispatchM atomicBs #[mVar, mkIdent `reqBytes] #[strTy, bytesTy] bytesTy (← mkFb1 mVar dispatchArms (← mkPureErr ``Qed.Server.ApiError.notFound (← `("unknown RPC method: " ++ $mVar))))]
  if !chanNames.isEmpty then cmds := cmds.push (← mkDispatchDefPure c `wsDispatchM atomicBs #[wsKVar, wsCVar, wsPVar, wsPayVar] #[u8Ty, strTy, bytesTy, bytesTy] bytesTy (← mkFb2 wsKVar wsCVar wsDispatchArms (← mkPureErr ``Qed.Server.ApiError.notFound (← `("unknown WebSocket channel: " ++ $wsCVar)))))
  if !wsProjectArms.isEmpty then cmds := cmds.push (← noUnusedVarsPure (← `(command|
    @[noinline] def $(c.subId `wsProject) ($(c.ctxId):ident : Qed.Server.RequestCtx) ($wsCVar:ident : String) ($wsPVar:ident : ByteArray) ($wsPayVar:ident : ByteArray) : Qed.Server.WsProjectOut :=
      $(← mkFb1 wsCVar wsProjectArms (mkCIdent ``Qed.Server.WsProjectOut.passthrough)))))
  if !httpDispatchArms.isEmpty then cmds := cmds.push (← mkDispatchDefPure c `httpDispatchM atomicBs #[hMVar, hPVar] #[strTy, strTy] (← mkAppC ``Option #[mkCIdent ``Qed.Server.HttpResponse]) (← mkFb2 hMVar hPVar httpDispatchArms (← mkPureOk (mkCIdent ``Option.none))))
  if let some (_, ai) := c.authDecl? then if onCreateRun?.isSome || onSignInRun?.isSome then
    let (hkVar, okU) := (mkIdent `hookKind, ← mkPureOk (mkCIdent ``Unit.unit))
    cmds := cmds.push (← mkDispatchDefPure c `authHookM atomicBs #[hkVar] #[u8Ty] (mkCIdent ``Unit) (← wrapAuthUserPure c.ctxId (mkIdentFrom c.srvIdent `_authUser) (mkIdent `_hAuthEq) (mkIdent `_hAuth) (some ai) "missing authenticated user" true
      (← `(match $hkVar:ident with | (0 : UInt8) => $(onCreateRun?.getD okU) | (1 : UInt8) => $(onSignInRun?.getD okU) | _ => $okU))))
  return cmds

@[noinline] def elabServerDispatchCmds (methodInfos : Array ServerMethodInfo) (dispatchArms : Array (TSyntax ``Lean.Parser.Term.matchAltExpr))
    (chanNames : Array String) (wsDispatchArms : Array (TSyntax ``Lean.Parser.Term.matchAltExpr))
    (wsProjectArms httpDispatchArms : Array (TSyntax ``Lean.Parser.Term.matchAltExpr) := #[])
    (httpRoutes : Array Qed.Server.RouteMeta := #[]) (blockingHttpRoutes cookieHttpRoutes sseHttpRoutes nonCookieHttpRoutes : Array (String × String) := #[])
    (wsHasBlocking : Bool := false) (jobNames : Array String := #[]) (onCreateRun? onSignInRun? : Option Term := none)
    (origins : Qed.Cloud.EnvMap (Array String) := Qed.Cloud.EnvMap.ofDefault #[]) (devLoopbackOrigins : Bool := false)
    (csp? : Option String := none) (rateLimits : Array Qed.Cloud.RateLimitSpec := #[]) (proxyHops? : Option Nat := none)
    (clientOut? staticDir? : Option String := none) (usesSystemOidc : Bool := false) : SrvElabM Unit := do
  let c ← read; let (reqSecrets, ownSecrets, usedExts, allDbs, allEnvs) ← collectServerSecretsAndExts
  elabSrvPureCmds (mkServerDispatchCmdsPure c methodInfos reqSecrets dispatchArms chanNames wsDispatchArms wsProjectArms httpDispatchArms httpRoutes blockingHttpRoutes wsHasBlocking onCreateRun? onSignInRun?)
  modifyEnv fun env => serverRegistry.addEntry env {
    serverName := c.fullSrvName, shortName := c.srvName.toString, hasState := c.hasState, secrets := reqSecrets, ownSecrets,
    envVars := allEnvs, externalServices := usedExts, methods := methodInfos, channels := chanNames, jobs := jobNames, databases := allDbs,
    authName? := c.authDecl?.map (·.2.authName), authConfig? := c.authDecl?.map (·.2.configConst),
    hasOnCreateAccount := onCreateRun?.isSome, hasOnSignIn := onSignInRun?.isSome, hasHttpRoutes := !httpDispatchArms.isEmpty, hasWsProject := !wsProjectArms.isEmpty,
    blockingHttpRoutes, cookieHttpRoutes, sseHttpRoutes, nonCookieHttpRoutes, cookieRpcMethods := methodInfos.filterMap fun m => if m.hasCookieOp then some m.name else none,
    wsHasBlocking, usesSystemOidc, origins, devLoopbackOrigins, csp?, rateLimits, proxyHops?, clientOut?, staticDir? }

@[noinline] def parseSrvExOidcStub (exNm : Name) (lowerVal : Syntax → CommandElabM Term) (sub : Syntax) : CommandElabM Term := do
  let tok := (⟨sub.getArg 1⟩ : TSyntax `str).getString; let rhs := sub.getArg 3
  if rhs.getKind == `Qed.Server.srvExOidcErr then
    let msg? ← if (rhs.getArg 3).getNumArgs == 2 then some <$> lowerVal ((rhs.getArg 3).getArg 1) else pure none
    runPQ <| mkAppC `Qed.Server.Eval.OidcStub.err #[Syntax.mkStrLit tok, ⟨rhs.getArg 2⟩, msg?.getD (Syntax.mkStrLit "OIDC provider unavailable")]
  else
    let init : Option Term × Option Term × Option Term × Option Term × Option Term × Option Term := (none, none, none, none, none, none)
    let (iss?, aud?, sub?, email?, ev?, exp?) ← foldlCmd (rhs.getArg 1).getSepArgs init fun (i?, a?, s?, e?, v?, x?) f => do
      let (k, vStx) := ((f.getArg 0).getId.eraseMacroScopes.toString, f.getArg 2)
      let setF (cur : Option Term) (val : Term) : CommandElabM (Option Term) := if cur.isSome then errAt f s!"duplicate `{k}` in `with oidc` in `example {exNm}`" else pure (some val)
      match k with
      | "issuer" => return (← setF i? (← lowerVal vStx), a?, s?, e?, v?, x?)
      | "audience" => return (i?, ← setF a? (← lowerVal vStx), s?, e?, v?, x?)
      | "sub" => return (i?, a?, ← setF s? (← lowerVal vStx), e?, v?, x?)
      | "email" =>
          let u := unwrapParens1 vStx
          let isSomeCall := u.getKind == ``qedCall && (u.getArg 0).getKind == ``qedIdent && ((u.getArg 0).getArg 0).getId.eraseMacroScopes == `some
          let emT ← if u.getKind == ``qedIdent && (u.getArg 0).getId.eraseMacroScopes == `none then runPQ (mkOptTermPure none)
            else if isSomeCall then lowerVal vStx
            else do let v ← lowerVal vStx; runPQ (mkOptTermPure (some v))
          return (i?, a?, s?, ← setF e? emT, v?, x?)
      | "emailVerified" => return (i?, a?, s?, e?, ← setF v? (← lowerVal vStx), x?)
      | "exp" => return (i?, a?, s?, e?, v?, ← setF x? (← lowerVal vStx))
      | _ => errAt f s!"unknown field `{k}` in `with oidc` in `example {exNm}`; expected `issuer`, `audience`, `sub`, `email`, `emailVerified`, or `exp`"
    let some issT := iss? | errAt rhs s!"`with oidc` in `example {exNm}` requires `issuer = ...`"
    let some audT := aud? | errAt rhs s!"`with oidc` in `example {exNm}` requires `audience = ...`"
    runPQ do
      let noneEm ← mkOptTermPure none
      mkAppC `Qed.Server.Eval.OidcStub.ok #[
        Syntax.mkStrLit tok, issT, audT, sub?.getD (Syntax.mkStrLit "test-sub"),
        email?.getD noneEm, ev?.getD (mkCIdent ``Bool.false), exp?.getD (Syntax.mkNumLit "1700003600")]

@[noinline] def mkServerPolicyTermsPure (srvInfo : ServerInfo) (authOrigins : Qed.Cloud.EnvMap (Option String))
    (devExtDefaults : Array (String × String)) (isDevBuild : Bool) :
    PureQuotM (Term × Term × Term × Term × Term × Term × Term) := do
  let mkStrArr (xs : Array String) := mkArrLitPure (xs.map (Syntax.mkStrLit · : String → Term))
  let mkOptStr (o? : Option String) := mkOptTermPure (o?.map (Syntax.mkStrLit · : String → Term))
  let originsT ← mkAppC ``Qed.Cloud.EnvMap.mk #[← mkStrArr (if isDevBuild then srvInfo.origins.dev else #[]), ← mkStrArr srvInfo.origins.preview, ← mkStrArr srvInfo.origins.staging, ← mkStrArr srvInfo.origins.prod]
  let devLbT : Term := quote (isDevBuild && srvInfo.devLoopbackOrigins)
  let cspT : Term := Syntax.mkStrLit (srvInfo.csp?.getD Qed.Server.defaultCsp)
  let rlT ← mkArrLitPure (← mapPQ srvInfo.rateLimits fun rl => mkAppC ``Qed.Cloud.RateLimitSpec.mk #[quote rl.requests, quote rl.windowMs, quote rl.burst])
  let phT ← mkOptTermPure (srvInfo.proxyHops?.map (quote · : Nat → Term))
  let authOrigT ← mkAppC ``Qed.Cloud.EnvMap.mk #[← mkOptStr (if isDevBuild then authOrigins.dev else none), ← mkOptStr authOrigins.preview, ← mkOptStr authOrigins.staging, ← mkOptStr authOrigins.prod]
  let devExtPairs ← mapPQ (if isDevBuild then devExtDefaults else #[]) fun (s, u) => mkPairPure (Syntax.mkStrLit s) (Syntax.mkStrLit u)
  return (originsT, devLbT, cspT, rlT, phT, authOrigT, ← mkListLitPure devExtPairs)

@[noinline] private def mkStepRelInvCmdPure (c : SrvElabCtx) (isAsync : Bool) (fnIdent targetId sOldId sNewId : Ident)
    (fnLit : StrLit) (allBinderIds : Array Ident) (allBinderTys : Array Term) (targetCall : Term)
    (suffix lbl : String) (relOrFld : Sum Term (Ident × Term)) : PureQuotM (TSyntax `command) := do
  let (thmId, lblLit, allBs) := (c.fnSubId fnIdent suffix, Syntax.mkStrLit lbl, ← mkTypedBindersPure allBinderIds allBinderTys)
  let (aRel, pGoal) ← match relOrFld with
    | .inl relProp => pure (relProp, ← mkAppC ``Qed.Server.srvWithNewState #[← `(($targetCall).1), ← `(fun ($sNewId:ident : $(c.stateId)) => $relProp)])
    | .inr (fldId, miProp) => pure (← `(($sNewId).$fldId:ident = ($sOldId).$fldId:ident ∨ $miProp), ← `((($targetCall).1).$fldId:ident = ($sOldId).$fldId:ident ∨ $miProp))
  if isAsync then
    let invUnfolds := #[c.stateInvId] ++ c.statefulHelperIds
    let progT ← mkAscribePure targetCall (← mkAppC ``Qed.Server.ThreadProg #[c.stateId, ← `(_)])
    mkSrvThmPure thmId allBs (← mkAppC ``Qed.Server.ProgPreservesStepRel #[c.stateInvId, ← `(fun ($sOldId:ident $sNewId:ident : $(c.stateId)) => $aRel), progT])
      (← `(Lean.Parser.Tactic.tacticSeq| qedSrvProveAsync $targetId [$[$invUnfolds],*] $fnLit $lblLit))
  else
    let bs := #[← `(bracketedBinder| ($sOldId:ident : $(c.stateId)))] ++ allBs ++ #[← `(bracketedBinder| (_hInv : $(c.stateInvId) $sOldId))]
    mkSrvThmPure thmId bs pGoal (← `(Lean.Parser.Tactic.tacticSeq| qedSrvProveStep [$(c.stateInvId), $targetId] $fnLit $lblLit))

@[noinline] def elabServerFnInvariants (isAsync : Bool) (fnStr : String) (fnIdent targetId : Ident)
    (allBinderIds : Array Ident) (allBinderTys : Array Term) (targetCall : Term) : SrvElabM Bool := do
  let c ← read; let (fnLit, sOldId, sNewId) := (Syntax.mkStrLit fnStr, mkIdent (if isAsync then `_sOld else `_s0), mkIdent `_sNew)
  let (ok1, _) ← foldlSrv c.invs (true, 0) fun (ok, i) (exprStx, isTwoSt, lbl) => do
    if !ok || !isTwoSt then return (ok, i)
    let rel ← lowerSrvExpr { fnName := "invariant", stateFields := c.stateFieldNames, envVars := c.envVarNames, stateRule := .invariantProp sNewId sOldId false } .propInv exprStx
    let cmd ← withRef fnIdent (runSrvPQ (mkStepRelInvCmdPure c isAsync fnIdent targetId sOldId sNewId fnLit allBinderIds allBinderTys targetCall s!"_twoInv{i}" lbl (.inl rel)))
    elabSrvCmdCtx fnIdent.raw s!"invariant `{lbl}` in `{fnStr}`" cmd
    return (!(← hasSrvErrors), i + 1)
  if !ok1 then return false
  foldlSrv c.mutInvs.zipIdx true fun ok ((fldId, condStx, lbl), i) => do
    if !ok then return false
    let mi ← lowerSrvExpr { fnName := fnStr, envVars := c.envVarNames } .propInv condStx
    let cmd ← withRef fnIdent (runSrvPQ (mkStepRelInvCmdPure c isAsync fnIdent targetId sOldId sNewId fnLit allBinderIds allBinderTys targetCall s!"_mutInv{i}" lbl (.inr (fldId, mi))))
    elabSrvCmdCtx fnIdent.raw s!"invariant `{lbl}` in `{fnStr}`" cmd
    return !(← hasSrvErrors)

@[noinline] def mkEnsProofTacPure (asyncTarget? : Option Ident) (unfoldIds : Array Ident) (fnLit : StrLit) (labelStr : String)
    (tac? : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) : PureQuotM (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
  match asyncTarget?, tac? with
  | none, some ts     => `(Lean.Parser.Tactic.tacticSeq| qedSrvPrepStep [$[$unfoldIds],*]; first | done | ($ts))
  | none, none        => `(Lean.Parser.Tactic.tacticSeq| qedSrvProveStep [$[$unfoldIds],*] $fnLit $(Syntax.mkStrLit s!"ensures: {labelStr}"))
  | some tid, some ts => `(Lean.Parser.Tactic.tacticSeq| qedSrvPrepAsyncEnsures $tid [$[$unfoldIds],*]; first | done | ($ts))
  | some tid, none    => `(Lean.Parser.Tactic.tacticSeq| qedSrvProveAsyncEnsures $tid [$[$unfoldIds],*] $fnLit $(Syntax.mkStrLit s!"ensures: {labelStr}"))

def ElabHandlerRes.isReadOnly (r : ElabHandlerRes) : Bool := !r.mutatesState && !r.dbWrite

@[noinline] private def mkHandlerCmdsPure (c : SrvElabCtx) (isStatefulPure isStatelessPure : Bool) (fnStr : String) (fnIdent targetId s0Id es0Id : Ident)
    (allBinderIds : Array Ident) (allBinderTys callArgs : Array Term) (payloadTerm errTyTerm rawBody : Term)
    (isReadOnly hasEmit : Bool) (ensSpec? : Option FnEnsSpec) : PureQuotM (Command × Term × Option Command × Option Command × Term) := do
  let (fnLit, singleInvLbl, invThmId, allBs, bArgs) := (Syntax.mkStrLit fnStr, Syntax.mkStrLit (singleInvLabelStr c.invs), c.fnSubId fnIdent "_inv", ← mkTypedBindersPure allBinderIds allBinderTys, allBinderIds.map (⟨·.raw⟩))
  let excTy ← mkAppC ``Except #[errTyTerm, payloadTerm]
  let (defCmd, targetCall, invCmd?, callExpr, ensBs, ensAsync?, ensUnfolds, mkEnsGoal) ← if isStatefulPure then
      let (stepRetTy, stepBody) ← if hasEmit then
          pure (← mkAppC ``Prod #[c.stateId, ← mkAppC ``Prod #[excTy, ← mkAppC ``List #[mkCIdent ``Qed.Server.WsEmit]]], ← `(Qed.Server.srvFinishEmit $s0Id (let $es0Id:ident : List Qed.Server.WsEmit := []; $rawBody)))
        else pure (← mkAppC ``Prod #[c.stateId, excTy], ← mkAppC ``Qed.Server.srvFinish #[s0Id, rawBody])
      let s0B ← `(bracketedBinder| ($s0Id:ident : $(c.stateId)))
      let (preBs, invBs, stepCall) := (#[s0B] ++ allBs, #[s0B] ++ allBs ++ #[← `(bracketedBinder| (_hInv : $(c.stateInvId) $s0Id))], ← mkAppTermsPure (← `($targetId $s0Id)) bArgs)
      let invCmd ← if isReadOnly then mkSrvThmPure (c.fnSubId fnIdent "_readOnly") preBs (← `(($stepCall).1 = $s0Id)) (← `(Lean.Parser.Tactic.tacticSeq| qedSrvProveStep [$targetId] $fnLit $(Syntax.mkStrLit s!"{fnStr} read-only state preservation")))
        else mkSrvThmPure invThmId invBs (← mkAppTermsPure c.stateInvId #[← `(($stepCall).1)]) (← `(Lean.Parser.Tactic.tacticSeq| qedSrvProveStep [$(c.stateInvId), $targetId] $fnLit $singleInvLbl))
      pure (← mkDefValPure targetId preBs stepRetTy stepBody true, stepCall, some invCmd, ← mkAppTermsPure (← `($targetId $(mkIdent `_sSnap))) callArgs, invBs, none, #[c.stateInvId, targetId], fun (ens : FnEnsSpec) => do ens.postFn (← if hasEmit then `(($stepCall).2.1) else `(($stepCall).2)))
    else if isStatelessPure then
      let stepCall ← mkAppTermsPure targetId bArgs
      pure (← mkDefValPure targetId allBs excTy (← `(let $s0Id:ident : Unit := (); (Qed.Server.srvFinish $s0Id $rawBody).2)) true, stepCall, none, ← mkAppTermsPure targetId callArgs, allBs, none, #[targetId], (·.postFn stepCall))
    else
      let defCmd ← noUnusedVarsPure (← `(command| @[noinline, specialize] def $targetId {m : Type → Type} [Monad m] [Qed.Server.MonadServer m] $[$(← c.atomicBindersPure):bracketedBinder]* $[$allBs:bracketedBinder]* : m $excTy := $(← mkAppC ``Qed.Server.srvFinishM #[rawBody])))
      let hCall ← mkAppTermsPure targetId bArgs
      let invCmd? ← if !c.hasState then pure none else do
        let invUnfolds := #[c.stateInvId] ++ c.statefulHelperIds
        some <$> mkSrvThmPure invThmId allBs (← mkAppC ``Qed.Server.ProgPreservesInv #[c.stateInvId, ← mkAscribePure hCall (← mkAppC ``Qed.Server.ThreadProg #[c.stateId, ← `(_)])]) (← `(Lean.Parser.Tactic.tacticSeq| qedSrvProveAsync $targetId [$[$invUnfolds],*] $fnLit $singleInvLbl))
      let (invT, tyT, extra) ← if c.hasState then pure ((c.stateInvId : Term), (c.stateId : Term), #[c.stateInvId]) else pure (← `(fun _ : Unit => True), mkCIdent ``Unit, #[])
      pure (defCmd, hCall, invCmd?, ← mkAppTermsPure targetId callArgs, allBs, some targetId, extra ++ c.statefulHelperIds, fun (ens : FnEnsSpec) => do
        let outVar := mkIdent `_srvOut; mkAppC ``Qed.Server.ProgEnsures #[invT, ← `(fun ($outVar:ident : $excTy) => $(← ens.postFn outVar)), ← mkAscribePure hCall (← mkAppC ``Qed.Server.ThreadProg #[tyT, ← `(_)])])
  let ensCmd? ← ensSpec?.mapM fun ens => withRef (ens.ref?.getD fnIdent.raw) do
    mkSrvThmPure (c.fnSubId fnIdent "_ensures") ensBs (← mkEnsGoal ens) (← mkEnsProofTacPure ensAsync? (ensUnfolds.push ens.ensId) fnLit ens.labelStr ens.tac?)
  return (defCmd, targetCall, invCmd?, ensCmd?, callExpr)

@[noinline] def elabServerHandler (isAsync : Bool) (fnStr : String) (fnIdent : Ident)
    (extraBinderIds : Array Ident) (extraBinderTys extraCallArgs : Array Term) (payloadTerm errTyTerm : Term)
    (baseCtx : LowerCtx) (bodyStmts : Array Syntax) (ensSpec? : Option FnEnsSpec) (ctxArg? : Option Term := none)
    (usedEnvs : Array ParsedEnvDecl := #[]) : SrvElabM (Option ElabHandlerRes) := do
  let c ← read; let usedEnvIds := usedEnvs.map (·.ident)
  let (allBinderIds, allBinderTys, callArgs) ← runSrvPQ do
    return (usedEnvIds ++ #[c.ctxId] ++ extraBinderIds, (← SrvElabCtx.envBinderTysOfPure usedEnvs) ++ #[mkCIdent ``Qed.Server.RequestCtx] ++ extraBinderTys,
            usedEnvIds.map (⟨·.raw⟩) ++ #[ctxArg?.getD ⟨c.ctxId.raw⟩] ++ extraCallArgs)
  let (hasEmit, isStatefulPure) := (blockHasEmit bodyStmts, c.hasState && !isAsync)
  let isStatelessPure := !c.hasState && !isAsync && !hasEmit && !blockHasAtomic bodyStmts
  let (isPureStep, s0Id, es0Id) := (isStatefulPure || isStatelessPure, mkIdent `_s0, mkIdent `_es0)
  let targetId := c.fnSubId fnIdent (if isPureStep then "_step" else "_handler")
  let (rawBody, lSt) ← liftM <| (if isStatefulPure then lowerPureBlock (if hasEmit then { baseCtx with emitAcc? := some es0Id } else baseCtx) false s0Id s0Id bodyStmts
    else if isStatelessPure then lowerPureBlock { baseCtx with stateRule := .statelessServer } false s0Id s0Id bodyStmts
    else lowerAsyncBlock baseCtx (if c.hasState then some ⟨c.stateId.raw⟩ else none) bodyStmts).run {}
  recordSrvLowerState lSt; let isReadOnly := lSt.mutated.isEmpty
  let (defCmd, targetCall, invCmd?, ensCmd?, callExpr) ← withRef fnIdent <| runSrvPQ (mkHandlerCmdsPure c isStatefulPure isStatelessPure fnStr fnIdent targetId s0Id es0Id allBinderIds allBinderTys callArgs payloadTerm errTyTerm rawBody isReadOnly hasEmit ensSpec?)
  elabSrvCmdCtx fnIdent.raw s!"`{fnStr}` in server `{c.srvName}`" defCmd; if (← hasSrvErrors) then return none
  if let some ic := invCmd? then
    let invLbl := s!"invariant check in `{fnStr}`"
    if isStatefulPure && isReadOnly then deferSrvCmd ic (some fnIdent.raw) invLbl else deferSrvProof do
      Qed.Diag.elabCmdWithContext fnIdent.raw invLbl ic; if Qed.Diag.hasNewLogErrors (← get).messages c.priorRep c.priorUnrep then return false
      (elabServerFnInvariants (!isStatefulPure) fnStr fnIdent targetId allBinderIds allBinderTys targetCall).run c
  if let some ec := ensCmd? then deferSrvCmd ec (some (ensSpec?.bind (·.ref?) |>.getD fnIdent.raw)) s!"`ensures` in `{fnStr}`"
  let (runExpr, pureRunKind) ← if isStatefulPure then pure (← liftM <| mkAtomicRunTerm (mkIdent `_sSnap) ⟨c.stateId.raw⟩ callExpr isReadOnly hasEmit, if isReadOnly && !hasEmit then .statefulReadOnly callExpr else .monadic)
    else if isStatelessPure then pure (← runSrvPQ (mkAppC ``Pure.pure #[callExpr]), .statelessPure callExpr) else pure (callExpr, .monadic)
  return some { runExpr, targetId, isAsync := !isPureStep, allBinderIds, allBinderTys, mutatesState := !isReadOnly, dbWrite := lSt.dbWrite, hasEmit,
                hasCookieOp := lSt.hasCookieOp, hasSseOp := lSt.hasSseOp, hasAsyncIo := lSt.hasAsyncIo, txUnsafeReason := lSt.txUnsafeReason, pureRunKind, usedEnvs }

end SrvHelpers
end Qed.Server

end
