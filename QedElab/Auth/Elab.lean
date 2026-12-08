module
public import QedElab.Lang
public import Qed.Auth.Core
public import Qed.Server.Core
public import QedElab.Server.Registry
public import QedElab.Verify.Core

public section

namespace Qed.Auth

section AuthParsers
open Lean Parser Qed.Lang
private def authClaimLineP : Parser := posNode `Qed.Auth.authClaimLine (ident >> ":" >> categoryParser `qedType 91 >> optional (checkLineEq >> "=" >> pExpr))
private def authOriginEntryP : Parser := posNode `Qed.Auth.authOriginEntry (atomic deployEnvName >> strLit)
private def authOriginClauseP : Parser := kwNode `Qed.Auth.authOriginClause `origin (
  node `Qed.Auth.authOriginStr strLit <|>
  node `Qed.Auth.authOriginMap (indentedBlock "indented `origin:` entries (`prod`, `staging`, `preview`, `dev`)" authOriginEntryP))
private def authClauseP : Parser :=
  posNode `Qed.Auth.authEnvClause (atomic (identEq `issuer <|> identEq `audience <|> identEq `clientId <|> identEq `clientSecret) >> qedEnvRef) <|>
  kwNode `Qed.Auth.authManagedClause `managed ("[" >> commaSep1 ident >> "]") <|> kwNode `Qed.Auth.authProvidersClause `providers ("[" >> commaSep ident >> "]") <|>
  kwNode `Qed.Auth.authSessionClause `session (identEq `ttl >> qedDurationLit) <|>
  authOriginClauseP <|>
  kwNode `Qed.Auth.authClaimsClause `claims (indentedBlock "indented `claims:` fields" authClaimLineP) <|>
  posNode `Qed.Auth.authInvClause namedInvBody
def authCmd : Parser := topBlockCmd `Qed.Auth.authCmd (identEq `auth >> ident) "indented `auth` clauses" authClauseP
end AuthParsers

open Lean Elab Command Qed.Lang Qed.Server

private inductive AuthClaimKind where | str | bool | nat | int | optStr
private structure ParsedClaimDecl where (ident : Ident) (name typeName defaultStr : String) (kind : AuthClaimKind) (tyTm defaultTm : Term)
private def claimTypeSpecs : Array (String × AuthClaimKind × String × String) :=
  #[("String", .str, "String", "\"\""), ("Bool", .bool, "Bool", "false"), ("Nat", .nat, "Nat", "0"), ("Int", .int, "Int", "0"), ("String?", .optStr, "Option String", "none")]

@[noinline] private def claimTyDefPure : AuthClaimKind → PureQuotM (Term × Term)
  | .str => pure (mkCIdent ``String, Syntax.mkStrLit "") | .bool => pure (mkCIdent ``Bool, mkCIdent ``Bool.false)
  | .nat => do return (mkCIdent ``Nat, ← mkAscribePure (Syntax.mkNumLit "0") (mkCIdent ``Nat))
  | .int => do return (mkCIdent ``Int, ← mkAscribePure (Syntax.mkNumLit "0") (mkCIdent ``Int))
  | .optStr => do let ty ← mkAppC ``Option #[mkCIdent ``String]; return (ty, ← mkAscribePure (mkCIdent ``Option.none) ty)

@[noinline] private def parseClaimDecl (stx : Syntax) : CommandElabM ParsedClaimDecl := do
  let (id, tyStx) : Ident × Syntax := (⟨stx.getArg 0⟩, stx.getArg 2); let name := id.getId.eraseMacroScopes.toString
  if name == "id" then errAt id "claim name `id` is reserved for the OIDC `sub` subject identifier"
  if name == "emailVerified" then errAt id "claim name `emailVerified` is built-in on `<Auth>.User` (populated from OIDC `email_verified`)"
  let tyRepr := ((tyStx.reprint.getD "").replace " " "").trimAscii.toString
  let some (_, kind, typeName, defStr0) := claimTypeSpecs.find? (·.1 == tyRepr) | errAt tyStx s!"unsupported `auth` claim type `{tyRepr}` (supported: `String`, `Bool`, `Nat`, `Int`, `String?`)"
  let (tyTm, defTm0) ← runPQ (claimTyDefPure kind); let defOpt := stx.getArg 3
  let (defaultStr, defaultTm) ← if defOpt.getNumArgs == 2 then let v := defOpt.getArg 1; pure ((v.reprint.getD "").trimAscii.toString, ← liftMacroCmd (lowerSimpleQedExpr .val v)) else pure (defStr0, defTm0)
  return { ident := id, name, kind, typeName, tyTm, defaultStr, defaultTm }

@[noinline] private def oidcAuthSpecToTermPure (s : OidcAuthSpec) : PureQuotM Term := do
  let claimTms ← mapPQ s.claims.toArray fun cl => mkAppC ``Qed.Auth.AuthClaimSpec.mk #[quote cl.name, quote cl.typeName, quote cl.defaultValue]
  mkAppC ``Qed.Auth.OidcAuthSpec.mk #[quote s.name, quote s.isManaged, quote s.issuerEnv, quote s.issuerDefault?, quote s.audienceEnv, quote s.audienceDefault?,
    quote s.clientIdEnv?, quote s.clientIdDefault?, quote s.clientSecretEnv?, ← mkListLitPure (s.providers.toArray.map quote),
    quote s.sessionTtlSec, quote s.loginPath, quote s.callbackPath, quote s.logoutPath, quote s.mePath, ← mkListLitPure claimTms,
    quote s.originDev?, quote s.originPreview?, quote s.originStaging?, quote s.originProd?]

@[noinline] private def claimExtractTermPure (c : ParsedClaimDecl) (lookupFn : Term) : PureQuotM Term := do
  let lk ← mkAppTermsPure lookupFn #[Syntax.mkStrLit c.name]
  match c.kind with
  | .str => mkAppC ``Option.getD #[lk, c.defaultTm] | .bool => mkAppC ``Qed.Auth.parseBoolClaim #[lk, c.defaultTm]
  | .nat => mkAppC ``Qed.Auth.parseNatClaim #[lk, c.defaultTm] | .int => mkAppC ``Qed.Auth.parseIntClaim #[lk, c.defaultTm]
  | .optStr => mkAppC ``Option.orElse #[lk, ← `(fun _ => $(c.defaultTm))]

@[noinline] private def mkAuthCmdsPure (doc? : Option (TSyntax ``Lean.Parser.Command.docComment)) (authIdent : Ident) (authName : Name) (claims : Array ParsedClaimDecl)
    (secrets : Array String) (spec : OidcAuthSpec) : PureQuotM (Array (TSyntax `command)) := do
  let mkSub (leaf : Name) := mkIdentFrom authIdent (authName ++ leaf)
  let mkB (fId : Ident) (tyTm defTm : Term) := `(Lean.Parser.Command.structSimpleBinder| $fId:ident : $tyTm := $defTm)
  let mkF (id : Ident) (val : Term) := `(Lean.Parser.Term.structInstField| $id:ident := $val)
  let (userTyId, fromLookupId, fromClaimsId, fromCtxId) := (mkSub `User, mkSub `fromLookup, mkSub `fromClaims, mkSub `fromCtx)
  let (uidId, lookupId, uId, f0, f1, ctxId, strTy, boolTy) := (mkIdent `uid, mkIdent `lookup, mkIdent `u, mkIdent `_f0, mkIdent `_f1, mkIdent `ctx, mkCIdent ``String, mkCIdent ``Bool)
  let evExtract ← mkAppC ``Qed.Auth.parseBoolClaim #[← mkAppTermsPure lookupId #[Syntax.mkStrLit "email_verified"], mkCIdent ``Bool.false]
  let initAcc := (#[← mkB (mkIdent `id) strTy (Syntax.mkStrLit ""), ← mkB (mkIdent `emailVerified) boolTy (mkCIdent ``Bool.false)],
    ← mkAppC ``Prod #[strTy, boolTy], ← mkPairPure (← `(($uId).id)) (← `(($uId).emailVerified)), ← mkPairPure f0 f1,
    #[← mkF (mkIdent `id) f0, ← mkF (mkIdent `emailVerified) f1], #[← mkF (mkIdent `id) uidId, ← mkF (mkIdent `emailVerified) evExtract])
  let (fStxs, tTy, tVal, tPat, fInits, lInits) ← foldlPQ claims.zipIdx initAcc fun (fStxs, tTy, tVal, tPat, fInits, lInits) (cl, idx) => do
    let (fId, v) := (mkIdentFrom cl.ident cl.ident.getId.eraseMacroScopes, mkIdent (Name.mkSimple s!"_f{idx + 2}"))
    return (fStxs.push (← mkB fId cl.tyTm cl.defaultTm), ← mkAppC ``Prod #[tTy, cl.tyTm], ← mkPairPure tVal (← `(($uId).$fId)), ← mkPairPure tPat v, fInits.push (← mkF fId v), lInits.push (← mkF fId (← claimExtractTermPure cl lookupId)))
  let (toFn, fromFn, leftInv) := (← `(fun ($uId:ident : $userTyId) => ($tVal : $tTy)), ← `(fun ($tPat : $tTy) => ({ $[$fInits:structInstField],* } : $userTyId)), ← `(fun u => by cases u; rfl))
  let mkInst (leaf cls : Name) (rhs : Term) := `(command| instance $(mkSub leaf):ident : $(mkCIdent cls) $userTyId := $rhs)
  let mkUrlCmd (leaf : Name) (pfx : String) := `(command| def $(mkSub leaf) (returnTo : Qed.HrefTarget := Qed.HrefTarget.root) : Qed.Url := Qed.Auth.mkAuthActionUrl $(Syntax.mkStrLit pfx) returnTo)
  let mkCtxThm (leaf : Name) (goal pf : Term) := `(command| theorem $(mkSub leaf) ($ctxId:ident : Qed.Server.RequestCtx) ($uId:ident : $userTyId) (h : $fromCtxId $ctxId = Option.some $uId) : $goal := $pf)
  return #[
    ← `(command| $[$doc?:docComment]? structure $userTyId where $[$fStxs]* deriving Inhabited, DecidableEq, Repr),
    ← mkInst `instLawfulJsonUser ``Qed.LawfulJson (← mkAppC ``Qed.LawfulJson.iso #[mkCIdent ``inferInstance, toFn, fromFn, leftInv]),
    ← mkInst `instLawfulProtoUser ``Qed.LawfulProto (← mkAppC ``Qed.LawfulProto.ofEquiv #[toFn, fromFn, leftInv]),
    ← `(command| def $fromLookupId ($uidId:ident : String) ($lookupId:ident : String → Option String) : $userTyId := { $[$lInits:structInstField],* }),
    ← `(command| def $fromClaimsId (c : Qed.Auth.JwtClaims) : $userTyId := $fromLookupId c.sub c.claim),
    ← `(command| def $fromCtxId ($ctxId:ident : Qed.Server.RequestCtx) : Option $userTyId := ($ctxId).userId.map ($fromLookupId · ($ctxId).claim)),
    ← mkCtxThm `fromCtx_userId (← `(Option.some ($uId).id = ($ctxId).userId)) (← `(Qed.Auth.option_map_eq_some_elim h fun _ hu hf => hf ▸ hu.symm)),
    ← mkCtxThm `fromCtx_emailVerified (← `(($uId).emailVerified = Qed.Auth.parseBoolClaim (($ctxId).claim "email_verified") false)) (← `(Qed.Auth.option_map_eq_some_elim h fun _ _ hf => hf ▸ rfl)),
    ← mkUrlCmd `loginUrl "/_qed/auth/login?returnTo=", ← mkUrlCmd `logoutUrl "/_qed/auth/logout?returnTo=",
    ← mkMarkerThmPure (mkSub `_qed_auth_marker), ← mkStrArrDefPure (mkSub `secrets) secrets, ← mkDefValPure (mkSub `config) #[] (mkCIdent ``Qed.Auth.OidcAuthSpec) (← oidcAuthSpecToTermPure spec)]

private structure AuthParseAcc where
  (isManaged hasExplicitOidc : Bool := false) (sessionTtlSec : Nat := 86400) (envRefs : Array (Name × String × Option String) := #[])
  (origins : Qed.Cloud.EnvMap (Option String) := Qed.Cloud.EnvMap.ofDefault none)
  (seen : Array Name := #[]) (providers secrets : Array String := #[]) (claims : Array ParsedClaimDecl := #[]) (invs : Array (Ident × Array Syntax) := #[])

@[noinline] private def checkAuthOrigin (authShort envLabel : String) (env : Qed.Cloud.DeployEnv) (stx : Syntax) : CommandElabM String := do
  let raw := (⟨stx⟩ : TSyntax `str).getString
  unless Qed.Cloud.isValidCorsOrigin env raw do
    let hint := if env != .dev && Qed.Cloud.isValidCorsOrigin .dev raw then " (loopback/local origins are only allowed under `dev` inside `origin:`)"
      else if env == .dev then " (expected strict loopback or `https://<host>[:port]` with no path or trailing slash)"
      else " (expected non-local `https://<host>[:port]` with no path or trailing slash)"
    errAt stx s!"invalid `{envLabel}` origin `{raw}` in `auth {authShort}`{hint}"
  return raw

@[noinline] private def parseOneAuthClause (authShort : String) (acc : AuthParseAcc) (c : Syntax) : CommandElabM AuthParseAcc := do
  let k := c.getKind; let seenKey := if k == `Qed.Auth.authEnvClause then (c.getArg 0).getId.eraseMacroScopes else k
  if k != `Qed.Auth.authInvClause && acc.seen.contains seenKey then errAt c s!"duplicate clause in `auth {authShort}`"
  let acc := if k != `Qed.Auth.authInvClause then { acc with seen := acc.seen.push seenKey } else acc
  let pushProvs (args : Array Syntax) := args.foldl (init := acc.providers) fun ps p => Lang.pushUnique ps p.getId.eraseMacroScopes.toString
  match k with
  | `Qed.Auth.authManagedClause =>
      if acc.hasExplicitOidc then errAt c s!"cannot combine `managed [...]` with explicit OIDC clauses in `auth {authShort}`"
      return { acc with isManaged := true, secrets := acc.secrets.push "QED_AUTH_CLIENT_SECRET", providers := pushProvs (c.getArg 2).getSepArgs }
  | `Qed.Auth.authEnvClause | `Qed.Auth.authProvidersClause =>
      let isProv := k == `Qed.Auth.authProvidersClause
      if acc.isManaged then errAt c s!"cannot combine `managed [...]` with {if isProv then "`providers`" else "explicit OIDC clauses"} in `auth {authShort}`"
      if isProv then return { acc with hasExplicitOidc := true, providers := pushProvs (c.getArg 2).getSepArgs }
      let r ← parseQedEnvRef "`auth`" (c.getArg 1)
      return { acc with hasExplicitOidc := true, envRefs := acc.envRefs.push (seenKey, r.envKey, r.default?), secrets := if r.isSecret then Lang.pushUnique acc.secrets r.envKey else acc.secrets }
  | `Qed.Auth.authSessionClause =>
      let durStx := c.getArg 2
      let (_, _, ttl) ← match parseDurationLitSec? durStx s!"`auth {authShort}` session `ttl`" with
        | .ok r => pure r | .error e => errAt durStx e
      if ttl == 0 then errAt durStx s!"`auth {authShort}` session `ttl` must be positive"
      return { acc with sessionTtlSec := ttl }
  | `Qed.Auth.authOriginClause =>
      let body := c.getArg 1
      if body.getKind == `Qed.Auth.authOriginStr then
        let raw ← checkAuthOrigin authShort "origin" .prod (body.getArg 0)
        return { acc with origins := { dev := none, preview := some raw, staging := some raw, prod := some raw } }
      else
        let (mp, _) ← foldlCmd (body.getArg 1).getArgs (Qed.Cloud.EnvMap.ofDefault none, (#[] : Array Qed.Cloud.DeployEnv)) fun (m, seenE) ent => do
          let envId := ent.getArg 0; let envStr := envId.getId.eraseMacroScopes.toString
          let some e := Qed.Cloud.DeployEnv.parse? envStr | errAt envId s!"unknown environment `{envStr}` in `origin:`"
          if seenE.contains e then errAt envId s!"duplicate `{envStr}` entry in `origin:` of `auth {authShort}`"
          return (m.set e (some (← checkAuthOrigin authShort envStr e (ent.getArg 1))), seenE.push e)
        return { acc with origins := mp }
  | `Qed.Auth.authClaimsClause =>
      return { acc with claims := ← foldlCmd (c.getArg 2).getArgs acc.claims fun cs cl => do
        let decl ← parseClaimDecl cl
        if cs.any (·.name == decl.name) then errAt decl.ident s!"duplicate claim `{decl.name}` in `auth {authShort}`"
        return cs.push decl }
  | `Qed.Auth.authInvClause =>
      let invId : Ident := ⟨c.getArg 1⟩; let leaf := invId.getId.eraseMacroScopes
      if [`User, `config, `secrets, `fromClaims, `fromCtx, `loginUrl, `logoutUrl].contains leaf then errAt invId s!"invariant name `{leaf}` is reserved in `auth {authShort}`"
      if acc.invs.any (·.1.getId.eraseMacroScopes == leaf) then errAt invId s!"duplicate invariant `{leaf}` in `auth {authShort}`"
      return { acc with invs := acc.invs.push (invId, (c.getArg 3).getSepArgs) }
  | _ => errAt c s!"unexpected clause in `auth {authShort}`"

@[noinline] def elabAuthCmd : CommandElab := fun stx => Qed.Lang.withQedPublicScope false stx do
  let (doc?, authIdent) := (extractOptDoc (stx.getArg 0), (⟨stx.getArg 2⟩ : Ident)); let authName := authIdent.getId.eraseMacroScopes
  let (fullAuthName, authShort) := ((← getCurrNamespace) ++ authName, authName.toString)
  let acc ← foldlCmd (stx.getArg 4).getArgs ({} : AuthParseAcc) (parseOneAuthClause authShort)
  let findEnv (k : Name) := (acc.envRefs.find? (·.1 == k)).map Prod.snd
  let (iss?, aud?, cid?, csec?) := (findEnv `issuer, findEnv `audience, findEnv `clientId, findEnv `clientSecret)
  let spec : OidcAuthSpec := {
    name := authShort, isManaged := acc.isManaged, issuerEnv := iss?.map (·.1) |>.getD "QED_AUTH_ISSUER", issuerDefault? := iss?.bind (·.2),
    audienceEnv := aud?.map (·.1) |>.getD "QED_AUTH_AUDIENCE", audienceDefault? := if acc.isManaged then none else aud?.elim (some authShort) (·.2),
    clientIdEnv? := some (cid?.map (·.1) |>.getD "QED_AUTH_CLIENT_ID"), clientIdDefault? := if acc.isManaged then none else cid?.elim (some authShort) (·.2),
    clientSecretEnv? := if acc.isManaged then some "QED_AUTH_CLIENT_SECRET" else csec?.map (·.1),
    providers := acc.providers.toList, sessionTtlSec := acc.sessionTtlSec,
    claims := acc.claims.toList.map fun cl => { name := cl.name, typeName := cl.typeName, defaultValue := cl.defaultStr },
    originDev? := acc.origins.dev, originPreview? := acc.origins.preview, originStaging? := acc.origins.staging, originProd? := acc.origins.prod }
  elabPureCmds (mkAuthCmdsPure doc? authIdent authName acc.claims acc.secrets spec) (what := s!"auth `{authName}`") (ref? := some authIdent.raw)
  if !acc.invs.isEmpty then
    let (cfgId, secId) : Term × Term := (mkCIdent (fullAuthName ++ `config), mkCIdent (fullAuthName ++ `secrets))
    let (provT, ttlT, mgdT, clmT) ← runPQ do return (← `(($cfgId).providers), ← `(($cfgId).sessionTtl), ← `(($cfgId).isManaged), ← `(($cfgId).claims))
    foldlCmd acc.invs () fun () (invId, exprs) => Qed.Verify.Core.elabStaticMetaInv authShort (fullAuthName ++ invId.getId.eraseMacroScopes)
      #[("secrets", secId), ("config", cfgId), ("providers", provT), ("sessionTtl", ttlT), ("isManaged", mgdT), ("claims", clmT)] #[fullAuthName ++ `secrets, fullAuthName ++ `config] invId exprs
  modifyEnv fun env => authRegistry.addEntry env { authName := fullAuthName, shortName := authShort, configConst := fullAuthName ++ `config, secrets := acc.secrets, spec }

initialize do
  Qed.Diag.addBuiltinLead `command ``authCmd authCmd
  Command.commandElabAttribute.addBuiltin ``authCmd ``elabAuthCmd elabAuthCmd

end Qed.Auth

end
