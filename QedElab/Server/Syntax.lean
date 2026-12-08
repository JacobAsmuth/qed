module
public import QedElab.Lang

public section

namespace Qed.Server

/-! ## Server, External & Fullstack Surface Syntax -/

section SrvParsers
open Lean Parser Qed.Lang

private def qExpr : Parser := categoryParser `qedExpr 0
private def qType : Parser := withPosition (categoryParser `qedType 0)
private def callSig (p : Parser) : Parser := ident >> checkNoWsBefore "" >> "(" >> commaSep p >> ")" >> "->" >> qType
private def secretArg : Parser := identEq `secret >> "(" >> strLit >> ")"
private def authHook (k kw : Name) : Parser := posNode k (atomic (identEq kw >> checkNoWsBefore "" >> "(") >> ident >> ")" >> ":" >> qedSuite)
private def srvContractSuite (msg : String) (lineP : Parser) : Parser := qedSuiteWithHeader msg (some lineP)
private def optLine (k kw : Name) (p : Parser) : Parser := kwNode k kw (p >> Qed.fnOptProof)

def srvParam : Parser := node `Qed.Server.srvParam (ident >> ":" >> qType >> optional ("=" >> qExpr))
def srvRequiresLine : Parser := kwNode `Qed.Server.srvRequiresLine `requires (sepBy1 qExpr ",")
def srvEnsuresLine : Parser := optLine `Qed.Server.srvEnsuresLine `ensures (sepBy1 qExpr ",")
def srvEnsuresFailsLine : Parser := optLine `Qed.Server.srvEnsuresFailsLine `ensuresFails (optional (checkLineEq >> numLit))
def srvEffectTag : Parser := node `Qed.Server.srvEffectTag (identEq `noHttp <|> identEq `noDecrypt <|> identEq `noCrypto <|> identEq `noDbWrite <|> identEq `noProc <|> identEq `noFs)
def srvEffectLine : Parser := posNode `Qed.Server.srvEffectLine (atomic (sepBy1 srvEffectTag ",") >> Qed.fnOptProof)
def srvBlindToLine : Parser := optLine `Qed.Server.srvBlindToLine `blindTo (sepBy1 Qed.fnBlindTarget ",")
def srvContractLine : Parser := mkRecParser fun self =>
  srvRequiresLine <|> srvEnsuresLine <|> srvEnsuresFailsLine <|> srvEffectLine <|> srvBlindToLine <|>
  posNode `Qed.Server.srvCIIf (atomic (symbol "if" >> notFollowedBy (symbol "let") "let" >> sepBy1 qExpr "," >> ":" >>
    checkColGt "indented contract clauses" >> many1Indent self))
def extHttpMethod : Parser := identEq `get <|> identEq `post <|> identEq `put <|> identEq `patch <|> identEq `delete

def extParamHeader : Parser := node `Qed.Server.extParamHeader (atomic (identEq `header >> checkNoWsBefore "" >> "(") >> strLit >> ")" >> ident >> ":" >> qType)
def extParamQuery  : Parser := node `Qed.Server.extParamQuery (atomic (identEq `query >> optional (checkNoWsBefore "" >> "(" >> strLit >> ")") >> ident >> ":") >> qType)
def extParamPlain  : Parser := typedParam `Qed.Server.extParamPlain
def extBaseWhereEnum : Parser := node `Qed.Server.extBaseWhereEnum (atomic (ident >> ":") >> ident)
def extBaseWhereIn   : Parser := node `Qed.Server.extBaseWhereIn (atomic (ident >> symbol "in" >> "[") >> sepBy1 strLit "," >> "]")
def extBaseClause : Parser := kwNode `Qed.Server.extBaseClause `base
  (strLit >> optional (checkLineEq >> symbol "where" >> sepBy1 (extBaseWhereIn <|> extBaseWhereEnum) ","))
def extDevBaseClause : Parser := posNode `Qed.Server.extDevBaseClause (atomic (identEq `dev >> identEq `base) >> strLit)
def extSsrfGuardClause : Parser := kwNode `Qed.Server.extSsrfGuardClause `ssrfGuard (optional (checkLineEq >> (identEq `true <|> identEq `false)))
def extAuthClause : Parser := kwNode `Qed.Server.extAuthClause `auth (
  node `Qed.Server.extAuthBearer  (atomic (identEq `bearer >> "(") >> secretArg >> ")") <|>
  node `Qed.Server.extAuthHeader  (atomic (identEq `header >> "(") >> strLit >> "," >> secretArg >> ")") <|>
  node `Qed.Server.extAuthGcp     (atomic (identEq `gcpServiceAccount >> "(") >> secretArg >> optional ("," >> strLit) >> ")") <|>
  node `Qed.Server.extAuthGcpMeta (atomic (identEq `gcpMetadata) >> optional ("(" >> strLit >> ")")))
def extEndpointClause : Parser := posNode `Qed.Server.extEndpointClause
  (atomic (extHttpMethod >> strLit) >> checkColGt "endpoint signature" >> callSig (extParamHeader <|> extParamQuery <|> extParamPlain) >>
    optional (atomic (checkColGt "`ok [...]`" >> identEq `ok >> "[") >> sepBy1 numLit "," >> "]"))
def extWsReconnectClause : Parser := reconnectClause `Qed.Server.extWsReconnectClause
def extWsSendClause : Parser := posNode `Qed.Server.extWsSendClause
  (atomic (kw "send" >> checkNoWsBefore "" >> "(") >> commaSep1 srvParam >> ")" >> optional (indentedBlock "indented `requires` clauses" srvRequiresLine))
def extWsClause : Parser := kwNode `Qed.Server.extWsClause `ws
  (strLit >> checkColGt "WebSocket channel signature" >>
    callSig srvParam >> optional (indentedBlock "indented `ws` channel clauses" (srvRequiresLine <|> extWsReconnectClause <|> extWsSendClause)))
def extInvClause : Parser := posNode `Qed.Server.extInvClause namedInvBody
def extClauseP : Parser := opaqueP (
  extBaseClause <|> extDevBaseClause <|> extSsrfGuardClause <|> extAuthClause <|> extEndpointClause <|> extWsClause <|> extInvClause)
def externalCmd : Parser := topBlockCmd `Qed.Server.externalCmd (identEq `external >> ident) "indented `external` clauses" (categoryParser `extClause 0)

def srvDbClause : Parser := kwNode `Qed.Server.srvDbClause `use (ident >> ":" >> ident)
def srvEnvBindingClause : Parser := posNode `Qed.Server.srvEnvBindingClause (atomic (symbol "let" >> ident >> "=") >> qedEnvRef)
def srvStateClause : Parser := kwNode `Qed.Server.srvStateClause `state (ident >> optional (":" >> qType) >> optional ("=" >> qExpr))
def srvInvClause : Parser := posNode `Qed.Server.srvInvClause (
  atomic (identEq `invariant >> ident >> ":") >> (
    node `Qed.Server.srvInvMutBody  (atomic (identEq `mutating) >> ident >> kw "requires" >> qExpr) <|>
    node `Qed.Server.srvInvExprBody (sepBy1 qExpr ",")))
def srvChanReconnectClause : Parser := reconnectClause `Qed.Server.srvChanReconnectClause
def srvChanOnJoinClause : Parser := kwNode `Qed.Server.srvChanOnJoinClause `onJoin (optional ("->" >> qType) >> ":" >> qedSuite)
def srvChanOnSendClause : Parser := posNode `Qed.Server.srvChanOnSendClause
  (atomic (identEq `onSend >> checkNoWsBefore "" >> "(") >> commaSep1 srvParam >> ")" >> ":" >> srvContractSuite "indented `onSend` body" srvRequiresLine)
def srvChanOnLeaveClause : Parser := kwNode `Qed.Server.srvChanOnLeaveClause `onLeave (":" >> qedSuite)
def srvChanProjectClause : Parser := posNode `Qed.Server.srvChanProjectClause
  (atomic (identEq `project >> checkNoWsBefore "" >> "(") >> srvParam >> ")" >> optional ("->" >> qType) >> ":" >>
    qedSuiteWithHeader "indented `project` body" (some (categoryParser `qedFnContract 0)) (allowInline := false))
def srvChannelClause : Parser := kwNode `Qed.Server.srvChannelClause `channel
  (callSig srvParam >> optional (indentedBlock "indented `channel` clauses"
    (srvRequiresLine <|> srvEnsuresLine <|> srvChanReconnectClause <|> srvChanOnJoinClause <|> srvChanOnSendClause <|> srvChanOnLeaveClause <|> srvChanProjectClause)))

private def identDotTransaction : Parser :=
  withFn (fun fn c s =>
    let s' := fn c s
    if s'.hasError then s'
    else match s'.stxStack.back.getId.eraseMacroScopes with
      | .str (.str .anonymous _) "transaction" => s' | _ => s.mkError "`<db>.transaction`") Parser.ident
def qedStmtDbTransaction : Parser := opaqueP (
  posNode `Qed.Server.qedStmtDbTransaction (atomic (identDotTransaction >> optional (identEq `as >> ident) >> ":") >> qedSuite))

def srvHttpRouteClause : Parser := posNode `Qed.Server.srvHttpRouteClause (atomic (extHttpMethod >> strLit >> ":") >> srvContractSuite "indented HTTP route body" srvContractLine)
def srvStreamClause : Parser := kwNode `Qed.Server.srvStreamClause `stream (strLit >> ":" >> srvContractSuite "indented `stream` body" srvContractLine)
def srvFnClause : Parser := posNode `Qed.Server.srvFnClause
  (atomic (optional (identEq `readOnly) >> identEq `rpc) >> callSig srvParam >> ":" >> srvContractSuite "indented RPC body" srvContractLine)
def srvHelperFnClause : Parser := posNode `Qed.Server.srvHelperFnClause
  (atomic (optional (identEq `readOnly) >> identEq `fn) >> ident >> checkNoWsBefore "" >> "(" >> commaSep srvParam >> ")" >> optional ("->" >> qType) >> ":" >>
    srvContractSuite "indented helper function body" srvContractLine)
def srvBeforeClause : Parser := posNode `Qed.Server.srvBeforeClause (atomic (identEq `before >> ":") >> qedSuite)
def srvJobClause : Parser := kwNode `Qed.Server.srvJobClause `every
  (qedDurationLit >> ident >> optional ("->" >> qType) >> ":" >> srvContractSuite "indented `every` job body" srvContractLine)
def srvExMethod : Parser := extHttpMethod <|> identEq `GET <|> identEq `POST <|> identEq `PUT <|> identEq `PATCH <|> identEq `DELETE
private def srvExCallP : Parser := kwNode `Qed.Server.srvExCall `call (ident >> checkNoWsBefore "" >> "(" >> commaSep qExpr >> ")")
private def srvExReqP  : Parser := posNode `Qed.Server.srvExReq (atomic (extHttpMethod >> strLit))
private def srvExOutcomeP : Parser :=
  node `Qed.Server.srvExOutcomeOk (atomic (identEq `ok) >> optional (checkNoWsBefore "" >> "(" >> qExpr >> ")")) <|>
  node `Qed.Server.srvExOutcomeErr (atomic (identEq `error) >> optional (checkNoWsBefore "" >> "(" >> (
    node `Qed.Server.srvExErrTag (atomic ("." >> checkNoWsBefore "") >> ident >> optional ("," >> qExpr)) <|>
    node `Qed.Server.srvExErrNum (atomic (numLit >> lookahead ")")) <|>
    node `Qed.Server.srvExErrMsg qExpr) >> ")")) <|>
  node `Qed.Server.srvExOutcomeStatus (atomic (identEq `status >> "==") >> qExpr) <|>
  node `Qed.Server.srvExOutcomeExpr (notFollowedBy (identEq `ok <|> identEq `error <|> (identEq `status >> "==")) "expect expr" >> qExpr)
private def srvExErrP (k : Name) : Parser :=
  node k (atomic (identEq `error >> checkNoWsBefore "" >> "(") >> numLit >> optional ("," >> qExpr) >> ")")
private def srvExItemP : Parser :=
  posNode `Qed.Server.srvExWith (atomic (symbol "with") >> (
    node `Qed.Server.srvExWithEq    (atomic ((identEq `now <|> identEq `session <|> identEq `query <|> identEq `body <|> identEq `principal <|> identEq `ctx <|> identEq `state <|> identEq `user <|> identEq `role) >> "=") >> qExpr) <|>
    node `Qed.Server.srvExWithStrEq (atomic (identEq `env <|> identEq `header <|> identEq `cookie <|> identEq `file) >> strLit >> "=" >> qExpr) <|>
    node `Qed.Server.srvExWithHttp  (atomic (identEq `http) >> srvExMethod >> strLit >> "=>" >> (
      srvExErrP `Qed.Server.srvExHttpErr <|>
      node `Qed.Server.srvExHttpOk  (numLit >> optional (checkLineEq >> qExpr)))) <|>
    node `Qed.Server.srvExWithProc  (atomic (identEq `proc) >> strLit >> optional (checkLineEq >> identEq `after >> numLit) >> "=>" >> numLit >> optional (checkLineEq >> qExpr)) <|>
    node `Qed.Server.srvExWithOidc  (atomic (identEq `oidc) >> strLit >> "=>" >> (
      srvExErrP `Qed.Server.srvExOidcErr <|>
      node `Qed.Server.srvExOidcOk  ("{" >> commaSep1 (node `Qed.Server.srvExOidcField (atomic (ident >> "=") >> qExpr)) >> "}"))) <|>
    node `Qed.Server.srvExDb        (atomic (identEq `db) >> ident >> "=" >> qExpr))) <|>
  srvExCallP <|> srvExReqP <|>
  kwNode `Qed.Server.srvExExpect `expect srvExOutcomeP
def srvExampleClause : Parser := posNode `Qed.Server.srvExampleClause (
  atomic (symbol "example" >> ident >> ":") >> (
    node `Qed.Server.srvExInline (checkLineEq "same-line `example` assertion" >> (srvExCallP <|> srvExReqP) >> "->" >> srvExOutcomeP) <|>
    node `Qed.Server.srvExBlock  (checkColGt "indented `example` steps" >> many1Indent srvExItemP)))
def srvOnCreateAccountClause : Parser := authHook `Qed.Server.srvOnCreateAccountClause `onCreateAccount
def srvOnSignInClause : Parser := authHook `Qed.Server.srvOnSignInClause `onSignIn
def srvOriginsEntry : Parser := posNode `Qed.Server.srvOriginsEntry (
  atomic deployEnvName >> (
    node `Qed.Server.srvOriginsLoopback (identEq `loopback) <|>
    node `Qed.Server.srvOriginsArr ("[" >> commaSep strLit >> "]")))
def srvOriginsClause : Parser := kwNode `Qed.Server.srvOriginsClause `origins (
  node `Qed.Server.srvOriginsList ("[" >> commaSep strLit >> "]") <|>
  node `Qed.Server.srvOriginsMap (indentedBlock "indented `origins:` entries (`prod`, `staging`, `preview`, `dev`)" srvOriginsEntry))
def srvStrClause : Parser := posNode `Qed.Server.srvStrClause (atomic (identEq `client <|> identEq `static <|> identEq `csp) >> strLit)
def srvRateLimitItem : Parser := posNode `Qed.Server.srvRateLimitItem
  (numLit >> "/" >> checkLineEq >> (qedDurationLit <|> ident) >> optional (checkLineEq >> identEq `burst >> numLit))
def srvRateLimitClause : Parser := kwNode `Qed.Server.srvRateLimitClause `rateLimit
  (indentedBlock "indented `rateLimit:` rules (e.g. `10/s`, `100/m`, `1000/h`)" srvRateLimitItem)
def srvProxyHopsClause : Parser := kwNode `Qed.Server.srvProxyHopsClause `proxyHops numLit
def srvDocClause : Parser := posNode `Qed.Server.srvDocClause (Command.docComment >> checkColEq "aligned `server` clause" >> categoryParser `srvClause 0)
def srvClauseP : Parser := opaqueP (
  srvDocClause <|> srvDbClause <|> srvEnvBindingClause <|> srvStateClause <|>
  srvOriginsClause <|> srvStrClause <|> srvRateLimitClause <|> srvProxyHopsClause <|>
  srvInvClause <|>
  srvChannelClause <|> srvHttpRouteClause <|> srvStreamClause <|> srvFnClause <|> srvHelperFnClause <|>
  srvBeforeClause <|> srvJobClause <|> srvExampleClause <|> srvOnCreateAccountClause <|> srvOnSignInClause)

def serverCmd : Parser := topBlockCmd `Qed.Server.serverCmd (identEq `server >> optional (atomic (identEq `stateless)) >> ident) "indented `server` body" (categoryParser `srvClause 0)
def serviceCmd : Parser := topBlockCmd `Qed.Server.serviceCmd (identEq `service >> ident) "indented `service` body" (categoryParser `srvClause 0)
def fullstackCmd : Parser := topBlockCmd `Qed.Server.fullstackCmd (identEq `fullstack >> ident) "indented `fullstack` clauses"
  (kwNode `Qed.Server.fsServerClause `server ident <|> kwNode `Qed.Server.fsClientClause `client ident <|> kwNode `Qed.Server.fsTitleClause `title strLit)

end SrvParsers

@[noinline] def lowerSrvType (stx : Lean.Syntax) (allowFallible : Bool := false) (ctxDesc : String := "") : Lean.MacroM Qed.Lang.LoweredQedType :=
  Qed.Lang.lowerQedTypeInfo stx (allowFallible := allowFallible) (allowHigherOrder := false) (ctxDesc? := if ctxDesc.isEmpty then none else some ctxDesc)

initialize do
  Qed.Diag.addBuiltinCat `extClause
  Qed.Diag.addBuiltinCat `srvClause
  Qed.Diag.addBuiltinLead `extClause ``extClauseP extClauseP
  Qed.Diag.addBuiltinLead `command ``externalCmd externalCmd
  Qed.Diag.addBuiltinLead `qedStmt ``qedStmtDbTransaction qedStmtDbTransaction
  Qed.Diag.addBuiltinLead `srvClause ``srvClauseP srvClauseP
  Qed.Diag.addBuiltinLead `command ``serverCmd serverCmd
  Qed.Diag.addBuiltinLead `command ``serviceCmd serviceCmd
  Qed.Diag.addBuiltinLead `command ``fullstackCmd fullstackCmd

end Qed.Server

end
