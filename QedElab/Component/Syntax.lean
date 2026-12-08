module
public import Qed.Collection
public import QedElab.Style.Syntax
public import QedElab.Jsx
public import QedElab.Lang

public section

namespace Qed

/-! ## Persistent Component Registry (`componentRegistry`) -/

inductive CompMountKind | pureView | stateful deriving Inhabited, BEq
structure CompEventSig where mk :: (name : Lean.Name) (arity : Nat) deriving Inhabited

structure ComponentInfo where mk ::
  (fullName : Lean.Name) (kind : CompMountKind) (hasProps : Bool)
  (propNames slotNames bindNames : Array Lean.Name) (hasChildren : Bool) (events : Array CompEventSig)
  (hasOut hasEffects hasStart : Bool := false) (mountable : Bool := true) (hasLocalDef : Bool := false)
  (hasQueries hasSubscriptions hasSession : Bool := false)
  (rootTag? : Option String) (usedRpcs usedChannels : Array (String × String) := #[])
deriving Inhabited

initialize componentRegistry : Lean.SimplePersistentEnvExtension ComponentInfo (Lean.NameMap ComponentInfo) ← Qed.Diag.mkNameMapExt (·.fullName)
initialize failedComponentRegistry : Lean.SimplePersistentEnvExtension Lean.Name (Lean.NameMap Lean.Name) ← Qed.Diag.mkNameMapExt id

open Lean in
def lookupComponent? (cName : Name) : CoreM (Option ComponentInfo) := do
  return Qed.Diag.lookupNameMapExt? componentRegistry (← getEnv) (← getCurrNamespace) (← getOpenDecls) cName (some `view)

open Lean in
def isFailedComponent (cName : Name) : CoreM Bool := do
  return (Qed.Diag.lookupNameMapExt? failedComponentRegistry (← getEnv) (← getCurrNamespace) (← getOpenDecls) cName).isSome

/-! ## Component Surface Syntax (Sharing `Qed.Lang` Expressions, Statements & Types) -/

section CompParsers
open Lean Parser Qed.Lang

private abbrev pExpr (p : Nat := 0) : Parser := categoryParser `qedExpr p
private abbrev pType : Parser := withPosition (categoryParser `qedType 0)
private abbrev pPat  : Parser := categoryParser `qedPat 0
private def compParam     : Parser := typedParam `Qed.componentParam
private def compParamsOpt : Parser := optional (checkLineEq >> "(" >> commaSep compParam >> ")")
def compIfLet             : Parser := node `Qed.compIfLet (atomic (symbol "let" >> pPat >> "=") >> pExpr >> optional ("," >> sepBy1 pExpr ","))
private def compIfCond    : Parser := node `Qed.compIfCond (atomic (symbol "if") >> (compIfLet <|> sepBy1 pExpr ","))
private def compInvName   : Parser := node `Qed.compInvName (ident >> ":")
private def compInvProveCaseP : Parser :=
  posNode `Qed.compInvProveCase (atomic (kw "case" >> sepBy1 ident "," >> ":") >> checkColGt "indented proof tactics" >> Parser.Tactic.tacticSeq)
private def compInvProveClause : Parser :=
  node `Qed.compInvProveClause (
    atomic (checkColGt "indented `prove:` block" >> identEq `prove >> ":") >>
    checkColGt "indented proof tactics or `case <action>:` proofs" >>
    (node `Qed.compInvProveCases (many1Indent compInvProveCaseP) <|> node `Qed.compInvProveTac Parser.Tactic.tacticSeq))
def compInvariantClause : Parser := posNode `Qed.compInvariantClause (
  atomic (identEq `invariant >> compInvName) >> pExpr >> (
    node `Qed.compForEachTail (atomic (kw "forEach") >> ident >> optional (kw "holdsIn" >> identEq `view) >> optional (kw "using" >> ident) >> qedOptProof) <|>
    node `Qed.compInvTail (many ("," >> pExpr) >>
      optional (kw "holdsIn" >> identEq `view >> optional (kw "assuming" >> pExpr)) >>
      optional (kw "using" >> "[" >> sepBy termParser "," >> "]") >>
      optional compInvProveClause)))
private def compExRecord : Parser := node `Qed.compExRecord ("{" >> commaSep (node `Qed.compExAssign (ident >> "=" >> pExpr)) >> "}")
private def compExStep : Parser :=
  node `Qed.compExOnReply (atomic (identEq `on >> ident >> "=>") >> (
    node `Qed.compExReplyOk (atomic (identEq `ok) >> checkNoWsBefore "" >> "(" >> pExpr >> ")") <|>
    node `Qed.compExReplyDomain (atomic (identEq `error >> checkNoWsBefore "" >> "(" >> "." >> checkNoWsBefore "") >> ident >> optional ("," >> pExpr) >> ")") <|>
    node `Qed.compExReplyErr (atomic (identEq `error) >> checkNoWsBefore "" >> "(" >> pExpr >> ")"))) <|>
  pExpr 55
private def compExBlockItem : Parser :=
  posNode `Qed.compExWithProps (atomic (symbol "with" >> identEq `props >> "=") >> (atomic compExRecord <|> pExpr)) <|>
  posNode `Qed.compExWithState (atomic (symbol "with" >> identEq `state >> "=") >> (atomic compExRecord <|> pExpr)) <|>
  posNode `Qed.compExExpect    (atomic (identEq `expect) >> optional (identEq `emits) >> pExpr) <|>
  posNode `Qed.compExStepItem  (notFollowedBy (symbol "with" <|> identEq `expect <|> identEq `prove) "step" >> sepBy1 compExStep ",")
def compExampleClause : Parser := posNode `Qed.compExampleClause (
  atomic (symbol "example" >> ident) >>
  optional (checkNoWsBefore "" >> "(" >> commaSep1 compParam >> ")") >>
  optional (symbol "where" >> sepBy1 pExpr ",") >> ":" >>
  (node `Qed.compExInline (checkLineEq "same-line `example` assertion" >> sepBy1 compExStep "," >> "->" >> pExpr >>
     optional (node `Qed.compExEmits (atomic (identEq `emits) >> pExpr))) <|>
   node `Qed.compExBlock (checkColGt "indented `example` steps" >> many1Indent compExBlockItem)) >>
  qedOptProof)

private def compHeadDirective : Parser :=
  posNode `Qed.compHeadSimple (atomic (identEq `title <|> identEq `description <|> identEq `canonical <|> identEq `status) >> pExpr) <|>
  posNode `Qed.compHeadMeta (atomic (symbol "meta") >> pExpr >> "," >> pExpr) <|>
  kwNode `Qed.compHeadRedirect `redirect (pExpr >> optional ("," >> identEq `status >> "=" >> pExpr))

def compInvAny : Parser := compInvariantClause <|> compExampleClause
def compClause : Parser :=
  kwNode `Qed.compSessionClause `session (ident >> optional (":" >> pType)) <|>
  posNode `Qed.compFieldClause (
    (atomic (identEq `state) <|> atomic (identEq `ephemeral) <|> atomic (identEq `prop) <|> atomic (identEq `bind) <|> atomic (identEq `collection)) >>
    ident >> optional (":" >> pType) >> optional ("=" >> pExpr)) <|>
  posNode `Qed.compLetClause (atomic (symbol "let" >> optional (kw "mut") >> qedLetBinder >> optional (":" >> pType) >> "=") >> pExpr) <|>
  kwNode `Qed.compKeyClause `key ident <|>
  kwNode `Qed.compEventClause `event (ident >> compParamsOpt) <|>
  kwNode `Qed.compStartClause `start ((checkLineEq "same-line `start` expression" <|> checkColGt "indented `start` expression") >> pExpr) <|>
  kwNode `Qed.compRouteClause `route (optional ident >> optional (":" >> pType) >> "=" >> pExpr >> optional (":" >> many1 (checkColGt "indented `case` arm" >> qedStmtCase))) <|>
  posNode `Qed.compPortClause (atomic (identEq `port >> ident) >> (
    node `Qed.compPortOutTail (":" >> pType) <|>
    node `Qed.compPortInTail ("(" >> ident >> ":" >> pType >> ")" >> ":" >> qedSuite))) <|>
  posNode `Qed.compRpcQueryClause (atomic (identEq `query >> ident >> optional (":" >> pType) >> "=") >> ident >> "(" >> commaSep pExpr >> ")" >> optional compIfCond) <|>
  posNode `Qed.compSubscribeClause (
    atomic (identEq `subscribe >> ident >> "=") >> ident >> "(" >> commaSep pExpr >> ")" >> optional compIfCond >>
    optional (indentedBlock "indented `subscribe` handlers" (
      reconnectClause `Qed.compSubReconnect <|>
      kwNode `Qed.compSubOnJoin `onJoin (optional (checkLineEq >> "(" >> qedBinder >> ")") >> ":" >> qedSuite) <|>
      kwNode `Qed.compSubOnMsg `onMessage ("(" >> qedBinder >> ")" >> ":" >> qedSuite) <|>
      kwNode `Qed.compSubOnStatus `onStatus ("(" >> qedBinder >> ")" >> ":" >> qedSuite)))) <|>
  posNode `Qed.compStyleClause (
    atomic (identEq `style >> ident) >> optional Qed.StyleDsl.styleExtendsClause >> ":" >> Qed.StyleDsl.cssBlockItems) <|>
  kwNode `Qed.compStylesheetClause `stylesheet strLit <|>
  posNode `Qed.compHeadClause (
    atomic (identEq `head) >> indentedBlock "indented `head` directives"
      (posNode `Qed.compHeadCase (atomic (kw "case") >> qedCasePats >> indentedBlock "indented `head` directives" compHeadDirective) <|> compHeadDirective)) <|>
  posNode `Qed.compFnClause (atomic (optional (kw "mut") >> identEq `fn) >> ident >> compParamsOpt >> optional ("->" >> pType) >> ":" >> qedSuite) <|>
  kwNode `Qed.compActionClause `action (ident >> compParamsOpt >> ":" >> qedSuite) <|>
  compInvAny

def componentCmd : Parser := opaqueP (node `Qed.componentCmd (
  optional Command.docComment >>
  withPosition (atomic (identEq `component >> ident >> ":") >> many (checkColGt "indented `component` clause" >> compClause) >>
    checkColGt "indented `component` clause or `view:`" >> identEq `view >> ":" >> (checkLineEq "same-line `view:` expression" <|> checkColGt "indented `view:` expression") >> pExpr >> many (checkColGt "indented `component` invariant or example" >> compInvAny))))

end CompParsers

/-! ## Shared Syntax & JSX Helpers -/

section CompElab
open Lean Elab Command Qed.Lang

abbrev CmdStx      := TSyntax `command
abbrev MatchAltStx := TSyntax ``Lean.Parser.Term.matchAltExpr
abbrev BinderStx   := TSyntax `Lean.Parser.Term.bracketedBinder

structure OutArm where mk :: (ctor : Name) (arity : Nat) (handler : Term)

def bindSetName (f : Name) : Name := Name.mkSimple s!"set_{f}"
def resolveBindSetterName (info? : Option ComponentInfo) (bNm : Name) : Name :=
  match info? with
  | some info =>
      if info.bindNames.contains bNm then bindSetName bNm
      else
        let ev1 := info.events.filter (·.arity == 1)
        let preferred := match bNm.toString with
          | "value"   => [`onInput, `onChange]
          | "checked" => [`onChange, `onCheck]
          | _         => [`onChange, `onInput]
        match preferred.find? (fun cand => ev1.any (·.name == cand)) with
        | some ev => ev
        | none => if ev1.size == 1 then ev1[0]!.name else bindSetName bNm
  | none => bindSetName bNm
def setStxArg (n : Syntax) (i : Nat) (v : Syntax) : Syntax := Syntax.node n.getHeadInfo n.getKind (n.getArgs.set! i v)
def isPlaceholder (stx : Syntax) : Bool := let u := unwrapParens1 stx; u.getKind == ``qedPlaceholder || (u.reprint.getD "").trimmed == "_"
def atomStr : Syntax → String := Qed.Jsx.tokenVal
def mentionsIdent (stx : Syntax) (n : Name) : Bool := stxAny (fun | .ident _ _ v _ => n.isPrefixOf v.eraseMacroScopes | _ => false) stx
def hasFreeIdent (target : Name) (stx : Syntax) : Bool := Qed.Lang.stxMentionsVar target.toString stx
def isEventEmitExpr (eventNames : Array Name) (exprStx : Syntax) : Bool :=
  match matchIdentMethodCall? exprStx with | some (id, "emit", _) => eventNames.contains id.getId.eraseMacroScopes | _ => false
def isAwaitStmt (s : Syntax) : Bool :=
  let k := s.getKind
  (k == ``qedStmtLet && (unwrapParens1 (s.getArg 4)).getKind == ``qedAwait) || (k == ``qedStmtAssign && (unwrapParens1 (s.getArg 2)).getKind == ``qedAwait)
def isCollMutExpr (e : Syntax) : Bool := (matchPushCall? e).isSome || (matchRemoveCall? e).isSome
def unpackBindProp (nm : String) (v : Term) : PureQuotM (Option (String × Term × Term)) := do
  if nm.startsWith "bind:" then return some ((nm.drop 5).toString, ← `(($v).1), ← `(($v).2)) else return none
def isPlainCallTo (names : Array Name) (exprStx : Syntax) : Bool :=
  let u := unwrapParens1 exprStx
  u.getKind == ``qedCall && (u.getArg 0).getKind == ``qedIdent && names.contains (((u.getArg 0).getArg 0).getId.eraseMacroScopes)
def matchInvalidateCall? (exprStx : Syntax) : Option (Array Syntax) :=
  let u := unwrapParens1 exprStx
  if u.getKind == ``qedCall && (u.getArg 0).getKind == ``qedIdent && ((u.getArg 0).getArg 0).getId.eraseMacroScopes == `invalidate then
    some (u.getArg 2).getSepArgs
  else none
def hasEffectStmt (eventNames : Array Name) (stx : Syntax) (pureMutFns : Array Name := #[]) : Bool :=
  stxAny (fun s => (s.getKind == ``qedStmtExpr && !isCollMutExpr (s.getArg 0) && !isEventEmitExpr eventNames (s.getArg 0) && !isPlainCallTo pureMutFns (s.getArg 0)) || isAwaitStmt s) stx
def hasReturnStmt (stx : Syntax) : Bool := stxAny (·.getKind == ``qedStmtReturn) stx
def lowerTypeStx (stx : Syntax) : CommandElabM Term := liftMacroM (return (← lowerQedType stx false).1)
def lowerOptType (optNode : Syntax) : CommandElabM (Option Term) := if optNode.getNumArgs == 2 then some <$> lowerTypeStx (optNode.getArg 1) else pure none
def parseParamList (optNode : Syntax) : CommandElabM (Array (Ident × Term)) :=
  if optNode.getNumArgs == 3 then Lang.mapCmd (optNode.getArg 1).getSepArgs fun p => return (⟨p.getArg 0⟩, ← lowerTypeStx (p.getArg 2)) else pure #[]
def getErrorCount : CommandElabM Nat := return Qed.Diag.countLogErrors (← get).messages

def matchNamedAttr? (a : Syntax) : Option (Syntax × String × Syntax) :=
  if a.getKind == ``Qed.Jsx.attrNamed then some (a.getArg 0, atomStr (a.getArg 0), a.getArg 1) else none
def attrNamed (nm : String) (a : Syntax) : Bool := (matchNamedAttr? a).any (·.2.1 == nm)
def matchAttrValExpr? (a : Syntax) : Option (Syntax × String × Syntax) := do
  let (ref, nm, valNode) ← matchNamedAttr? a; guard (valNode.getNumArgs == 2 && (valNode.getArg 1).getKind == ``Qed.Jsx.attrValExpr); return (ref, nm, valNode)

def splitCompProps (propNodes : Array Syntax) (specials : List String) :
    Array (Syntax × String × Term) × Std.HashMap String (Syntax × Term) := Id.run do
  let mut rest : Array (Syntax × String × Term) := #[]; let mut spec : Std.HashMap String (Syntax × Term) := {}
  for p in propNodes do
    let ref := p.getArg 0; let nm := (⟨ref⟩ : TSyntax `str).getString; let v : Term := ⟨p.getArg 2⟩
    if specials.contains nm then spec := spec.insert nm (ref, v) else rest := rest.push (ref, nm, v)
  return (rest, spec)

def qedSpecDispatchKind : Name := `Qed.specDispatchMarker
def mkSpecDispatchMarker (info : SourceInfo) (idx : Nat) : Syntax := Syntax.node info qedSpecDispatchKind #[Syntax.mkNumLit (toString idx)]
def matchSpecDispatchMarker? (st : Syntax) : Option Nat := if st.getKind == qedSpecDispatchKind then some (⟨st.getArg 0⟩ : TSyntax `num).getNat else none

def staticRootTag? (body : Syntax) : Option String :=
  if body.getKind == ``Qed.Jsx.qedExprJsx || body.getKind == ``Qed.Jsx.jsxTerm then
    let el := body.getArg 0
    if el.getKind == ``Qed.Jsx.jsxTag then
      let tag := atomStr (el.getArg 1); if !tag.isEmpty && !tag.front.isUpper then some tag else none
    else none
  else none

def mkJsxAttrValNode (val : Term) : Syntax :=
  Syntax.node .none ``Qed.Jsx.attrValExpr #[Syntax.atom .none "{", Qed.Lang.mkRawExpr val, Syntax.atom .none "}"]
def mkJsxAttrExpr (name : String) (val : Term) : Syntax :=
  Syntax.node .none ``Qed.Jsx.attrNamed #[Syntax.node .none `Qed.Jsx.jsxName #[Syntax.atom .none name], Syntax.node .none nullKind #[Syntax.atom .none "=", mkJsxAttrValNode val]]
def rebuildJsxEl (stx : Syntax) (attrs : Array Syntax) (kids? : Option Syntax) : Syntax :=
  let info := stx.getHeadInfo; let aNode := Syntax.node info nullKind attrs
  let tail := match kids? with | none => stx.getArg 3 | some kn => setStxArg (stx.getArg 3) 1 kn
  Syntax.node info stx.getKind #[stx.getArg 0, stx.getArg 1, aNode, tail]

inductive ClassifiedCompProp where
  | bindProp (name : Name) (valTerm setTerm : Term)
  | eventProp (arm : OutArm)
  | dataProp (name : Name) (valTerm : Term)

def classifyCompPropPure (evSigs : Array CompEventSig) (nm : String) (v : Term) : PureQuotM ClassifiedCompProp := do
  if let some (bStr, v1, v2) ← unpackBindProp nm v then return .bindProp (Name.mkSimple bStr) v1 v2
  else if let some sig := evSigs.find? (·.name.toString == nm) then return .eventProp (.mk sig.name sig.arity v)
  else return .dataProp (Name.mkSimple nm) v

@[noinline] def mkOutMatchTermPure (baseName : Name) (totalCtors : Nat) (arms : Array OutArm) (outVar : Ident) : PureQuotM Term := do
  let mut alts ← Lang.mapPQ arms fun arm => do
    let patTerms : Array Term := (Array.range arm.arity).map fun i => ⟨(mkIdent (Name.mkSimple s!"_a{i}")).raw⟩
    `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (baseName ++ `Out ++ arm.ctor)) $patTerms* => some ($(← Qed.Lang.mkAppTermsPure arm.handler patTerms)))
  if arms.size < totalCtors then alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
  `(match $outVar:ident with $[$alts:matchAlt]*)

def mkPassSt (info : SourceInfo) : Syntax := Syntax.node info ``qedStmtPass #[Syntax.atom info "pass"]
def packSuite (refStx : Syntax) (stmts : Array Syntax) : Syntax :=
  let i := SourceInfo.fromRef refStx; Syntax.node i `Qed.Lang.suite #[Syntax.node i nullKind (if stmts.isEmpty then #[mkPassSt i] else stmts)]

inductive ViewBinderFrame where
  | forIter (pat scrut : Syntax) (names : Array Name)
  | ifLet (pat scrut : Syntax) (names : Array Name)
  | matchArm (scruts : Array Syntax) (allArmPats : Array (Array (Array Syntax))) (activeIdx : Nat) (names : Array Name)
  | letBind (binder : Syntax) (ty? : Option Syntax) (val : Syntax) (names : Array Name)
  | awaitAs (ofStx : Syntax) (asId : Ident)
  | awaitErr (errId : Ident)
  | lamInCall (callStx : Syntax) (argIdx : Nat) (params : Array (Syntax × Option Syntax)) (names : Array Name)
  | lamBind (params : Array (Syntax × Option Syntax)) (names : Array Name)

def ViewBinderFrame.boundNames : ViewBinderFrame → Array Name
  | .forIter _ _ ns | .ifLet _ _ ns | .matchArm _ _ _ ns | .letBind _ _ _ ns | .lamInCall _ _ _ ns | .lamBind _ ns => ns
  | .awaitAs _ id | .awaitErr id => #[id.getId.eraseMacroScopes]

def pendingCapTyName : Name := `_qed_pending_cap_ty

def extractLamParamList (lamStx : Syntax) : Array (Syntax × Option Syntax) :=
  match lamStx.getKind with
  | `Qed.Jsx.jsxLamMany | ``qedLamN =>
      (lamStx.getArg 1).getSepArgs.map fun p => (p.getArg 0, if (p.getArg 1).getNumArgs == 2 then some ((p.getArg 1).getArg 1) else none)
  | `Qed.Jsx.jsxLamOne | ``qedLam1 => #[(lamStx.getArg 0, none)]
  | _ => #[]

def extractJsxLamParams (optNode : Syntax) : Array (Syntax × Option Syntax) :=
  if optNode.getNumArgs == 0 then #[] else extractLamParamList (optNode.getArg 0)

def stripExprLam (e : Syntax) : Array (Syntax × Option Syntax) × Syntax :=
  let u := unwrapParens1 e
  if u.getKind == ``qedLam1 then (extractLamParamList u, u.getArg 2)
  else if u.getKind == ``qedLamN then (extractLamParamList u, u.getArg 4)
  else (#[], u)

partial def exprToHandlerStmts (e : Syntax) : Array Syntax :=
  let u := unwrapParens1 e; let i := SourceInfo.fromRef u
  match u.getKind with
  | ``qedExprLet =>
      #[Syntax.node i ``qedStmtLet #[u.getArg 0, u.getArg 1, u.getArg 2, u.getArg 3, u.getArg 4, Syntax.node i nullKind #[]]] ++ exprToHandlerStmts (u.getArg 6)
  | ``qedExprIf =>
      let elifs' := (u.getArg 4).getArgs.map fun el =>
        Syntax.node (SourceInfo.fromRef el) `Qed.Lang.elifClause #[el.getArg 0, el.getArg 1, el.getArg 2, packSuite el (exprToHandlerStmts (el.getArg 3))]
      let optE := u.getArg 5
      let optE' := if optE.getNumArgs == 3 then Syntax.node i nullKind #[optE.getArg 0, optE.getArg 1, packSuite u (exprToHandlerStmts (optE.getArg 2))] else optE
      #[Syntax.node i ``qedStmtIf #[u.getArg 0, u.getArg 1, u.getArg 2, packSuite u (exprToHandlerStmts (u.getArg 3)), Syntax.node i nullKind elifs', optE']]
  | ``qedExprMatch =>
      let cases' := (u.getArg 3).getArgs.map fun c =>
        Syntax.node (SourceInfo.fromRef c) ``qedStmtCase #[c.getArg 0, c.getArg 1, c.getArg 2, packSuite c (exprToHandlerStmts (c.getArg 3))]
      #[Syntax.node i ``qedStmtMatch #[u.getArg 0, u.getArg 1, u.getArg 2, Syntax.node i nullKind cases']]
  | ``qedExprFor =>
      match patToLetBinder? true (u.getArg 1) with
      | some b => #[Syntax.node i ``qedStmtFor #[u.getArg 0, b, u.getArg 2, u.getArg 3, u.getArg 4, packSuite u (exprToHandlerStmts (u.getArg 5))]]
      | none => #[Syntax.node i ``qedStmtExpr #[u]]
  | _ => #[Syntax.node i ``qedStmtExpr #[u]]

end CompElab

initialize do
  Qed.Diag.addBuiltinCat `qedCompClause
  Qed.Diag.addBuiltinLead `qedCompClause ``compClause compClause
  Qed.Diag.addBuiltinCat `qedCompInvAny
  Qed.Diag.addBuiltinLead `qedCompInvAny ``compInvAny compInvAny
  Qed.Diag.addBuiltinLead `command ``componentCmd componentCmd

end Qed

end
