module
public import QedElab.Diag
public import Qed.Notation
public import Qed.Syntax
public import Lean.Parser.Command
public import Lean.Parser.Term
public import Lean.Parser.Tactic

public section

namespace Qed.Lang

/-! ## Shared Proof Helpers (`qedAsProp`, `qedEqProp`, `qedSeqLit%`) -/

open Lean Meta Elab Term in
def elabQedAsProp : TermElab := fun stx _ => do
  let e ← instantiateMVars (← elabTerm (stx.getArg 1) none); let ty ← whnf (← inferType e)
  if ty.isProp then return e else if ty.isConstOf ``Bool then mkEq e (mkConst ``Bool.true) else ensureHasType (mkSort Level.zero) e

open Lean Meta Elab Term in
@[noinline] def elabQedSeqLit : TermElab := fun stx expectedType? => do
  let elems : Array Term := (stx.getArg 1).getSepArgs.map (⟨·⟩)
  if let some expTy := expectedType? then
    tryPostponeIfMVar expTy
    let expTy ← instantiateMVars expTy
    if !expTy.getAppFn.isMVar then
      let expWhnf ← if expTy.isAppOfArity ``List 1 || expTy.isAppOfArity ``Array 1 then pure expTy else withTransparency .reducible (whnf expTy)
      if expWhnf.isAppOfArity ``List 1 then
        return ← elabTerm (← `([$[$elems:term],*])) (some expTy)
      if expWhnf.isAppOfArity ``Array 1 then
        return ← elabTerm (← `(#[$[$elems:term],*])) (some expTy)
  elabTerm (← `($(mkCIdent `Qed.Lang.QedSeqLit.ofList) [$[$elems:term],*])) expectedType?

open Lean Meta Elab Term in
def elabQedEqProp : TermElab := fun stx _ => do
  let (aStx, bStx) : Term × Term := (⟨stx.getArg 1⟩, ⟨stx.getArg 3⟩); let savedMsgs ← Core.getMessageLog; Core.resetMessageLog
  let eqTry? ← try
      let e ← elabTerm (← `(($aStx = $bStx))) (some (mkSort Level.zero)); let newMsgs ← Core.getMessageLog
      if newMsgs.hasErrors then Core.setMessageLog savedMsgs; pure none
      else
        Core.setMessageLog (savedMsgs ++ newMsgs)
        if (← try synthInstance? (← mkAppM ``Decidable #[e]) catch _ => pure none).isSome then pure (some e) else pure none
    catch _ => Core.setMessageLog savedMsgs; pure none
  if let some e := eqTry? then return e
  elabTerm (← `(($aStx == $bStx) = true)) (some (mkSort Level.zero))

open Lean Meta Elab Term in
@[noinline] def elabQedNamedCall : TermElab := fun stx expectedType? => do
  let `(qedNamedCall($calleeStx, [$[$fIds:ident],*], [$[$fVals:term],*])) := stx | throwUnsupportedSyntax
  let isStruct ← do
    let saved ← saveState; let savedLog ← Core.getMessageLog; Core.resetMessageLog
    let res ← try
      let ce ← Term.withoutErrToSorry <| elabTerm calleeStx none
      let ceTy ← whnf (← inferType ce)
      let ceVal ← whnf ce
      let env ← getEnv
      pure (ceTy.isSort && match ceVal.getAppFn.constName? with | some nm => isStructure env nm | none => false)
    catch _ => pure false
    restoreState saved; Core.setMessageLog savedLog
    pure res
  if isStruct then
    elabTerm (← `(({ $[$fIds:ident := $fVals:term],* } : $calleeStx))) expectedType?
  else
    let namedArgs ← (fIds.zip fVals).mapM fun (fid, fv) => `(Lean.Parser.Term.namedArgument| ($fid:ident := $fv))
    let info := SourceInfo.fromRef stx
    elabTerm (Syntax.node info ``Lean.Parser.Term.app #[calleeStx.raw, Syntax.node info nullKind (namedArgs.map (·.raw))]) expectedType?

/-! ## Shared Opaque Parser Wrapper & Unified Python-esque Grammar -/

section OpaqueParser
open Lean Parser
def opaqueP (p : Parser) : Parser := p
end OpaqueParser

section Parsers
open Lean Parser

abbrev pExpr (p : Nat := 0) : Parser := categoryParser `qedExpr p
abbrev pType (p : Nat := 0) : Parser := if p == 0 then withPosition (categoryParser `qedType 0) else categoryParser `qedType p
abbrev pPat  (p : Nat := 0) : Parser := categoryParser `qedPat p
def leadP  (k : Name) (p : Parser) (prec : Nat := maxPrec) : Parser := leadingNode k prec p
def trailP (k : Name) (prec : Nat) (p : Parser) : TrailingParser := trailingNode k prec 0 p
def binOpP (k : Name) (prec rPrec : Nat) (sym : String) : TrailingParser := trailP k prec (symbol sym >> pExpr rPrec)
def binOpsP (k : Name) (prec rPrec : Nat) (opP : Parser) : TrailingParser := trailP k prec (opP >> pExpr rPrec)
def stmtP  (k : Name) (p : Parser) : Parser := leadP k (withPosition p)

/-- Shared DSL parser combinators reused across component, server, db, schema, auth, deploy, and router blocks. -/
@[noinline] def posNode (k : Name) (p : Parser) : Parser := node k (withPosition p)
@[noinline] def kwNode (k kw : Name) (p : Parser) : Parser := node k (withPosition (atomic (identEq kw) >> p))
@[noinline] def indentedBlock (msg : String) (p : Parser) : Parser := ":" >> checkColGt msg >> many1Indent p
def deployEnvName : Parser := identEq `dev <|> identEq `preview <|> identEq `staging <|> identEq `prod
@[noinline] def typedParam (k : Name) : Parser := node k (ident >> ":" >> pType)
def namedInvBody : Parser := atomic (identEq `invariant >> ident >> ":") >> sepBy1 pExpr ","
@[noinline] def reconnectClause (k : Name) : Parser := kwNode k `reconnect pExpr
@[noinline] def topBlockCmd (k : Name) (hdr : Parser) (msg : String) (itemP : Parser) : Parser :=
  opaqueP (node k (optional Command.docComment >> withPosition (atomic (hdr >> ":") >> checkColGt msg >> many1Indent itemP)))
partial def mkRecParser (mk : Parser → Parser) : Parser :=
  let rec fn (c : ParserContext) (s : ParserState) : ParserState := (mk { fn }).fn c s
  { fn }

/-- Non-reserved keyword parser so English keywords never pollute Lean's global token table. -/
def kw (s : String) : Parser := nonReservedSymbol s (includeIdent := true)
def commaSep (p : Parser) : Parser := sepBy p "," (symbol ",") true
def commaSep1 (p : Parser) : Parser := sepBy1 p "," (symbol ",") true
def qedAssignOp : Parser :=
  (symbol "=" >> notFollowedBy (symbol "=") "=") <|>
  symbol "+=" <|> symbol "-=" <|> symbol "*=" <|> symbol "/=" <|> symbol "%=" <|>
  symbol "&=" <|> symbol "|=" <|> symbol "^=" <|> symbol "<<=" <|> symbol ">>="
def qedBinder : Parser := ident <|> symbol "_"
def qedEnvRef : Parser := opaqueP (group ((identEq `secret <|> identEq `env) >> "(" >> strLit >> optional ("," >> strLit) >> ")"))

def qedTypeAtom : Parser := leadP `Qed.Lang.qedTypeAtom ident
def qedTypeLeadP : Parser := opaqueP (
  leadP `Qed.Lang.qedTypeCall  (atomic (((kw "Proto" <|> identEq `Form) >> "(") <|> (identEq `Vector >> checkNoWsBefore "" >> "(")) >> pType >> ")") <|>
  leadP `Qed.Lang.qedTypeDict  (atomic ("{" >> pType >> ":") >> pType >> "}") <|>
  leadP `Qed.Lang.qedTypeParen ("(" >> commaSep1 pType >> ")") <|>
  qedTypeAtom <|> leadP `Qed.Lang.qedTypeNum numLit)
def qedTypeMod   : TrailingParser := opaqueP (trailP `Qed.Lang.qedTypeMod maxPrec (
  node `Qed.Lang.qedTypeModArr (atomic ("[" >> "]")) <|> node `Qed.Lang.qedTypeModOpt (symbol "?") <|> node `Qed.Lang.qedTypeModErr (symbol "!")))
def qedTypeApp   : TrailingParser := opaqueP (trailP `Qed.Lang.qedTypeApp   90 (checkLineEq >> notFollowedBy (atomic (identEq `ok >> "[")) "ok" >> pType 91))
def qedTypeArrow : TrailingParser := opaqueP (trailP `Qed.Lang.qedTypeArrow 25 (symbol "->" >> pType 25))

def qedDurUnit : Parser :=
  identEq `ms <|> identEq `s <|> identEq `sec <|> identEq `m <|> identEq `min <|>
  identEq `h <|> identEq `hr <|> identEq `d <|> identEq `day
def qedDurationLit : Parser := node `Qed.Lang.qedDurationLit (numLit >> checkLineEq >> ident)

abbrev pPatArgsOpt : Parser := optional (checkNoWsBefore "" >> "(" >> commaSep pPat >> ")")
def qedPatWild  : Parser := leadP `Qed.Lang.qedPatWild  (symbol "_")
def qedPatParen : Parser := leadP `Qed.Lang.qedPatParen ("(" >> commaSep pPat >> ")")
def qedPatList  : Parser := leadP `Qed.Lang.qedPatList  ("[" >> commaSep pPat >> "]")
def qedPatDot   : Parser := leadP `Qed.Lang.qedPatDot   (atomic ("." >> checkNoWsBefore "") >> ident >> pPatArgsOpt)
def qedPatIdent : Parser := leadP `Qed.Lang.qedPatIdent (ident >> pPatArgsOpt)
def qedPatLeadP : Parser := opaqueP (
  qedPatWild <|> leadP `Qed.Lang.qedPatDur (atomic (numLit >> checkNoWsBefore "" >> qedDurUnit)) <|>
  leadP `Qed.Lang.qedPatNum numLit <|> leadP `Qed.Lang.qedPatStr strLit <|> leadP `Qed.Lang.qedPatChar charLit <|>
  qedPatParen <|> qedPatList <|> qedPatDot <|> qedPatIdent)
def qedPatCons : TrailingParser := opaqueP (trailP `Qed.Lang.qedPatCons 67 (symbol "::" >> pPat 67))

def isPatVarName (vn : Name) : Bool :=
  let s := vn.toString; vn.isAtomic && !["_", "none", "true", "false"].contains s && !s.front.isUpper
def patVarIdent? (p : Syntax) : Option Ident :=
  if p.isIdent then some ⟨p⟩
  else if p.getKind == ``qedPatIdent && (p.getArg 1).getNumArgs == 0 && isPatVarName (p.getArg 0).getId.eraseMacroScopes then some ⟨p.getArg 0⟩
  else none
partial def isIrrefutableLetPat (p : Syntax) : Bool :=
  (patVarIdent? p).isSome || p.getKind == ``qedPatWild || p.isAtom ||
  (p.getKind == ``qedPatParen && !(p.getArg 1).getSepArgs.isEmpty && (p.getArg 1).getSepArgs.all isIrrefutableLetPat)
def qedLetBinder : Parser := withFn (fun fn c s =>
  let s := fn c s; if s.hasError || isIrrefutableLetPat s.stxStack.back then s else s.mkError "identifier, `_`, or tuple pattern") pPat

def qedCallArgNamed : Parser := node `Qed.Lang.qedCallArgNamed (atomic (rawIdent >> "=" >> notFollowedBy (symbol "=") "=") >> pExpr)
def qedCallArgPos   : Parser := node `Qed.Lang.qedCallArgPos pExpr
def qedCallArgP : Parser := opaqueP (qedCallArgNamed <|> qedCallArgPos)

def qedCasePats : Parser := sepBy1 (node `Qed.Lang.qedPatAlt (sepBy1 pPat ",")) "|"

def notReservedExprKw : Parser := notFollowedBy (
  kw "and" <|> kw "or" <|> kw "not" <|> kw "is" <|> kw "pass" <|> kw "break" <|> kw "continue" <|> kw "elif" <|> kw "case" <|> kw "catch" <|> kw "atomic" <|>
  symbol "in" <|> symbol "if" <|> symbol "else" <|> symbol "match" <|> symbol "for" <|> symbol "return" <|> symbol "let") "expression"

def qedRawTerm     : Parser := leadP `Qed.Lang.qedRawTerm     ("qedRaw%(" >> termParser >> ")")
def qedSqlIdentLit : Parser := leadP `Qed.Lang.qedSqlIdentLit (atomic (symbol "sql!" >> checkNoWsBefore "") >> strLit)
def qedLitDur      : Parser := leadP `Qed.Lang.qedLitDur      (atomic (numLit >> checkNoWsBefore "" >> qedDurUnit))
def qedLitNum      : Parser := leadP `Qed.Lang.qedLitNum      numLit
def qedLitStr      : Parser := leadP `Qed.Lang.qedLitStr      strLit
def qedFStr        : Parser := leading_parser:maxPrec atomic (kw "f" >> checkNoWsBefore "") >> interpolatedStr (categoryParser `qedExpr 0)
def qedArrLit      : Parser := leadP `Qed.Lang.qedArrLit      ("[" >> commaSep pExpr >> "]")
def qedRecField : Parser := node `Qed.Lang.recField (atomic (ident >> qedAssignOp) >> pExpr)
def qedBrace : Parser := leadP `Qed.Lang.qedBrace ("{" >> optional (
  node `Qed.Lang.braceRecFields (commaSep1 qedRecField) <|>
  node `Qed.Lang.braceExprLead (pExpr >> (
    node `Qed.Lang.braceDictTail (":" >> pExpr >> many ("," >> node `Qed.Lang.dictEntry (pExpr >> ":" >> pExpr)) >> optional ",") <|>
    node `Qed.Lang.braceWithTail (symbol "with" >> commaSep qedRecField)))) >> "}")
def qedFieldSetter : Parser := leadP `Qed.Lang.qedFieldSetter (atomic ("(" >> ident >> "=" >> symbol "_" >> ")"))
def qedParen : Parser := leadP `Qed.Lang.qedParen ("(" >> optional (pExpr >> optional (
  node `Qed.Lang.qedParenAscrTail (":" >> pType) <|> node `Qed.Lang.qedParenTupleTail ("," >> commaSep pExpr))) >> ")")
def qedPlaceholder : Parser := leadP `Qed.Lang.qedPlaceholder (symbol "_")
def qedDotIdent    : Parser := leadP `Qed.Lang.qedDotIdent    (atomic ("." >> checkNoWsBefore "") >> ident)
def qedIdent       : Parser := leadP `Qed.Lang.qedIdent       (notReservedExprKw >> ident)
def qedExprAtomP : Parser := opaqueP (
  qedRawTerm <|> qedSqlIdentLit <|> leadP `Qed.Lang.qedLitSci scientificLit <|> qedLitDur <|> qedLitNum <|> qedLitStr <|> leadP `Qed.Lang.qedLitChar charLit <|> qedArrLit <|>
  qedBrace <|> qedFieldSetter <|> qedParen <|> qedPlaceholder <|> qedDotIdent <|> qedIdent)

def qedCall   : TrailingParser := opaqueP (trailP `Qed.Lang.qedCall   90 (checkNoWsBefore "" >> "(" >> commaSep qedCallArgP >> ")"))
def qedIndex  : TrailingParser := opaqueP (trailP `Qed.Lang.qedIndex  90 (checkNoWsBefore "" >> "[" >> pExpr >> "]" >> optional (atomic (checkNoWsBefore "" >> symbol "?"))))
def checkTailHasNewline : Parser := { fn := fun _ s =>
  let prev := if s.stxStack.size > 0 then s.stxStack.back else .missing
  match prev.getTailInfo with
  | .original _ _ trailing _ => if trailing.contains '\n' then s else s.mkError "newline"
  | _ => s.mkError "newline" }
def qedProj   : TrailingParser := opaqueP (trailP `Qed.Lang.qedProj   90 (
  (checkNoWsBefore "" <|> (checkTailHasNewline >> checkColGt)) >> "." >> checkNoWsBefore "" >> (rawIdent <|> fieldIdx)))
def qedUnwrap : TrailingParser := opaqueP (trailP `Qed.Lang.qedUnwrap 90 (checkNoWsBefore "" >> symbol "?"))

def qedPow      : TrailingParser := opaqueP (binOpP `Qed.Lang.qedPow 85 80 "**")
def qedNeg      : Parser         := opaqueP (leadP `Qed.Lang.qedNeg ("-" >> pExpr 80) 80)
def qedBitNot   : Parser         := opaqueP (leadP `Qed.Lang.qedBitNot ("~" >> pExpr 80) 80)
def qedAwait    : Parser         := opaqueP (leadP `Qed.Lang.qedAwait (atomic (kw "await") >> pExpr 75) 75)
def qedMulOp    : TrailingParser := opaqueP (binOpsP `Qed.Lang.qedMulOp   70 71 (symbol "*" <|> symbol "/" <|> symbol "%"))
def qedAddOp    : TrailingParser := opaqueP (binOpsP `Qed.Lang.qedAddOp   65 66 (symbol "++" <|> symbol "+" <|> symbol "-"))
def qedShiftOp  : TrailingParser := opaqueP (binOpsP `Qed.Lang.qedShiftOp 64 65 (symbol "<<" <|> symbol ">>"))
def qedCons     : TrailingParser := opaqueP (binOpP `Qed.Lang.qedCons 63 63 "::")
def qedBitAnd   : TrailingParser := opaqueP (binOpP `Qed.Lang.qedBitAnd 62 63 "&")
def qedBitXor   : TrailingParser := opaqueP (binOpP `Qed.Lang.qedBitXor 61 62 "^")
def qedBitOr    : TrailingParser := opaqueP (binOpP `Qed.Lang.qedBitOr 60 61 "|")
def qedCoalesce : TrailingParser := opaqueP (binOpP `Qed.Lang.qedCoalesce 57 57 "??")

def qedCmp : TrailingParser := opaqueP (trailP `Qed.Lang.qedCmp 50 (many1 (node `Qed.Lang.cmpLink (
  node `Qed.Lang.cmpOp (symbol "==" <|> symbol "!=" <|> symbol "<=" <|> symbol ">=" <|> symbol "<" <|> symbol ">" <|>
    symbol "in" <|> atomic (kw "not" >> symbol "in") <|> atomic (kw "is" >> kw "not") <|> kw "is") >> pExpr 55))))

def qedNot : Parser         := opaqueP (leadP  `Qed.Lang.qedNot (atomic (kw "not") >> pExpr 40) 40)
def qedAnd : TrailingParser := opaqueP (trailP `Qed.Lang.qedAnd 35 (atomic (kw "and") >> pExpr 35))
def qedOr  : TrailingParser := opaqueP (trailP `Qed.Lang.qedOr  30 (atomic (kw "or")  >> pExpr 30))
def qedImp : TrailingParser := opaqueP (binOpP `Qed.Lang.qedImp 25 25 "->")
def qedTernary : TrailingParser := opaqueP (trailP `Qed.Lang.qedTernary 20 (atomic (checkColGt >> symbol "if") >> pExpr 21 >> optional (atomic (checkColGt >> symbol "else") >> pExpr 20)))

abbrev qedLam1 : SyntaxNodeKind := `Qed.Lang.qedLam1
abbrev qedLamN : SyntaxNodeKind := `Qed.Lang.qedLamN
def qedLamHead : Parser :=
  node qedLam1 (atomic (qedBinder >> "=>")) <|>
  node qedLamN (atomic ("(" >> commaSep (node `Qed.Lang.lamParam (qedLetBinder >> optional (":" >> pType))) >> ")" >> "=>"))
def qedExprLamP : Parser := opaqueP (withFn (fun _ c s =>
  let iniSz := s.stackSize; let sH := qedLamHead.fn c s
  if sH.hasError then sH else
  let hdr := sH.stxStack.back; let sB := (pExpr 10).fn c sH
  if sB.hasError then sB else (sB.shrinkStack iniSz).pushSyntax (Syntax.node .none hdr.getKind (hdr.getArgs.push sB.stxStack.back))) qedLamHead)

def qedQuantVarList : Parser :=
  atomic (sepBy1 (node `Qed.Lang.qedAllVarTyped (ident >> ":" >> notFollowedBy (kw "all" <|> kw "any") "quantifier" >> pType)) "," >> lookahead (symbol ":")) <|>
  sepBy1 ident ","
abbrev qedQuantIn   : SyntaxNodeKind := `Qed.Lang.qedQuantIn
abbrev qedQuantVars : SyntaxNodeKind := `Qed.Lang.qedQuantVars
private def qedQuantCoreFn : ParserFn := fun c s =>
  let iniSz := s.stackSize; let iniPos := s.pos; let sKw := (kw "all" <|> kw "any").fn c s
  if sKw.hasError then sKw else
  let sIn := (atomic (qedLetBinder >> symbol "in")).fn c sKw
  if !sIn.hasError then let sR := (pExpr 55 >> ":" >> pExpr 15).fn c sIn; if sR.hasError then sR else sR.mkNode qedQuantIn iniSz
  else let sV := (atomic (qedQuantVarList >> ":")).fn c sKw
    if !sV.hasError then let sB := (pExpr 10).fn c sV; if sB.hasError then sB else sB.mkNode qedQuantVars iniSz
    else (s.restore iniSz iniPos).mkError "quantifier"
def qedExprQuantP : Parser := opaqueP (withFn (fun _ => qedQuantCoreFn) (kw "all" <|> kw "any"))

def qedIfCondLet : Parser := node `Qed.Lang.qedIfCondLet (atomic (symbol "let") >> pPat >> "=" >> pExpr)
def qedIfCond    : Parser := qedIfCondLet <|> pExpr
def mkIfChainP (k elifK : Name) (colP bodyP : Parser) (wrapPos : Parser → Parser) (prec : Nat := maxPrec) : Parser :=
  let elifP := node elifK (atomic (colP >> kw "elif") >> qedIfCond >> ":" >> bodyP)
  leadP k (wrapPos (symbol "if" >> qedIfCond >> ":" >> bodyP >> many elifP >> optional (atomic (colP >> symbol "else" >> ":") >> bodyP))) prec
def qedExprLet   : Parser := leadP `Qed.Lang.qedExprLet   (withPosition (symbol "let" >> qedLetBinder >> optional (":" >> pType) >> "=" >> pExpr >> ";" >> pExpr)) 10
def qedExprIf    : Parser := mkIfChainP `Qed.Lang.qedExprIf `Qed.Lang.exprElif checkColGe pExpr withPositionAfterLinebreak 10
def qedExprFor   : Parser := leadP `Qed.Lang.qedExprFor   (withPosition (atomic (symbol "for" >> pPat >> symbol "in") >> pExpr >> ":" >> pExpr)) 10
def qedExprMatch : Parser := leadP `Qed.Lang.qedExprMatch (withPosition (symbol "match" >> sepBy1 pExpr "," >> ":" >> many1 (checkColGt "indented `case` arm" >> node `Qed.Lang.qedExprCase (withPosition (atomic (kw "case") >> qedCasePats >> ":" >> pExpr))))) 10
def qedExprCtrlP : Parser := opaqueP (qedExprLet <|> qedExprIf <|> qedExprFor <|> qedExprMatch)

def qedOptProof : Parser := optional (
  node `Qed.fnProofProve (atomic (checkColGt "indented `prove:` block" >> identEq `prove >> ":") >> checkColGt "indented proof tactics" >> Parser.Tactic.tacticSeq))

def qedInlineOrIndent (msg : String) (itemP : Parser) : Parser :=
  node `Qed.Lang.inlineItems (checkLineEq ("same-line " ++ msg) >> sepBy1 itemP ",") <|>
  node `Qed.Lang.indentItems (checkColGt ("indented " ++ msg) >> many1Indent (node `Qed.Lang.indentRow (sepBy1 itemP ",")))

def extractInlineOrIndent (body : Syntax) : Array Syntax :=
  if body.getKind == `Qed.Lang.inlineItems then (body.getArg 0).getSepArgs
  else if body.getKind == `Qed.Lang.indentItems then (body.getArg 0).getArgs.flatMap fun r => (r.getArg 0).getSepArgs
  else #[]

def durationUnitMs? (u : String) : Option Nat :=
  match u.toLower with
  | "ms" => some 1 | "s" | "sec" => some 1000 | "m" | "min" => some 60000
  | "h" | "hr" => some 3600000 | "d" | "day" => some 86400000 | _ => none

def parseDurationLitMs? (stx : Syntax) : Except String (Nat × String × Nat) :=
  let (n, u) := ((⟨stx.getArg 0⟩ : TSyntax `num).getNat, (stx.getArg 1).getId.eraseMacroScopes.toString)
  match durationUnitMs? u with
  | some mult => .ok (n, u, n * mult)
  | none => .error s!"unknown duration unit `{u}` in `{n}{u}` (expected `ms`, `s`, `m`, `h`, or `d`, e.g. `500ms`, `30s`, `5m`, `2h`, `7d`)"

def parseDurationLitSec? (stx : Syntax) (label : String) : Except String (Nat × String × Nat) := do
  let (n, u, ms) ← parseDurationLitMs? stx
  if ms % 1000 != 0 then .error s!"{label} requires whole seconds (got `{n}{u}`)"
  else .ok (n, u, ms / 1000)

def qedSuiteWithHeader (msg : String) (headerP? : Option Parser := none) (allowInline : Bool := true) : Parser :=
  let stmt := categoryParser `qedStmt 0
  let indentP := checkColGt msg >> withPosition (match headerP? with
    | some hp => many (checkColEq "header" >> hp) >> many1 (checkColEq "statement" >> stmt)
    | none => many1 (checkColEq "aligned statement" >> stmt))
  if allowInline then (if headerP?.isSome then checkLineEq "same-line statement" >> pushNone >> sepBy1 stmt ";" else checkLineEq "same-line statement" >> sepBy1 stmt ";") <|> indentP else indentP

def qedSuite : Parser := node `Qed.Lang.suite (qedSuiteWithHeader "indented block")
def qedForInv : Parser := posNode `Qed.Lang.qedForInv (atomic (kw "invariant" >> notFollowedBy (qedAssignOp <|> (checkNoWsBefore "" >> symbol "(") <|> symbol ".") "invariant") >> sepBy1 pExpr "," >> qedOptProof)
def qedForSuite : Parser := node `Qed.Lang.forSuite (qedSuiteWithHeader "indented block" (some qedForInv))
def qedStmtCase : Parser := posNode `Qed.Lang.qedStmtCase (atomic (kw "case") >> qedCasePats >> ":" >> qedSuite)
def qedLetPredict : Parser :=
  node `Qed.Lang.letPredictBlock (checkColGe >> withPosition (atomic (kw "predict" >> ":") >> qedSuite)) <|>
  node `Qed.Lang.letPredictExpr  (checkColGe >> withPosition (atomic (kw "predict" >> notFollowedBy (symbol ":" <|> qedAssignOp) "predict") >> pExpr))
def qedLetClause : Parser := qedLetPredict <|>
  node `Qed.Lang.letOnConfirm (checkColGe >> withPosition (atomic (kw "onConfirm" >> ":") >> qedSuite)) <|>
  node `Qed.Lang.letRollback  (checkColGe >> withPosition (atomic (kw "rollback" >> optional (checkLineEq >> "(" >> qedBinder >> ")") >> ":") >> qedSuite)) <|>
  node `Qed.Lang.letCatch     (atomic (checkColGe >> kw "catch" >> notFollowedBy qedAssignOp "assignment") >>
    (node `Qed.Lang.catchArms (":" >> many1 (checkColGt "indented `case` arm" >> qedStmtCase)) <|> node `Qed.Lang.catchSingle (qedBinder >> ":" >> qedSuite)))

abbrev qedStmtLetElse : SyntaxNodeKind := `Qed.Lang.qedStmtLetElse
abbrev qedStmtLet     : SyntaxNodeKind := `Qed.Lang.qedStmtLet
private def qedStmtLetCoreFn : ParserFn := fun c s =>
  let iniSz := s.stackSize; let s := (symbol "let" >> pPat >> optional (":" >> pType) >> "=" >> pExpr).fn c s
  if s.hasError then s else
  let (letA, pat, optTy, eqA, rhs) := (s.stxStack.get! iniSz, s.stxStack.get! (iniSz + 1), s.stxStack.get! (iniSz + 2), s.stxStack.get! (iniSz + 3), s.stxStack.get! (iniSz + 4))
  let sElse := if optTy.getNumArgs == 0 then (atomic (checkColGe >> symbol "else")).fn c s else s.mkError ""
  if !sElse.hasError then
    let elseA := sElse.stxStack.back
    let sBody := (node `Qed.Lang.letElseBlock (":" >> qedSuite) <|> node `Qed.Lang.letElseInline (checkLineEq "same-line `else` statement" >> categoryParser `qedStmt 0)).fn c sElse
    if sBody.hasError then sBody else (sBody.shrinkStack iniSz).pushSyntax (Syntax.node .none qedStmtLetElse #[letA, pat, eqA, rhs, elseA, sBody.stxStack.back])
  else if isIrrefutableLetPat pat then
    let sCl := (many qedLetClause).fn c s
    if sCl.hasError then sCl else (sCl.shrinkStack iniSz).pushSyntax (Syntax.node .none qedStmtLet #[letA, pat, optTy, eqA, rhs, sCl.stxStack.back])
  else s.mkError "`else` after refutable pattern in `let`"

abbrev qedStmtExpr : SyntaxNodeKind := `Qed.Lang.qedStmtExpr
private def qedStmtExprLead : Parser :=
  notFollowedBy (symbol "if" <|> symbol "match" <|> symbol "for" <|> symbol "return" <|> symbol "let" <|> kw "atomic" <|> kw "pass" <|> kw "break" <|> kw "continue") "statement" >> pExpr

def qedStmtPass     : Parser := stmtP `Qed.Lang.qedStmtPass     (atomic (kw "pass"))
def qedStmtBreak    : Parser := stmtP `Qed.Lang.qedStmtBreak    (atomic (kw "break"))
def qedStmtContinue : Parser := stmtP `Qed.Lang.qedStmtContinue (atomic (kw "continue"))
def qedStmtReturn   : Parser := stmtP `Qed.Lang.qedStmtReturn   (symbol "return" >> optional ((checkLineEq <|> checkColGt) >> pExpr))
def qedStmtAtomic   : Parser := stmtP `Qed.Lang.qedStmtAtomic   (atomic (kw "atomic" >> ":") >> qedSuite)
def qedStmtLetMut   : Parser := stmtP `Qed.Lang.qedStmtLetMut   (atomic (symbol "let" >> kw "mut" >> ident) >> optional (":" >> pType) >> "=" >> pExpr)
def qedStmtLetP     : Parser := withPosition (withFn (fun _ => qedStmtLetCoreFn) (symbol "let"))
def qedStmtIf       : Parser := mkIfChainP `Qed.Lang.qedStmtIf `Qed.Lang.elifClause (checkLineEq <|> checkColEq) qedSuite withPosition
def qedStmtMatch    : Parser := stmtP `Qed.Lang.qedStmtMatch    (symbol "match" >> sepBy1 pExpr "," >> ":" >> many1 (checkColGt "indented `case` arm" >> qedStmtCase))
def qedStmtFor      : Parser := stmtP `Qed.Lang.qedStmtFor      (atomic (symbol "for" >> pPat >> symbol "in") >> pExpr >> ":" >> qedForSuite)
def qedStmtAssign   : Parser := stmtP `Qed.Lang.qedStmtAssign   (atomic (pExpr 90 >> qedAssignOp) >> pExpr >> optional qedLetPredict)
def qedStmtExprP    : Parser := withPosition (withFn (fun _ c s =>
  let iniSz := s.stackSize; let s := qedStmtExprLead.fn c s
  if s.hasError then s else
  let expr := s.stxStack.back
  if expr.getKind != ``qedAwait then (s.shrinkStack iniSz).pushSyntax (Syntax.node .none qedStmtExpr #[expr])
  else
    let sCl := (many qedLetClause).fn c s
    if sCl.hasError then sCl else
    let clauses := sCl.stxStack.back
    if clauses.getNumArgs == 0 then (sCl.shrinkStack iniSz).pushSyntax (Syntax.node .none qedStmtExpr #[expr])
    else let info := SourceInfo.fromRef expr
         (sCl.shrinkStack iniSz).pushSyntax (Syntax.node .none qedStmtLet #[Syntax.atom info "let", Syntax.atom info "_", Syntax.node .none nullKind #[], Syntax.atom info "=", expr, clauses])) qedStmtExprLead)
def qedStmtP : Parser := opaqueP (
  qedStmtPass <|> qedStmtBreak <|> qedStmtContinue <|> qedStmtReturn <|> qedStmtAtomic <|>
  qedStmtLetMut <|> qedStmtLetP <|> qedStmtIf <|>
  qedStmtMatch <|> qedStmtFor <|> qedStmtAssign <|> qedStmtExprP)

end Parsers

/-! ## Zero-Branch Quotation Monad (`PureQuotM`), Shared Loop Combinators & Unified AST Helpers -/

open Lean

structure PureQuotCtx where
  ref            : Syntax
  currMacroScope : MacroScope
  mainModule     : Name

abbrev PureQuotM := ReaderT PureQuotCtx Id

instance : MonadRef PureQuotM where
  getRef := return (← read).ref
  withRef ref k := withReader (fun c => { c with ref }) k

instance : MonadQuotation PureQuotM where
  getCurrMacroScope := return (← read).currMacroScope
  getContext := return (← read).mainModule
  withFreshMacroScope k := withReader (fun c => { c with currMacroScope := c.currMacroScope + 1 }) k

@[inline] def PureQuotCtx.runPure {α : Type} (ctx : PureQuotCtx) (k : PureQuotM α) : α := k.run ctx
@[inline] def PureQuotCtx.runPureAt {α : Type} (ctx : PureQuotCtx) (ref : Syntax) (k : PureQuotM α) : α := k.run { ctx with ref }
@[noinline, nospecialize] def runPureQuot {m : Type → Type} [Monad m] [MonadQuotation m] {α : Type} (k : PureQuotM α) : m α := do
  return k.run { ref := ← getRef, currMacroScope := ← getCurrMacroScope, mainModule := ← MonadQuotation.getContext }
@[noinline, nospecialize] def getPureQuotCtx {m : Type → Type} [Monad m] [MonadQuotation m] : m PureQuotCtx := runPureQuot read

@[noinline] protected def runPQ {α : Type} (k : PureQuotM α) : Elab.Command.CommandElabM α := do
  return k.run { ref := ← getRef, currMacroScope := ← getCurrMacroScope, mainModule := ← MonadQuotation.getContext }
@[noinline] def runPQTactic {α : Type} (k : PureQuotM α) : Elab.Tactic.TacticM α := do
  return k.run { ref := ← getRef, currMacroScope := ← getCurrMacroScope, mainModule := ← MonadQuotation.getContext }
@[noinline] def runPQMacro {α : Type} (k : PureQuotM α) : MacroM α := do
  return k.run { ref := ← getRef, currMacroScope := ← getCurrMacroScope, mainModule := ← MonadQuotation.getContext }
@[noinline] def getPureQuotCtxCmd : Elab.Command.CommandElabM PureQuotCtx := Lang.runPQ read
@[noinline] def getPureQuotCtxMacro : MacroM PureQuotCtx := runPQMacro read
@[noinline] protected def foldlPQ {α β : Type} (xs : Array α) (init : β) (f : β → α → PureQuotM β) : PureQuotM β :=
  let rec go : Nat → β → PureQuotM β | 0, acc => pure acc | r + 1, acc => do let i := xs.size - (r + 1); if h : i < xs.size then go r (← f acc xs[i]) else pure acc
  go xs.size init
@[noinline] protected def foldrPQ {α β : Type} (xs : Array α) (init : β) (f : α → β → PureQuotM β) : PureQuotM β :=
  let rec go : Nat → β → PureQuotM β | 0, acc => pure acc | j + 1, acc => do if h : j < xs.size then go j (← f xs[j] acc) else pure acc
  go xs.size init
@[noinline] protected def mapPQ {α β : Type} (xs : Array α) (f : α → PureQuotM β) : PureQuotM (Array β) :=
  Lang.foldlPQ xs (Array.mkEmpty xs.size) fun acc x => return acc.push (← f x)
@[noinline] protected def mapIdxPQ {α β : Type} (xs : Array α) (f : α → Nat → PureQuotM β) : PureQuotM (Array β) :=
  let rec go : Nat → Array β → PureQuotM (Array β) | 0, acc => pure acc | r + 1, acc => do let i := xs.size - (r + 1); if h : i < xs.size then go r (acc.push (← f xs[i] i)) else pure acc
  go xs.size (Array.mkEmpty xs.size)
@[noinline] protected def foldlCmd {α β : Type} (xs : Array α) (init : β) (f : β → α → Elab.Command.CommandElabM β) : Elab.Command.CommandElabM β :=
  let rec go : Nat → β → Elab.Command.CommandElabM β | 0, acc => pure acc | r + 1, acc => do let i := xs.size - (r + 1); if h : i < xs.size then go r (← f acc xs[i]) else pure acc
  go xs.size init
@[noinline] protected def mapCmd {α β : Type} (xs : Array α) (f : α → Elab.Command.CommandElabM β) : Elab.Command.CommandElabM (Array β) :=
  Lang.foldlCmd xs (Array.mkEmpty xs.size) fun acc x => return acc.push (← f x)
@[noinline] protected def elabPureCmd (k : PureQuotM (TSyntax `command)) (what : String := "generated Qed declaration") (ref? : Option Syntax := none) : Elab.Command.CommandElabM Unit :=
  Elab.withEnableInfoTree false do
    let ref ← match ref? with | some r => pure r | none => getRef
    let cmd ← withRef ref (Lang.runPQ k)
    Qed.Diag.elabCmdWithContext ref what cmd
@[noinline] protected def elabPureCmds (k : PureQuotM (Array (TSyntax `command))) (what : String := "generated Qed declaration") (ref? : Option Syntax := none) : Elab.Command.CommandElabM Unit :=
  Elab.withEnableInfoTree false do
    let ref ← match ref? with | some r => pure r | none => getRef
    let cmds ← withRef ref (Lang.runPQ k)
    Lang.foldlCmd cmds () fun _ c => Qed.Diag.elabCmdWithContext ref what c
@[noinline] protected def noUnusedVarsPure (cmd : TSyntax `command) : PureQuotM (TSyntax `command) := `(command| set_option linter.unusedVariables false in $cmd)
@[noinline] protected def mkMarkerThmPure (id : Ident) : PureQuotM (TSyntax `command) := `(command| theorem $id : True := True.intro)
@[noinline] protected def mkStrArrDefPure (id : Ident) (xs : Array String) : PureQuotM (TSyntax `command) := do
  let lits : Array Term := xs.map (Syntax.mkStrLit ·); `(command| @[noinline] def $id : Array String := #[$[$lits],*])

@[noinline] def foldlIdxExcept {ε α β : Type} (xs : Array α) (init : β) (f : β → α → Nat → Except ε β) : Except ε β :=
  let rec go : Nat → β → Except ε β
    | 0, acc => .ok acc
    | r + 1, acc => let i := xs.size - (r + 1); if h : i < xs.size then match f acc xs[i] i with | .ok b => go r b | .error e => .error e else .ok acc
  go xs.size init
@[noinline] def mapExcept {ε α β : Type} (xs : Array α) (f : α → Except ε β) : Except ε (Array β) :=
  foldlIdxExcept xs (Array.mkEmpty xs.size) fun acc x _ => match f x with | .ok b => .ok (acc.push b) | .error e => .error e
@[noinline, nospecialize] def mapArrM {m : Type → Type} [Monad m] {α β : Type} (xs : Array α) (f : α → m β) : m (Array β) :=
  let rec go : Nat → Array β → m (Array β)
    | 0, acc => pure acc
    | r + 1, acc => do let i := xs.size - (r + 1); if h : i < xs.size then go r (acc.push (← f xs[i])) else pure acc
  go xs.size (Array.mkEmpty xs.size)
@[noinline, nospecialize] def liftPureErr {m : Type → Type} [Monad m] [MonadError m] {α : Type} : Except (Syntax × String) α → m α
  | .ok v => pure v | .error (ref, msg) => throwErrorAt ref msg
@[noinline] def runPureErrMacro {α : Type} (k : PureQuotCtx → Except (Syntax × String) α) : MacroM α := do
  match k (← getPureQuotCtxMacro) with | .ok v => pure v | .error (ref, msg) => Macro.throwErrorAt ref msg

def qValId     : Ident := mkCIdent `Qed.Lang.QedVal.val
def qMemId       : Ident := mkCIdent `Qed.Lang.QedMem.mem
def qMemPropId   : Ident := mkCIdent `Qed.Lang.QedMemProp.memProp
def qInListId    : Ident := mkCIdent `Qed.Lang.qedInList
def qInListPrId  : Ident := mkCIdent `Qed.Lang.qedInListProp
def qRange1Id  : Ident := mkCIdent `Qed.QedRange.mk1
def qRange2Id  : Ident := mkCIdent `Qed.QedRange.mk2
def qRange3Id  : Ident := mkCIdent `Qed.QedRange.mk3
def qCoalId    : Ident := mkCIdent `Qed.QedCoalesce.toOption

def pushUnique {α : Type} [BEq α] (xs : Array α) (x : α) : Array α := if xs.contains x then xs else xs.push x
partial def stxAny (p : Syntax → Bool) (stx : Syntax) : Bool := p stx || stx.getArgs.any (stxAny p)

def splitCallArgsPure (callName : String) (rawArgs : Array Syntax) (validKeys : Option (List String) := none)
    (errRef : Syntax := Syntax.missing) : Except (Syntax × String) (Array Syntax × Array (String × Syntax)) :=
  foldlIdxExcept rawArgs (#[], #[]) fun (posArgs, namedArgs) a _ =>
    let k := a.getKind
    if k == ``qedCallArgPos then .ok (posArgs.push (a.getArg 0), namedArgs)
    else if k == ``qedCallArgNamed then
      let key := (a.getArg 0).getId.eraseMacroScopes.toString
      match validKeys with
      | some allowed =>
          if allowed.contains key then .ok (posArgs, namedArgs.push (key, a.getArg 2))
          else .error (if errRef.isMissing then a else errRef, s!"unknown argument `{key}` in `{callName}(...)`{Qed.Diag.didYouMean key allowed} (supported: {String.intercalate ", " allowed})")
      | none => .ok (posArgs, namedArgs.push (key, a.getArg 2))
    else .error (a, s!"unexpected argument in `{callName}(...)`")

@[noinline, nospecialize] def splitCallArgs {m : Type → Type} [Monad m] [MonadError m] (callName : String) (rawArgs : Array Syntax)
    (validKeys : Option (List String) := none) (errRef : Syntax := Syntax.missing) : m (Array Syntax × Array (String × Syntax)) :=
  liftPureErr (splitCallArgsPure callName rawArgs validKeys errRef)

structure ParsedEnvRef where mk :: (isSecret : Bool) (envKey : String) (default? : Option String) deriving Inhabited, Repr

@[noinline, nospecialize] def parseQedEnvRef {m : Type → Type} [Monad m] [MonadError m] (ctxDesc : String) (stx : Syntax) : m ParsedEnvRef := do
  let isSecret := (stx.getArg 0).getId.eraseMacroScopes == `secret
  let envKey := (⟨stx.getArg 2⟩ : TSyntax `str).getString
  if envKey.isEmpty then throwErrorAt stx s!"environment variable name in {ctxDesc} must not be empty"
  let defOpt := stx.getArg 3
  let def? := if defOpt.getNumArgs == 2 then some (⟨defOpt.getArg 1⟩ : TSyntax `str).getString else none
  if isSecret && def?.isSome then
    throwErrorAt stx s!"`secret(\"{envKey}\")` in {ctxDesc} takes strictly one argument; fallback defaults are forbidden on secrets (use `env(\"{envKey}\", \"...\")` for non-secret config with a default)"
  if !isSecret && def?.isNone then
    throwErrorAt stx s!"`env(\"{envKey}\", ...)` in {ctxDesc} requires a default value as its second argument; use `secret(\"{envKey}\")` for required credentials or `env(\"{envKey}\", \"default\")` for config"
  return .mk isSecret envKey def?

partial def suiteStmts (stx : Syntax) : Array Syntax :=
  if stx.getKind == `Qed.Lang.forSuite then
    let body := if stx.getNumArgs == 2 then stx.getArg 1 else stx.getArg 0
    if body.getKind == nullKind then body.getArgs.filter (!·.isAtom) else #[body]
  else let body := if stx.getKind == `Qed.Lang.suite then stx.getArg 0 else stx; if body.getKind == nullKind then body.getArgs.filter (!·.isAtom) else #[body]
def forSuiteInvs (stx : Syntax) : Array Syntax :=
  if stx.getKind == `Qed.Lang.forSuite && stx.getNumArgs == 2 then (stx.getArg 0).getArgs else #[]
def parseOptTacSeq (optNode : Syntax) : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
  if optNode.getNumArgs == 1 then
    let i := optNode.getArg 0; if i.getKind == `Qed.fnProofProve then some ⟨i.getArg 2⟩ else none
  else none
def unwrapParenElems? (stx : Syntax) : Option (Array Syntax) :=
  if stx.getKind != ``qedParen then none else
  let inner := stx.getArg 1
  if inner.getNumArgs == 0 then some #[] else
  let optTail := inner.getArg 1
  if optTail.getNumArgs == 0 then some #[inner.getArg 0]
  else if (optTail.getArg 0).getKind == `Qed.Lang.qedParenTupleTail then some (#[inner.getArg 0] ++ ((optTail.getArg 0).getArg 1).getSepArgs) else none
def matchParenAscr? (stx : Syntax) : Option (Syntax × Syntax) :=
  if stx.getKind == ``qedParen && (stx.getArg 1).getNumArgs == 2 && ((stx.getArg 1).getArg 1).getNumArgs == 1 && (((stx.getArg 1).getArg 1).getArg 0).getKind == `Qed.Lang.qedParenAscrTail then
    some ((stx.getArg 1).getArg 0, (((stx.getArg 1).getArg 1).getArg 0).getArg 1) else none
def mkQedParen1 (info : SourceInfo) (inner : Syntax) : Syntax :=
  Syntax.node info ``qedParen #[Syntax.atom info "(", Syntax.node info nullKind #[inner, Syntax.node info nullKind #[]], Syntax.atom info ")"]
partial def unwrapParens1 (stx : Syntax) : Syntax :=
  match unwrapParenElems? stx with | some #[e] => unwrapParens1 e | _ => stx
def matchBraceDict? (stx : Syntax) : Option (Array (Syntax × Syntax)) :=
  if stx.getKind == ``qedBrace && (stx.getArg 1).getNumArgs == 1 && ((stx.getArg 1).getArg 0).getKind == `Qed.Lang.braceExprLead then
    let lead := (stx.getArg 1).getArg 0; let tail := lead.getArg 1
    if tail.getKind == `Qed.Lang.braceDictTail then
      some (#[(lead.getArg 0, tail.getArg 1)] ++ (tail.getArg 2).getArgs.map fun r => let e := r.getArg 1; (e.getArg 0, e.getArg 2)) else none
  else none
def matchBraceRec? (stx : Syntax) : Option (Option Syntax × Array Syntax) :=
  if stx.getKind != ``qedBrace then none else
  let optBody := stx.getArg 1
  if optBody.getNumArgs == 0 then some (none, #[]) else
  let body := optBody.getArg 0
  if body.getKind == `Qed.Lang.braceRecFields then some (none, (body.getArg 0).getSepArgs)
  else if body.getKind == `Qed.Lang.braceExprLead && (body.getArg 1).getKind == `Qed.Lang.braceWithTail then some (some (body.getArg 0), ((body.getArg 1).getArg 1).getSepArgs) else none
def isQuantAll (stx : Syntax) : Bool := (stx.getArg 0).getAtomVal == "all"
def isAnyInNode (stx : Syntax) : Bool := stx.getKind == qedQuantIn && (stx.getArg 0).getAtomVal == "any"
def matchAnyIn? (stx : Syntax) : Option (Option Ident × Syntax × Syntax) :=
  if isAnyInNode stx then some (patVarIdent? (stx.getArg 1), unwrapParens1 (stx.getArg 3), stx.getArg 5) else none
def matchIfCondLet? (condNode : Syntax) : Option (Syntax × Syntax) :=
  if condNode.getKind == ``qedIfCondLet then some (condNode.getArg 1, condNode.getArg 3) else none
def parseDurationExprMs? (stx : Syntax) : Option (Nat × String × Nat) :=
  let u := unwrapParens1 stx
  if u.getKind == ``qedLitDur then (parseDurationLitMs? u).toOption else none
def parseDurationExprSec? (stx : Syntax) (label : String) : Except String (Option Nat) :=
  let u := unwrapParens1 stx
  if u.getKind == ``qedLitDur then (parseDurationLitSec? u label).map (some ·.2.2) else .ok none
partial def extractDottedChain? (stx : Syntax) : Option (List String) :=
  let u := unwrapParens1 stx
  if u.getKind == ``qedIdent then some ((u.getArg 0).getId.eraseMacroScopes.components.map (·.toString))
  else if u.getKind == ``qedProj && (u.getArg 2).isIdent then (extractDottedChain? (u.getArg 0)).map (· ++ [(u.getArg 2).getId.eraseMacroScopes.toString]) else none
partial def splitAndStx (stx : Syntax) : Array Syntax :=
  let u := unwrapParens1 stx; if u.getKind == ``qedAnd then splitAndStx (u.getArg 0) ++ splitAndStx (u.getArg 2) else #[u]

partial def collectQedPatIds (stx : Syntax) : Array Name :=
  if stx.isIdent then #[stx.getId.eraseMacroScopes]
  else let k := stx.getKind
  if k == ``qedPatIdent then
    if (stx.getArg 1).getNumArgs == 3 then ((stx.getArg 1).getArg 1).getSepArgs.flatMap collectQedPatIds
    else let vn := (stx.getArg 0).getId.eraseMacroScopes; if isPatVarName vn then #[vn] else #[]
  else if k == ``qedPatDot && (stx.getArg 2).getNumArgs == 3 then ((stx.getArg 2).getArg 1).getSepArgs.flatMap collectQedPatIds
  else if k == ``qedPatParen || k == ``qedPatList then (stx.getArg 1).getSepArgs.flatMap collectQedPatIds
  else if k == ``qedPatCons then collectQedPatIds (stx.getArg 0) ++ collectQedPatIds (stx.getArg 2) else #[]

def ifCondIds (condNode : Syntax) : Array Name :=
  match matchIfCondLet? condNode with | some (pat, _) => collectQedPatIds pat | none => #[]

def extractCasePatAlts (patsNode : Syntax) : Array (Array Syntax) :=
  let items := patsNode.getSepArgs
  if items.any (·.getKind == `Qed.Lang.qedPatAlt) then items.map fun alt => if alt.getKind == `Qed.Lang.qedPatAlt then (alt.getArg 0).getSepArgs else #[alt] else #[items]

def collectCasePatIds (altStxs : Array (Array Syntax)) : Array Name := altStxs.foldl (init := #[]) fun acc ps => acc ++ ps.flatMap collectQedPatIds

@[noinline] def mkMatchAltFromAlts (altPatTerms : Array (Array Term)) (rhs : Term) : PureQuotM (TSyntax ``Lean.Parser.Term.matchAltExpr) := do
  if h : altPatTerms.size = 1 then
    let ps := altPatTerms[0]; `(Lean.Parser.Term.matchAltExpr| | $[$ps:term],* => $rhs)
  else
    let groups ← Lang.mapPQ altPatTerms fun ps => do return ((← `(Lean.Parser.Term.matchAltExpr| | $[$ps:term],* => $rhs)).raw.getArg 1).getArg 0
    let sepArgs := groups.foldl (init := #[]) fun acc g => (if acc.isEmpty then acc else acc.push (Syntax.atom .none "|")).push g
    return ⟨(← `(Lean.Parser.Term.matchAltExpr| | _ => $rhs)).raw.setArg 1 (Syntax.node .none nullKind sepArgs)⟩

def qedAllVarIdent (s : Syntax) : Ident := if s.getKind == `Qed.Lang.qedAllVarTyped then ⟨s.getArg 0⟩ else ⟨s⟩

partial def stxMentionsVar (v : String) (stx : Syntax) : Bool :=
  let k := stx.getKind; let isB (b : Syntax) := b.isIdent && b.getId.eraseMacroScopes.toString == v
  if k == ``qedIdent then match (stx.getArg 0).getId.eraseMacroScopes.components with | root :: _ => root.toString == v | [] => false
  else if k == ``qedLam1 then !isB (stx.getArg 0) && stxMentionsVar v (stx.getArg 2)
  else if k == ``qedLamN then !(stx.getArg 1).getSepArgs.any (fun p => (collectQedPatIds (p.getArg 0)).any (·.toString == v)) && stxMentionsVar v (stx.getArg 4)
  else if k == qedQuantIn then stxMentionsVar v (stx.getArg 3) || (!(collectQedPatIds (stx.getArg 1)).any (·.toString == v) && stxMentionsVar v (stx.getArg 5))
  else if k == qedQuantVars then !(stx.getArg 1).getSepArgs.any (fun b => isB (qedAllVarIdent b).raw) && stxMentionsVar v (stx.getArg 3)
  else if k == ``qedExprLet then stxMentionsVar v (stx.getArg 4) || (!(collectQedPatIds (stx.getArg 1)).any (·.toString == v) && stxMentionsVar v (stx.getArg 6))
  else if k == ``qedExprFor then stxMentionsVar v (stx.getArg 3) || (!(collectQedPatIds (stx.getArg 1)).any (·.toString == v) && stxMentionsVar v (stx.getArg 5))
  else stx.getArgs.any (stxMentionsVar v)

def extractElseSuite (optElse : Syntax) : Option (Array Syntax) := if optElse.getNumArgs == 3 then some (suiteStmts (optElse.getArg 2)) else none
def extractLetElseStmts (stmt : Syntax) : Array Syntax :=
  let tail := stmt.getArg 5; if tail.getKind == `Qed.Lang.letElseBlock then suiteStmts (tail.getArg 1) else #[tail.getArg 0]
def extractOptElseExpr? (optElse : Syntax) : Option Syntax :=
  if optElse.getNumArgs == 2 then some (optElse.getArg 1) else if optElse.getNumArgs == 3 then some (optElse.getArg 2) else none
def desugarElifs (elifs : Array Syntax) (optElse : Syntax) : Option (Array Syntax) :=
  if elifs.isEmpty then extractElseSuite optElse else
  let f := elifs[0]!; let i := f.getHeadInfo
  some #[Syntax.node i ``qedStmtIf #[Syntax.atom i "if", f.getArg 1, f.getArg 2, f.getArg 3, Syntax.node i nullKind (elifs.extract 1 elifs.size), optElse]]
def desugarExprElifs? (elifs : Array Syntax) (optElse : Syntax) : Option Syntax :=
  if elifs.isEmpty then extractOptElseExpr? optElse else
  let f := elifs[0]!; let i := f.getHeadInfo
  some (Syntax.node i ``qedExprIf #[Syntax.atom i "if", f.getArg 1, f.getArg 2, f.getArg 3, Syntax.node i nullKind (elifs.extract 1 elifs.size), optElse])

def matchMethodCall? (stx : Syntax) : Option (Syntax × String × Array Syntax) := do
  let u := unwrapParens1 stx; guard (u.getKind == ``qedCall); let (callee, rawArgs) := (u.getArg 0, (u.getArg 2).getSepArgs)
  if callee.getKind == ``qedProj && (callee.getArg 2).isIdent then return (callee.getArg 0, (callee.getArg 2).getId.toString, rawArgs)
  else if callee.getKind == ``qedIdent then
    let parts := (callee.getArg 0).getId.toString.splitOn "."; guard (parts.length >= 2)
    return (Syntax.node (SourceInfo.fromRef (callee.getArg 0)) ``qedIdent #[mkIdentFrom (callee.getArg 0) ((parts.take (parts.length - 1)).foldl Name.str .anonymous)], parts.getLast!, rawArgs)
  else failure

def matchIdentMethodCall? (stx : Syntax) : Option (Ident × String × Array Syntax) := do
  let (target, meth, rawArgs) ← matchMethodCall? stx; guard (target.getKind == ``qedIdent)
  let id : Ident := ⟨target.getArg 0⟩; match id.getId.eraseMacroScopes with | .str .anonymous _ => return (id, meth, rawArgs) | _ => failure

def matchUnaryMethodCall? (expected : String) (stx : Syntax) : Option (Syntax × Syntax) := do
  let (target, meth, rawArgs) ← matchMethodCall? stx; guard (meth == expected && rawArgs.size == 1 && rawArgs[0]!.getKind == ``qedCallArgPos); return (target, rawArgs[0]![0])

def matchPushCall?   : Syntax → Option (Syntax × Syntax) := matchUnaryMethodCall? "push"
def matchRemoveCall? : Syntax → Option (Syntax × Syntax) := matchUnaryMethodCall? "remove"

inductive TypeMod where | array | option | fallible deriving Inhabited, DecidableEq, Repr

def stxSnippet (stx : Syntax) : String :=
  match ((stx.unsetTrailing.reprint.getD "").trimAscii.toString).splitOn "\n" with | [] => "" | [s] => s.trimAscii.toString | f :: _ => f.trimAscii.toString ++ " ..."

def splitIdentMods (id : Ident) : Except (Syntax × String) (Ident × Array TypeMod) :=
  let chars := id.getId.toString.toList; let revMods := chars.reverse.takeWhile fun c => c == '?' || c == '!'
  let baseChars := chars.take (chars.length - revMods.length)
  if baseChars.isEmpty then .error (id, s!"invalid type `{id.getId}`")
  else .ok (mkIdentFrom id ((String.ofList baseChars |>.splitOn ".").foldl Name.str .anonymous),
            revMods.reverse.toArray.filterMap fun c => if c == '?' then some .option else if c == '!' then some .fallible else none)

def parseTypeModNode (m : Syntax) : Except (Syntax × String) TypeMod :=
  let k := m.getKind
  if k == `Qed.Lang.qedTypeModArr then .ok .array else if k == `Qed.Lang.qedTypeModOpt then .ok .option else if k == `Qed.Lang.qedTypeModErr then .ok .fallible
  else match (m.reprint.getD "").trimAscii.toString with | "[]" => .ok .array | "?" => .ok .option | "!" => .ok .fallible | s => .error (m, s!"unknown type modifier `{s}`")

def resolveBaseTypeTerm (baseId : Ident) : Term := match baseId.getId with
  | `Bytes => mkIdentFrom baseId `Qed.Bytes | `Json => mkIdentFrom baseId `Qed.Json | `Secret => mkIdentFrom baseId `Qed.Secret
  | `Timestamp => mkIdentFrom baseId `Qed.Timestamp | `Duration => mkIdentFrom baseId `Qed.Duration | `Uuid => mkIdentFrom baseId `Qed.Uuid
  | `WebhookUrl => mkIdentFrom baseId `Qed.Server.WebhookUrl | `ProcOutput => mkIdentFrom baseId `Qed.Server.ProcOutput | `ProcHandle => mkIdentFrom baseId `Qed.Server.ProcHandle | `ProcRunResult => mkIdentFrom baseId `Qed.Server.ProcRunResult | `OutboundResp => mkIdentFrom baseId `Qed.Server.OutboundResp
  | `SqlIdent => mkIdentFrom baseId `Qed.Server.Db.SqlIdent | `SqlVal => mkIdentFrom baseId `Qed.Server.Db.SqlVal | `DbRow => mkIdentFrom baseId `Qed.Server.Db.DbRow
  | `PgHandle => mkIdentFrom baseId `Qed.Server.Db.PgHandle | `PgTableInfo => mkIdentFrom baseId `Qed.Server.Db.PgTableInfo
  | `PgColumnInfo => mkIdentFrom baseId `Qed.Server.Db.PgColumnInfo | `PgIndexInfo => mkIdentFrom baseId `Qed.Server.Db.PgIndexInfo
  | `PgConstraintInfo => mkIdentFrom baseId `Qed.Server.Db.PgConstraintInfo | `PgTableStat => mkIdentFrom baseId `Qed.Server.Db.PgTableStat
  | _ => ⟨baseId.raw⟩

@[noinline] def foldRight1PQ (empty : PureQuotM Term) (combine : Term → Term → PureQuotM Term) (xs : Array Term) : PureQuotM Term :=
  if xs.isEmpty then empty else if xs.size == 1 then pure xs[0]! else Lang.foldrPQ (xs.extract 0 (xs.size - 1)) xs.back! combine

@[noinline] def buildProdTypePure (xs : Array Term) : PureQuotM Term := foldRight1PQ `(Unit) (fun a b => `($a × $b)) xs
@[noinline] def buildTupleValPure (xs : Array Term) : PureQuotM Term := foldRight1PQ `(()) (fun a b => `(($a, $b))) xs
@[noinline, nospecialize] def buildProdType {m : Type → Type} [Monad m] [MonadQuotation m] (xs : Array Term) : m Term := runPureQuot (buildProdTypePure xs)
@[noinline, nospecialize] def buildTupleVal {m : Type → Type} [Monad m] [MonadQuotation m] (xs : Array Term) : m Term := runPureQuot (buildTupleValPure xs)

@[noinline] partial def lowerLetBinderPatPure (stx : Syntax) : PureQuotM Term := do
  if let some id := patVarIdent? stx then return ⟨id.raw⟩
  if stx.getKind == ``qedPatParen then buildTupleValPure (← Lang.mapPQ (stx.getArg 1).getSepArgs lowerLetBinderPatPure)
  else `(_)

@[noinline] def mkLetBindTerm (bStx : Syntax) (ty? : Option Term) (val body : Term) : PureQuotM Term := do
  if let some id := patVarIdent? bStx then
    match ty? with | some ty => `(let $id:ident : $ty := $val; $body) | none => `(let $id:ident := $val; $body)
  else if bStx.getKind == ``qedPatParen then
    let pat ← lowerLetBinderPatPure bStx
    match ty? with | some ty => `(let $pat:term := ($val : $ty); $body) | none => `(let $pat:term := $val; $body)
  else match ty? with | some ty => `(let _ : $ty := $val; $body) | none => `(let _ := $val; $body)

@[noinline] def mkAppTermsPure (fn : Term) (args : Array Term) : PureQuotM Term := if args.isEmpty then pure fn else `($fn $args*)
@[noinline, nospecialize] def mkAppTerms {m : Type → Type} [Monad m] [MonadQuotation m] (fn : Term) (args : Array Term) : m Term := runPureQuot (mkAppTermsPure fn args)
@[noinline] def foldProjTermsPure (ref : Syntax) (base : Term) (fs : List Name) : PureQuotM Term :=
  fs.foldlM (init := base) fun acc f => `(($acc).$(mkIdentFrom ref f):ident)

@[noinline] def extractTupleProjectionsPure (tupleVar : Ident) (n : Nat) : PureQuotM (Array Term) :=
  let rec go : Nat → Term → Array Term → PureQuotM (Array Term)
    | 0, _, out => pure out
    | 1, cur, out => pure (out.push cur)
    | r + 2, cur, out => do go (r + 1) (← `(($cur).2)) (out.push (← `(($cur).1)))
  go n ⟨tupleVar.raw⟩ (Array.mkEmpty n)

@[noinline, nospecialize] def extractTupleProjections {m : Type → Type} [Monad m] [MonadQuotation m] (tupleVar : Ident) (n : Nat) : m (Array Term) :=
  runPureQuot (extractTupleProjectionsPure tupleVar n)

structure LoweredQedType where mk ::
  (term : Term) (isFallible isProto isForm isOption : Bool := false) (innerOpt? : Option Term := none)
  (baseName : Name := .anonymous) (mods : Array TypeMod := #[]) (vectorDim? : Option Nat := none)
deriving Inhabited

@[noinline] def applyTypeModsInfoPure (qctx : PureQuotCtx) (base : Term) (mods : Array TypeMod) (allowFallible : Bool)
    (ref : Syntax) (ctxDesc? : Option String := none) (nestedErr? : Option String := none) : Except (Syntax × String) (Term × Bool × Option Term) :=
  foldlIdxExcept mods (base, false, none) fun (acc, isFallible, innerOpt?) md i =>
    match md with
    | .array  => .ok (qctx.runPure `(Array $acc), isFallible, none)
    | .option => .ok (qctx.runPure `(Option $acc), isFallible, some acc)
    | .fallible =>
        if !allowFallible then .error (ref, nestedErr?.getD <| match ctxDesc? with
          | some d => s!"fallible `!` modifier is not allowed on {d}; only server `rpc`, `fn`, or `every` return types may use `T!`"
          | none   => "fallible `!` modifier is only allowed on server `rpc`, `fn`, or `every` return types")
        else if i + 1 < mods.size then .error (ref, "place `!` last on fallible return types (for example `Book[]!` instead of `Book![]`)")
        else .ok (acc, true, innerOpt?)

private partial def peelTypeMods (s : Syntax) (acc : Array TypeMod := #[]) : Except (Syntax × String) (Syntax × Array TypeMod) :=
  if s.getKind == ``qedTypeMod then do
    peelTypeMods (s.getArg 0) (acc.push (← parseTypeModNode (s.getArg 1)))
  else .ok (s, acc.reverse)

@[noinline] partial def lowerQedTypeInfoPure (qctx : PureQuotCtx) (stx : Syntax) (allowFallible := false) (allowHigherOrder := true) (ctxDesc? : Option String := none) : Except (Syntax × String) LoweredQedType :=
  let rec go (s : Syntax) (allowFall : Bool) (nestedErr? : Option String) : Except (Syntax × String) LoweredQedType := do
    let mkInvalidErr (node : Syntax) : Except (Syntax × String) LoweredQedType :=
      let sn := stxSnippet node; let what := if sn.isEmpty then "" else s!" `{sn}`"
      .error (node, if allowHigherOrder then s!"invalid Qed type{what}; expected a type such as `T`, `T[]`, `T?`, `T!`, `Resource T`, or `A -> B`"
        else s!"invalid server type{what}; expected `T`, `T[]`, `T?`, `T!`, `(T, U)`, `Proto(T)`, or `Form(T)`")
    let (core, trailingMods) ← peelTypeMods s
    let finishMods (base : Term) (mods : Array TypeMod) (baseName : Name) (isProto := false) (isForm := false) (vecDim? : Option Nat := none) : Except (Syntax × String) LoweredQedType := do
      let (term, isFallible, innerOpt?) ← applyTypeModsInfoPure qctx base mods allowFall s ctxDesc? nestedErr?
      return .mk term isFallible isProto isForm innerOpt?.isSome innerOpt? baseName mods vecDim?
    let k := core.getKind
    if k == `Qed.Lang.qedTypeCall then
      let headStx := core.getArg 0
      let callNm := if headStx.isIdent then headStx.getId.eraseMacroScopes.toString else headStx.getAtomVal
      if callNm == "Vector" then
        let dimArg := core.getArg 2
        if dimArg.getKind != `Qed.Lang.qedTypeNum then return ← .error (dimArg, "`Vector(N)` dimension `N` must be a positive integer")
        let dimLit : TSyntax `num := ⟨dimArg.getArg 0⟩; let dim := dimLit.getNat
        if dim == 0 then return ← .error (dimLit, "`Vector(N)` dimension `N` must be at least 1")
        finishMods (qctx.runPure `($(mkIdentFrom core `Qed.Vector) $dimLit)) trailingMods `Qed.Vector (vecDim? := some dim)
      else
        let isProtoNode := callNm == "Proto"
        let inner ← go (core.getArg 2) false (some s!"fallible `!` modifier cannot appear inside `{callNm}(...)`")
        let (term, isFallible, innerOpt?) ← applyTypeModsInfoPure qctx inner.term trailingMods allowFall s ctxDesc? nestedErr?
        let opt? := innerOpt? <|> (if trailingMods.isEmpty then inner.innerOpt? else none)
        return .mk term isFallible (inner.isProto || isProtoNode) (inner.isForm || !isProtoNode) opt?.isSome opt? inner.baseName (inner.mods ++ trailingMods) inner.vectorDim?
    else if k == `Qed.Lang.qedTypeDict then
      let kI ← go (core.getArg 1) false (some "fallible `!` modifier cannot appear inside a dictionary key type")
      let vI ← go (core.getArg 3) false (some "fallible `!` modifier cannot appear inside a dictionary value type")
      finishMods (qctx.runPure `($(mkIdentFrom core `Qed.Dict) $(kI.term) $(vI.term))) trailingMods `Qed.Dict
    else if k == `Qed.Lang.qedTypeParen then
      let ls ← mapExcept (core.getArg 1).getSepArgs fun p => return (← go p false (some "fallible `!` modifier cannot appear inside a tuple type")).term
      finishMods (qctx.runPure (buildProdTypePure ls)) trailingMods `Prod
    else if k == ``qedTypeAtom then
      let (baseId, initMods) ← splitIdentMods ⟨core.getArg 0⟩
      finishMods (resolveBaseTypeTerm baseId) (initMods ++ trailingMods) baseId.getId.eraseMacroScopes
    else if k == `Qed.Lang.qedTypeNum then
      if !trailingMods.isEmpty then return ← mkInvalidErr s
      return { term := ⟨core.getArg 0⟩ }
    else if k == ``qedTypeApp || k == ``qedTypeArrow then
      if k == ``qedTypeApp && (core.getArg 0).getKind == ``qedTypeAtom then
        let fnName := ((core.getArg 0).getArg 0).getId.eraseMacroScopes; let argStr := let sn := stxSnippet (core.getArg 1); if sn.isEmpty then "T" else sn
        if fnName == `Array || fnName == `Option then return ← .error (core, s!"use `{argStr}{if fnName == `Array then "[]" else "?"}` instead of `{fnName} {argStr}`")
        if allowHigherOrder && fnName == `hidden then return ← .error (core, s!"use `hidden({argStr})` with parentheses instead of `hidden {argStr}`")
      if k == ``qedTypeArrow && !allowHigherOrder then return ← mkInvalidErr core
      let (l, r) := ((← go (core.getArg 0) false none).term, (← go (core.getArg (if k == ``qedTypeApp then 1 else 2)) false none).term)
      let base := qctx.runPure (if k == ``qedTypeApp then `($l $r) else `($l → $r))
      if trailingMods.isEmpty then return { term := base } else finishMods base trailingMods .anonymous
    else mkInvalidErr s
  go stx allowFallible none

def lowerQedTypePure (qctx : PureQuotCtx) (stx : Syntax) (allowFallible := false) : Except (Syntax × String) (Term × Bool) := do
  let info ← lowerQedTypeInfoPure qctx stx allowFallible; return (info.term, info.isFallible)
def lowerQedTypeInfo (stx : Syntax) (allowFallible := false) (allowHigherOrder := true) (ctxDesc? : Option String := none) : MacroM LoweredQedType :=
  runPureErrMacro (lowerQedTypeInfoPure · stx allowFallible allowHigherOrder ctxDesc?)
def lowerQedType (stx : Syntax) (allowFallible := false) : MacroM (Term × Bool) :=
  runPureErrMacro (lowerQedTypePure · stx allowFallible)

@[noinline] partial def inferQedTypeDefaultPure? (qctx : PureQuotCtx) (stx : Syntax) : Except (Syntax × String) (Option Term) := do
  let (core, trailingMods) ← peelTypeMods stx
  let initMods ← if core.getKind == ``qedTypeAtom then pure (← splitIdentMods ⟨core.getArg 0⟩).2 else pure #[]
  match (initMods ++ trailingMods).back? with
  | some .array => return some (qctx.runPure `(#[])) | some .option => return some (mkIdent `none)
  | _ =>
    let k := core.getKind
    if k == `Qed.Lang.qedTypeDict then return some ⟨(mkIdentFrom core `Qed.Dict.empty).raw⟩
    else if k == `Qed.Lang.qedTypeParen then
      if (core.getArg 1).getSepArgs.size == 1 then inferQedTypeDefaultPure? qctx (core.getArg 1).getSepArgs[0]! else return none
    else if k == ``qedTypeApp && (core.getArg 0).getKind == ``qedTypeAtom then
      match ((core.getArg 0).getArg 0).getId.eraseMacroScopes with
      | `Resource => return some ⟨Syntax.node .none ``Lean.Parser.Term.dotIdent #[Syntax.atom .none ".", mkIdent `idle]⟩
      | `Cached => return some (qctx.runPure `({})) | _ => return none
    else return none

def inferQedTypeDefault? (stx : Syntax) : MacroM (Option Term) := runPureErrMacro (inferQedTypeDefaultPure? · stx)

@[noinline] partial def lowerQedPatPure (qctx : PureQuotCtx) (stx : Syntax) : Except (Syntax × String) Term := do
  let k := stx.getKind
  if k == ``qedPatWild then return qctx.runPure `(_)
  else if k == `Qed.Lang.qedPatDur then
    match parseDurationLitMs? stx with
    | .ok (_, _, ms) => return qctx.runPure `($(mkCIdent `Qed.Duration.mk) $(Syntax.mkNumLit (toString ms)))
    | .error e => .error (stx, e)
  else if k == `Qed.Lang.qedPatNum || k == `Qed.Lang.qedPatStr || k == `Qed.Lang.qedPatChar then return ⟨stx.getArg 0⟩
  else if k == ``qedPatParen then return qctx.runPure (buildTupleValPure (← mapExcept (stx.getArg 1).getSepArgs (lowerQedPatPure qctx)))
  else if k == ``qedPatList then let ps ← mapExcept (stx.getArg 1).getSepArgs (lowerQedPatPure qctx); return qctx.runPure `([$[$ps:term],*])
  else if k == ``qedPatCons then return qctx.runPure `(List.cons $(← lowerQedPatPure qctx (stx.getArg 0)) $(← lowerQedPatPure qctx (stx.getArg 2)))
  else if k == ``qedPatDot || k == ``qedPatIdent then
    let headT : Term := if k == ``qedPatDot then ⟨Syntax.node (.fromRef stx) ``Lean.Parser.Term.dotIdent #[Syntax.atom (.fromRef stx) ".", stx.getArg 1]⟩ else ⟨stx.getArg 0⟩
    let argsNode := stx.getArg (if k == ``qedPatDot then 2 else 1)
    if argsNode.getNumArgs == 3 then return qctx.runPure (mkAppTermsPure headT (← mapExcept (argsNode.getArg 1).getSepArgs (lowerQedPatPure qctx)))
    else return headT
  else let sn := stxSnippet stx; .error (stx, s!"unsupported pattern{if sn.isEmpty then "" else s!" `{sn}`"}; expected `_`, a literal, an identifier, `.ctor(a, b)`, or a tuple `(a, b)`")

def lowerCasePatAltsPure (qctx : PureQuotCtx) (patsNode : Syntax) : Except (Syntax × String) (Array (Array Term)) :=
  mapExcept (extractCasePatAlts patsNode) (mapExcept · (lowerQedPatPure qctx))
def lowerQedPat (stx : Syntax) : MacroM Term := runPureErrMacro (lowerQedPatPure · stx)
def lowerCasePatAlts (patsNode : Syntax) : MacroM (Array (Array Term)) := runPureErrMacro (lowerCasePatAltsPure · patsNode)

/-! ## Unified Expression Lowering (`ExprMode`, `lowerQedExpr`, `lowerSimpleQedExpr`) -/

inductive ExprMode where | val | boolCond | propGuard | propInv deriving BEq, DecidableEq
def ExprMode.isProp (m : ExprMode) : Bool := m == .propInv || m == .propGuard
def exprHasIndex (stx : Syntax) : Bool := stxAny (fun s => s.getKind == ``qedIndex && (s.getArg 4).getNumArgs == 0) stx

def isPlainLiteralOrCtor (stx : Syntax) : Bool :=
  let u := unwrapParens1 stx; let k := u.getKind; let plainFields := ["size", "length", "isSome", "isNone", "isEmpty", "val"]
  if [``qedLitDur, ``qedLitNum, `Qed.Lang.qedLitSci, ``qedLitStr, `Qed.Lang.qedLitChar, ``qedFStr, ``qedArrLit, ``qedBrace, ``qedDotIdent, ``qedNeg, ``qedMulOp, ``qedAddOp, ``qedCons].contains k then true
  else if k == ``qedIdent then
    let nm := (u.getArg 0).getId; let s := nm.toString
    ["true", "false", "none"].contains s || (nm.isStr && nm.getPrefix != .anonymous && plainFields.contains (match nm with | .str _ f => f | _ => s))
  else if k == ``qedProj then (u.getArg 2).isIdent && plainFields.contains (u.getArg 2).getId.toString
  else k == ``qedCall && ((u.getArg 0).getKind == ``qedDotIdent || ((u.getArg 0).getKind == ``qedIdent && ((u.getArg 0).getArg 0).getId.toString == "some"))

def isNoneExpr (stx : Syntax) : Bool := let u := unwrapParens1 stx; u.getKind == ``qedIdent && (u.getArg 0).getId.toString == "none"
def cmpOpKind (opStx : Syntax) : String := let raw := (opStx.reprint.getD "").trimAscii.toString; if raw.contains ' ' then String.intercalate " " ((raw.splitOn " ").filter (!·.isEmpty)) else raw
def mkRawExpr (t : Term) : Syntax := let info := t.raw.getHeadInfo; Syntax.node info ``qedRawTerm #[Syntax.atom info "qedRaw%(", t.raw, Syntax.atom info ")"]

structure LowerHooks (m : Type → Type) where mk ::
  (lowerIdent : Syntax → Ident → ExprMode → m Term) (lowerProj : Syntax → Term → Syntax → ExprMode → m Term)
  (lowerIndex lowerIndexOpt : Syntax → Term → Term → ExprMode → m Term)
  (lowerCall : Syntax → Syntax → Array Syntax → ExprMode → (ExprMode → Syntax → m Term) → m (Option Term))
  (lowerUnwrap lowerAwait : Syntax → Syntax → ExprMode → m Term) (lowerJsx : Syntax → ExprMode → m Term)
  (lowerArrElem wrapNamedField : Term → m Term) (lowerType lowerPat : Syntax → m Term)
  (withLocals : Array String → m Term → m Term) (useDirectArray allowOptElse : Bool := false)
  (optElseFallback : Syntax → Term → m Term) (wrapForMap : Syntax → Term → Term → m Term)
  (freshIdent : String → m Ident) (throwErr : Syntax → String → m Term)

inductive LValPathStep where | field (id : Ident) | index (idxStx : Syntax)
inductive LValTermStep where | field (id : Ident) | index (idxTerm : Term)

inductive LocalMutAction where
  | assign (root : Ident) (path : Array LValPathStep) (op : String) (rhsStx : Syntax)
  | push   (root : Ident) (path : Array LValPathStep) (elemStx : Syntax)
  | remove (root : Ident) (path : Array LValPathStep) (keyStx : Syntax)
def LocalMutAction.targetIdent : LocalMutAction → Ident | .assign id _ _ _ | .push id _ _ | .remove id _ _ => id
def LocalMutAction.path : LocalMutAction → Array LValPathStep | .assign _ p _ _ | .push _ p _ | .remove _ p _ => p
def LocalMutAction.rhsSyntax : LocalMutAction → Syntax | .assign _ _ _ s | .push _ _ s | .remove _ _ s => s

@[noinline] def finishTermModePure (mode : ExprMode) (t : Term) : PureQuotM Term := if mode.isProp then `(qedAsProp($t)) else return t
@[noinline, nospecialize] def finishTermMode {m : Type → Type} [Monad m] [MonadQuotation m] (mode : ExprMode) (t : Term) : m Term := runPureQuot (finishTermModePure mode t)

@[noinline] def mkProjTermPure (obj : Term) (fld : Syntax) : PureQuotM Term := do
  if fld.isIdent then `(($obj).$(⟨fld⟩):ident)
  else
    let info := SourceInfo.fromRef fld
    return ⟨Syntax.node info ``Lean.Parser.Term.proj #[(← `(($obj))).raw, Syntax.atom info ".", fld]⟩
@[noinline] def mkDefaultProjPure (obj : Term) (fld : Syntax) (mode : ExprMode) : PureQuotM Term := do finishTermModePure mode (← mkProjTermPure obj fld)
@[noinline] def mkDefaultIndexPure (opt : Bool) (arr idx : Term) (mode : ExprMode) : PureQuotM Term := do finishTermModePure mode (← if opt then `($arr[$idx]?) else `($arr[$idx]))

@[noinline] def defaultJsxErrMsg (ref : Syntax) : String :=
  if ref.getKind.getPrefix == `Qed.Jsx then "JSX elements are only allowed inside view expressions"
  else let sn := stxSnippet ref; s!"unsupported Qed expression{if sn.isEmpty then s!"({ref.getKind})" else s!" `{sn}`"}"

@[noinline, nospecialize] def LowerHooks.mkDefault {m : Type → Type} [Monad m] [MonadQuotation m] (throwErr : Syntax → String → m Term) : LowerHooks m := {
  lowerIdent := fun _ id mode => finishTermMode mode ⟨id.raw⟩
  lowerProj  := fun _ obj fld mode => runPureQuot (mkDefaultProjPure obj fld mode)
  lowerIndex := fun _ arr idx mode => runPureQuot (mkDefaultIndexPure false arr idx mode)
  lowerIndexOpt := fun _ arr idx mode => runPureQuot (mkDefaultIndexPure true arr idx mode)
  lowerCall  := fun _ _ _ _ _ => pure none
  lowerUnwrap := fun ref _ _ => throwErr ref "operator `?` is only supported in functions returning `T?`, `T!`, or `Except`"
  lowerAwait  := fun ref _ _ => throwErr ref "`await` is only supported in statements (`let x = await ...` or `field = await ...`)"
  lowerJsx    := fun ref _ => throwErr ref (defaultJsxErrMsg ref)
  lowerArrElem := pure, wrapNamedField := fun t => runPureQuot `(qedAutoField($t))
  lowerType := fun ref => throwErr ref "type annotations are not supported here"
  lowerPat  := fun ref => throwErr ref "patterns are not supported here"
  withLocals := fun _ k => k, optElseFallback := fun _ _ => runPureQuot (buildTupleValPure #[])
  wrapForMap := fun _ _ t => pure t, freshIdent := fun pfx => pure (mkIdent (Name.mkSimple pfx)), throwErr
}

@[noinline] def mkParen (t : Term) : PureQuotM Term := `(($t))

@[noinline] def mkBinNode (kind : Name) (tok : String) (a b : Term) (paren : Bool := true) : PureQuotM Term := do
  let info := SourceInfo.fromRef (← getRef)
  let a' ← if paren then mkParen a else pure a
  let b' ← if paren then mkParen b else pure b
  return ⟨Syntax.node info kind #[a'.raw, Syntax.atom info tok, b'.raw]⟩

@[noinline] def mkUnNode (kind : Name) (tok : String) (a : Term) : PureQuotM Term := do
  let info := SourceInfo.fromRef (← getRef)
  return ⟨Syntax.node info kind #[Syntax.atom info tok, (← mkParen a).raw]⟩

@[noinline] def mkBinOpPure (op : String) (a b : Term) : PureQuotM Term :=
  let (kind, tok) := match op with
    | "**" => (`«term_^_», "^")     | "*"  => (`«term_*_», "*")   | "/"  => (`«term_/_», "/")
    | "%"  => (`«term_%_», "%")     | "+"  => (`«term_+_», "+")   | "-"  => (`«term_-_», "-")
    | "<<" => (`«term_<<<_», "<<<") | ">>" => (`«term_>>>_», ">>>")
    | "&"  => (`«term_&&&_», "&&&") | "^"  => (`«term_^^^_», "^^^")
    | "|"  => (`«term_|||_», "|||") | _    => (`«term_++_», "++")
  mkBinNode kind tok a b

def assignOpToBinKind? : String → Option String
  | "+=" => some "+" | "-=" => some "-" | "*=" => some "*" | "/=" => some "/" | "%=" => some "%"
  | "&=" => some "&" | "|=" => some "|" | "^=" => some "^" | "<<=" => some "<<" | ">>=" => some ">>" | _ => none

@[noinline] def applyAssignOpPure (qctx : PureQuotCtx) (ref : Syntax) (op : String) (lhs rhs : Term) : Except (Syntax × String) Term :=
  if op == "=" then .ok rhs
  else match assignOpToBinKind? op with
    | some bk => .ok (qctx.runPure do mkBinOpPure bk (← `($qValId $lhs)) (← `($qValId $rhs)))
    | none    => .error (ref, s!"unsupported assignment operator `{op}`")

@[noinline] def mkCmpSinglePure (mode : ExprMode) (opStr : String) (a b : Term) (rhsIsListLit : Bool := false) : PureQuotM Term := do
  if ["==", "!=", "is", "is not"].contains opStr then
    let isEq := opStr == "==" || opStr == "is"
    match mode with
    | .propInv   => if isEq then mkBinNode `«term_=_» "=" a b else mkBinNode `«term_≠_» "≠" a b
    | .propGuard => let p ← `(qedEqProp($a, $b)); if isEq then pure p else mkUnNode `«term¬_» "¬" p
    | _          => if isEq then mkBinNode `«term_==_» "==" a b else mkBinNode `«term_!=_» "!=" a b
  else if opStr == "in" || opStr == "not in" then
    let mem ← if rhsIsListLit then
        if mode.isProp then `($qInListPrId ($a) ($b)) else `($qInListId ($a) ($b))
      else
        if mode.isProp then `($qMemPropId ($a) ($b)) else `($qMemId ($a) ($b))
    if opStr == "in" then pure mem else if mode.isProp then mkUnNode `«term¬_» "¬" mem else mkUnNode `term!_ "!" mem
  else
    let (kind, tok) := match opStr with | "<=" => (`«term_≤_», "≤") | ">=" => (`«term_≥_», "≥") | "<" => (`«term_<_», "<") | _ => (`«term_>_», ">")
    let p ← mkBinNode kind tok a b
    if mode.isProp then pure p else `(decide ($p))

@[noinline] def mkAndOrPure (isAnd : Bool) (mode : ExprMode) (h? : Option Ident) (a b : Term) : PureQuotM Term :=
  match h? with
  | some h =>
      if mode == .propGuard then if isAnd then `(Qed.Lang.QedAndProp ($a) (fun ($h:ident : $a) => $b)) else `(Qed.Lang.QedOrProp ($a) (fun ($h:ident : ¬ ($a)) => $b))
      else `(if $h:ident : ($a) = true then $b else false)
  | none =>
      let (kind, tok) := match mode.isProp, isAnd with
        | true, true => (`«term_∧_», "∧") | true, false => (`«term_∨_», "∨")
        | false, true => (`«term_&&_», "&&") | false, false => (`«term_||_», "||")
      mkBinNode kind tok a b (paren := false)

@[noinline] def mkArrLitPure (direct : Bool) (elems : Array Term) : PureQuotM Term :=
  if direct then `(#[$[$elems],*]) else `(qedSeqLit%[$[$elems],*])
@[noinline] def mkDictLitPure (stx : Syntax) (pairs : Array Term) : PureQuotM Term :=
  `($(mkIdentFrom stx `Qed.Dict.ofList) [$[$pairs],*])
@[noinline] def mkCoalescePure (a b : Term) : PureQuotM Term :=
  `(match ($qCoalId ($a)) with | Option.some _qedC => _qedC | Option.none => $b)
@[noinline] def mkIfTermPure (hIf : Ident) (condT thenT elseT : Term) : PureQuotM Term :=
  `(if $hIf:ident : $condT then $thenT else $elseT)
@[noinline] def mkIfLetTermPure (patT scrutT thenT elseT : Term) : PureQuotM Term :=
  `(if let $patT := $scrutT then $thenT else $elseT)
@[noinline] def mkMatchTermPure (scruts : Array Term) (alts : Array (TSyntax ``Lean.Parser.Term.matchAltExpr)) : PureQuotM Term :=
  `(match $[$scruts:term],* with $[$alts:matchAlt]*)
@[noinline] def mkForMapTermPure (stx : Syntax) (xsT bodyT : Term) (patId? : Option Ident) (patT? : Option Term) : PureQuotM Term := do
  let fnT ← match patId?, patT? with
    | some pid, _ => `(fun $pid:ident => $bodyT)
    | none, some pT => `(fun _qed_fe => match _qed_fe with | $pT => $bodyT)
    | none, none => `(fun _ => $bodyT)
  `($(mkIdentFrom stx `Qed.mapList) ($(mkIdentFrom stx `Qed.ForEachItems.toList) $xsT) $fnT)

@[noinline] def mkLamPure (entries : Array (Syntax × Option Term)) (body : Term) : PureQuotM Term :=
  Lang.foldrPQ entries.zipIdx body fun ((b, ty?), idx) acc =>
    if b.getKind == ``qedPatParen then do
      let pid := mkIdent (Name.mkSimple s!"_qedLam{idx}")
      let pat ← lowerLetBinderPatPure b
      let inner ← `(let $pat:term := $pid:ident; $acc)
      match ty? with | some ty => `(fun ($pid:ident : $ty) => $inner) | none => `(fun $pid:ident => $inner)
    else match ty?, patVarIdent? b with
      | some ty, some id => `(fun ($id:ident : $ty) => $acc) | some ty, none => `(fun (_ : $ty) => $acc)
      | none, some id => `(fun $id:ident => $acc) | none, none => `(fun _ => $acc)

@[noinline] def mkAllAnyInPure (isAll : Bool) (mode : ExprMode) (bId : Ident) (bStx : Syntax) (arrT bodyT : Term) : PureQuotM Term := do
  let body ← if bStx.getKind == ``qedPatParen then do
      let pat ← lowerLetBinderPatPure bStx
      `(let $pat:term := $bId:ident; $bodyT)
    else pure bodyT
  match isAll, mode.isProp with
  | true,  true  => `(∀ $bId:ident ∈ $arrT, $body) | true,  false => `(($arrT).all (fun $bId:ident => $body))
  | false, true  => `(∃ $bId:ident ∈ $arrT, $body) | false, false => `(($arrT).any (fun $bId:ident => $body))

@[noinline] def mkQuantVarsPure (isAll : Bool) (entries : Array (Ident × Option Term)) (bodyT : Term) : PureQuotM Term :=
  Lang.foldrPQ entries bodyT fun (vid, ty?) acc => match isAll, ty? with
    | true,  some ty => `(∀ ($vid:ident : $ty), $acc) | true,  none => `(∀ $vid:ident, $acc)
    | false, some ty => `(∃ ($vid:ident : $ty), $acc) | false, none => `(∃ $vid:ident, $acc)

@[noinline] def mkRangeCallPure (argTs : Array Term) : PureQuotM (Option Term) :=
  match argTs with
  | #[s] => some <$> `($qRange1Id $s) | #[a, b] => some <$> `($qRange2Id $a $b) | #[a, b, c] => some <$> `($qRange3Id $a $b $c) | _ => pure none

inductive CollArgKind where | lam1 | lam2 | other deriving BEq

def classifyCollArgStx (argStx : Syntax) : CollArgKind :=
  let u := unwrapParens1 (argStx.getArg 0)
  if u.getKind == ``qedLam1 then .lam1
  else if u.getKind == ``qedLamN then
    if (u.getArg 1).getSepArgs.size == 2 then .lam2 else .lam1
  else .other

def nameRootStartsLower : Name → Bool
  | .str .anonymous s => match s.toList.head? with | some c => c.isLower || c == '_' | none => false
  | .str p _ => nameRootStartsLower p
  | _ => false

structure CollOrdSpec where
  takesRes : Bool
  keyFn    : Name
  cmpFn    : Name
  argFn    : Name

def collOrdSpec? (nm : Name) (isProp : Bool) : Option CollOrdSpec :=
  match nm with
  | `min          => some ⟨false, `Qed.qedMinKey, `Qed.qedMinCmp, `Qed.QedOrdArg.minFn⟩
  | `max          => some ⟨false, `Qed.qedMaxKey, `Qed.qedMaxCmp, `Qed.QedOrdArg.maxFn⟩
  | `sort         => some ⟨false, `Qed.qedSortKey, `Qed.qedSortCmp, `Qed.QedOrdArg.sortFn⟩
  | `sortDesc     => some ⟨false, `Qed.qedSortDescKey, `Qed.qedSortDescCmp, `Qed.QedOrdArg.sortDescFn⟩
  | `isSorted     => some ⟨false,
      if isProp then `Qed.qedIsSortedKey else `Qed.qedIsSortedKeyB,
      if isProp then `Qed.qedIsSortedCmp else `Qed.qedIsSortedCmpB,
      if isProp then `Qed.QedOrdArg.isSortedFn else `Qed.QedOrdArg.isSortedBFn⟩
  | `isSortedDesc => some ⟨false,
      if isProp then `Qed.qedIsSortedDescKey else `Qed.qedIsSortedDescKeyB,
      if isProp then `Qed.qedIsSortedDescCmp else `Qed.qedIsSortedDescCmpB,
      if isProp then `Qed.QedOrdArg.isSortedDescFn else `Qed.QedOrdArg.isSortedDescBFn⟩
  | `isMinOf      => some ⟨true, `Qed.qedIsMinOfKey, `Qed.qedIsMinOfCmp, `Qed.QedOrdArg.isMinOfFn⟩
  | `isMaxOf      => some ⟨true, `Qed.qedIsMaxOfKey, `Qed.qedIsMaxOfCmp, `Qed.QedOrdArg.isMaxOfFn⟩
  | _             => none

@[noinline] def mkCollOrdAppPure (spec : CollOrdSpec) (recv : Term) (extraPrefix? : Option Term)
    (optArg? : Option (Term × CollArgKind)) : PureQuotM Term := do
  let (fnId, keyT) := match optArg? with
    | none              => (mkCIdent spec.keyFn, mkCIdent `id)
    | some (t, .lam1)   => (mkCIdent spec.keyFn, t)
    | some (t, .lam2)   => (mkCIdent spec.cmpFn, t)
    | some (t, .other)  => (mkCIdent spec.argFn, t)
  match extraPrefix? with
  | some pfx => `($fnId $pfx $recv $keyT)
  | none     => `($fnId $recv $keyT)

@[noinline, nospecialize] def tryLowerCollectionCall {m : Type → Type} [Monad m]
    (qctx : PureQuotCtx) (go : ExprMode → Syntax → m Term) (finish : Term → Term) (mode : ExprMode)
    (calleeStx : Syntax) (rawArgs : Array Syntax) : m (Option Term) := do
  if !rawArgs.all (·.getKind == ``qedCallArgPos) then return none
  let lowerOptKey (a? : Option Syntax) : m (Option (Term × CollArgKind)) := match a? with
    | none => pure none
    | some a => return some (← go .val (a.getArg 0), classifyCollArgStx a)
  let methodRecv? : Option (Syntax × Name) :=
    if calleeStx.getKind == ``qedProj && (calleeStx.getArg 2).isIdent then
      some (calleeStx.getArg 0, (calleeStx.getArg 2).getId.eraseMacroScopes)
    else if calleeStx.getKind == ``qedIdent then
      match (calleeStx.getArg 0).getId.eraseMacroScopes with
      | .str pfx s =>
          if pfx != .anonymous && nameRootStartsLower pfx then
            some (calleeStx.setArg 0 (mkIdentFrom (calleeStx.getArg 0) pfx), Name.mkSimple s)
          else none
      | _ => none
    else none
  if let some (recvStx, nm) := methodRecv? then
    let strCall (fn : Name) (n : Nat) : m (Option Term) := do
      if rawArgs.size != n then return none
      let rT ← go .val recvStx; let aTs ← mapArrM rawArgs fun a => go .val (a.getArg 0)
      return some (finish (qctx.runPure `($(mkCIdent fn) $rT $aTs*)))
    let strOpt ← match nm, rawArgs.size with
      | `startsWith, 1 => strCall `Qed.Str.startsWith 1 | `endsWith, 1 => strCall `Qed.Str.endsWith 1
      | `split, 1 => strCall `Qed.Str.split 1 | `replace, 2 => strCall `Qed.Str.replace 2
      | `toLower, 0 => strCall `Qed.QedCaseConv.toLower 0 | `toUpper, 0 => strCall `Qed.QedCaseConv.toUpper 0
      | `contains, 1 => do
          let rT ← go .val recvStx; let aT ← go .val (rawArgs[0]!.getArg 0)
          pure (some (finish (qctx.runPure `($(mkCIdent `Qed.Lang.QedMem.mem) $aT $rT))))
      | _, _ => pure none
    if strOpt.isSome then return strOpt
    let some spec := collOrdSpec? nm mode.isProp | return none
    if !spec.takesRes && (rawArgs.size == 0 || rawArgs.size == 1) then
      let recvT ← go .val recvStx
      let optK ← lowerOptKey rawArgs[0]?
      return some (finish (qctx.runPure (mkCollOrdAppPure spec recvT none optK)))
    if spec.takesRes && (rawArgs.size == 1 || rawArgs.size == 2) then
      let resT ← go .val recvStx
      let xsT ← go .val (rawArgs[0]!.getArg 0)
      let optK ← lowerOptKey rawArgs[1]?
      return some (finish (qctx.runPure (mkCollOrdAppPure spec xsT (some resT) optK)))
    return none
  if calleeStx.getKind == ``qedIdent then
    let nm := (calleeStx.getArg 0).getId.eraseMacroScopes
    if (nm == `filter || nm == `map) && rawArgs.size == 2 then
      let xsT ← go .val (rawArgs[0]!.getArg 0)
      let fnT ← go .val (rawArgs[1]!.getArg 0)
      let mId := mkIdent nm
      return some (finish (qctx.runPure `(($xsT).$mId:ident $fnT)))
    if (nm == `min || nm == `max) && rawArgs.size == 2 && classifyCollArgStx rawArgs[1]! == .other then
      let aT ← go .val (rawArgs[0]!.getArg 0)
      let bT ← go .val (rawArgs[1]!.getArg 0)
      let runId := mkCIdent (if nm == `min then `Qed.QedMin2.run else `Qed.QedMax2.run)
      return some (finish (qctx.runPure `($runId $aT $bT)))
    let some spec := collOrdSpec? nm mode.isProp | return none
    if !spec.takesRes && (rawArgs.size == 1 || rawArgs.size == 2) then
      let xsT ← go .val (rawArgs[0]!.getArg 0)
      let optK ← lowerOptKey rawArgs[1]?
      return some (finish (qctx.runPure (mkCollOrdAppPure spec xsT none optK)))
    if spec.takesRes && (rawArgs.size == 2 || rawArgs.size == 3) then
      let resT ← go .val (rawArgs[0]!.getArg 0)
      let xsT ← go .val (rawArgs[1]!.getArg 0)
      let optK ← lowerOptKey rawArgs[2]?
      return some (finish (qctx.runPure (mkCollOrdAppPure spec xsT (some resT) optK)))
  return none

@[noinline] def mkRecLitPure (base? : Option Term) (fIds : Array Ident) (fVals : Array Term) : PureQuotM Term :=
  match base? with
  | some b => if fIds.isEmpty then pure b else `(qedRecUpd($b with [$[$fIds:ident],*][$[$fVals:term],*]))
  | none => if fIds.isEmpty then `({}) else `({ $[$fIds:ident := $fVals:term],* })

def builtinQualCall? : Name → Option (Name × Nat)
  | `Db.sqlIdent? | `SqlIdent.ofString? => some (`Qed.Server.Db.SqlIdent.ofString?, 1)
  | `Bytes.ctEq => some (`Qed.Bytes.ctEq, 2)
  | `Str.ctEq   => some (`Qed.Str.ctEq, 2)
  | _ => none

@[noinline, nospecialize] def lowerCallExpr {m : Type → Type} [Monad m]
    (qctx : PureQuotCtx) (hooks : LowerHooks m) (go : ExprMode → Syntax → m Term) (finish : Term → Term) (mode : ExprMode) (stx : Syntax) : m Term := do
  let (calleeStx, rawArgs) := (stx.getArg 0, (stx.getArg 2).getSepArgs)
  if let some custom ← hooks.lowerCall stx calleeStx rawArgs mode go then return custom
  if let some collT ← tryLowerCollectionCall qctx go finish mode calleeStx rawArgs then return collT
  if calleeStx.getKind == ``qedIdent then
    if let some (targetNm, arity) := builtinQualCall? (calleeStx.getArg 0).getId.eraseMacroScopes then
      if rawArgs.size == arity && rawArgs.all (·.getKind == ``qedCallArgPos) then
        let argTs ← mapArrM rawArgs fun a => go .val (a.getArg 0)
        return finish (qctx.runPure `($(mkCIdent targetNm) $argTs*))
  if calleeStx.getKind == ``qedIdent && (calleeStx.getArg 0).getId.eraseMacroScopes == `url &&
      rawArgs.size == 1 && rawArgs[0]!.getKind == ``qedCallArgPos && (rawArgs[0]!.getArg 0).getKind == ``qedLitStr then
    let info := SourceInfo.fromRef stx
    return finish ⟨Syntax.node info `Qed.Jsx.qedUrlLit #[calleeStx.getArg 0, Syntax.atom info "(", (rawArgs[0]!.getArg 0).getArg 0, Syntax.atom info ")"]⟩
  if calleeStx.getKind == ``qedIdent && (calleeStx.getArg 0).getId.eraseMacroScopes == `range && rawArgs.all (·.getKind == ``qedCallArgPos) then
    let argTs ← mapArrM rawArgs fun a => go .val (a.getArg 0)
    match qctx.runPure (mkRangeCallPure argTs) with
    | some t => return finish t
    | none => return ← hooks.throwErr stx "`range(...)` expects 1, 2, or 3 arguments: `range(stop)`, `range(start, stop)`, or `range(start, stop, step)`"
  if rawArgs.any (·.getKind == ``qedCallArgNamed) then
    let calleeT ← go .val calleeStx
    if rawArgs.all (·.getKind == ``qedCallArgNamed) then
      let fIds : Array Ident := rawArgs.map (⟨·[0]⟩)
      let fVals ← mapArrM rawArgs fun a => do hooks.wrapNamedField (← go .val (a.getArg 2))
      return finish (qctx.runPure `(qedNamedCall($calleeT, [$[$fIds:ident],*], [$[$fVals:term],*])))
    let argNodes ← mapArrM rawArgs fun a => do
      if a.getKind == ``qedCallArgNamed then
        let fid : Ident := ⟨a.getArg 0⟩
        let fv ← hooks.wrapNamedField (← go .val (a.getArg 2))
        return (qctx.runPure `(Lean.Parser.Term.namedArgument| ($fid:ident := $fv))).raw
      else return (← go .val (a.getArg 0)).raw
    let info := SourceInfo.fromRef stx
    return finish ⟨Syntax.node info ``Lean.Parser.Term.app #[calleeT.raw, Syntax.node info nullKind argNodes]⟩
  let calleeTerm ← go .val calleeStx
  let isPropAll := mode == .propInv && ((calleeStx.getKind == ``qedProj && (calleeStx.getArg 2).isIdent && [`all, `any].contains (calleeStx.getArg 2).getId) ||
    (calleeStx.getKind == ``qedIdent && match (calleeStx.getArg 0).getId with | .str _ "all" | .str _ "any" => true | _ => false))
  let argTerms ← mapArrM rawArgs fun a => let u := unwrapParens1 (a.getArg 0); go (if isPropAll && (u.getKind == ``qedLam1 || u.getKind == ``qedLamN) then .propInv else .val) (a.getArg 0)
  return finish (qctx.runPure (mkAppTermsPure calleeTerm argTerms))

@[noinline, nospecialize] def lowerCmpExpr {m : Type → Type} [Monad m]
    (qctx : PureQuotCtx) (hooks : LowerHooks m) (lowerValOp : Syntax → m Term) (mode : ExprMode) (stx : Syntax) : m Term := do
  let rec goLinks (prev : Syntax) (acc? : Option Term) : List Syntax → m Term
    | [] => match acc? with | some t => pure t | none => hooks.throwErr stx "empty comparison"
    | lk :: rest => do
        let opStr := cmpOpKind (lk.getArg 0); let rhsStx := lk.getArg 1
        let (lS, rS) := if ["==", "!=", "is", "is not"].contains opStr && isNoneExpr prev && !isNoneExpr rhsStx then (rhsStx, prev) else (prev, rhsStx)
        let uR := unwrapParens1 rS
        let cur ← if (opStr == "in" || opStr == "not in") && uR.getKind == ``qedArrLit then do
            let aT ← lowerValOp lS
            let elems ← mapArrM (uR.getArg 1).getSepArgs lowerValOp
            pure (qctx.runPure do mkCmpSinglePure mode opStr aT (← `([$[$elems],*])) true)
          else pure (qctx.runPure (mkCmpSinglePure mode opStr (← lowerValOp lS) (← lowerValOp rS)))
        let next := match acc? with | none => cur | some acc => qctx.runPure (if mode.isProp then mkBinNode `«term_∧_» "∧" acc cur false else mkBinNode `«term_&&_» "&&" acc cur false)
        goLinks rhsStx (some next) rest
  goLinks (stx.getArg 0) none (stx.getArg 1).getArgs.toList

@[noinline, nospecialize] def lowerFStrExpr {m : Type → Type} [Monad m]
    (qctx : PureQuotCtx) (go : ExprMode → Syntax → m Term) (args : Array Syntax) : m Term := do
  let rec loop (acc? : Option Term) : List Syntax → m Term
    | [] => pure (acc?.getD (Syntax.mkStrLit ""))
    | ch :: rest => do
        let part? : Option Term ← if let some litStr := ch.isInterpolatedStrLit? then
            pure (if litStr.isEmpty then none else some (Syntax.mkStrLit litStr))
          else let t ← go .val ch; pure (some (qctx.runPure `(toString ($qValId $t))))
        let next? := match acc?, part? with | _, none => acc? | none, some p => some p | some acc, some p => some (qctx.runPure `($acc ++ $p))
        loop next? rest
  loop none args.toList

@[noinline, nospecialize] def lowerAndOrExpr {m : Type → Type} [Monad m]
    (qctx : PureQuotCtx) (hooks : LowerHooks m) (go : ExprMode → Syntax → m Term) (isAnd : Bool) (mode : ExprMode) (stx : Syntax) : m Term := do
  let subMode := if mode.isProp then mode else .boolCond
  let (a, b) := (← go subMode (stx.getArg 0), ← go subMode (stx.getArg 2))
  let h? ← if (mode == .propGuard || (!mode.isProp && isAnd)) && exprHasIndex (stx.getArg 2) then some <$> hooks.freshIdent (if isAnd then "_qedAnd" else "_qedOr") else pure none
  return qctx.runPure (mkAndOrPure isAnd mode h? a b)

@[noinline, nospecialize] def lowerLamExpr {m : Type → Type} [Monad m]
    (qctx : PureQuotCtx) (hooks : LowerHooks m) (go : ExprMode → Syntax → m Term) (isLam1 : Bool) (mode : ExprMode) (stx : Syntax) : m Term := do
  let pRaw : Array (Syntax × Option Syntax) := if isLam1 then #[(stx.getArg 0, none)]
    else (stx.getArg 1).getSepArgs.map fun p => (p.getArg 0, if (p.getArg 1).getNumArgs == 2 then some ((p.getArg 1).getArg 1) else none)
  let body ← hooks.withLocals (pRaw.flatMap fun (b, _) => (collectQedPatIds b).map (·.toString))
    (go (if mode == .propInv then .propInv else .val) (stx.getArg (if isLam1 then 2 else 4)))
  let entries ← mapArrM pRaw fun (b, tyOpt?) => match tyOpt? with | some tyStx => return (b, some (← hooks.lowerType tyStx)) | none => pure (b, none)
  return qctx.runPure (mkLamPure entries body)

@[noinline, nospecialize] partial def lowerQedExprGo {m : Type → Type} [Monad m] [MonadRef m]
    (qctx0 : PureQuotCtx) (hooks : LowerHooks m) (mode : ExprMode) (stx : Syntax) : m Term := withRef stx do
  let qctx := { qctx0 with ref := stx }; let go := lowerQedExprGo qctx hooks
  let lowerValOp (s : Syntax) : m Term := do let t ← go .val s; return if isPlainLiteralOrCtor s then t else qctx.runPure `($qValId $t)
  let finish (t : Term) : Term := qctx.runPure (finishTermModePure mode t)
  let lowerOptElse (ref : Syntax) (elseExpr? : Option Syntax) (thenStx : Syntax) (thenT : Term) (errMsg : String) : m Term :=
    if let some elseStx := elseExpr? then go mode elseStx
    else if hooks.allowOptElse then hooks.optElseFallback thenStx thenT else hooks.throwErr ref errMsg
  match stx.getKind with
  | .str (.str (.str .anonymous "Qed") "Lang") k =>
    match k with
    | "qedRawTerm" => return ⟨stx.getArg 1⟩
    | "qedSqlIdentLit" => return qctx.runPure `($(mkCIdent `Qed.Server.Db.SqlIdent.mk) $(⟨stx.getArg 1⟩) rfl)
    | "qedLitDur" =>
      match parseDurationLitMs? stx with
      | .ok (_, _, ms) => return qctx.runPure `($(mkCIdent `Qed.Duration.mk) $(Syntax.mkNumLit (toString ms)))
      | .error e => hooks.throwErr stx e
    | "qedLitNum" | "qedLitSci" | "qedLitStr" | "qedLitChar" => return ⟨stx.getArg 0⟩
    | "qedFStr" => lowerFStrExpr qctx go (stx.getArg 1).getArgs
    | "qedArrLit" =>
      let elems ← mapArrM (stx.getArg 1).getSepArgs fun e => do hooks.lowerArrElem (← go .val e)
      return qctx.runPure (mkArrLitPure hooks.useDirectArray elems)
    | "qedBrace" =>
      if let some dictPairs := matchBraceDict? stx then
        let mkPair (ks vs : Syntax) : m Term := do let (kt, vt) := (← go .val ks, ← go .val vs); return qctx.runPure (buildTupleValPure #[kt, vt])
        let pairs ← mapArrM dictPairs fun (ks, vs) => mkPair ks vs
        return qctx.runPure (mkDictLitPure stx pairs)
      else
        let (baseStx?, fields) := (matchBraceRec? stx).getD (none, #[])
        let fIds : Array Ident := fields.map (⟨·[0]⟩)
        let ops := fields.map fun f => ((f.getArg 1).reprint.getD "=").trimAscii.toString
        let hasCompound := ops.any (· != "=")
        if hasCompound && baseStx?.isNone then
          let badIdx := (ops.findIdx? (· != "=")).getD 0
          return ← hooks.throwErr fields[badIdx]! s!"`{ops[badIdx]!}` in record literal requires a base record (`\{ base with field {ops[badIdx]!} val }`) or database `.update(\{ ... })` / `.updateOne(\{ ... })`"
        let base? ← baseStx?.mapM (go .val)
        if hasCompound then
          let baseId ← hooks.freshIdent "_qedRec"
          let fVals ← mapArrM (fields.zip ops) fun (f, op) => do
            let rhsT ← go .val (f.getArg 2)
            let combined ← if op == "=" then pure rhsT else
              match applyAssignOpPure qctx (f.getArg 1) op (qctx.runPure `(($baseId).$(⟨f.getArg 0⟩):ident)) rhsT with
              | .ok t => pure t | .error (ref, msg) => hooks.throwErr ref msg
            hooks.wrapNamedField combined
          let baseT := base?.get!
          return qctx.runPure do let recT ← mkRecLitPure (some ⟨baseId.raw⟩) fIds fVals; `(let $baseId:ident := $baseT; $recT)
        else
          let fVals ← mapArrM fields fun f => do hooks.wrapNamedField (← go .val (f.getArg 2))
          return qctx.runPure (mkRecLitPure base? fIds fVals)
    | "qedFieldSetter" => hooks.throwErr stx s!"`({(stx.getArg 1).getId} = _)` is a component field setter and can only be used inside a `component`"
    | "qedParen" =>
      if let some (eStx, tyStx) := matchParenAscr? stx then
        let (eT, tyT) := (← go mode eStx, ← hooks.lowerType tyStx); return qctx.runPure `(($eT : $tyT))
      else
        let elems := (unwrapParenElems? stx).getD #[]
        if elems.size == 1 then go mode elems[0]! else return qctx.runPure (buildTupleValPure (← mapArrM elems (go .val)))
    | "qedPlaceholder" => return qctx.runPure `(_)
    | "qedDotIdent"    => return finish ⟨Syntax.node (.fromRef stx) ``Lean.Parser.Term.dotIdent #[Syntax.atom (.fromRef stx) ".", stx.getArg 1]⟩
    | "qedIdent"  =>
      let id : Ident := ⟨stx.getArg 0⟩
      match id.getId.eraseMacroScopes with
      | .str pfx "length" =>
        if pfx == .anonymous then hooks.lowerIdent stx id mode else
        let objId : Ident := match id.raw with | .ident info rv _ pre => ⟨.ident info rv pfx pre⟩ | _ => mkIdentFrom id pfx (canonical := true)
        let objT ← hooks.lowerIdent stx objId .val
        return finish (qctx.runPure (if objT.raw.isIdent && objT.raw.getId.eraseMacroScopes == pfx then `(qedLength($objT, $id)) else `(qedLength($objT))))
      | _ => hooks.lowerIdent stx id mode
    | "qedUnwrap" => hooks.lowerUnwrap stx (stx.getArg 0) mode
    | "qedAwait"  => hooks.lowerAwait stx (stx.getArg 1) mode
    | "qedIndex"  =>
      let (arrT, idxT) := (← go .val (stx.getArg 0), ← go .val (stx.getArg 2))
      if (stx.getArg 4).getNumArgs > 0 then hooks.lowerIndexOpt stx arrT idxT mode else hooks.lowerIndex stx arrT idxT mode
    | "qedProj"   =>
      let (objT, fld) := (← go .val (stx.getArg 0), stx.getArg 2)
      if fld.isIdent && fld.getId.eraseMacroScopes == `length then return finish (qctx.runPure `(qedLength($objT)))
      else hooks.lowerProj stx objT fld mode
    | "qedCall"   => lowerCallExpr qctx hooks go finish mode stx
    | "qedNeg"    => let a ← lowerValOp (stx.getArg 1); return qctx.runPure (mkUnNode `«term-_» "-" a)
    | "qedBitNot" => let a ← lowerValOp (stx.getArg 1); return qctx.runPure (mkUnNode `«term~~~_» "~~~" a)
    | "qedPow" | "qedMulOp" | "qedAddOp" | "qedShiftOp" | "qedBitAnd" | "qedBitXor" | "qedBitOr" =>
      return qctx.runPure (mkBinOpPure (stx.getArg 1).getAtomVal (← lowerValOp (stx.getArg 0)) (← lowerValOp (stx.getArg 2)))
    | "qedCons" =>
      let (hd, tl) := (← go .val (stx.getArg 0), ← go .val (stx.getArg 2))
      return qctx.runPure `(List.cons $hd $tl)
    | "qedCoalesce" =>
      let (a, b) := (← go .val (stx.getArg 0), ← go .val (stx.getArg 2))
      return finish (qctx.runPure (mkCoalescePure a b))
    | "qedCmp" => lowerCmpExpr qctx hooks lowerValOp mode stx
    | "qedNot" =>
      let a ← go (if mode.isProp then mode else .boolCond) (stx.getArg 1)
      return qctx.runPure (if mode.isProp then mkUnNode `«term¬_» "¬" a else mkUnNode `term!_ "!" a)
    | "qedAnd" | "qedOr" => lowerAndOrExpr qctx hooks go (k == "qedAnd") mode stx
    | "qedImp" =>
      let sub := if mode.isProp then mode else .boolCond; let (a, b) := (← go sub (stx.getArg 0), ← go sub (stx.getArg 2))
      return qctx.runPure (if mode.isProp then mkBinNode ``Lean.Parser.Term.arrow "→" a b false else do mkBinNode `«term_||_» "||" (← mkUnNode `term!_ "!" a) b false)
    | "qedTernary" | "qedExprIf" =>
      if k == "qedExprIf" then
        if let some (patStx, scrutStx) := matchIfCondLet? (stx.getArg 1) then
          let (patT, scrutT) := (← hooks.lowerPat patStx, ← go .val scrutStx)
          let thenT ← hooks.withLocals ((collectQedPatIds patStx).map (·.toString)) (go mode (stx.getArg 3))
          let elseT ← lowerOptElse stx (desugarExprElifs? (stx.getArg 4).getArgs (stx.getArg 5)) (stx.getArg 3) thenT "`if let pat = expr: ...` expression requires `else:` here"
          return qctx.runPure (mkIfLetTermPure patT scrutT thenT elseT)
      let (cI, tI, elseExpr?, err) := if k == "qedTernary" then
          (2, 0, extractOptElseExpr? (stx.getArg 3), "conditional expression `a if cond else b` requires an `else` branch here")
        else (1, 3, desugarExprElifs? (stx.getArg 4).getArgs (stx.getArg 5), "`if cond: ...` expression requires `else:` here")
      if k == "qedExprIf" && mode.isProp && elseExpr?.isNone && hooks.allowOptElse then
        let (condT, thenT) := (← go .propInv (stx.getArg cI), ← go mode (stx.getArg tI)); return qctx.runPure (mkBinNode ``Lean.Parser.Term.arrow "→" condT thenT false)
      else
        let (hIf, condT, thenT) := (← hooks.freshIdent "_qedIf", ← go .propGuard (stx.getArg cI), ← go mode (stx.getArg tI))
        let elseT ← lowerOptElse stx elseExpr? (stx.getArg tI) thenT err
        return qctx.runPure (mkIfTermPure hIf condT thenT elseT)
    | "qedLam1" | "qedLamN" => lowerLamExpr qctx hooks go (k == "qedLam1") mode stx
    | "qedQuantIn" =>
      let (bStx, arrT) := (stx.getArg 1, ← go .val (stx.getArg 3))
      let bId ← match patVarIdent? bStx with | some id => pure id | none => hooks.freshIdent "_qedEl"
      let bodyT ← hooks.withLocals ((collectQedPatIds bStx).map (·.toString)) (go (if mode.isProp then mode else .boolCond) (stx.getArg 5))
      return qctx.runPure (mkAllAnyInPure (isQuantAll stx) mode bId bStx arrT bodyT)
    | "qedQuantVars" =>
      let isAll := isQuantAll stx
      unless mode.isProp do return ← hooks.throwErr stx s!"`{if isAll then "all" else "any"} x, y: ...` without `in` is only valid in invariants and logical propositions; for a runtime check over a collection, write `{if isAll then "all" else "any"} x in items: ...`"
      let rawVs := (stx.getArg 1).getSepArgs
      let bodyT ← hooks.withLocals (rawVs.map fun v => (qedAllVarIdent v).getId.toString) (go mode (stx.getArg 3))
      let entries ← mapArrM rawVs fun vStx => do
        let vid := qedAllVarIdent vStx
        if vStx.getKind == `Qed.Lang.qedAllVarTyped then return (vid, some (← hooks.lowerType (vStx.getArg 2))) else pure (vid, none)
      return qctx.runPure (mkQuantVarsPure isAll entries bodyT)
    | "qedExprLet" =>
      let bStx := stx.getArg 1; let valT ← go .val (stx.getArg 4); let optTy := stx.getArg 2
      let ty? ← if optTy.getNumArgs == 2 then some <$> hooks.lowerType (optTy.getArg 1) else pure none
      let bodyT ← hooks.withLocals ((collectQedPatIds bStx).map (·.toString)) (go mode (stx.getArg 6))
      return qctx.runPure (mkLetBindTerm bStx ty? valT bodyT)
    | "qedExprMatch" =>
      let scruts ← mapArrM (stx.getArg 1).getSepArgs (go .val)
      let alts ← mapArrM (stx.getArg 3).getArgs fun c => do
        let altStxs := extractCasePatAlts (c.getArg 1)
        let altTerms ← mapArrM altStxs (mapArrM · hooks.lowerPat)
        let rhs ← hooks.withLocals ((collectCasePatIds altStxs).map (·.toString)) (go mode (c.getArg 3))
        return qctx.runPure (mkMatchAltFromAlts altTerms rhs)
      return qctx.runPure (mkMatchTermPure scruts alts)
    | "qedExprFor" =>
      let (patStx, bodyStx) := (stx.getArg 1, stx.getArg 5); let xsT ← go .val (stx.getArg 3)
      let bodyT ← hooks.withLocals ((collectQedPatIds patStx).map (·.toString)) (go .val bodyStx)
      let t ← if patStx.getKind == ``qedPatIdent && (patStx.getArg 1).getNumArgs == 0 then
          pure (qctx.runPure (mkForMapTermPure stx xsT bodyT (some ⟨patStx.getArg 0⟩) none))
        else pure (qctx.runPure (mkForMapTermPure stx xsT bodyT none (some (← hooks.lowerPat patStx))))
      hooks.wrapForMap bodyStx bodyT t
    | _ => hooks.lowerJsx stx mode
  | _ => hooks.lowerJsx stx mode

/-- Unified lowerer for all `qedExpr` nodes across `server`, `component`, `schema`, `invariant`, and JSX. -/
@[noinline, nospecialize] def lowerQedExpr {m : Type → Type} [Monad m] [MonadQuotation m] (hooks : LowerHooks m) (mode : ExprMode) (stx : Syntax) : m Term := do
  lowerQedExprGo (← getPureQuotCtx) hooks mode stx

@[noinline] def lowerSimpleQedExpr (mode : ExprMode) (stx : Syntax) (allowOptElse := false) (optElseFallback : MacroM Term := `(()))
    (lowerJsx? : Option (Syntax → ExprMode → MacroM Term) := none) (wrapNamedField : Term → MacroM Term := fun t => runPureQuot `(qedAutoField($t)))
    (lowerIndex? : Option (Syntax → Term → Term → ExprMode → MacroM Term) := none) : MacroM Term :=
  let base := LowerHooks.mkDefault Macro.throwErrorAt
  lowerQedExpr { base with
    lowerIndex := lowerIndex?.getD base.lowerIndex, lowerJsx := lowerJsx?.getD base.lowerJsx,
    wrapNamedField, lowerType := fun t => return (← lowerQedType t false).1, lowerPat := lowerQedPat,
    allowOptElse, optElseFallback := fun _ _ => optElseFallback } mode stx

/-! ## Shared Visibility & Mutable-Local / Loop Lowering Helpers -/

@[noinline] partial def markCmdPrivatePure (cmd : TSyntax `command) : PureQuotM (TSyntax `command) := do
  let raw := cmd.raw
  if raw.getKind == ``Lean.Parser.Command.declaration then
    let mods := raw.getArg 0
    if mods.getKind == ``Lean.Parser.Command.declModifiers then
      let vis := mods.getArg 2
      if vis.getNumArgs == 0 then return ⟨raw.setArg 0 (mods.setArg 2 (vis.setArgs #[(← `(Lean.Parser.Command.visibility| private)).raw]))⟩
  else if raw.getKind == ``Lean.Parser.Command.in then
    return ⟨raw.setArg 2 (← markCmdPrivatePure ⟨raw.getArg 2⟩).raw⟩
  return cmd

@[noinline] def markCmdPrivate (cmd : TSyntax `command) : Elab.Command.CommandElabM (TSyntax `command) := Lang.runPQ (markCmdPrivatePure cmd)
@[noinline] def checkModuleQedImport (ref : Syntax) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  if !env.header.isModule then return
  if env.contains `Qed.Html && !(env.setExporting true).contains `Qed.Html then
    throwErrorAt ref "in a `module` file, Qed declarations are exported publicly and require `public import Qed` instead of private `import Qed`"
@[noinline] def withQedPublicScope {α : Type} (isPrivate : Bool := false) (ref : Syntax := Syntax.missing)
    (k : Elab.Command.CommandElabM α) : Elab.Command.CommandElabM α := do
  let env ← getEnv
  if !env.header.isModule || isPrivate then return ← k
  checkModuleQedImport ref
  let openCmd ← Lang.runPQ `(command| @[expose] public section)
  let closeCmd ← Lang.runPQ `(command| end)
  Elab.Command.elabCommand openCmd
  try k finally Elab.Command.elabCommand closeCmd
@[noinline] def elabQedPublicCmds (cmds : Array (TSyntax `command)) (isPrivate : Bool := false) : Elab.Command.CommandElabM Unit := do
  if cmds.isEmpty then return
  withQedPublicScope isPrivate cmds[0]!.raw do
    Lang.foldlCmd cmds () fun _ c => do
      let c' ← if isPrivate then markCmdPrivate c else pure c
      Elab.Command.elabCommand c'
@[noinline, nospecialize] def withQedExporting {m : Type → Type} [Monad m] [MonadEnv m] [MonadFinally m] [MonadOptions m]
    (isPrivate : Bool := false) (k : m α) : m α :=
  Lean.withExporting (isExporting := !isPrivate) k
@[noinline] def elabCmdWithVis (isPrivate : Bool) (cmd : TSyntax `command) : Elab.Command.CommandElabM Unit :=
  elabQedPublicCmds #[cmd] isPrivate
def extractOptDoc (optDoc : Syntax) : Option (TSyntax ``Lean.Parser.Command.docComment) :=
  if optDoc.getNumArgs == 1 then some ⟨optDoc.getArg 0⟩ else none

def isRangeCallExpr (stx : Syntax) : Bool :=
  let u := unwrapParens1 stx
  u.getKind == ``qedCall && (u.getArg 0).getKind == ``qedIdent && ((u.getArg 0).getArg 0).getId.eraseMacroScopes == `range

partial def parseLValStx? (stx : Syntax) : Option (Ident × Array LValPathStep) :=
  let u := unwrapParens1 stx
  match u.getKind with
  | ``qedIdent =>
      let idStx := u.getArg 0
      match idStx.getId.eraseMacroScopes.components with
      | [] => none
      | [_] => some (⟨idStx⟩, #[])
      | root :: rest =>
          some (mkIdentFrom idStx root (canonical := true), rest.toArray.map fun f => .field (mkIdentFrom idStx f (canonical := true)))
  | ``qedProj =>
      if (u.getArg 2).isIdent then
        (parseLValStx? (u.getArg 0)).map fun (r, ps) => (r, ps.push (.field ⟨u.getArg 2⟩))
      else none
  | ``qedIndex =>
      if (u.getArg 4).getNumArgs == 0 then
        (parseLValStx? (u.getArg 0)).map fun (r, ps) => (r, ps.push (.index (u.getArg 2)))
      else none
  | _ => none

def tryMatchLocalMut? (muts : Array Ident) (stmt : Syntax) : Option LocalMutAction :=
  let asMutPath (e : Syntax) : Option (Ident × Array LValPathStep) :=
    match parseLValStx? e with
    | some (rootId, path) =>
        let nm := rootId.getId.eraseMacroScopes
        if muts.any (·.getId.eraseMacroScopes == nm) then some (rootId, path) else none
    | none => none
  match stmt.getKind with
  | ``qedStmtAssign => (asMutPath (stmt.getArg 0)).map fun (id, p) => .assign id p (((stmt.getArg 1).reprint.getD "=").trimAscii.toString) (stmt.getArg 2)
  | ``qedStmtExpr =>
      let e := stmt.getArg 0
      match matchPushCall? e with
      | some (tgt, arg) => (asMutPath tgt).map fun (id, p) => .push id p arg
      | none => (matchRemoveCall? e).bind fun (tgt, arg) => (asMutPath tgt).map fun (id, p) => .remove id p arg
  | _ => none

@[noinline] partial def buildLValUpdatePure (cur : Term) (steps : Array LValTermStep) (mkLeaf : Term → PureQuotM Term) (needsCurLeaf : Bool := true)
    (wrapField : Term → PureQuotM Term := fun t => `(qedAutoField($t))) (mkGetElem : Term → Term → PureQuotM Term := fun a i => `(qedGetAt($a, $i)))
    (mkSetElem : Term → Term → Term → PureQuotM Term := fun a i v => `(qedSetAt($a, $i, $v))) (idx : Nat := 0) : PureQuotM Term := do
  if h : idx < steps.size then
    match steps[idx] with
    | .field fid =>
        let wrapped ← wrapField (← buildLValUpdatePure (← `(($cur).$fid:ident)) steps mkLeaf needsCurLeaf wrapField mkGetElem mkSetElem (idx + 1))
        `(qedRecUpd($cur with [$fid:ident][$wrapped]))
    | .index idxT =>
        if idx + 1 == steps.size then
          mkSetElem cur idxT (← mkLeaf (← if needsCurLeaf then mkGetElem cur idxT else `(_)))
        else
          let elemId := mkIdent (Name.mkSimple s!"_qedElem_{idx}")
          let inner ← buildLValUpdatePure ⟨elemId.raw⟩ steps mkLeaf needsCurLeaf wrapField mkGetElem mkSetElem (idx + 1)
          `(let $elemId:ident := $(← mkGetElem cur idxT); $(← mkSetElem cur idxT inner))
  else mkLeaf cur

@[noinline] def applyLocalMutTermPathPure (qctx : PureQuotCtx) (act : LocalMutAction) (steps : Array LValTermStep) (rhsTerm : Term)
    (wrapField : Term → PureQuotM Term := fun t => `(qedAutoField($t))) (mkGetElem : Term → Term → PureQuotM Term := fun a i => `(qedGetAt($a, $i)))
    (mkSetElem : Term → Term → Term → PureQuotM Term := fun a i v => `(qedSetAt($a, $i, $v))) : Except (Syntax × String) Term := do
  let rootId := act.targetIdent
  if let .assign _ _ op _ := act then if op != "=" && (assignOpToBinKind? op).isNone then return ← .error (rootId, s!"unsupported assignment operator `{op}`")
  let needsCurLeaf := match act with | .assign _ _ op _ => op != "=" | _ => true
  .ok <| qctx.runPure <| buildLValUpdatePure ⟨rootId.raw⟩ steps (needsCurLeaf := needsCurLeaf) (wrapField := wrapField) (mkGetElem := mkGetElem) (mkSetElem := mkSetElem) fun curLeaf => do
    match act with
    | .assign _ _ op _ => if op == "=" then pure rhsTerm else match assignOpToBinKind? op with | some k => mkBinOpPure k curLeaf rhsTerm | none => pure rhsTerm
    | .push _ _ _ => `(($curLeaf).push $(← wrapField rhsTerm))
    | .remove _ _ _ => `(($curLeaf).remove $rhsTerm)

@[noinline] def lowerForLoopPat? (qctx : PureQuotCtx) (bStx : Syntax) : Except (Syntax × String) (Option Term) :=
  if isIrrefutableLetPat bStx then .ok none else some <$> lowerQedPatPure qctx bStx

@[noinline] def mkForLoopLamPure (elemPfx : String) (stParam : Ident) (bStx : Syntax) (bodyWithUnpack : Term) (patT? : Option Term := none) : PureQuotM Term := do
  if let some id := patVarIdent? bStx then `(fun $stParam:ident $id:ident => $bodyWithUnpack)
  else if let some patT := patT? then
    let elemId := mkIdent (Name.mkSimple elemPfx)
    `(fun $stParam:ident $elemId:ident => match $elemId:ident with | $patT:term => $bodyWithUnpack)
  else if bStx.getKind == ``qedPatParen then
    let elemId := mkIdent (Name.mkSimple elemPfx)
    let pat ← lowerLetBinderPatPure bStx
    `(fun $stParam:ident $elemId:ident => let $pat:term := $elemId:ident; $bodyWithUnpack)
  else `(fun $stParam:ident _ => $bodyWithUnpack)

partial def collectMutatedInNode (shadowed : Std.HashSet Name) (node : Syntax) (acc : Std.HashSet Name) : Std.HashSet Name :=
  if node.getKind == `Qed.Lang.suite then collectMutatedInStmts shadowed (suiteStmts node) 0 acc
  else node.getArgs.foldl (fun a ch => collectMutatedInNode shadowed ch a) acc
where
  addNames (s : Std.HashSet Name) (ns : Array Name) : Std.HashSet Name := ns.foldl (·.insert ·) s
  collectMutatedInStmts (shadowed : Std.HashSet Name) (stmts : Array Syntax) (i : Nat) (acc : Std.HashSet Name) : Std.HashSet Name :=
    if h : i < stmts.size then
      let st := stmts[i]
      let recordTarget (tgt : Syntax) (a : Std.HashSet Name) : Std.HashSet Name :=
        match parseLValStx? tgt with
        | some (rootId, _) => let nm := rootId.getId.eraseMacroScopes; if !shadowed.contains nm then a.insert nm else a
        | none => a
      match st.getKind with
      | ``qedStmtLet     => collectMutatedInStmts (addNames shadowed (collectQedPatIds (st.getArg 1))) stmts (i + 1) (collectMutatedInNode shadowed (st.getArg 5) acc)
      | ``qedStmtLetMut  => collectMutatedInStmts (shadowed.insert (st.getArg 2).getId.eraseMacroScopes) stmts (i + 1) acc
      | ``qedStmtLetElse => collectMutatedInStmts (addNames shadowed (collectQedPatIds (st.getArg 1))) stmts (i + 1) (collectMutatedInStmts shadowed (extractLetElseStmts st) 0 acc)
      | ``qedStmtAssign  => collectMutatedInStmts shadowed stmts (i + 1) (recordTarget (st.getArg 0) acc)
      | ``qedStmtExpr    =>
          let acc1 := match matchPushCall? (st.getArg 0) <|> matchRemoveCall? (st.getArg 0) with | some (t, _) => recordTarget t acc | none => acc
          collectMutatedInStmts shadowed stmts (i + 1) acc1
      | ``qedStmtFor     =>
          let shBody := addNames shadowed (collectQedPatIds (st.getArg 1))
          collectMutatedInStmts shadowed stmts (i + 1) (collectMutatedInStmts shBody (suiteStmts (st.getArg 5)) 0 acc)
      | ``qedStmtIf      =>
          let acc1 := collectMutatedInStmts (addNames shadowed (ifCondIds (st.getArg 1))) (suiteStmts (st.getArg 3)) 0 acc
          let acc2 := match desugarElifs (st.getArg 4).getArgs (st.getArg 5) with | some es => collectMutatedInStmts shadowed es 0 acc1 | none => acc1
          collectMutatedInStmts shadowed stmts (i + 1) acc2
      | ``qedStmtMatch   =>
          let acc1 := (st.getArg 3).getArgs.foldl (init := acc) fun a c =>
            collectMutatedInStmts (addNames shadowed (collectCasePatIds (extractCasePatAlts (c.getArg 1)))) (suiteStmts (c.getArg 3)) 0 a
          collectMutatedInStmts shadowed stmts (i + 1) acc1
      | _ => collectMutatedInStmts shadowed stmts (i + 1) (collectMutatedInNode shadowed st acc)
    else acc

def collectMutatedIds (stmts : Array Syntax) : Std.HashSet Name := collectMutatedInNode.collectMutatedInStmts {} stmts 0 {}
@[noinline] def mkMutPack (ids : List Ident) : PureQuotM Term := buildTupleValPure (ids.toArray.map (⟨·.raw⟩))
@[noinline] def wrapMutUnpack (stId : Ident) (ids : List Ident) (body : Term) : PureQuotM Term :=
  match ids with
  | [] => pure body
  | [x] => if x.getId.eraseMacroScopes == stId.getId.eraseMacroScopes then pure body else `(let $x:ident := $stId:ident; $body)
  | _ => do let pat ← mkMutPack ids; `(let $pat:term := $stId:ident; $body)

end Qed.Lang

namespace Qed

export Qed.Lang (PureQuotCtx PureQuotM runPureQuot parseOptTacSeq)

open Lean Meta Elab Tactic Command Term PrettyPrinter

def compStepOwnSub   : Name := `stepOwn
def compReconcileSub : Name := `_reconcileHoisted
def compActionSub (ctor : Name) : Name := Name.mkSimple s!"_act_{ctor}"

def qedLooksGenerated (n : Name) : Bool := match n with
  | .str _ s => !["_qed_render", "_qed_renderTag", "_qed_mount", "_qed_mountWithOpt"].contains s && (n.isInternalDetail ||
      ["casesOn", "recOn", "rec", "brecOn", "below", "ibelow", "noConfusion", "noConfusionType", "toCtorIdx", "ofNat", "print", "parse", "toSeg", "fromSeg", "toJson", "fromJson"].contains s ||
      ["match_", "eq_", "inst", "_wsKey_"].any (s.startsWith ·) || ["_key", "_sub", "_unsub", "_send"].any (s.endsWith ·))
  | _ => n.isInternalDetail

def qedIsHelper (env : Environment) (n : Name) : Bool :=
  Qed.Diag.isUserOrUiDef env n &&
  (match env.find? n with | some (.defnInfo d) => !d.type.isConstOf `Qed.Style | _ => false) && !qedLooksGenerated n

@[noinline] def mkUnfoldSimpTac (present : Array Name) (extraLemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma))
    (includeLCtx useSimpAll tryRfl : Bool) : PureQuotM (TSyntax `tactic) := do
  let combined := (← Lang.mapPQ present fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)) ++ extraLemmas
  if useSimpAll then `(tactic| simp_all only [$[$combined],*])
  else
    let base ← if includeLCtx then `(tactic| simp only [$[$combined],*] at *) else `(tactic| simp only [$[$combined],*])
    if tryRfl then `(tactic| ($base:tactic; try rfl)) else pure base

@[noinline] def qedUnfoldHelperLoop (maxIters : Nat) (keep : Environment → Name → MetaM Bool)
    (extraLemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]) (includeLCtx useSimpAll tryRfl : Bool := false) : TacticM Unit := do
  let rec go : Nat → TacticM Unit
    | 0 => pure ()
    | n + 1 => do
        if (← getGoals).isEmpty then return
        let env ← getEnv
        let present ← withMainContext do
          let mut cs := (← instantiateMVars (← getMainTarget)).getUsedConstants
          if includeLCtx then
            let tys := (← getLCtx).foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d.type
            let rec addTys : Nat → Array Name → MetaM (Array Name)
              | 0, acc => pure acc
              | r + 1, acc => do let i := tys.size - (r + 1); if h : i < tys.size then addTys r ((← instantiateMVars tys[i]).getUsedConstants.foldl Qed.Lang.pushUnique acc) else pure acc
            cs ← addTys tys.size cs
          let rec filt : Nat → Array Name → MetaM (Array Name)
            | 0, acc => pure acc
            | r + 1, acc => do let i := cs.size - (r + 1); if h : i < cs.size then let nm := cs[i]; filt r (if ← keep env nm then acc.push nm else acc) else pure acc
          filt cs.size #[]
        if present.isEmpty then
          if useSimpAll && !extraLemmas.isEmpty then
            try evalTactic (← Qed.Lang.runPQTactic `(tactic| simp_all only [$[$extraLemmas],*])) catch _ => pure ()
        else
          let tac ← Qed.Lang.runPQTactic (mkUnfoldSimpTac present extraLemmas includeLCtx useSimpAll tryRfl)
          if ← try evalTactic tac; pure true catch _ => pure false then go n
  go maxIters

@[noinline] def mkConjBodyPure (clauses : Array Term) (ascribeProp : Bool := true) : PureQuotM Term := do
  let props ← if ascribeProp then Lang.mapPQ clauses fun c => `(($c : Prop)) else pure clauses
  if h : props.size = 0 then `(True) else Lang.foldlPQ (props.extract 1 props.size) props[0] fun acc x => `($acc ∧ $x)
@[noinline, nospecialize] def mkConjBody {m : Type → Type} [Monad m] [MonadQuotation m] (clauses : Array Term) (ascribeProp : Bool := true) : m Term :=
  runPureQuot (mkConjBodyPure clauses ascribeProp)

@[noinline] def extractInvPred (id : Ident) : TermElabM (TSyntax `term) := do
  let cTy := (← getConstInfo (← realizeGlobalConstNoOverload id)).type
  forallTelescope (if cTy.isAppOfArity ``And 2 then cTy.appArg! else cTy) fun args _ => do
    let some hIdx ← (List.range args.size).findM? fun i => do if i ≥ 2 then isProp (← inferType args[i]!) else pure false
      | throwErrorAt id "`{id}` doesn't look like a state invariant, so its predicate can't be inferred; write it explicitly (`<pred> forEach … using {id}`)."
    delab (← mkLambdaFVars #[args[hIdx - 2]!] (← inferType args[hIdx]!)).eta

/-- If `ty` is a non-recursive zero-param/zero-index inductive with all nullary constructors, return its constructor count. -/
def nullaryEnumCtorCount? (env : Environment) (ty : Expr) : Option Nat :=
  match ty.getAppFn with
  | .const nm _ => match env.find? nm with
      | some (.inductInfo iv) =>
          if iv.numParams == 0 && iv.numIndices == 0 && !iv.isRec &&
             iv.ctors.all (fun c => match env.find? c with | some (.ctorInfo ci) => ci.numFields == 0 | _ => false)
          then some iv.ctors.length else none
      | _ => none
  | _ => none

/-! ## Pure `fn` Surface Syntax (`qedFnContract`, `fnCmd`, `fnOptProof`, `fnBlindTarget`) -/

section FnParsers
open Lean Parser Qed.Lang

def fnBlindTarget : Parser := node `Qed.fnBlindTarget (ident >> optional (checkNoWsBefore "" >> ".{" >> sepBy1 ident "," >> "}"))
def fnOptProof : Parser := qedOptProof

def fnRequiresClause : Parser := stmtP `Qed.fnRequiresClause (atomic (identEq `requires) >> sepBy1 pExpr ",")
def fnEnsuresClause  : Parser := stmtP `Qed.fnEnsuresClause  (atomic (identEq `ensures) >> sepBy1 pExpr "," >> fnOptProof)
def fnBlindToClause  : Parser := stmtP `Qed.fnBlindToClause  (atomic (identEq `blindTo) >> sepBy1 fnBlindTarget "," >> fnOptProof)
def fnExampleClause  : Parser := stmtP `Qed.fnExampleClause  (atomic (symbol "example" >> ident) >>
  optional (checkNoWsBefore "" >> "(" >> sepBy1 (typedParam `Qed.fnExParam) "," >> ")") >>
  optional (symbol "where" >> sepBy1 pExpr ",") >> ":" >> sepBy1 pExpr "," >> fnOptProof)
def fnContractIf     : Parser := stmtP `Qed.fnContractIf     (atomic (symbol "if" >> notFollowedBy (symbol "let") "let" >> sepBy1 pExpr "," >>
  indentedBlock "indented contract clauses" (categoryParser `qedFnContract 0)))
def qedFnContractP : Parser := opaqueP (fnRequiresClause <|> fnEnsuresClause <|> fnBlindToClause <|> fnExampleClause <|> fnContractIf)

def fnCmd : Parser := opaqueP (node `Qed.fnCmd (
  optional Command.docComment >>
  withPosition (atomic (optional (symbol "private") >> identEq `fn >> ident >> "(") >>
    commaSep (node `Qed.fnParam (ident >> ":" >> pType >> optional ("=" >> pExpr))) >> ")" >>
    optional ("->" >> pType) >> ":" >> qedSuiteWithHeader "indented `fn` body" (some (categoryParser `qedFnContract 0)))))

end FnParsers

/-! ## Shared Pure Statement Lowering (`lowerPureStmtsM`, `lowerPureFnStmts`) -/

section PureStmtLower
open Qed.Lang

structure PureStmtHooks (m : Type → Type) (σ : Type) where
  (withVal withGuard : σ → Syntax → (Term → m Term) → m Term) (extendLocals : σ → Array Name → σ) (onEmpty : σ → m Term)
  (onReturn onExpr : σ → Syntax → List Syntax → m Term) (onMissingElse : Syntax → String → m Term) (onUnsupported : Syntax → m Term)
  (onCustom? : Option (σ → Syntax → List Syntax → (σ → List Syntax → m Term) → m (Option Term)) := none)
  (freshIfId? : Option (m Ident) := none) (depIfLet appendRest : Bool := true)
  (letClauseErr : String := "`predict`/`catch` clauses are not supported here")

@[noinline, nospecialize] partial def lowerPureStmtsGo {m : Type → Type} {σ : Type} [Monad m] [MonadError m]
    (qctx : PureQuotCtx) (h : PureStmtHooks m σ) (env : σ) (stmts : List Syntax) : m Term := do
  let go := lowerPureStmtsGo qctx h
  let lowerBranchElse (st : Syntax) (kindName : String) (elseSuite? : Option (Array Syntax)) (rest : List Syntax) : m Term :=
    match elseSuite?, h.appendRest with
    | some es, true => go env (es.toList ++ rest) | some es, false => go env es.toList
    | none, true => go env rest | none, false => if rest.isEmpty then h.onMissingElse st kindName else go env rest
  match stmts with
  | [] => h.onEmpty env
  | s :: rest =>
      match s.getKind with
      | ``qedStmtPass => go env rest
      | ``qedStmtReturn => h.onReturn env s rest
      | ``qedStmtLet =>
        if (s.getArg 5).getNumArgs > 0 then
          if let some customFn := h.onCustom? then if let some custom ← customFn env s rest go then return custom
          throwErrorAt ((s.getArg 5).getArg 0) h.letClauseErr
        let bStx := s.getArg 1
        let ty? ← if (s.getArg 2).getNumArgs == 2 then some <$> (return (← liftPureErr (lowerQedTypePure qctx ((s.getArg 2).getArg 1) false)).1) else pure none
        h.withVal env (s.getArg 4) fun rhsT => do
          let cont ← go (h.extendLocals env (collectQedPatIds bStx)) rest
          return qctx.runPure (mkLetBindTerm bStx ty? rhsT cont)
      | ``qedStmtIf =>
        match matchIfCondLet? (s.getArg 1) with
        | some (patStx, scrStx) =>
            let pat ← liftPureErr (lowerQedPatPure qctx patStx)
            h.withVal env scrStx fun scrT => do
              let thenT ← go (h.extendLocals env (collectQedPatIds patStx)) ((suiteStmts (s.getArg 3)).toList ++ if h.appendRest then rest else [])
              let elseT ← lowerBranchElse s "if let" (desugarElifs (s.getArg 4).getArgs (s.getArg 5)) rest
              return qctx.runPure (if h.depIfLet then `(match $(mkIdent `_qedIfLet):ident : $scrT:term with | $pat:term => $thenT | _ => $elseT)
                                   else `(match $scrT:term with | $pat:term => $thenT | _ => $elseT))
        | none =>
            h.withGuard env (s.getArg 1) fun condT => do
              let thenT ← go env ((suiteStmts (s.getArg 3)).toList ++ if h.appendRest then rest else [])
              let elseT ← lowerBranchElse s "if" (desugarElifs (s.getArg 4).getArgs (s.getArg 5)) rest
              let hIf ← match h.freshIfId? with | some mk => mk | none => pure (mkIdent `_qedIf)
              return qctx.runPure (mkIfTermPure hIf condT thenT elseT)
      | ``qedStmtMatch =>
        let rec lowerScrs (rem : List Syntax) (acc : Array Term) : m Term := do
          match rem with
          | scr :: more => h.withVal env scr fun t => lowerScrs more (acc.push t)
          | [] =>
            let alts ← mapArrM (s.getArg 3).getArgs fun alt => do
              let altTerms ← liftPureErr (lowerCasePatAltsPure qctx (alt.getArg 1))
              let body ← go (h.extendLocals env (collectCasePatIds (extractCasePatAlts (alt.getArg 1)))) ((suiteStmts (alt.getArg 3)).toList ++ if h.appendRest then rest else [])
              return qctx.runPure (mkMatchAltFromAlts altTerms body)
            return qctx.runPure (mkMatchTermPure acc alts)
        lowerScrs (s.getArg 1).getSepArgs.toList #[]
      | sk =>
        if let some customFn := h.onCustom? then if let some custom ← customFn env s rest go then return custom
        if sk == ``qedStmtExpr then h.onExpr env s rest else h.onUnsupported s

@[noinline, nospecialize] def lowerPureStmtsM {m : Type → Type} {σ : Type} [Monad m] [MonadQuotation m] [MonadError m]
    [MonadLiftT CommandElabM m] (h : PureStmtHooks m σ) (env : σ) (stmts : List Syntax) : m Term := do
  lowerPureStmtsGo (← getPureQuotCtx) h env stmts

structure PureFnEnv where
  (locals : Array String := #[]) (muts : Array Ident := #[]) (loopMuts? : Option (Array Ident) := none) (depth : Nat := 0)

@[noinline] def mkPureForTerm (depth : Nat) (bStx iterStx : Syntax) (usedMuts : Array Ident)
    (outerMuts? : Option (Array Ident)) (iterTerm bodyInner restTerm : Term) (invBody? : Option Term := none) (patT? : Option Term := none) : PureQuotM Term := do
  let initSt ← mkMutPack usedMuts.toList
  let stParam := if usedMuts.size == 1 then usedMuts[0]! else mkIdent (Name.mkSimple s!"_qedSt{depth}")
  let (resSt, resRet, retValId) := (mkIdent (Name.mkSimple s!"_qedLoopSt{depth}"),
    mkIdent (Name.mkSimple s!"_qedLoopRet{depth}"), mkIdent (Name.mkSimple s!"_qedRet{depth}"))
  let bodyWithUnpack ← wrapMutUnpack stParam usedMuts.toList bodyInner
  let lam ← mkForLoopLamPure s!"_qedElem{depth}" stParam bStx bodyWithUnpack patT?
  let isRange := isRangeCallExpr iterStx
  let loopCall ← match invBody? with
    | none =>
        let loopFn := if isRange then mkCIdent `Qed.qedForRange else mkCIdent `Qed.qedForFold
        `($loopFn $iterTerm $initSt $lam)
    | some invBody =>
        let invWithUnpack ← wrapMutUnpack stParam usedMuts.toList invBody
        let invLam ← `(fun $(mkIdent `seen):ident $stParam:ident => $invWithUnpack)
        if isRange then `($(mkCIdent `Qed.qedForRangeAnn) $iterTerm $initSt $lam $invLam)
        else `($(mkCIdent `Qed.qedForFoldAnn) ($(mkCIdent `Qed.QedIterable.toList) $iterTerm) $initSt $lam $invLam)
  let someArm ← match outerMuts? with | none => pure (⟨retValId.raw⟩ : Term) | some om => `($(mkCIdent `Qed.QedLoopStep.ret) $(← mkMutPack om.toList) $retValId)
  let afterLoop ← wrapMutUnpack resSt usedMuts.toList (← `(match $resRet:ident with | Option.some $retValId:ident => $someArm | Option.none => $restTerm))
  `(let ($resSt:ident, $resRet:ident) := $loopCall; $afterLoop)

inductive PureUnwrapMode where | none | option | except (errTy : Term)

@[noinline] def mkLoopStepPure (ctor : Name) (lm : Array Ident) (retVal? : Option Term := none) : PureQuotM Term := do
  let st ← mkMutPack lm.toList; match retVal? with | some v => `($(mkCIdent ctor) $st $v) | none => `($(mkCIdent ctor) $st)

@[noinline] def wrapPureUnwrapsPure (mode : PureUnwrapMode) (lm? : Option (Array Ident))
    (hs : Array (Ident × Term)) (body : Term) : PureQuotM Term :=
  Lang.foldrPQ hs body fun (tmp, inner) acc => match mode with
    | .option => do
        let noneArm ← match lm? with
          | none => `(Option.none)
          | some lm => mkLoopStepPure `Qed.QedLoopStep.ret lm (some (← `(Option.none)))
        let scrut ← mkAppTermsPure (mkCIdent `Qed.Lang.qedUnwrapOpt) #[inner]
        `(match $scrut:term with | Option.none => $noneArm | Option.some $tmp:ident => $acc)
    | .except errTy => do
        let errId := mkIdent `_qedUnwErr
        let errArm ← match lm? with
          | none => `(Except.error $errId)
          | some lm => mkLoopStepPure `Qed.QedLoopStep.ret lm (some (← `(Except.error $errId)))
        let scrut ← mkAppTermsPure (mkCIdent `Qed.Lang.qedUnwrapExc) #[errTy, inner]
        `(match $scrut:term with | Except.error $errId:ident => $errArm | Except.ok $tmp:ident => $acc)
    | .none => pure acc

abbrev PureUnwrapM := ReaderT (Array String × Bool) CommandElabM

def stripIdentTrailingQ (id : Ident) (base : String) : Ident :=
  let (info, rawVal) := match id.raw with
    | .ident (.original l p t e) rv _ _ =>
        (.original l p t ⟨e.byteIdx - 1⟩, ⟨rv.str, rv.startPos, ⟨rv.stopPos.byteIdx - 1⟩⟩)
    | _ => (id.raw.getHeadInfo, ⟨base, ⟨0⟩, ⟨base.utf8ByteSize⟩⟩)
  ⟨.ident info rawVal (Name.mkSimple base) []⟩

@[noinline] partial def lowerPureExprUnwrap (qctx : PureQuotCtx) (hoistRef : IO.Ref (Nat × Array (Ident × Term)))
    (mode : ExprMode) (stx : Syntax) : PureUnwrapM Term :=
  let freshId (pfx : String) : PureUnwrapM Ident := liftM (m := CommandElabM) do
    let (n, hs) ← hoistRef.get; hoistRef.set (n + 1, hs); return mkIdent (Name.mkSimple s!"{pfx}{n}")
  let hoistUnw (ref : Syntax) (innerT : Term) (m' : ExprMode) : PureUnwrapM Term := do
    unless (← read).2 do throwErrorAt ref "operator `?` cannot be used inside a lambda, quantifier, or nested expression branch"
    let tmp ← freshId "_qedUnw"
    liftM (m := CommandElabM) <| hoistRef.modify fun (n, hs) => (n, hs.push (tmp, innerT))
    return qctx.runPure (finishTermMode m' ⟨tmp.raw⟩)
  let hooks : LowerHooks PureUnwrapM := { LowerHooks.mkDefault (fun ref msg => throwErrorAt ref msg) with
    lowerIdent := fun ref id m' => do
      let (locs, allowU) ← read
      let sId := id.getId.eraseMacroScopes.toString
      if allowU && sId.endsWith "?" && !locs.contains sId then
        let base := (sId.dropEnd 1).toString
        if locs.contains base then return ← hoistUnw ref (stripIdentTrailingQ id base) m'
      return qctx.runPure (finishTermMode m' ⟨id.raw⟩)
    lowerUnwrap := fun ref innerRaw m' => do
      unless (← read).2 do throwErrorAt ref "operator `?` cannot be used inside a lambda, quantifier, or nested expression branch"
      hoistUnw ref (← lowerPureExprUnwrap qctx hoistRef .val innerRaw) m'
    lowerType := fun t => liftM (m := CommandElabM) <| liftPureErr (return (← lowerQedTypePure qctx t false).1)
    lowerPat := fun p => liftM (m := CommandElabM) <| liftPureErr (lowerQedPatPure qctx p)
    withLocals := fun names k => withReader (fun (ls, _) => (ls ++ names, false)) k
    freshIdent := freshId }
  lowerQedExpr hooks mode stx

@[noinline] def lowerPureFnForStmt (qctx : PureQuotCtx) (e : PureFnEnv) (s : Syntax) (rest : List Syntax)
    (withVal : PureFnEnv → Syntax → (Term → CommandElabM Term) → CommandElabM Term)
    (lowerInv : Array String → Syntax → CommandElabM Term)
    (onLoopInv? : Option (Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) → CommandElabM Unit))
    (go : PureFnEnv → List Syntax → CommandElabM Term) : CommandElabM Term := do
  let bStx := s.getArg 1; let iterStx := s.getArg 3
  let invStxs := forSuiteInvs (s.getArg 5); let bodyStmts := suiteStmts (s.getArg 5)
  let bNames := collectQedPatIds bStx
  for bNm in bNames do
    if e.muts.any (·.getId.eraseMacroScopes == bNm) then
      throwErrorAt bStx s!"`for` loop variable `{bNm}` shadows mutable variable `{bNm}`; use a different loop variable name"
  let patT? ← liftPureErr (lowerForLoopPat? qctx bStx)
  withVal e iterStx fun iterTerm => do
    let mutated := collectMutatedIds bodyStmts
    let usedMuts := e.muts.filter fun m => mutated.contains m.getId.eraseMacroScopes
    let invBody? ← if invStxs.isEmpty then pure none else do
      let invLocs := e.locals.push "seen"
      let preds ← Lang.foldlCmd invStxs (#[] : Array Term) fun acc iv => do
        if let some cb := onLoopInv? then cb (parseOptTacSeq (iv.getArg 2))
        let ps ← Lang.mapCmd (iv.getArg 1).getSepArgs (lowerInv invLocs)
        return acc ++ ps
      some <$> mkConjBody preds
    let bodyLocs := e.locals ++ bNames.map (·.toString)
    let bodyInner ← go { e with locals := bodyLocs, loopMuts? := some usedMuts, depth := e.depth + 1 } bodyStmts.toList
    let restTerm ← go { e with depth := e.depth + 1 } rest
    return qctx.runPure (mkPureForTerm e.depth bStx iterStx usedMuts e.loopMuts? iterTerm bodyInner restTerm invBody? patT?)

mutual
  partial def qedStmtAlwaysTerminates (allowLoopExit : Bool) (st : Syntax) : Bool :=
    match st.getKind with
    | ``qedStmtReturn => true
    | ``qedStmtBreak | ``qedStmtContinue => allowLoopExit
    | ``qedStmtIf =>
        qedBlockAlwaysTerminates allowLoopExit (suiteStmts (st.getArg 3)) &&
        ((desugarElifs (st.getArg 4).getArgs (st.getArg 5)).any (qedBlockAlwaysTerminates allowLoopExit))
    | ``qedStmtMatch =>
        let cs := (st.getArg 3).getArgs
        !cs.isEmpty && cs.all fun c => qedBlockAlwaysTerminates allowLoopExit (suiteStmts (c.getArg 3))
    | _ => false
  partial def qedBlockAlwaysTerminates (allowLoopExit : Bool) (stmts : Array Syntax) : Bool :=
    stmts.any (qedStmtAlwaysTerminates allowLoopExit)
end

def extendPureFnEnv (e : PureFnEnv) (names : Array Name) : PureFnEnv :=
  { e with locals := e.locals ++ names.map (·.toString), muts := e.muts.filter fun m => !names.contains m.getId.eraseMacroScopes }

@[noinline] private def lowerPureFnCatch (fnDesc : String) (qctx : PureQuotCtx) (hasUnwrap : Bool)
    (withVal : PureFnEnv → Syntax → (Term → CommandElabM Term) → CommandElabM Term)
    (e : PureFnEnv) (s : Syntax) (rest : List Syntax) (go : PureFnEnv → List Syntax → CommandElabM Term) : CommandElabM Term := do
  let stxHasPotentialUnwrap (stx : Syntax) : Bool :=
    stxAny (fun n => n.getKind == ``qedUnwrap || (n.getKind == ``qedIdent && (n.getArg 0).getId.toString.endsWith "?")) stx
  let isNoneCatchPat (p : Syntax) : Bool :=
    p.getKind == ``qedPatIdent && (p.getArg 0).getId.eraseMacroScopes == `none && (p.getArg 1).getNumArgs == 0
  let mut catchNode? : Option (Syntax × Syntax) := none
  for cl in (s.getArg 5).getArgs do
    match cl.getKind with
    | `Qed.Lang.letCatch =>
        if catchNode?.isSome then throwErrorAt cl "duplicate `catch` clause"
        catchNode? := some (cl, cl.getArg 1)
    | _ =>
        throwErrorAt cl s!"`predict`, `onConfirm`, and `rollback` clauses are not supported in pure `{fnDesc}`"
  let some (catchRef, catchNode) := catchNode? | throwErrorAt s s!"unsupported clause on `let` in pure `{fnDesc}`"
  let (xStx, optTyNode, rhsRaw) := (s.getArg 1, s.getArg 2, s.getArg 4)
  let ty? ← if optTyNode.getNumArgs == 2 then some <$> (return (← liftPureErr (lowerQedTypePure qctx (optTyNode.getArg 1) false)).1) else pure none
  let isWild := (patVarIdent? xStx).isNone && xStx.getKind != ``qedPatParen && ty?.isNone
  let inLoop := e.loopMuts?.isSome
  let okEnv := extendPureFnEnv e (collectQedPatIds xStx)
  let classifyArm (armRef : Syntax) (armEnv : PureFnEnv) (armStmts : Array Syntax) (label : String) :
      CommandElabM (Sum Unit (Array Syntax × Syntax × Bool)) := do
    if qedBlockAlwaysTerminates inLoop armStmts then return .inl ()
    if let some last := armStmts.back? then
      if last.getKind == ``qedStmtExpr && (tryMatchLocalMut? armEnv.muts last).isNone then
        let fbExpr := last.getArg 0
        let isCompact := armStmts.size == 1 && (!hasUnwrap || !stxHasPotentialUnwrap fbExpr)
        return .inr (armStmts.extract 0 (armStmts.size - 1), fbExpr, isCompact)
    throwErrorAt armRef (if inLoop then s!"{label} must end with `return`, `break`, `continue`, or a fallback value expression"
      else s!"{label} must either `return` on all paths or end with a fallback value expression")
  let lowerFullArm (armEnv : PureFnEnv) (armStmts : Array Syntax) (cls : Sum Unit (Array Syntax × Syntax × Bool)) : CommandElabM Term :=
    match cls with
    | .inl () => go armEnv armStmts.toList
    | .inr (pfx, fbExpr, _) =>
        let info := SourceInfo.fromRef fbExpr
        let bindSt := Syntax.node info ``qedStmtLet #[Syntax.atom info "let", xStx, optTyNode, Syntax.atom info "=", fbExpr, Syntax.node info nullKind #[]]
        go armEnv (pfx.toList ++ [bindSt] ++ rest)
  let mkOkPatBody (okTerm : Term) : PureQuotM (Term × Term) := do
    match ty? with
    | some ty =>
        let okValId := mkIdent `_qedCatchOk
        return (⟨okValId.raw⟩, ← mkLetBindTerm xStx (some ty) ⟨okValId.raw⟩ okTerm)
    | none =>
        let okPat ← match patVarIdent? xStx with
          | some id => pure ⟨id.raw⟩
          | none => if xStx.getKind == ``qedPatParen then lowerLetBinderPatPure xStx else `(_)
        return (okPat, okTerm)
  let mkCompactVal (fbExpr : Syntax) (armEnv : PureFnEnv) : CommandElabM Term := do
    let fbT ← withVal armEnv fbExpr pure
    return if isWild then qctx.runPure `(let _ := $fbT; ()) else fbT
  withVal e rhsRaw fun rhsT => do
    let okTerm ← go okEnv rest
    let scrutExc := qctx.runPure `($(mkCIdent `Qed.Lang.qedCatch) $rhsT)
    let emitMatch (isOpt : Bool) (errPat? : Option Term) (isCompact : Bool) (errBody : Term) : Term :=
      qctx.runPure do
        let mkPair (okPat okBody : Term) : PureQuotM Term :=
          if isOpt then
            `(match $rhsT:term with | Option.none => $errBody | Option.some $okPat:term => $okBody)
          else do
            let ep ← match errPat? with | some ep => pure ep | none => `(_)
            `(match $scrutExc:term with | Except.error $ep:term => $errBody | Except.ok $okPat:term => $okBody)
        if isCompact then
          let mTerm ← if isWild then mkPair (← `(_)) (← `(()))
            else let okV := mkIdent `_qedCatchOk; mkPair ⟨okV.raw⟩ ⟨okV.raw⟩
          mkLetBindTerm xStx ty? mTerm okTerm
        else
          let (okPat, okBody) ← mkOkPatBody okTerm
          mkPair okPat okBody
    if catchNode.getKind == `Qed.Lang.catchArms then
      let cases := (catchNode.getArg 1).getArgs
      let allPats := cases.flatMap fun c => (extractCasePatAlts (c.getArg 1)).flatten
      let isOptArms := allPats.any isNoneCatchPat && allPats.all fun p => isNoneCatchPat p || p.getKind == ``qedPatWild
      if isOptArms then
        if cases.size > 1 then throwErrorAt cases[1]! "redundant `catch` arm: `Option` has only one failure case (`none`)"
        let c0 := cases[0]!
        let c0Stmts := suiteStmts (c0.getArg 3)
        let cls0 ← classifyArm c0 e c0Stmts "each `catch` `case` arm"
        match cls0 with
        | .inr (_, fbExpr, true) => return emitMatch true none true (← mkCompactVal fbExpr e)
        | _ => return emitMatch true none false (← lowerFullArm e c0Stmts cls0)
      else
        let errId := mkIdent `_qedCatchErr
        let armInfo ← Lang.mapCmd cases fun c => do
          let altStxs := extractCasePatAlts (c.getArg 1)
          let altTerms ← liftPureErr (lowerCasePatAltsPure qctx (c.getArg 1))
          let armEnv := extendPureFnEnv e (collectCasePatIds altStxs)
          let cStmts := suiteStmts (c.getArg 3)
          let cls ← classifyArm c armEnv cStmts "each `catch` `case` arm"
          return (altTerms, armEnv, cStmts, cls)
        let allCompact := armInfo.all fun (_, _, _, cls) => match cls with | .inr (_, _, true) => true | _ => false
        let alts ← Lang.mapCmd armInfo fun (altTerms, armEnv, cStmts, cls) => do
          let bodyT ← if allCompact then
              let fbExpr := match cls with | .inr (_, fb, _) => fb | .inl () => Syntax.missing
              mkCompactVal fbExpr armEnv
            else lowerFullArm armEnv cStmts cls
          return qctx.runPure (mkMatchAltFromAlts altTerms bodyT)
        let errMatch := qctx.runPure `(match $errId:ident with $[$alts:matchAlt]*)
        return emitMatch false (some ⟨errId.raw⟩) allCompact errMatch
    else
      let (binderStx, catchStmts) := (catchNode.getArg 0, suiteStmts (catchNode.getArg 2))
      let errPat : Term := if binderStx.isIdent then ⟨binderStx⟩ else qctx.runPure `(_)
      let armEnv := extendPureFnEnv e (collectQedPatIds binderStx)
      let cls ← classifyArm catchRef armEnv catchStmts "the `catch` block"
      match cls with
      | .inr (_, fbExpr, true) => return emitMatch false (some errPat) true (← mkCompactVal fbExpr armEnv)
      | _ => return emitMatch false (some errPat) false (← lowerFullArm armEnv catchStmts cls)

@[noinline] def lowerPureFnCustomStmt (fnDesc : String) (qctx : PureQuotCtx) (hasUnwrap : Bool)
    (withVal : PureFnEnv → Syntax → (Term → CommandElabM Term) → CommandElabM Term)
    (lowerInv : Array String → Syntax → CommandElabM Term)
    (onLoopInv? : Option (Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) → CommandElabM Unit))
    (e : PureFnEnv) (s : Syntax) (rest : List Syntax) (go : PureFnEnv → List Syntax → CommandElabM Term) : CommandElabM (Option Term) := do
  let lowerMutAct (act : LocalMutAction) : CommandElabM (Option Term) :=
    let rec lowerSteps (steps : List LValPathStep) (acc : Array LValTermStep) : CommandElabM Term := do
      match steps with
      | [] =>
          withVal e act.rhsSyntax fun rhsT => do
            let newVal ← liftPureErr (applyLocalMutTermPathPure qctx act acc rhsT)
            let cont ← go e rest
            return qctx.runPure (mkLetBindTerm act.targetIdent.raw none newVal cont)
      | .field fid :: tl => lowerSteps tl (acc.push (.field fid))
      | .index idxStx :: tl => withVal e idxStx fun idxT => lowerSteps tl (acc.push (.index idxT))
    some <$> lowerSteps act.path.toList #[]
  match s.getKind with
  | ``qedStmtLet =>
    if (s.getArg 5).getNumArgs > 0 then some <$> lowerPureFnCatch fnDesc qctx hasUnwrap withVal e s rest go else pure none
  | ``qedStmtBreak | ``qedStmtContinue =>
    let isBrk := s.getKind == ``qedStmtBreak
    let some lm := e.loopMuts? | throwErrorAt s s!"`{if isBrk then "break" else "continue"}` can only be used inside a `for` loop"
    return some (qctx.runPure (mkLoopStepPure (if isBrk then `Qed.QedLoopStep.breakLoop else `Qed.QedLoopStep.next) lm))
  | ``qedStmtLetMut =>
    let lId : Ident := ⟨s.getArg 2⟩; let nm := lId.getId.eraseMacroScopes
    if e.muts.any (·.getId.eraseMacroScopes == nm) then
      throwErrorAt lId s!"mutable variable `{nm}` is already declared in this scope; update it with `{nm} = ...`"
    let ty? ← if (s.getArg 3).getNumArgs == 2 then some <$> (return (← liftPureErr (lowerQedTypePure qctx ((s.getArg 3).getArg 1) false)).1) else pure none
    some <$> withVal e (s.getArg 5) fun rhsT => do
      let cont ← go { e with locals := e.locals.push nm.toString, muts := e.muts.push lId } rest
      return qctx.runPure (mkLetBindTerm lId.raw ty? rhsT cont)
  | ``qedStmtFor => some <$> lowerPureFnForStmt qctx e s rest withVal lowerInv onLoopInv? go
  | ``qedStmtLetElse =>
    let elseStmts := extractLetElseStmts s
    unless qedBlockAlwaysTerminates e.loopMuts?.isSome elseStmts do
      throwErrorAt s (if e.loopMuts?.isSome then "guard `let ... = ... else` branch must `return`, `break`, or `continue` on all paths" else "guard `let ... = ... else` branch must `return` on all paths")
    let pat ← liftPureErr (lowerQedPatPure qctx (s.getArg 1))
    some <$> withVal e (s.getArg 3) fun scrut => do
      let elseT ← go e elseStmts.toList; let thenT ← go (extendPureFnEnv e (collectQedPatIds (s.getArg 1))) rest
      return qctx.runPure `(match $(mkIdent `_qedLetElse):ident : $scrut:term with | $pat:term => $thenT | _ => $elseT)
  | ``qedStmtAssign =>
    if let some act := tryMatchLocalMut? e.muts s then
      if s.getNumArgs > 3 && (s.getArg 3).getNumArgs > 0 then throwErrorAt ((s.getArg 3).getArg 0) s!"`predict` is not supported in pure `{fnDesc}`"
      lowerMutAct act
    else
      let lhs := s.getArg 0; let lhsStr := stxSnippet lhs
      match parseLValStx? lhs with
      | some (rootId, path) =>
          let rootNm := rootId.getId.eraseMacroScopes
          if path.isEmpty then throwErrorAt s s!"cannot assign to `{lhsStr}` in pure `{fnDesc}`; declare local variables with `let mut {rootNm} = ...` to mutate them"
          else throwErrorAt s s!"cannot mutate `{lhsStr}` in pure `{fnDesc}`; `{rootNm}` is immutable (declare it with `let mut {rootNm} = ...` to mutate its fields or elements)"
      | none => throwErrorAt s s!"cannot assign to `{lhsStr}` in pure `{fnDesc}`; expected a `let mut` variable, field path, or index expression"
  | ``qedStmtExpr => if let some act := tryMatchLocalMut? e.muts s then lowerMutAct act else pure none
  | _ => pure none

@[noinline] def lowerPureFnStmtsAux (fnDesc : String) (hasUnwrap : Bool)
    (withVal : PureFnEnv → Syntax → (Term → CommandElabM Term) → CommandElabM Term)
    (withGuard : PureFnEnv → Syntax → (Term → CommandElabM Term) → CommandElabM Term)
    (lowerInv : Array String → Syntax → CommandElabM Term)
    (onLoopInv? : Option (Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) → CommandElabM Unit))
    (allowImplicitUnit autoFieldReturn : Bool) (initLocals : Array String)
    (stmts : List Syntax) : CommandElabM Term := do
  let qctx ← getPureQuotCtxCmd
  let wrapRet (v : Term) : Term := if autoFieldReturn then qctx.runPure `(qedAutoField($v)) else v
  let hooks : PureStmtHooks CommandElabM PureFnEnv := {
    withVal, withGuard, extendLocals := extendPureFnEnv
    onEmpty := fun e => match e.loopMuts? with
      | none => if allowImplicitUnit then pure (qctx.runPure `(())) else throwError s!"missing `return` on fallthrough path of `{fnDesc}`"
      | some lm => pure (qctx.runPure (mkLoopStepPure `Qed.QedLoopStep.next lm))
    onReturn := fun e s _ => do
      let finishRet (v : Term) : CommandElabM Term :=
        let v' := wrapRet v
        match e.loopMuts? with | none => pure v' | some lm => pure (qctx.runPure (mkLoopStepPure `Qed.QedLoopStep.ret lm (some v')))
      if (s.getArg 1).getNumArgs == 1 then withVal e ((s.getArg 1).getArg 0) finishRet
      else if allowImplicitUnit then finishRet (qctx.runPure `(()))
      else throwErrorAt s s!"`return` inside `{fnDesc}` must return a value"
    onExpr := fun e s rest => do
      if rest.isEmpty && e.loopMuts?.isNone then withVal e (s.getArg 0) fun v => pure (wrapRet v)
      else throwErrorAt s s!"unexpected bare expression statement in pure `{fnDesc}`; bind it with `let _ = ...` or return it"
    onMissingElse := fun _ _ => if allowImplicitUnit then pure (qctx.runPure `(())) else throwError s!"missing `return` on fallthrough path of `{fnDesc}`"
    onUnsupported := fun s => let sn := stxSnippet s; throwErrorAt s s!"unsupported statement{if sn.isEmpty then "" else s!" `{sn}`"} in pure `{fnDesc}`"
    letClauseErr := s!"`predict`/`catch` clauses are not supported in pure `{fnDesc}`"
    onCustom? := some (lowerPureFnCustomStmt fnDesc qctx hasUnwrap withVal lowerInv onLoopInv?)
  }
  lowerPureStmtsGo qctx hooks { locals := initLocals } stmts

@[noinline] def lowerPureFnStmts (fnDesc : String) (stmts : List Syntax)
    (lowerVal : Syntax → CommandElabM Term := fun s => liftMacroM (lowerSimpleQedExpr .val s))
    (lowerGuard : Syntax → CommandElabM Term := fun s => liftMacroM (lowerSimpleQedExpr .propGuard s))
    (lowerWithLocals? : Option (Array String → ExprMode → Syntax → CommandElabM Term) := none)
    (onLoopInv? : Option (Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) → CommandElabM Unit) := none)
    (allowImplicitUnit : Bool := false)
    (unwrapMode : PureUnwrapMode := .none)
    (autoFieldReturn : Bool := false)
    (initLocals : Array String := #[]) : CommandElabM Term := do
  let defaultInv (_ : Array String) (s : Syntax) : CommandElabM Term :=
    liftMacroM (lowerSimpleQedExpr .propInv s (allowOptElse := true) (optElseFallback := `(True)))
  match unwrapMode, lowerWithLocals? with
  | .none, some f =>
      lowerPureFnStmtsAux fnDesc false (fun e s k => do k (← f e.locals .val s)) (fun e s k => do k (← f e.locals .propGuard s))
        (fun ls s => f ls .propInv s) onLoopInv? allowImplicitUnit autoFieldReturn initLocals stmts
  | .none, none =>
      lowerPureFnStmtsAux fnDesc false (fun _ s k => do k (← lowerVal s)) (fun _ s k => do k (← lowerGuard s))
        defaultInv onLoopInv? allowImplicitUnit autoFieldReturn initLocals stmts
  | uMode, _ =>
      let qctx ← getPureQuotCtxCmd
      let hoistRef ← IO.mkRef ((0 : Nat), (#[] : Array (Ident × Term)))
      let withHoist (mode : ExprMode) (e : PureFnEnv) (s : Syntax) (k : Term → CommandElabM Term) : CommandElabM Term := do
        let (n0, saved) ← hoistRef.get; hoistRef.set (n0, #[])
        let t ← (lowerPureExprUnwrap qctx hoistRef mode s).run (e.locals, true)
        let (n1, hs) ← hoistRef.get; hoistRef.set (n1, saved)
        let body ← k t
        if hs.isEmpty then pure body else pure (qctx.runPure (wrapPureUnwrapsPure uMode e.loopMuts? hs body))
      lowerPureFnStmtsAux fnDesc true (withHoist .val) (withHoist .propGuard)
        defaultInv onLoopInv? allowImplicitUnit autoFieldReturn initLocals stmts

end PureStmtLower

open Lean Parser in
def qedRollbackEnvCmd    : Parser := leading_parser "_qed_rollback_env " >> categoryParser `command 0
open Lean Parser in
def qedExpectParseErrCmd : Parser := leading_parser "_qed_expect_parse_err " >> strLit >> strLit

def elabQedRollbackEnv : Lean.Elab.Command.CommandElab := fun stx => do
  let priorTasks := (← get).snapshotTasks.size
  try
    Lean.Elab.withEnableInfoTree false (Lean.withoutModifyingEnv (Lean.Elab.Command.elabCommand (stx.getArg 1)))
  finally
    Qed.Diag.drainSnapshotTasks priorTasks

open Lean in
def elabQedExpectParseErr : Elab.Command.CommandElab := fun stx => do
  let (want, src) := ((⟨stx.getArg 1⟩ : TSyntax `str).getString, (⟨stx.getArg 2⟩ : TSyntax `str).getString)
  match Parser.runParserCategory (← getEnv) `command src "<qed>" with
  | .ok _ => throwErrorAt stx s!"expected parse error containing `{want}`, but input parsed cleanly"
  | .error err => unless err.contains want do throwErrorAt stx s!"parse error mismatch:\n  expected: `{want}`\n  actual:   {err}"

initialize do
  for cat in #[`qedType, `qedPat, `qedExpr, `qedStmt, `qedFnContract] do Qed.Diag.addBuiltinCat cat
  for (cat, k, p, pr) in #[
    (`qedType, ``Qed.Lang.qedTypeLeadP, Qed.Lang.qedTypeLeadP, eval_prio default),
    (`qedPat, ``Qed.Lang.qedPatLeadP, Qed.Lang.qedPatLeadP, eval_prio default),
    (`qedExpr, ``Qed.Lang.qedFStr, Qed.Lang.qedFStr, eval_prio default),
    (`qedExpr, ``Qed.Lang.qedExprAtomP, Qed.Lang.qedExprAtomP, eval_prio default),
    (`qedExpr, ``Qed.Lang.qedNeg, Qed.Lang.qedNeg, 80), (`qedExpr, ``Qed.Lang.qedBitNot, Qed.Lang.qedBitNot, 80),
    (`qedExpr, ``Qed.Lang.qedAwait, Qed.Lang.qedAwait, 75), (`qedExpr, ``Qed.Lang.qedNot, Qed.Lang.qedNot, 40),
    (`qedExpr, ``Qed.Lang.qedExprLamP, Qed.Lang.qedExprLamP, 18), (`qedExpr, ``Qed.Lang.qedExprQuantP, Qed.Lang.qedExprQuantP, 15),
    (`qedExpr, ``Qed.Lang.qedExprCtrlP, Qed.Lang.qedExprCtrlP, 10), (`qedStmt, ``Qed.Lang.qedStmtP, Qed.Lang.qedStmtP, eval_prio default),
    (`qedFnContract, ``Qed.qedFnContractP, Qed.qedFnContractP, eval_prio default),
    (`command, ``Qed.fnCmd, Qed.fnCmd, eval_prio default),
    (`command, ``Qed.qedRollbackEnvCmd, Qed.qedRollbackEnvCmd, eval_prio default),
    (`command, ``Qed.qedExpectParseErrCmd, Qed.qedExpectParseErrCmd, eval_prio default)] do
    Qed.Diag.addBuiltinLead cat k p pr
  for (cat, k, p, pr) in #[
    (`qedType, ``Qed.Lang.qedTypeMod, Qed.Lang.qedTypeMod, Lean.Parser.maxPrec),
    (`qedType, ``Qed.Lang.qedTypeApp, Qed.Lang.qedTypeApp, 90), (`qedType, ``Qed.Lang.qedTypeArrow, Qed.Lang.qedTypeArrow, 25),
    (`qedPat, ``Qed.Lang.qedPatCons, Qed.Lang.qedPatCons, 67),
    (`qedExpr, ``Qed.Lang.qedCall, Qed.Lang.qedCall, 90), (`qedExpr, ``Qed.Lang.qedIndex, Qed.Lang.qedIndex, 90),
    (`qedExpr, ``Qed.Lang.qedProj, Qed.Lang.qedProj, 90), (`qedExpr, ``Qed.Lang.qedUnwrap, Qed.Lang.qedUnwrap, 90),
    (`qedExpr, ``Qed.Lang.qedPow, Qed.Lang.qedPow, 85), (`qedExpr, ``Qed.Lang.qedMulOp, Qed.Lang.qedMulOp, 70),
    (`qedExpr, ``Qed.Lang.qedAddOp, Qed.Lang.qedAddOp, 65), (`qedExpr, ``Qed.Lang.qedShiftOp, Qed.Lang.qedShiftOp, 64),
    (`qedExpr, ``Qed.Lang.qedCons, Qed.Lang.qedCons, 63), (`qedExpr, ``Qed.Lang.qedBitAnd, Qed.Lang.qedBitAnd, 62),
    (`qedExpr, ``Qed.Lang.qedBitXor, Qed.Lang.qedBitXor, 61), (`qedExpr, ``Qed.Lang.qedBitOr, Qed.Lang.qedBitOr, 60),
    (`qedExpr, ``Qed.Lang.qedCoalesce, Qed.Lang.qedCoalesce, 57), (`qedExpr, ``Qed.Lang.qedCmp, Qed.Lang.qedCmp, 50),
    (`qedExpr, ``Qed.Lang.qedAnd, Qed.Lang.qedAnd, 35), (`qedExpr, ``Qed.Lang.qedOr, Qed.Lang.qedOr, 30),
    (`qedExpr, ``Qed.Lang.qedImp, Qed.Lang.qedImp, 25), (`qedExpr, ``Qed.Lang.qedTernary, Qed.Lang.qedTernary, 20)] do
    Qed.Diag.addBuiltinTrail cat k p pr
  Lean.Elab.Command.commandElabAttribute.addBuiltin ``Qed.qedRollbackEnvCmd ``Qed.elabQedRollbackEnv Qed.elabQedRollbackEnv
  Lean.Elab.Command.commandElabAttribute.addBuiltin ``Qed.qedExpectParseErrCmd ``Qed.elabQedExpectParseErr Qed.elabQedExpectParseErr
  Lean.Elab.Term.termElabAttribute.addBuiltin ``Qed.Lang.qedAsPropStx ``Qed.Lang.elabQedAsProp Qed.Lang.elabQedAsProp
  Lean.Elab.Term.termElabAttribute.addBuiltin ``Qed.Lang.qedSeqLitStx ``Qed.Lang.elabQedSeqLit Qed.Lang.elabQedSeqLit
  Lean.Elab.Term.termElabAttribute.addBuiltin ``Qed.Lang.qedEqPropStx ``Qed.Lang.elabQedEqProp Qed.Lang.elabQedEqProp
  Lean.Elab.Term.termElabAttribute.addBuiltin ``Qed.Lang.qedNamedCallStx ``Qed.Lang.elabQedNamedCall Qed.Lang.elabQedNamedCall

end Qed

end
