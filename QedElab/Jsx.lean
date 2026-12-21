module
public import QedElab.Diag
public import QedElab.Lang
public import Qed.Notation
public import Qed.View.Core

public section

namespace Qed.Jsx
open Lean Parser Qed.Lang

private def mkTokenParserFn (kind : Name) (pred : Char → Bool) (desc : String) : ParserFn := fun c s =>
  let startPos := s.pos; let s := takeWhile1Fn pred desc c s
  if s.hasError then s else mkNodeToken kind startPos true c s

private def jsxCommentFn : ParserFn := fun c s =>
  let startPos := s.pos; let input := c.inputString; let n := input.utf8ByteSize
  let rec skipWs : Nat → String.Pos.Raw → String.Pos.Raw
    | 0, p => p
    | fuel + 1, p => if p.byteIdx < n && (p.get input).isWhitespace then skipWs fuel (p.next input) else p
  let rec findEnd : Nat → String.Pos.Raw → Option String.Pos.Raw
    | 0, _ => none
    | fuel + 1, p =>
        if p.byteIdx >= n then none
        else
          let ch := p.get input; let p1 := p.next input
          if ch == '*' && p1.byteIdx < n && p1.get input == '/' then some (p1.next input)
          else findEnd fuel p1
  let fuel := n - startPos.byteIdx + 1
  if startPos.byteIdx >= n || startPos.get input != '{' then s.mkError "JSX comment"
  else
    let p1 := skipWs fuel (startPos.next input)
    if p1.byteIdx >= n || p1.get input != '/' then s.mkError "JSX comment"
    else
      let p2 := p1.next input
      if p2.byteIdx >= n || p2.get input != '*' then s.mkError "JSX comment"
      else match findEnd fuel (p2.next input) with
        | none => s.mkError "unterminated JSX comment `{/* ... */}`"
        | some pAfter =>
            let p3 := skipWs fuel pAfter
            if p3.byteIdx >= n || p3.get input != '}' then s.mkError "`}` to close JSX comment `{/* ... */}`"
            else mkNodeToken `Qed.Jsx.jsxComment startPos true c (s.setPos (p3.next input))

def jsxComment : Parser := { fn := jsxCommentFn }
def jsxText : Parser := { fn := mkTokenParserFn `Qed.Jsx.jsxText (fun ch => ch != '<' && ch != '{' && ch != '}') "JSX text" }
def jsxName : Parser := { fn := mkTokenParserFn `Qed.Jsx.jsxName (fun ch => ch.isAlphanum || ch == '-' || ch == '_' || ch == '.' || ch == ':') "tag or attribute name" }

def qedExprJsx : Parser := opaqueP (leadingNode `Qed.Jsx.qedExprJsx maxPrec (categoryParser `jsxElement 0))
def jsxStmtRow   : Parser := node `Qed.Jsx.jsxStmtRow (sepBy1 (categoryParser `qedStmt 0) ";" (symbol ";") true)
def jsxStmtsBody : Parser := withPosition (many1 (notFollowedBy (symbol "}") "closing brace" >> checkColEq "aligned statement" >> jsxStmtRow))

def attrValStr : Parser := node `Qed.Jsx.attrValStr strLit
abbrev attrValStmts : SyntaxNodeKind := `Qed.Jsx.attrValStmts
abbrev attrValExpr  : SyntaxNodeKind := `Qed.Jsx.attrValExpr
def jsxAttrValP : Parser := opaqueP (attrValStr <|> withPosition (withFn (fun _ c s =>
  let iniSz := s.stackSize; let sL := (symbol "{").fn c s
  if sL.hasError then sL else
  let lBrace := sL.stxStack.back; let sLam := (optional Qed.Lang.qedLamHead).fn c sL
  let optLam := sLam.stxStack.back
  let sExpr := (categoryParser `qedExpr 0 >> symbol "}").fn c sLam
  if !sExpr.hasError then
    let expr := sExpr.stxStack.get! (sExpr.stackSize - 2)
    let fullExpr := if optLam.getNumArgs == 0 then expr else let h := optLam.getArg 0; Syntax.node .none h.getKind (h.getArgs.push expr)
    (sExpr.shrinkStack iniSz).pushSyntax (Syntax.node .none attrValExpr #[lBrace, fullExpr, sExpr.stxStack.back])
  else
    let sSt := (jsxStmtsBody >> symbol "}").fn c sLam
    if !sSt.hasError then
      (sSt.shrinkStack iniSz).pushSyntax (Syntax.node .none attrValStmts #[lBrace, optLam, sSt.stxStack.get! (sSt.stackSize - 2), sSt.stxStack.back])
    else if sExpr.pos >= sSt.pos then sExpr else sSt) (symbol "{")))

def attrNamed  : Parser := node `Qed.Jsx.attrNamed (jsxName >> optional ("=" >> jsxAttrValP))
def attrSplice : Parser := node `Qed.Jsx.attrSplice (withPosition ("{" >> categoryParser `qedExpr 0 >> "}"))
def jsxAttrP   : Parser := opaqueP (attrNamed <|> attrSplice)
-- Ordered `<|>` (not a syntax category) so `jsxText` runs before tokenizing non-token chars like `•`.
def jsxChild : Parser := node `Qed.Jsx.jsxChild (jsxText <|> atomic jsxComment <|> group (withPosition ("{" >> categoryParser `qedExpr 0 >> "}")) <|> categoryParser `jsxElement 0)
def jsxFragment : Parser := opaqueP (leadingNode `Qed.Jsx.jsxFragment maxPrec (atomic ("<" >> ">") >> many jsxChild >> "</" >> ">"))
def jsxTag : Parser := opaqueP (leadingNode `Qed.Jsx.jsxTag maxPrec (
  "<" >> jsxName >> many jsxAttrP >> (
    node `Qed.Jsx.tagSelfClose (symbol "/>") <|>
    node `Qed.Jsx.tagChildren (">" >> many jsxChild >> "</" >> jsxName >> ">"))))
def jsxTerm : Parser := opaqueP (leadingNode `Qed.Jsx.jsxTerm maxPrec (atomic (categoryParser `jsxElement 0)))

open Lean Meta Elab Term in
@[noinline] def elabQedCheckUrlVal : TermElab := fun stx expectedType? => do
  let attrName := (⟨stx.getArg 1⟩ : TSyntax `str).getString
  let e ← elabTerm (stx.getArg 2) expectedType?; synthesizeSyntheticMVars (postpone := .yes)
  let ty ← instantiateMVars (← inferType e)
  unless ty.hasMVar do
    if (← trySynthInstance (← mkAppM ``Qed.ToHref #[ty])) matches .none then
      throwErrorAt (stx.getArg 2) m!"URL attribute `{attrName}` requires a typed `Router` route or `Url`, got `{← Meta.ppExpr ty}` (raw strings are disallowed to prevent XSS).\nPass a route value (e.g. `{attrName}=\{Route.home}`), a validated literal (`{attrName}=\{url(\"/path\")}`), or parse dynamic strings with `Url.parse?`."
  return e

def tokenVal : Syntax → String | .node _ _ #[.atom _ v] | .atom _ v => v | _ => ""
private def trailingWs (stx : Syntax) : String := match stx.getTailInfo with | .original _ _ trail _ => trail.toString | _ => ""

private def normalizeText (lead raw : String) : String :=
  let sep (run : List Char) (edge : Bool) : List Char := if run.isEmpty || (edge && run.contains '\n') then [] else [' ']
  let rec go : List Char → List Char → List Char → Bool → List Char
    | [], acc, run, _ => acc ++ sep run true
    | ch :: rest, acc, run, atStart => if ch.isWhitespace then go rest acc (ch :: run) atStart else go rest (acc ++ sep run atStart ++ [ch]) [] false
  String.ofList (go (lead ++ raw).toList [] [] true)

private def helperAttrs : List String :=
  "value placeholder name href src action alt title style key role testId onClick onInput onChange onCheck onKeyDown onKeyUp onSubmit onBlur onFocus onDoubleClick onMouseDown onMouseUp onMouseOver onMouseOut onMouseEnter onMouseLeave onPointerOver onPointerOut onPointerEnter onPointerLeave onEscape onClose onCancel onToggle disabled required checked readOnly".splitOn " "
private def flagAttrMap : List (String × String) := [
  ("disabled", "disabled"), ("required", "required"), ("checked", "checked"),
  ("readOnly", "readonly"), ("readonly", "readonly"),
  ("open", "open"), ("hidden", "hidden"), ("selected", "selected"), ("multiple", "multiple"),
  ("controls", "controls"), ("muted", "muted"), ("loop", "loop"), ("reversed", "reversed"),
  ("inert", "inert"), ("async", "async"), ("defer", "defer"), ("default", "default"),
  ("autoplay", "autoplay"), ("autoPlay", "autoplay"),
  ("autofocus", "autofocus"), ("autoFocus", "autofocus"),
  ("playsinline", "playsinline"), ("playsInline", "playsinline"),
  ("novalidate", "novalidate"), ("noValidate", "novalidate"),
  ("formnovalidate", "formnovalidate"), ("formNoValidate", "formnovalidate"),
  ("allowfullscreen", "allowfullscreen"), ("allowFullScreen", "allowfullscreen"),
  ("ismap", "ismap"), ("isMap", "ismap"),
  ("itemscope", "itemscope"), ("itemScope", "itemscope"),
  ("nomodule", "nomodule"), ("noModule", "nomodule"), ("switch", "switch")
]
private def flagAttrKey? (name : String) : Option String := (flagAttrMap.find? (·.1 == name)).map Prod.snd
private def dynOptAttrNames : List String := ["placeholder", "name", "alt", "title", "type"]
private def attrHelper? : String → Option Name
  | "class" => some `Qed.cls | "type" => some `Qed.type'
  | n => if helperAttrs.contains n then some (Name.mkStr2 "Qed" n) else none

def childCtxOfRootTag (tag : String) : HtmlCtx := match stepHtmlCtx {} tag with
  | some ctx => ctx
  | none => match tag with
      | "optgroup" => { mode := .optgroup } | "option" => { mode := .option } | "colgroup" => { mode := .colgroup }
      | "tr" => { mode := .tableRow } | "thead" | "tbody" | "tfoot" => { mode := .tableSection } | _ => {}

def ctxOfPath (path : String) : Option (String × HtmlCtx) := match path.splitOn "/" with
  | [] | [""] => none
  | root :: rest => rest.foldlM (fun (_, c) t => (t, ·) <$> stepHtmlCtx c t) (root, childCtxOfRootTag root)

private def checkSafeAttrName (ref : Syntax) (name : String) : MacroM Unit := do
  unless isSafeAttrName name do
    if hasOnPrefix (name.toList.map asciiLowerChar) then
      Macro.throwErrorAt ref s!"inline event attribute `{name}` is forbidden; use Qed's typed event handlers (`onClick`, `onInput`, `on \"{name.drop 2}\" …`, …)"
    else if asciiLower name == "srcdoc" then Macro.throwErrorAt ref "`srcdoc` is forbidden in Qed views (iframe raw-HTML execution sink)"
    else Macro.throwErrorAt ref s!"invalid HTML attribute name `{name}`: attribute names must be non-empty ASCII without whitespace, quotes, `<`, `>`, `/`, or `=`"

private def isJsxTextKid (k : Syntax) : Bool := (k.getArg 0).getKind == `Qed.Jsx.jsxText
private def isJsxCommentKid (k : Syntax) : Bool := (k.getArg 0).getKind == `Qed.Jsx.jsxComment
private def isJsxElementKid (k : Syntax) : Bool := [``jsxTag, ``jsxFragment].contains (k.getArg 0).getKind

private def validateHtmlTag (ref : Syntax) (tag : String) (parentCtx? : Option (String × HtmlCtx)) : MacroM HtmlCtx := do
  if !isSafeTagName tag then Macro.throwErrorAt ref s!"invalid HTML tag name `<{tag}>`: HTML tags must start with a lowercase ASCII letter and contain only letters, digits, or `-`"
  if isForbiddenTag tag then Macro.throwErrorAt ref s!"<{tag}> is forbidden in Qed views (untrusted script/plugin execution sink)"
  match parentCtx? with
  | none => pure (childCtxOfRootTag tag)
  | some (parentTag, ctx) => match stepHtmlCtx ctx tag with
      | some nextCtx => pure nextCtx
      | none => Macro.throwErrorAt ref s!"invalid HTML5 nesting: <{tag}> is not allowed inside <{parentTag}> (browsers rewrite this tree during HTML parsing, causing hydration mismatch)"

inductive KidPart where | single (t : Term) | many (t : Term) deriving Inhabited

private def isCheckboxAttrs (attrStxs : Array Syntax) : Bool := attrStxs.any fun a =>
  a.getKind == ``attrNamed && tokenVal (a.getArg 0) == "type" && (a.getArg 1).getNumArgs == 2 &&
  ((a.getArg 1).getArg 1).getKind == ``attrValStr && (((a.getArg 1).getArg 1).getArg 0).isStrLit? == some "checkbox"

@[noinline] private def mkBindAttrsPure (isCheck : Bool) (textEvt : Name) (vT : Term) : PureQuotM (Array Term) := do
  let (valE, setE) ← match vT with | `(($a:term, $b:term)) => pure (a, b) | _ => pure (← `(($vT).1), ← `(($vT).2))
  pure #[← `($(mkCIdent (if isCheck then ``Qed.checked else ``Qed.value)) $valE), ← `($(mkCIdent (if isCheck then ``Qed.onCheck else textEvt)) $setE)]

@[noinline] private def mkKidListsPure (parts : Array KidPart) : PureQuotM Term := do
  let (lists, cur) ← Lang.foldlPQ parts (#[], #[]) fun (ls, cur) p => match p with
    | .single t => pure (ls, cur.push t)
    | .many lt  => if cur.isEmpty then pure (ls.push lt, #[]) else do pure ((ls.push (← `([$cur,*]))).push lt, #[])
  let lists ← if cur.isEmpty then pure lists else do pure (lists.push (← `([$cur,*])))
  if lists.isEmpty then `([]) else Lang.foldlPQ (lists.extract 1 lists.size) lists[0]! fun acc x => `($acc ++ $x)

@[noinline] private def mkAwaitCallPure (methName : Name) (ofT readyBody : Term) (asId? errId? : Option Ident) (attrs : Std.HashMap String Term) : PureQuotM Term := do
  let readyT ← match asId? with | some b => `(fun $b:ident => $readyBody) | none => pure readyBody
  let failT ← match attrs["failed"]?, errId? with
    | none, _ => `((fun (e : String) => Qed.Html.text e))
    | some f, some b => `(fun ($b:ident : String) => $f)
    | some f, none =>
        let isEl := f.raw.getKind == ``qedCompTerm || (f.raw.getKind == ``Lean.Parser.Term.app && ((f.raw.getArg 0).getId.eraseMacroScopes == ``Qed.el || (f.raw.getArg 0).getKind == ``qedCompTerm))
        if isEl then `((fun (_ : String) => $f)) else pure f
  `(($(mkIdent `Qed.ToResource.toResource) $ofT).$(mkIdent methName):ident $readyT $(← attrs["loading"]?.getDM `(Qed.Html.text "Loading…")) $failT $(← attrs["idle"]?.getDM `(Qed.Html.empty)))

private def isMapCall (stx : Syntax) : Bool :=
  let s := if stx.getKind == ``Lean.Parser.Term.paren && stx.getNumArgs == 3 then stx.getArg 1 else stx
  s.getKind == ``Lean.Parser.Term.app && s.getNumArgs == 2 && (s.getArg 1).getNumArgs == 1 &&
  match s.getArg 0 with | .ident _ _ n _ => (match n.eraseMacroScopes with | .str _ "map" => true | _ => false) | _ => false

private def isAwaitListCall (stx : Syntax) : Bool :=
  let s := if stx.getKind == ``Lean.Parser.Term.paren && stx.getNumArgs == 3 then stx.getArg 1 else stx
  s.getKind == ``Lean.Parser.Term.app && s.getNumArgs == 2 &&
  (s.getArg 0).getKind == ``Lean.Parser.Term.proj && ((s.getArg 0).getArg 2).isIdent &&
  ((s.getArg 0).getArg 2).getId.eraseMacroScopes == `viewList

private def isListLowered (stx : Syntax) : Bool := isMapCall stx || isAwaitListCall stx

private def isWsStrPart : KidPart → Bool
  | .single t => (t.raw.isStrLit?.map (·.all Char.isWhitespace)).getD false
  | .many _ => false

private def trimWsParts (parts : Array KidPart) : Array KidPart :=
  let lo := (Array.range parts.size).find? (!isWsStrPart parts[·]!) |>.getD parts.size
  let hi := ((Array.range parts.size).reverse.find? (!isWsStrPart parts[·]!)).map (· + 1) |>.getD lo
  if lo >= hi then #[] else parts.extract lo hi

mutual
private partial def isMultiChildAwait (el : Syntax) : Bool :=
  if el.getKind == ``jsxTag && (el.getArg 3).getKind == `Qed.Jsx.tagChildren && tokenVal (el.getArg 1) == "Await" then
    let kids := ((el.getArg 3).getArg 1).getArgs.filter fun k => !(isJsxCommentKid k || (isJsxTextKid k && (tokenVal (k.getArg 0)).all Char.isWhitespace))
    kids.size > 1 || (kids.size == 1 && (
      let inner := kids[0]!.getArg 0
      inner.getKind == ``jsxFragment || (!isJsxTextKid kids[0]! && !isJsxElementKid kids[0]! && isListJsxExpr (inner.getArg 1))))
  else false

private partial def isListJsxExpr (stx : Syntax) : Bool :=
  match stx.getKind with
  | ``qedExprJsx => let el := stx.getArg 0; el.getKind == ``jsxFragment || isMultiChildAwait el
  | ``Qed.Lang.qedRawTerm => isListLowered (stx.getArg 1)
  | ``Qed.Lang.qedParen => match unwrapParenElems? stx with | some #[e] => isListJsxExpr e | _ => false
  | ``Qed.Lang.qedIdent => (stx.getArg 0).getId.eraseMacroScopes == `children
  | ``Qed.Lang.qedTernary => isListJsxExpr (stx.getArg 0) || (extractOptElseExpr? (stx.getArg 3)).any isListJsxExpr
  | ``Qed.Lang.qedExprLet => isListJsxExpr (stx.getArg 6)
  | ``Qed.Lang.qedExprIf => isListJsxExpr (stx.getArg 3) || (desugarExprElifs? (stx.getArg 4).getArgs (stx.getArg 5)).any isListJsxExpr
  | ``Qed.Lang.qedExprMatch => (stx.getArg 3).getArgs.any fun c => isListJsxExpr (c.getArg 3)
  | ``Qed.Lang.qedCall => (stx.getArg 0).getKind == ``Qed.Lang.qedProj && ((stx.getArg 0).getArg 2).isIdent && ((stx.getArg 0).getArg 2).getId.eraseMacroScopes == `map
  | ``Qed.Lang.qedExprFor => true
  | _ => false
end

private partial def hasOmittedElseAttr (stx : Syntax) : Bool :=
  let u := unwrapParens1 stx
  (u.getKind == ``Qed.Lang.qedTernary && (u.getArg 3).getNumArgs == 0) ||
  (u.getKind == ``Qed.Lang.qedExprIf && (u.getArg 5).getNumArgs == 0)

mutual
@[noinline] partial def expandJsxExprMode (pPath : String) (parentCtx? : Option (String × HtmlCtx)) (fallback : MacroM Term) (mode : ExprMode) (stx : Syntax) : MacroM (Term × Bool) := do
  let hooks : LowerHooks MacroM := { LowerHooks.mkDefault Macro.throwErrorAt with
    lowerJsx := fun j _ => do
      if j.getKind == ``qedExprJsx then elementToTerm pPath parentCtx? (j.getArg 0)
      else let sn := stxSnippet j; Macro.throwErrorAt j s!"unsupported JSX expression{if sn.isEmpty then s!"({j.getKind})" else s!" `{sn}`"}"
    lowerType := fun s => return (← lowerQedType s false).1, lowerPat := lowerQedPat, allowOptElse := true
    optElseFallback := fun thenStx thenT => if isListJsxExpr thenStx || isListLowered thenT.raw then `([]) else fallback
    wrapForMap := fun bodyStx bodyT mapT => if isListJsxExpr bodyStx || isListLowered bodyT.raw then `(($mapT).flatten) else pure mapT }
  let exp ← lowerQedExpr hooks mode stx
  return (exp, isListJsxExpr stx || isListLowered exp.raw)

@[noinline] partial def expandJsxExpr (pPath : String) (parentCtx? : Option (String × HtmlCtx)) (fallback : MacroM Term) (stx : Syntax) : MacroM (Term × Bool) :=
  expandJsxExprMode pPath parentCtx? fallback .val stx

@[noinline] partial def expandCondAttr (mkLeaf : Syntax → Term → MacroM Term) (stx : Syntax) : MacroM Term := do
  let u := unwrapParens1 stx
  let mkElse (next? : Option Syntax) : MacroM Term := match next? with | some e => expandCondAttr mkLeaf e | none => runPQMacro `(Qed.Attr.empty)
  if u.getKind == ``Qed.Lang.qedTernary && (u.getArg 3).getNumArgs == 0 then
    let condT := (← expandJsxExprMode "" none (`(false)) .propGuard (u.getArg 2)).1
    let thenT ← expandCondAttr mkLeaf (u.getArg 0)
    runPQMacro `(if $(mkIdent `_qedIf):ident : $condT then $thenT else Qed.Attr.empty)
  else if u.getKind == ``Qed.Lang.qedExprIf && (u.getArg 5).getNumArgs == 0 then
    let thenT ← expandCondAttr mkLeaf (u.getArg 3)
    let elseT ← mkElse (desugarExprElifs? (u.getArg 4).getArgs (u.getArg 5))
    match matchIfCondLet? (u.getArg 1) with
    | some (patStx, scrutStx) =>
        let patT ← lowerQedPat patStx
        let scrutT := (← expandJsxExpr "" none (`(none)) scrutStx).1
        runPQMacro `(match $scrutT:term with | $patT:term => $thenT | _ => $elseT)
    | none =>
        let condT := (← expandJsxExprMode "" none (`(false)) .propGuard (u.getArg 1)).1
        runPQMacro `(if $(mkIdent `_qedIf):ident : $condT then $thenT else $elseT)
  else
    let vT := (← expandJsxExpr "" none (`("")) u).1
    mkLeaf u vT

@[noinline] partial def expandStyleLeaf (rawStx : Syntax) (vT : Term) : MacroM Term :=
  if rawStx.getKind == ``Qed.Lang.qedLitStr || rawStx.getKind == ``Qed.Lang.qedFStr then runPQMacro `(Qed.style $vT)
  else runPQMacro `(qedStyleAttr% ($vT))

@[noinline] partial def expandStyleExprs (exprStx : Syntax) : MacroM (Array Term) := do
  let u := unwrapParens1 exprStx
  if u.getKind == ``Qed.Lang.qedArrLit then
    mapArrM (u.getArg 1).getSepArgs (expandCondAttr expandStyleLeaf)
  else
    return #[← expandCondAttr expandStyleLeaf u]

@[noinline] partial def expandAttrVal (valNode : Syntax) (fallback : MacroM Term) : MacroM Term := do
  let inner := valNode.getArg 1
  match inner.getKind with
  | ``attrValStr => pure ⟨inner.getArg 0⟩
  | ``attrValStmts => Macro.throwErrorAt inner "inline statement handler mutates component state; it only has meaning inside a `component … view:` body"
  | ``attrValExpr => return (← expandJsxExpr "" none fallback (inner.getArg 1)).1
  | _ => Macro.throwUnsupported

@[noinline] private partial def expandOneAttr (isCheck : Bool) (textEvt : Name) (stx : Syntax) : MacroM (Array Term) := withRef stx do
  if stx.getKind == ``attrSplice then
    Macro.throwErrorAt stx "bare attribute splices (`{...}`) are not supported in Qed; use `style={myStyle}` / `style={[s1, s2 if cond]}` for styles, or `attr={val if cond}` for conditional attributes"
  let (nameRef, name, valNode) := (stx.getArg 0, tokenVal (stx.getArg 0), stx.getArg 1); let isUrl := isUrlAttrName name
  if name == "className" then
    Macro.throwErrorAt nameRef "`className` is not an HTML attribute in Qed; use `class=\"...\"` (or `style={myStyle}` for scoped Qed styles)"
  if name == "htmlFor" then
    Macro.throwErrorAt nameRef "`htmlFor` is not an HTML attribute in Qed; use standard HTML `for=\"...\"`"
  if name == "ariaRole" then
    Macro.throwErrorAt nameRef "`ariaRole` was removed; use standard HTML `role=\"...\"` for WAI-ARIA roles and `testId=\"...\"` for invariant test markers"
  if name == "bind" then
    if valNode.getNumArgs == 0 then Macro.throwErrorAt stx "`bind` requires `{field}` (in a component) or `{(value, onEdit)}`"
    let vT ← expandAttrVal valNode (`(""))
    if vT.raw.isIdent then Macro.throwErrorAt vT s!"`bind=\{{vT.raw.getId}}` shorthands state binding inside a `component`; outside a `component` view, pass `bind=\{({vT.raw.getId}, onEdit)}`"
    return ← runPQMacro (mkBindAttrsPure isCheck textEvt vT)
  let h? := attrHelper? name
  let flagKey? := flagAttrKey? name
  if valNode.getNumArgs == 0 then
    if let some h := h? then
      if flagKey?.isSome then return #[← runPQMacro `($(mkCIdent h) true)]
    if let some htmlKey := flagKey? then return #[← runPQMacro `(Qed.Attr.flag $(Syntax.mkStrLit htmlKey) true)]
    checkSafeAttrName nameRef name
    if isUrl then Macro.throwErrorAt nameRef s!"URL attribute `{name}` requires a value (a `Router` route, safe literal `\"/path\"`, or `Url`)"
    return #[← runPQMacro `(Qed.attr $(Syntax.mkStrLit name) "")]
  let inner := valNode.getArg 1
  if name == "style" then
    if inner.getKind == ``attrValStr then return #[← runPQMacro `(Qed.style $(⟨inner.getArg 0⟩))]
    if inner.getKind == ``attrValExpr then return ← expandStyleExprs (inner.getArg 1)
    let vT ← expandAttrVal valNode (`(""))
    return #[← runPQMacro `(qedStyleAttr% ($vT))]
  if isUrl && inner.getKind == ``attrValStr then
    let strStx : TSyntax `str := ⟨inner.getArg 0⟩; let raw := strStx.getString
    unless Qed.isSafeUrl raw do
      Macro.throwErrorAt strStx s!"unsafe URL literal `\"{raw}\"` in `{name}`: URLs must be root-relative (`/path`, not `//`), `#fragment`, `?query`, or explicit `https://`, `http://`, `mailto:`, `tel:` with no whitespace or control characters"
    return #[← runPQMacro do
      let urlT ← `(Qed.Url.mk $strStx (by decide))
      match h? with
      | some h => `($(mkCIdent h) $urlT)
      | none => `(Qed.attr $(Syntax.mkStrLit name) (Qed.ToHref.toHref $urlT))]
  if h?.isNone && flagKey?.isNone then checkSafeAttrName nameRef name
  let mkAttrLeaf (isStaticLit : Bool) (rawStx : Syntax) (vT : Term) : MacroM Term := runPQMacro do
    let vChecked ← if isUrl then withRef rawStx `(qedCheckUrlVal% $(Syntax.mkStrLit name) ($vT)) else pure vT
    if isStaticLit && name == "hidden" then `(Qed.attr "hidden" $vT)
    else if !isStaticLit && dynOptAttrNames.contains name then `(Qed.attr $(Syntax.mkStrLit name) $vChecked)
    else match h? with
      | some h => `($(mkCIdent h) $vChecked)
      | none =>
          if let some htmlKey := flagKey? then `(Qed.Attr.flag $(Syntax.mkStrLit htmlKey) $vT)
          else if isUrl then `(Qed.attr $(Syntax.mkStrLit name) (Qed.ToHref.toHref $vChecked))
          else `(Qed.attr $(Syntax.mkStrLit name) $vT)
  if inner.getKind == ``attrValStr then
    return #[← mkAttrLeaf true inner ⟨inner.getArg 0⟩]
  if inner.getKind == ``attrValExpr && hasOmittedElseAttr (inner.getArg 1) then
    return #[← expandCondAttr (mkAttrLeaf false) (inner.getArg 1)]
  let vT ← expandAttrVal valNode (`(""))
  return #[← mkAttrLeaf false inner vT]

@[noinline] partial def attrsToTerms (rawAttrs : Array Syntax) (tag : String := "") : MacroM (Array Term) := do
  let (isCheck, textEvt) := (isCheckboxAttrs rawAttrs, if tag == "select" then ``Qed.onChange else ``Qed.onInput)
  return (← mapArrM rawAttrs (expandOneAttr isCheck textEvt)).flatten

private partial def expandKidExpr (pPath : String) (parentCtx? : Option (String × HtmlCtx)) (exprStx : Syntax) : MacroM KidPart := do
  let (t, isList) ← expandJsxExpr pPath parentCtx? (`(Qed.Html.text "")) exprStx
  if isMapCall t.raw then return .many (← runPQMacro `(($t).toList)) else return if isList then .many t else .single t

@[noinline] partial def collectKidParts (pPath : String) (parentCtx? : Option (String × HtmlCtx)) (opener : Syntax) (kids : Array Syntax) : MacroM (Array KidPart) := do
  let mut parts : Array KidPart := #[]; let mut prev := opener
  for k in kids do
    if isJsxCommentKid k then
      prev := k; continue
    if isJsxTextKid k then
      let s := normalizeText (trailingWs prev) (tokenVal (k.getArg 0))
      if !s.isEmpty then
        if let some (ptag, pctx) := parentCtx? then
          if !validTextIn pctx s then
            Macro.throwErrorAt (k.getArg 0) s!"invalid HTML5 text content `\"{s}\"` inside <{ptag}>: <{ptag}> does not allow raw text children (browsers hoist text outside <{ptag}> during HTML parsing, causing hydration mismatch)"
        parts := parts.push (.single ⟨Syntax.mkStrLit s⟩)
    else
      let gap := trailingWs prev
      if !gap.isEmpty && !gap.contains '\n' && (prev == opener || !isJsxTextKid prev) && (parentCtx?.map (fun (_, c) => validTextIn c " ") |>.getD true) then
        parts := parts.push (.single ⟨Syntax.mkStrLit " "⟩)
      if isJsxElementKid k then
        let el := k.getArg 0
        if el.getKind == ``jsxFragment then parts := parts ++ (← collectKidParts pPath parentCtx? (el.getArg 1) (el.getArg 2).getArgs)
        else
          let t ← elementToTerm pPath parentCtx? el
          parts := parts.push (if isAwaitListCall t.raw then .many t else .single t)
      else parts := parts.push (← expandKidExpr pPath parentCtx? ((k.getArg 0).getArg 1))
    prev := k
  return parts

@[noinline] partial def childrenToTerm (pPath : String) (parentCtx? : Option (String × HtmlCtx)) (opener : Syntax) (kids : Array Syntax) : MacroM Term := do
  let activeKids := kids.filter (!isJsxCommentKid ·)
  if activeKids.size == 1 && !isJsxTextKid activeKids[0]! && !isJsxElementKid activeKids[0]! then
    match ← expandKidExpr pPath parentCtx? activeKids[0]![0][1] with | .many t => return t | .single t => return ← runPQMacro `([$t])
  runPQMacro (mkKidListsPure (← collectKidParts pPath parentCtx? opener kids))

@[noinline] partial def expandAwaitTag (pPath : String) (parentCtx? : Option (String × HtmlCtx)) (stx opener : Syntax) (attrStxs kids : Array Syntax) : MacroM Term := withRef stx do
  let valid := ["of", "as", "err", "loading", "failed", "idle"]
  let parseVar (attrNm : String) (v : Term) : MacroM Ident :=
    if v.raw.isIdent then pure ⟨v.raw⟩ else if let some s := v.raw.isStrLit? then pure (mkIdentFrom v (Name.mkSimple s))
    else Macro.throwErrorAt v s!"`{attrNm}` expects a variable name (`{attrNm}=\{val}` or `{attrNm}=\"val\"`)"
  let mut attrs : Std.HashMap String Term := {}
  for a in attrStxs do
    if a.getKind == ``attrSplice then Macro.throwErrorAt a "<Await> does not accept spliced HTML attributes"
    let name := tokenVal (a.getArg 0)
    unless valid.contains name do Macro.throwErrorAt (a.getArg 0) s!"<Await>: unknown attribute `{name}`{Qed.Diag.didYouMean name valid} (expected: {String.intercalate ", " valid})"
    if (a.getArg 1).getNumArgs == 0 then Macro.throwErrorAt a s!"<Await>: `{name}` requires a value"
    attrs := attrs.insert name (← expandAttrVal (a.getArg 1) (`("")))
  let some ofT := attrs["of"]? | Macro.throwErrorAt stx "<Await> requires `of={resource}`"
  let (asId?, errId?) := (← attrs["as"]?.mapM (parseVar "as"), ← attrs["err"]?.mapM (parseVar "err"))
  if errId?.isSome && !attrs.contains "failed" then Macro.throwErrorAt stx "<Await>: `err={…}` requires a `failed={…}` view"
  let parts := trimWsParts (← collectKidParts pPath parentCtx? opener kids)
  match parts with
  | #[] => Macro.throwErrorAt stx "<Await> requires at least one child element (with `as={val}`) or a lambda `{val => ...}`"
  | #[.single singleKid] => runPQMacro (mkAwaitCallPure `view ofT singleKid asId? errId? attrs)
  | _ =>
      if asId?.isNone then Macro.throwErrorAt stx "<Await> with multiple children requires `as={val}` (or pass a single lambda `{val => ...}`)"
      runPQMacro do mkAwaitCallPure `viewList ofT (← mkKidListsPure parts) asId? errId? attrs

@[noinline] partial def expandStylePropVal (valNode : Syntax) : MacroM Term := do
  let inner := valNode.getArg 1
  if inner.getKind == ``attrValExpr then
    let u := unwrapParens1 (inner.getArg 1)
    if u.getKind == ``Qed.Lang.qedArrLit then
      let items ← expandStyleExprs u
      return ← runPQMacro `([$items,*])
    if hasOmittedElseAttr u then
      return ← expandCondAttr expandStyleLeaf u
  expandAttrVal valNode (`(""))

@[noinline] partial def componentToTerm (pPath : String) (parentCtx? : Option (String × HtmlCtx)) (stx opener : Syntax) (tag : String) (attrStxs kids : Array Syntax) : MacroM Term := withRef stx do
  if tag == "Await" then return ← expandAwaitTag pPath parentCtx? stx opener attrStxs kids
  let propVals ← mapArrM attrStxs fun a => do
    if a.getKind == ``attrSplice then
      Macro.throwErrorAt a s!"<{tag}>: component tags do not accept spliced attributes (`\{...}`); pass `style=\{...}` or named props (`prop=\{...}`) instead"
    let nm := tokenVal (a.getArg 0)
    let v : Term ← if (a.getArg 1).getNumArgs == 0 then runPQMacro `(Bool.true)
      else if nm == "style" then expandStylePropVal (a.getArg 1)
      else expandAttrVal (a.getArg 1) (`(""))
    pure (Syntax.mkStrLit nm (info := (a.getArg 0).getHeadInfo), v)
  let kidsT ← if kids.isEmpty then runPQMacro `([]) else childrenToTerm "" none opener kids
  runPQMacro do
    let compProps ← Lang.mapPQ propVals fun (nameLit, v) => `(qedCompProp| $nameLit:str = $v)
    `(qedComp% $(Syntax.mkStrLit tag) $(Syntax.mkStrLit pPath) $(Syntax.mkNumLit (toString ((stx.getPos?.map (·.byteIdx)).getD 0))) [$[$compProps],*] $kidsT)

@[noinline] partial def elementToTerm (pPath : String) (parentCtx? : Option (String × HtmlCtx)) (stx : Syntax) : MacroM Term := withRef stx do
  if stx.getKind == ``jsxFragment then childrenToTerm pPath parentCtx? (stx.getArg 1) (stx.getArg 2).getArgs
  else if stx.getKind == ``jsxTag then
    let tail := stx.getArg 3; let hasKids := tail.getKind == `Qed.Jsx.tagChildren; let tag := tokenVal (stx.getArg 1)
    if hasKids then
      let closeTag := tokenVal (tail.getArg 3)
      if tag != closeTag then Macro.throwErrorAt (tail.getArg 3) s!"mismatched closing tag: expected </{tag}>, found </{closeTag}>"
    if !tag.isEmpty && tag.front.isUpper then
      return ← componentToTerm pPath parentCtx? stx (if hasKids then tail.getArg 0 else stx.getArg 1) tag (stx.getArg 2).getArgs (if hasKids then (tail.getArg 1).getArgs else #[])
    if hasKids && isVoidTag tag then Macro.throwErrorAt stx s!"<{tag}> is an HTML5 void element and cannot have children; write it self-closing (<{tag} …/>)"
    let childCtx ← validateHtmlTag (stx.getArg 1) tag parentCtx?
    let attrs ← attrsToTerms (stx.getArg 2).getArgs tag
    let kids ← if hasKids then childrenToTerm (if pPath.isEmpty then tag else pPath ++ "/" ++ tag) (some (tag, childCtx)) (tail.getArg 0) (tail.getArg 1).getArgs else runPQMacro `([])
    runPQMacro `(Qed.el $(Syntax.mkStrLit tag) [$attrs,*] $kids)
  else Macro.throwUnsupported
end

partial def expandJsxIn (stx : Syntax) : MacroM Syntax := do
  if stx.getKind == ``jsxTerm then elementToTerm "" none (stx.getArg 0)
  else match stx with | .node info kind args => return .node info kind (← mapArrM args expandJsxIn) | other => return other

def expandJsxTerm : Macro := fun stx => do return (← elementToTerm "" none (stx.getArg 0))

def qedUrlLit : Parser := opaqueP (leadingNode `Qed.Jsx.qedUrlLit maxPrec (atomic (kw "url" >> checkNoWsBefore "" >> "(") >> strLit >> ")"))
def expandQedUrlLit : Macro := fun stx => do
  let s : TSyntax `str := ⟨stx.getArg 2⟩
  if !Qed.isSafeUrl s.getString then
    Macro.throwErrorAt s s!"unsafe URL literal `{s.getString}`: URLs must be root-relative (`/path`, not `//`), `#fragment`, `?query`, or explicit `https://`, `http://`, `mailto:`, `tel:` with no whitespace or control characters"
  runPQMacro `(Qed.Url.mk $s (by decide))

@[noinline] private def elabStyleAttrCommon (isList : Bool) (valStx : Syntax) (expectedType? : Option Expr) : Elab.Term.TermElabM Expr := do
  let e ← Elab.Term.elabTerm valStx none
  let eTy ← Meta.whnf (← instantiateMVars (← Meta.inferType e))
  if !isList && eTy.isAppOfArity ``Qed.Attr 1 then return ← Elab.Term.ensureHasType expectedType? e
  if isList && eTy.isAppOfArity ``List 1 then
    if (← Meta.whnf eTy.appArg!).isAppOfArity ``Qed.Attr 1 then return ← Elab.Term.ensureHasType expectedType? e
  let msgTy ← match expectedType? with
    | some ty =>
        let ty ← Meta.whnf (← instantiateMVars ty)
        if !isList && ty.isAppOfArity ``Qed.Attr 1 then pure ty.appArg!
        else if isList && ty.isAppOfArity ``List 1 then
          let inner ← Meta.whnf ty.appArg!
          if inner.isAppOfArity ``Qed.Attr 1 then pure inner.appArg! else Meta.mkFreshTypeMVar
        else Meta.mkFreshTypeMVar
    | none => Meta.mkFreshTypeMVar
  if isList && eTy.isAppOfArity ``Qed.Attr 1 then
    let attrTy := Lean.mkApp (Lean.mkConst ``Qed.Attr) msgTy
    let e' ← Elab.Term.ensureHasType (some attrTy) e
    return Lean.mkApp3 (Lean.mkConst ``List.cons [Level.zero]) attrTy e' (Lean.mkApp (Lean.mkConst ``List.nil [Level.zero]) attrTy)
  let clsNm := if isList then ``Qed.ToStyleAttrs else ``Qed.ToStyleAttr
  let fnNm  := if isList then ``Qed.toStyleAttrs else ``Qed.toStyleAttr
  let inst ← Meta.synthInstance (Lean.mkApp2 (Lean.mkConst clsNm) eTy msgTy)
  Elab.Term.ensureHasType expectedType? (Lean.mkApp4 (Lean.mkConst fnNm) eTy msgTy inst e)

@[noinline] def elabQedStyleAttr : Elab.Term.TermElab := fun stx expectedType? =>
  elabStyleAttrCommon false (stx.getArg 1) expectedType?

@[noinline] def elabQedStyleAttrs : Elab.Term.TermElab := fun stx expectedType? =>
  elabStyleAttrCommon true (stx.getArg 1) expectedType?

initialize do
  Qed.Diag.addBuiltinCat `jsxElement
  Qed.Diag.addBuiltinLead `qedExpr ``qedExprJsx qedExprJsx
  Qed.Diag.addBuiltinLead `jsxElement ``jsxFragment jsxFragment
  Qed.Diag.addBuiltinLead `jsxElement ``jsxTag jsxTag
  Qed.Diag.addBuiltinLead `term ``jsxTerm jsxTerm
  Qed.Diag.addBuiltinLead `term ``qedUrlLit qedUrlLit
  Lean.Elab.Term.termElabAttribute.addBuiltin ``qedCheckUrlValTerm ``elabQedCheckUrlVal elabQedCheckUrlVal
  Lean.Elab.Term.termElabAttribute.addBuiltin ``qedStyleAttrTerm ``elabQedStyleAttr elabQedStyleAttr
  Lean.Elab.Term.termElabAttribute.addBuiltin ``qedStyleAttrsTerm ``elabQedStyleAttrs elabQedStyleAttrs
  Lean.Elab.macroAttribute.addBuiltin ``jsxTerm ``expandJsxTerm expandJsxTerm
  Lean.Elab.macroAttribute.addBuiltin ``qedUrlLit ``expandQedUrlLit expandQedUrlLit

end Qed.Jsx

end
