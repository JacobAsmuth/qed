module
public import QedElab.Verify.Core
public import Qed.Style.Core
public import Qed.Style.Contrast

public section

namespace Qed.StyleDsl
open Lean Parser Elab Command Term Meta Qed.Verify.Core Qed.Lang

structure StyleMetaInfo where mk ::
  (fullName : Name) (items : List Qed.Item) (usedTokens extraRules : List String)
  (depStyles : List Name := []) (hasGlobal : Bool := false) (palette : List Qed.ThemeColorEntry := [])
deriving Inhabited

structure TokenMetaInfo where mk ::
  (fullName : Name) (cssName kind : String) (ownerStyle? : Option Name := none)
  (lightCss : String := "") (lightRgb? : Option (Nat × Nat × Nat) := none)
  (darkCss? : Option String := none) (darkRgb? : Option (Nat × Nat × Nat) := none)
deriving Inhabited

structure KeyframesMetaInfo where mk :: (fullName : Name) (kfName rule : String) deriving Inhabited

initialize styleMetaRegistry     : SimplePersistentEnvExtension StyleMetaInfo     (NameMap StyleMetaInfo)     ← Qed.Diag.mkNameMapExt (·.fullName)
initialize tokenMetaRegistry     : SimplePersistentEnvExtension TokenMetaInfo     (NameMap TokenMetaInfo)     ← Qed.Diag.mkNameMapExt (·.fullName)
initialize keyframesMetaRegistry : SimplePersistentEnvExtension KeyframesMetaInfo (NameMap KeyframesMetaInfo) ← Qed.Diag.mkNameMapExt (·.fullName)

private def scanCssLine (input : String) : Nat → String.Pos.Raw → Bool → Char → Bool → String.Pos.Raw
  | 0, pos, _, _, _ => pos
  | fuel + 1, pos, inStr, q, esc =>
      if pos.atEnd input then pos else
      let ch := pos.get input; let nxt := pos.next input
      if ch == '\n' || ch == '\r' then pos
      else if inStr then scanCssLine input fuel nxt (esc || ch == '\\' || ch != q) q (!esc && ch == '\\')
      else if ch == '"' || ch == '\'' then scanCssLine input fuel nxt true ch false
      else if ch == '/' && !nxt.atEnd input && nxt.get input == '*' then pos
      else if ch == '-' && !nxt.atEnd input && nxt.get input == '-' then
        let a2 := nxt.next input; if a2.atEnd input || (a2.get input).isWhitespace then pos else scanCssLine input fuel a2 false q false
      else scanCssLine input fuel nxt false q false

private def skipToEol (input : String) : Nat → String.Pos.Raw → String.Pos.Raw
  | 0, pos => pos | fuel + 1, pos => if pos.atEnd input || pos.get input == '\n' || pos.get input == '\r' then pos else skipToEol input fuel (pos.next input)

private def skipCssBlockComment (input : String) : Nat → String.Pos.Raw → Option String.Pos.Raw
  | 0, _ => none
  | fuel + 1, pos =>
      if pos.atEnd input then none
      else
        let ch := pos.get input; let nxt := pos.next input
        if ch == '*' && !nxt.atEnd input && nxt.get input == '/' then some (nxt.next input)
        else skipCssBlockComment input fuel nxt

private def skipCssWsAndCommentsAux : Nat → ParserFn
  | 0, _, s => s
  | fuel + 1, c, s =>
      let s := whitespace c s
      if s.hasError then s else
      let input := c.inputString; let pos := s.pos
      if !pos.atEnd input && pos.get input == '/' then
        let nxt := pos.next input
        if !nxt.atEnd input && nxt.get input == '*' then
          match skipCssBlockComment input (input.utf8ByteSize - nxt.byteIdx + 1) (nxt.next input) with
          | some after => skipCssWsAndCommentsAux fuel c (s.setPos after)
          | none => s.mkUnexpectedError "unclosed CSS block comment `/* ... */`"
        else s
      else s

def skipCssWsAndComments : Parser := { fn := fun c s => skipCssWsAndCommentsAux (c.inputString.utf8ByteSize - s.pos.byteIdx + 1) c s }

private def takeRestOfLineFn (kind : Name) (mustColon : Bool) : ParserFn := fun c s =>
  let input := c.inputString; let startPos := s.pos
  let endPos := scanCssLine input (input.utf8ByteSize - startPos.byteIdx + 1) startPos false '"' false
  let trimmed := (String.Pos.Raw.extract input startPos endPos).trimmed
  if trimmed.isEmpty then s.mkError "CSS declaration or nested block"
  else if trimmed.endsWith ":" != mustColon then s.mkError (if mustColon then "CSS block header ending with ':'" else "CSS declaration")
  else
    let afterPos := if !endPos.atEnd input && endPos.get input == '/' then endPos else skipToEol input (input.utf8ByteSize - endPos.byteIdx + 1) endPos
    skipCssWsAndCommentsAux (input.utf8ByteSize - afterPos.byteIdx + 1) c
      ((mkNodeToken kind startPos true c (s.setPos endPos)).setPos afterPos)

def cssBlockHeader : Parser := { fn := takeRestOfLineFn `Qed.StyleDsl.cssBlockHeader true }
def cssDeclLine : Parser := { fn := takeRestOfLineFn `Qed.StyleDsl.cssDeclLine false }

def cssBlockItems : Parser := skipCssWsAndComments >> many1 (checkColGt "indented CSS declaration or nested block" >> categoryParser `cssBlockItem 0)
def cssNestedBlock : Parser := opaqueP (leadingNode `Qed.StyleDsl.cssNestedBlock maxPrec (withPosition (cssBlockHeader >> cssBlockItems)))
def cssSimpleDecl  : Parser := opaqueP (leadingNode `Qed.StyleDsl.cssSimpleDecl maxPrec cssDeclLine)
def styleExtendsClause : Parser := opaqueP (group (atomic (symbol "extends") >> sepBy1 Parser.ident ","))
def styleCmd : Parser := opaqueP (leadingNode `Qed.StyleDsl.styleCmd maxPrec
  (optional Command.docComment >> withPosition (atomic (identEq `style >> Parser.ident) >> optional styleExtendsClause >> ":" >> cssBlockItems)))

private inductive CssPropKind where | color | len | border | num | time | any | enum (vals : List String)
private def ws (s : String) : List String := s.splitOn " "
private def commonGlobalKw  : List String := ws "inherit initial unset revert revert-layer"
private def borderStyleVals : List String := ws "solid dashed dotted double groove ridge inset outset none hidden"
private def lenKeywords     : List String := ws "0 auto none fit-content min-content max-content"
private def tokenKinds      : List String := ws "color len num font time"
private def isGlobalOrVar (a : String) : Bool := a.startsWith "var(" || commonGlobalKw.contains a

private def cssPropTableRaw : String := "\
color|color background-color border-color border-top-color border-right-color border-bottom-color border-left-color outline-color text-decoration-color fill stroke accent-color caret-color;\
len|width height min-width max-width min-height max-height inline-size block-size min-inline-size max-inline-size min-block-size max-block-size padding padding-top padding-right padding-bottom padding-left padding-inline padding-block padding-inline-start padding-inline-end margin margin-top margin-right margin-bottom margin-left margin-inline margin-block margin-inline-start margin-inline-end inset inset-inline inset-block top right bottom left gap row-gap column-gap font-size border-radius border-width outline-offset letter-spacing flex-basis;\
border|border border-top border-right border-bottom border-left border-block border-block-start border-block-end border-inline border-inline-start border-inline-end outline;num|font-weight line-height opacity z-index;time|animation-duration transition-duration;\
any|aspect-ratio isolation float clear content vertical-align object-position flex flex-flow flex-grow flex-shrink justify-items align-content place-items place-content place-self order grid grid-template grid-template-columns grid-template-rows grid-template-areas grid-column grid-row grid-area grid-auto-flow grid-auto-columns grid-auto-rows font font-family font-variant font-size-adjust word-spacing text-decoration text-decoration-thickness text-underline-offset text-indent text-shadow text-wrap text-box text-box-trim text-box-edge overflow-wrap hyphens tab-size field-sizing interpolate-size content-visibility contain contain-intrinsic-size contain-intrinsic-block-size contain-intrinsic-inline-size scrollbar-color scrollbar-width scrollbar-gutter forced-color-adjust overlay background background-image background-position background-size background-repeat background-clip background-origin border-top-width border-right-width border-bottom-width border-left-width border-top-left-radius border-top-right-radius border-bottom-left-radius border-bottom-right-radius border-collapse border-spacing outline-width outline-style box-shadow filter backdrop-filter mix-blend-mode clip-path mask mask-image transform transform-origin perspective rotate scale translate transition transition-property transition-timing-function transition-delay transition-behavior animation animation-name animation-timing-function animation-delay animation-iteration-count animation-direction animation-fill-mode animation-play-state animation-timeline animation-range view-transition-name view-transition-class anchor-name anchor-scope position-anchor position-area position-try position-try-fallbacks position-try-order position-visibility will-change resize appearance touch-action list-style list-style-type list-style-position table-layout caption-side empty-cells stroke-width stroke-linecap stroke-linejoin stroke-dasharray scroll-margin scroll-padding scroll-padding-inline scroll-padding-block scroll-snap-type scroll-snap-align overscroll-behavior container-type container-name container;\
enum:display|flex inline-flex grid inline-grid block inline inline-block table table-row table-cell flow-root contents none list-item;enum:position|static relative absolute fixed sticky;enum:text-align|left right center justify start end;\
enum:flex-direction|row column row-reverse column-reverse;enum:flex-wrap|nowrap wrap wrap-reverse;enum:justify-content|flex-start flex-end start end center space-between space-around space-evenly stretch normal;\
enum:align-items|flex-start flex-end start end center stretch baseline normal;enum:align-self|auto flex-start flex-end start end center stretch baseline;enum:justify-self|auto start end center stretch;\
enum:box-sizing|content-box border-box;enum:scroll-behavior|auto smooth;enum:cursor|auto default pointer not-allowed text move grab grabbing wait progress help crosshair zoom-in zoom-out col-resize row-resize ew-resize ns-resize none;\
enum:overflow overflow-x overflow-y|visible hidden clip scroll auto;enum:white-space|normal nowrap pre pre-wrap pre-line break-spaces;enum:object-fit|fill contain cover none scale-down;\
enum:pointer-events|auto none all;enum:user-select|auto none text all contain;enum:visibility|visible hidden collapse;enum:font-style|normal italic oblique;enum:text-overflow|clip ellipsis;\
enum:text-transform|none capitalize uppercase lowercase full-width;enum:word-break|normal break-all keep-all break-word;enum:border-style|solid dashed dotted double groove ridge inset outset none hidden;\
enum:color-scheme|normal light dark only;enum:font-variant-numeric|normal ordinal slashed-zero lining-nums oldstyle-nums proportional-nums tabular-nums diagonal-fractions stacked-fractions"

private def cssPropMap : Std.HashMap String CssPropKind :=
  (cssPropTableRaw.splitOn ";").foldl (init := {}) fun m entry =>
    match entry.splitOn "|" with
    | [hdr, body] =>
        let (props, kind) := if hdr.startsWith "enum:" then (ws (String.ofList (hdr.toList.drop 5)), CssPropKind.enum (ws body))
          else (ws body, match hdr with | "color" => .color | "len" => .len | "border" => .border | "num" => .num | "time" => .time | _ => .any)
        props.foldl (fun acc p => acc.insert p kind) m
    | _ => m

private def knownCssProps   : List String := cssPropMap.keys
private def namedCssColors  : List String := ws "transparent currentcolor currentColor black white red green blue yellow orange purple pink gray grey cyan magenta navy teal maroon olive silver lime aqua fuchsia indigo violet gold coral crimson salmon tomato khaki plum orchid tan beige ivory linen snow azure mintcream honeydew lavender aliceblue whitesmoke gainsboro lightgray lightgrey darkgray darkgrey dimgray dimgrey slategray slategrey none"
private def systemCssColors : List String := ws "canvas canvastext buttontext buttonface buttonborder highlight highlighttext graytext linktext mark marktext field fieldtext"
private def isNamedColor (tok : String) : Bool := namedCssColors.contains tok || systemCssColors.contains tok.toLower
private def validUnits      : List String := ws "px rem em % vh vw dvh svh lvh dvw svw lvw fr ch ex vmin vmax pt cm mm in cqw cqh cqi cqb lh rlh cap ic"
private def anyReservedKws  : List String := ws "none auto normal all text inset outset solid dashed dotted double ease ease-in ease-out ease-in-out linear infinite alternate forwards backwards both running paused cover contain repeat no-repeat center top bottom left right"

private def isValidLenAtom (tok : String) : Bool :=
  isGlobalOrVar tok || lenKeywords.contains tok ||
  ["calc(", "clamp(", "min(", "max("].any (tok.startsWith ·) || (Qed.parseNumberWithUnit tok).any fun (_, u) => !u.isEmpty && validUnits.contains u
private def isValidTimeAtom (tok : String) : Bool :=
  tok == "0" || tok.startsWith "var(" || (Qed.parseNumberWithUnit tok).any fun (_, u) => u == "ms" || u == "s"

private def isLocalTokShadowed (propKind : CssPropKind) (a : String) : Bool :=
  isGlobalOrVar a || match propKind with
  | .enum _  => true
  | .color   => isNamedColor a
  | .len     => lenKeywords.contains a
  | .border  => a == "none" || borderStyleVals.contains a
  | .num | .time => false
  | .any     => cssPropMap.contains a || anyReservedKws.contains a

private def validateColorLiteral (tok : String) (fuel : Nat := 1) : Except String (Option (Nat × Nat × Nat)) := do
  if tok.startsWith "#" then
    if !Qed.isValidHexColor tok then throw s!"invalid hex color `{tok}` (expected 3, 4, 6, or 8 hex digits, e.g. `#06c` or `#2563eb`)"
    return Qed.parseHexRgb? tok
  if isNamedColor tok || commonGlobalKw.contains tok then return Qed.parseCssColorRgb? tok
  if tok.startsWith "var(" then return none
  let some (fn, args) := Qed.parseFuncCall? tok | throw s!"invalid CSS color value `{tok}`"
  match fn with
  | "rgb" | "rgba" => Qed.validateRgbArgs fn args
  | "light-dark" =>
      match fuel with
      | 0 => throw s!"nested `light-dark(...)` is not allowed in `{tok}`"
      | fuel' + 1 =>
          let [c1, c2] := Qed.splitTopLevel ',' args
            | throw s!"`light-dark(...)` expects exactly 2 color arguments, got `{tok}`"
          let _ ← validateColorLiteral c1 fuel'
          let _ ← validateColorLiteral c2 fuel'
          return none
  | "hsl" | "hsla" | "oklch" | "oklab" | "lab" | "lch" | "color-mix" => return none
  | _ => throw s!"unknown color function `{fn}(...)` in `{tok}`"

private structure CssCtx where
  (env : Environment) (currNs : Name) (openDecls : List OpenDecl) (localToks : List (String × TokenMetaInfo) := [])

private def CssCtx.resolve {α : Type} (ctx : CssCtx) (reg : NameMap α) (rawName : String) : Option α :=
  Qed.Diag.lookupNameMap? reg ctx.env ctx.currNs ctx.openDecls rawName.toName

private def CssCtx.lookupToken (ctx : CssCtx) (raw : String) : Option TokenMetaInfo :=
  (ctx.localToks.find? (·.1 == raw)).map (·.2) |>.orElse fun _ =>
    ctx.resolve (tokenMetaRegistry.getState ctx.env) raw

private def isIdentLike (tok : String) : Bool :=
  match tok.toList with | c :: rest => (c.isAlpha || c == '_') && rest.all fun ch => ch.isAlphanum || ch == '_' || ch == '.' | [] => false
private def stripQuotes (s : String) : String :=
  if s.startsWith "\"" && s.endsWith "\"" && s.length >= 2 then String.ofList (s.toList.drop 1 |>.dropLast) else s

private structure ResolvedCssValue where mk :: (cssText : String) (usedTokens extraRules : List String := []) (depStyles : List Name := [])

@[noinline] private def foldlCore {α β : Type} (xs : List α) (init : β) (f : β → α → CoreM β) : CoreM β :=
  let rec go (acc : β) : List α → CoreM β | [] => pure acc | x :: rest => do go (← f acc x) rest
  go init xs

@[noinline] private def checkStrictAndValidate (ref : Syntax) (strict : Bool) (p resolvedVal : String) (kind : CssPropKind) (atoms : List String) : CoreM Unit := do
  let checkOrThrow {α : Type} : Except String α → CoreM Unit | .ok _ => pure () | .error msg => throwErrorAt ref s!"in `{p}`: {msg}"
  let forAtoms (f : String → CoreM Unit) := foldlCore atoms () fun _ => f
  if strict then
    let failStrict (what a : String) : CoreM Unit := throwErrorAt ref s!"`strictTokens` violation on `{p}`: raw {what} `{a}` is disallowed; use a typed {what} token instead"
    let isStrictColor (a : String) : Bool :=
      isGlobalOrVar a || ["transparent", "currentColor", "currentcolor"].contains a || systemCssColors.contains a.toLower
    let isStrictLightDark (a : String) : Bool :=
      match Qed.parseFuncCall? a with
      | some ("light-dark", args) => let parts := Qed.splitTopLevel ',' args; parts.length == 2 && parts.all isStrictColor
      | _ => false
    forAtoms fun a => do match kind with
      | .color  => unless isStrictColor a || isStrictLightDark a do failStrict "color" a
      | .len    => unless isGlobalOrVar a || ["0", "auto", "none", "100%"].contains a do failStrict "length" a
      | .border =>
          if ["#", "rgb(", "rgba(", "hsl(", "oklch("].any (a.startsWith ·) || (a.startsWith "light-dark(" && !isStrictLightDark a) then
            failStrict "color" a
      | _ => pure ()
  match kind with
  | .enum allowed => forAtoms fun a => unless allowed.contains a || isGlobalOrVar a do throwErrorAt ref s!"invalid value `{a}` for CSS property `{p}` (expected one of: {String.intercalate ", " allowed})"
  | .color => if atoms.length != 1 then throwErrorAt ref s!"CSS color property `{p}` expects a single color value, got `{resolvedVal}`" else checkOrThrow (validateColorLiteral atoms.head!)
  | .len => forAtoms fun a => unless isValidLenAtom a do throwErrorAt ref s!"invalid length `{a}` for CSS property `{p}` (use a unit like `px`, `rem`, `em`, `%`, `vh`, `vw`, `0`, `auto`, `calc(...)`, or a `len` token)"
  | .border =>
      if atoms == ["none"] || atoms == ["0"] || atoms.all isGlobalOrVar then pure ()
      else if let [w, s, c] := atoms then
        unless isValidLenAtom w do throwErrorAt ref s!"in `{p}`: invalid border width `{w}`"
        unless borderStyleVals.contains s || s.startsWith "var(" do throwErrorAt ref s!"in `{p}`: invalid border style `{s}`"
        checkOrThrow (validateColorLiteral c)
      else throwErrorAt ref s!"`{p}` expects `none`, `0`, or `<width> <style> <color>` (e.g. `1px solid #ddd`), got `{resolvedVal}`"
  | .time => forAtoms fun a => unless isValidTimeAtom a do throwErrorAt ref s!"invalid duration `{a}` for `{p}` (expected e.g. `200ms` or `0.3s`)"
  | .num | .any => forAtoms fun a => do
      if a.startsWith "#" && !Qed.isValidHexColor a then throwErrorAt ref s!"in `{p}`: invalid hex color `{a}`"
      if let some (fn, args) := Qed.parseFuncCall? a then if fn == "rgb" || fn == "rgba" then checkOrThrow (Qed.validateRgbArgs fn args)

@[noinline] private def resolveAndValidateDecl (ctx : CssCtx) (ref : Syntax) (strictTokens : Bool) (prop rawVal : String) : CoreM ResolvedCssValue := do
  let p := prop.trimmed; let vRaw := rawVal.trimmed
  let v := if vRaw.endsWith ";" then (String.ofList vRaw.toList.dropLast).trimmed else vRaw
  if p.isEmpty then throwErrorAt ref "empty CSS property name"
  if v.isEmpty then throwErrorAt ref s!"missing value for CSS property `{p}`"
  let isCustom := p.startsWith "--"
  let propKind ← if isCustom then pure CssPropKind.any else match cssPropMap[p]? with | some k => pure k | none => throwErrorAt ref s!"unknown CSS property `{p}`{Qed.Diag.didYouMean p knownCssProps}"
  let (tokReg, kfReg) := (tokenMetaRegistry.getState ctx.env, keyframesMetaRegistry.getState ctx.env)
  let pushTok (k : CssPropKind) (outs : Array String) (ts : List String) (deps : List Name) (a : String) :
      CoreM (Option (Array String × List String × List Name)) := do
    if !isIdentLike a then return none
    let tok? := (ctx.resolve tokReg a).orElse fun _ =>
      if !a.contains '.' && !isLocalTokShadowed k a then (ctx.localToks.find? (·.1 == a)).map (·.2) else none
    let some tInfo := tok? | return none
    if tInfo.kind != "any" then
      if let some exp := match k with | .color => some "color" | .len => some "len" | .num => some "num" | .time => some "time" | _ => none then
        if tInfo.kind != exp then throwErrorAt ref s!"type mismatch in CSS `{p}`: token `{tInfo.fullName}` has kind `{tInfo.kind}`, expected `{exp}`"
    return some (outs.push s!"var(--{tInfo.cssName})", ts ++ [tInfo.cssName], deps ++ tInfo.ownerStyle?.toList)
  let (outs, usedToks, extraRules, usedDeps) ← foldlCore (Qed.splitTopLevel ' ' v) (#[], [], [], []) fun (outs, ts, rs, deps) a => do
    if let some (outs', ts', deps') ← pushTok propKind outs ts deps a then
      return (outs', ts', rs, deps')
    if isIdentLike a && (p == "animation" || p == "animation-name") then
      if let some kfInfo := ctx.resolve kfReg a then return (outs.push kfInfo.kfName, ts, rs ++ [kfInfo.rule], deps)
    if let some ("light-dark", args) := Qed.parseFuncCall? a then
      let (rArgs, ts', deps') ← foldlCore (Qed.splitTopLevel ',' args) (#[], ts, deps) fun (ra, ts1, d1) arg => do
        match ← pushTok .color ra ts1 d1 arg with
        | some next => return next
        | none => return (ra.push arg, ts1, d1)
      return (outs.push s!"light-dark({String.intercalate ", " rArgs.toList})", ts', rs, deps')
    return (outs.push a, ts, rs, deps)
  let resolvedAtoms := outs.toList; let resolvedVal := String.intercalate " " resolvedAtoms
  if !isCustom then checkStrictAndValidate ref strictTokens p resolvedVal propKind resolvedAtoms
  return .mk resolvedVal (usedToks ++ Qed.extractVarNames resolvedVal) extraRules.eraseDups usedDeps.eraseDups

private def atomText : Syntax → String | .node _ _ #[.atom _ v] | .atom _ v => v | _ => ""
private def stripTrailingColon (stx : Syntax) : String := (String.ofList (atomText stx).trimmed.toList.dropLast).trimmed
private def splitFirstChar (sep : Char) (s : String) : Option (String × String) :=
  let (lhs, rhs) := s.toList.span (· != sep); match rhs with | c :: rest => if c == sep then some ((String.ofList lhs).trimmed, (String.ofList rest).trimmed) else none | _ => none
private structure CompiledCssBlock where mk :: (items : List Qed.Item) (usedTokens extraRules : List String) (depStyles : List Name)

@[noinline] private partial def compileCssBlockItems (ctx : CssCtx) (strictTokens : Bool) (stxs : Array Syntax) : CoreM CompiledCssBlock := do
  let (_, items, toks, rules, deps) ← foldlCore stxs.toList (#[], #[], [], [], []) fun (seen, its, ts, rs, ds) stx => match stx.getKind with
    | ``cssNestedBlock => do
        let sel := stripTrailingColon (stx.getArg 0); if sel.isEmpty then throwErrorAt (stx.getArg 0) "empty nested CSS selector"
        let sub ← compileCssBlockItems ctx strictTokens (stx.getArg 1).getArgs
        return (seen, its.push (.nest sel sub.items), ts ++ sub.usedTokens, rs ++ sub.extraRules, ds ++ sub.depStyles)
    | ``cssSimpleDecl => do
        let line := (atomText (stx.getArg 0)).trimmed
        let some (p, v) := splitFirstChar ':' line | throwErrorAt (stx.getArg 0) s!"expected CSS declaration `property: value`, got `{line}`"
        let propKey := p.trimmed
        if seen.contains propKey then throwErrorAt (stx.getArg 0) s!"duplicate CSS property `{propKey}` in the same style block (remove the redundant declaration)"
        let res ← resolveAndValidateDecl ctx (stx.getArg 0) strictTokens p v
        return (seen.push propKey, its.push (.decl propKey res.cssText), ts ++ res.usedTokens, rs ++ res.extraRules, ds ++ res.depStyles)
    | k => throwErrorAt stx s!"unexpected syntax in CSS block ({k})"
  return .mk items.toList toks.eraseDups rules.eraseDups deps.eraseDups

private def toChunkedStrExpr (s : String) : Expr :=
  let rec go : Nat → List Char → Expr
    | 0, cs => toExpr (String.ofList cs)
    | fuel + 1, cs => match cs.drop 48 with | [] => toExpr (String.ofList cs) | rest => mkApp2 (mkConst ``String.append) (toExpr (String.ofList (cs.take 48))) (go fuel rest)
  if s.length ≤ 48 then toExpr s else go (s.length / 48 + 1) s.toList

mutual
  def toItemExpr : Qed.Item → Expr
    | .decl p v => mkApp2 (mkConst ``Qed.Item.decl) (toExpr p) (toExpr v)
    | .nest sel body => mkApp2 (mkConst ``Qed.Item.nest) (toExpr sel) (toItemListExpr body)
  private def toItemListExpr : List Qed.Item → Expr
    | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Qed.Item)
    | i :: rest => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Qed.Item) (toItemExpr i) (toItemListExpr rest)
end
local instance : ToExpr Qed.Item := ⟨toItemExpr, mkConst ``Qed.Item⟩
local instance : ToExpr Qed.ThemeColorEntry := ⟨fun e => mkApp3 (mkConst ``Qed.ThemeColorEntry.mk) (toExpr e.cssName) (toExpr e.lightRgb) (toExpr e.darkRgb?), mkConst ``Qed.ThemeColorEntry⟩
local instance : ToExpr Qed.StyleColorCheck := ⟨fun c => mkAppN (mkConst ``Qed.StyleColorCheck.mk) #[toExpr c.scope, toExpr c.fgCss, toExpr c.bgCss, toExpr c.fgRgb?, toExpr c.bgRgb?, toExpr c.fgTok?, toExpr c.bgTok?, toExpr c.forcedDark], mkConst ``Qed.StyleColorCheck⟩
local instance : ToExpr Qed.ContrastFallbackBg := ⟨fun fb => mkApp3 (mkConst ``Qed.ContrastFallbackBg.mk) (toExpr fb.css) (toExpr fb.rgb?) (toExpr fb.tok?), mkConst ``Qed.ContrastFallbackBg⟩
private def toStyleExpr (s : Qed.Style) (palExpr? : Option Expr := none) : Expr :=
  mkAppN (mkConst ``Qed.Style.mk) #[
    toExpr s.className, toChunkedStrExpr s.raw, toExpr s.items, toExpr s.usedTokens, toExpr s.extraRules,
    toExpr s.isGlobal, toExpr s.colorChecks, palExpr?.getD (toExpr s.themePalette), toExpr s.definedTokens, toExpr s.darkTokens
  ]

@[noinline] private def addClosedDef (doc? : Option (TSyntax ``Lean.Parser.Command.docComment)) (nameId : Ident) (ty val : Expr) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ nameId.getId
  Elab.withEnableInfoTree false <| liftTermElabM do
    Qed.Lang.withQedExporting false do
      addAndCompile (.defnDecl { name := declName, levelParams := [], type := ty, value := val, hints := .regular 0, safety := .safe })
    enableRealizationsForConst declName; addDeclarationRangesFromSyntax declName nameId; addDocString' declName Syntax.missing doc?

@[noinline] private def addBoolTrueThm (ref : Syntax) (declName : Name) (boolExpr : Expr) : CommandElabM Unit :=
  Elab.withEnableInfoTree false <| liftTermElabM do
    Qed.Lang.withQedExporting false do
      addDecl (.thmDecl { name := declName, levelParams := [], type := mkBoolEqTrue boolExpr, value := rflBoolTrue })
    addDeclarationRangesFromSyntax declName ref

private def parseDecimalX100 (s : String) : Option Nat := match s.trimmed.splitOn "." with
  | [w] => w.toNat?.map (· * 100)
  | [w, f] => do let wn ← w.toNat?; let fcs := f.toList; guard (!fcs.isEmpty && fcs.all Char.isDigit)
                 some (wn * 100 + (← if fcs.length == 1 then f.toNat?.map (· * 10) else (String.ofList (fcs.take 2)).toNat?))
  | _ => none

private def toKebabCase (s : String) : String :=
  let cs := s.toList.flatMap fun c => if c.isUpper then ['-', c.toLower] else if c == '_' then ['-'] else [c]
  String.ofList (match cs with | '-' :: r => r | _ => cs)

private structure StyleTokEntry where mk ::
  (ref : Syntax) (ident cssName kind lightCss : String)
  (lightRgb : Option (Nat × Nat × Nat) := none)
  (darkCss? : Option String := none) (darkRgb? : Option (Nat × Nat × Nat) := none)
deriving Inhabited

private inductive StyleInv where
  | strictTokens
  | pairContrast (ref : Syntax) (invName? : Option String) (fgRaw bgRaw : String) (minX100 : Nat)
  | selfContrast (ref : Syntax) (invName? : Option String) (minX100 : Nat) (bgRaw? : Option String)

private def isTokenDeclLine (line : String) : Bool :=
  match splitFirstChar '=' line with
  | none => false
  | some (lhs, _) => !lhs.contains ':' && match Qed.splitTopLevel ' ' lhs with | [kind, _] => tokenKinds.contains kind | _ => false

private def parseAndValidateTokenLine (ref : Syntax) (line : String) : CoreM (String × String × String × Option (Nat × Nat × Nat)) := do
  let some (lhs, val) := splitFirstChar '=' line | throwErrorAt ref s!"expected `<kind> <name> = <value>` in `style`, got `{line}`"
  let [kind, nm] := Qed.splitTopLevel ' ' lhs | throwErrorAt ref s!"expected `<kind> <name> = <value>` in `style`, got `{line}`"
  unless tokenKinds.contains kind do throwErrorAt ref s!"unknown style token kind `{kind}` (expected `color`, `len`, `num`, `font`, or `time`)"
  unless isIdentLike nm && !nm.contains '.' do throwErrorAt ref s!"invalid style token name `{nm}`"
  if val.isEmpty then throwErrorAt ref s!"missing value for token `{nm}`"
  let (cleanVal, rgb?) ← match kind with
    | "color" => match validateColorLiteral val with | .ok rgb? => pure (val, rgb?) | .error msg => throwErrorAt ref s!"invalid style color value: {msg}"
    | "len" | "num" | "time" =>
        let (ok, lbl) := match kind with | "len" => (isValidLenAtom val, "length") | "num" => (Qed.isNumericString val, "numeric") | _ => (isValidTimeAtom val, "time")
        if !ok then throwErrorAt ref s!"invalid style {lbl} value `{val}`" else pure (val, none)
    | _ => pure (stripQuotes val, none)
  return (kind, nm, cleanVal, rgb?)

private def parseStyleInvLine (ref : Syntax) (line : String) : CoreM StyleInv := do
  let rest := (String.ofList (line.toList.drop 10)).trimmed
  let (invName?, exprStr) ← match splitFirstChar ':' rest with
    | some (nm, rhs) =>
        unless isIdentLike nm && !nm.contains '.' do throwErrorAt ref s!"invalid invariant name `{nm}` in `style`"
        pure (some nm, rhs)
    | none => pure (none, rest)
  if exprStr == "strictTokens" then return .strictTokens
  if exprStr.startsWith "contrast(" then
    let [c, t] := exprStr.splitOn ">=" | throwErrorAt ref s!"expected `contrast(fg, bg) >= <ratio>`, got `{exprStr}`"
    let some ("contrast", argsStr) := Qed.parseFuncCall? c.trimmed | throwErrorAt ref s!"expected `contrast(fg, bg)`, got `{c.trimmed}`"
    let [fgRaw, bgRaw] := (Qed.splitTopLevel ',' argsStr).map String.trimmed | throwErrorAt ref s!"`contrast(...)` expects 2 color arguments, got `{argsStr}`"
    let some minX100 := parseDecimalX100 t.trimmed | throwErrorAt ref s!"invalid contrast threshold `{t.trimmed}` (expected e.g. `4.5`, `3.0`, or `7.0`)"
    return .pairContrast ref invName? fgRaw bgRaw minX100
  if exprStr.startsWith "contrast" then
    let afterKw := (String.ofList (exprStr.toList.drop 8)).trimmed
    if afterKw.startsWith ">=" then
      let afterGe := (String.ofList (afterKw.toList.drop 2)).trimmed
      let (ratioRaw, bgRaw?) ← match Qed.splitTopLevel ' ' afterGe with
        | [r] => pure (r, none) | [r, "on", bg] => pure (r, some bg)
        | _ => throwErrorAt ref s!"expected `contrast >= <ratio> [on <bg>]`, got `{exprStr}`"
      let some minX100 := parseDecimalX100 ratioRaw | throwErrorAt ref s!"invalid WCAG contrast threshold `{ratioRaw}` (expected e.g. `4.5`, `3.0`, or `7.0`)"
      return .selfContrast ref invName? minX100 bgRaw?
  throwErrorAt ref s!"unknown style invariant `{exprStr}` (expected `strictTokens`, `contrast >= <ratio> [on <bg>]`, or `contrast(fg, bg) >= <ratio>`)"

private def resolveColorArg (ctx : CssCtx) (ref : Syntax) (whereDesc raw0 : String) : CoreM (Sum TokenMetaInfo (String × (Nat × Nat × Nat))) := do
  let raw := stripQuotes raw0.trimmed
  if !raw0.startsWith "\"" then
    if let some tInfo := ctx.lookupToken raw then
      unless tInfo.kind == "color" do throwErrorAt ref s!"token `{tInfo.fullName}` has kind `{tInfo.kind}`, expected `color` in {whereDesc}"
      return .inl tInfo
  match validateColorLiteral raw with
  | .ok (some rgb) => return .inr (raw, rgb)
  | .ok none => throwErrorAt ref s!"color `{raw}` in {whereDesc} must be opaque hex, `rgb(...)`, `white`, or `black`"
  | .error msg =>
      if isIdentLike raw && !raw0.startsWith "\"" then throwErrorAt ref s!"unknown color token `{raw}` in {whereDesc}"
      else throwErrorAt ref s!"in {whereDesc}: {msg}"

@[noinline] private def verifySelfContrast (ctx : CssCtx) (ref : Syntax) (minX100 : Nat) (bgRaw? : Option String) (depStyles : List Name)
    (styleDecl thmDecl : Name) (baked : Qed.Style) (nameId : Ident) : CommandElabM Unit := do
  let (bgOpt?, extraDep?) ← liftCoreM do match bgRaw? with
    | none => pure (none, none)
    | some raw0 => match ← resolveColorArg ctx ref s!"`on {raw0}`" raw0 with
        | .inl tInfo => pure (some { css := s!"var(--{tInfo.cssName})", rgb? := none, tok? := some tInfo.cssName }, tInfo.ownerStyle?)
        | .inr (raw, rgb) => pure (some { css := raw, rgb? := some rgb, tok? := none }, none)
  unless baked.hasContrastPair bgOpt? do
    throwErrorAt ref s!"`contrast >= {Qed.formatContrastX100 minX100}` on style `{nameId.getId}` requires both `color` and `background-color` (or `on <bg>`)."
  let (env, styleReg, entryTy) := (ctx.env, styleMetaRegistry.getState ctx.env, Lean.mkConst ``Qed.ThemeColorEntry)
  let palStyles := ((if baked.themePalette.isEmpty then [] else [styleDecl]) ++ depStyles ++ extraDep?.toList).eraseDups
  let inMemPal := palStyles.flatMap fun n =>
    if n == styleDecl then baked.themePalette else (styleReg.find? n).map (·.palette) |>.getD []
  let errStr := Qed.formatContrastViolations minX100 (baked.contrastViolations minX100 inMemPal bgOpt?)
  unless errStr.isEmpty do throwErrorAt ref errStr
  let palOf (n : Name) : Expr :=
    let pDecl := n ++ `_palette
    if env.contains pDecl then Lean.mkConst pDecl else mkApp (Lean.mkConst ``Qed.Style.themePalette) (Lean.mkConst n)
  let palE := match palStyles with
    | [] => mkApp (Lean.mkConst ``List.nil [Level.zero]) entryTy
    | c :: rest => rest.foldl (init := palOf c) fun acc n =>
        mkApp3 (Lean.mkConst ``List.append [Level.zero]) entryTy acc (palOf n)
  let checkExpr := mkApp4 (mkConst ``Qed.Style.contrastOk) (toExpr minX100) palE (toExpr bgOpt?) (Lean.mkConst styleDecl)
  addBoolTrueThm ref thmDecl checkExpr

@[noinline] private def verifyPairContrast (ctx : CssCtx) (ref : Syntax) (thmDecl : Name) (invLabel fgRaw bgRaw : String) (minX100 : Nat) : CommandElabM Unit := do
  let toOperand (raw0 : String) : CoreM (String × Qed.Color × Option Qed.Color × Expr) := do
    let label := stripQuotes raw0.trimmed
    match ← resolveColorArg ctx ref s!"contrast invariant `{invLabel}`" raw0 with
    | .inl tInfo =>
        return (label, ⟨tInfo.lightCss, tInfo.lightRgb?⟩, tInfo.darkCss?.map fun dc => ⟨dc, tInfo.darkRgb?.orElse fun _ => tInfo.lightRgb?⟩, Lean.mkConst tInfo.fullName)
    | .inr (raw, rgb) =>
        let colTy := Lean.mkConst ``Qed.Color
        let colE := mkApp2 (Lean.mkConst ``Qed.Color.mk) (toExpr raw) (toExpr (some rgb))
        let tokE := mkApp4 (Lean.mkConst ``Qed.TypedToken.mk) colTy (toExpr "") (mkApp2 (Lean.mkConst ``Option.some [Level.zero]) colTy colE) (mkApp (Lean.mkConst ``Option.none [Level.zero]) colTy)
        return (raw, ⟨raw, some rgb⟩, none, tokE)
  let ((fgLbl, fgL, fgD?, fgE), (bgLbl, bgL, bgD?, bgE)) ← liftCoreM do return (← toOperand fgRaw, ← toOperand bgRaw)
  let checkMode (mode : String) (fg bg : Qed.Color) : CommandElabM Unit := do
    let ratio := Qed.Color.contrastX100 fg bg
    if ratio < minX100 then throwErrorAt ref s!"WCAG contrast invariant `{invLabel}` failed in {mode} mode: contrast({fgLbl}={fg.raw}, {bgLbl}={bg.raw}) is {Qed.formatContrastX100 ratio}, required >= {Qed.formatContrastX100 minX100}"
  checkMode "light" fgL bgL
  if fgD?.isSome || bgD?.isSome then checkMode "dark" (fgD?.getD fgL) (bgD?.getD bgL)
  addBoolTrueThm ref thmDecl (mkApp3 (mkConst ``Qed.TypedToken.wcagCheck) fgE bgE (toExpr minX100))

@[noinline] private def emitOneStyleToken (styleNm fullStyleName : Name) (e : StyleTokEntry) : CommandElabM (String × TokenMetaInfo) := do
  let wrap1 (t c : Name) : Expr × (String → Option (Nat × Nat × Nat) → Expr) := (Lean.mkConst t, fun s _ => mkApp (Lean.mkConst c) (toExpr s))
  let (tyE, mkVal) : Expr × (String → Option (Nat × Nat × Nat) → Expr) := match e.kind with
    | "color" => (Lean.mkConst ``Qed.Color, fun s rgb? => mkApp2 (Lean.mkConst ``Qed.Color.mk) (toExpr s) (toExpr rgb?))
    | "len" => wrap1 ``Qed.Len ``Qed.Len.mk | "num" => wrap1 ``Qed.CssNum ``Qed.CssNum.mk | "time" => wrap1 ``Qed.Time ``Qed.Time.mk
    | _ => (Lean.mkConst ``String, fun s _ => toExpr s)
  let optE : Option Expr → Expr | none => mkApp (Lean.mkConst ``Option.none [Level.zero]) tyE | some v => mkApp2 (Lean.mkConst ``Option.some [Level.zero]) tyE v
  let valE := mkApp4 (Lean.mkConst ``Qed.TypedToken.mk) tyE (toExpr e.cssName) (optE (some (mkVal e.lightCss e.lightRgb))) (optE (e.darkCss?.map (mkVal · e.darkRgb?)))
  addClosedDef none (mkIdentFrom e.ref (styleNm ++ Name.mkSimple e.ident)) (mkApp (Lean.mkConst ``Qed.TypedToken) tyE) valE
  let info : TokenMetaInfo := .mk (fullStyleName ++ Name.mkSimple e.ident) e.cssName e.kind (some fullStyleName) e.lightCss e.lightRgb e.darkCss? e.darkRgb?
  modifyEnv fun env' => tokenMetaRegistry.addEntry env' info
  return (e.ident, info)

private structure ParsedStyleBody where
  (tokens : Array StyleTokEntry := #[]) (darkStxs : Array Syntax := #[])
  (resetBlocks : Array (String × Array Syntax) := #[]) (kfBlocks : Array (String × Array Syntax) := #[])
  (layerRules : Array String := #[]) (cssStxs : Array Syntax := #[]) (invs : Array StyleInv := #[])

private def partitionStyleBody (styleNm : Name) (bodyStxs : Array Syntax) : CoreM ParsedStyleBody :=
  foldlCore bodyStxs.toList {} fun acc stx => match stx.getKind with
    | ``cssSimpleDecl => do
        let lineRef := stx.getArg 0; let line := (atomText lineRef).trimmed
        if line.startsWith "invariant " then
          return { acc with invs := acc.invs.push (← parseStyleInvLine lineRef line) }
        else if line.startsWith "@layer " then
          let clean := (Qed.sanitizeCssAtom (line.drop 7).toString).trimmed
          if clean.isEmpty then throwErrorAt lineRef "empty layer list in `@layer`"
          return { acc with layerRules := acc.layerRules.push s!"@layer {clean};" }
        else if isTokenDeclLine line || ((splitFirstChar ':' line).isNone && (splitFirstChar '=' line).isSome) then
          let (kind, nm, cleanVal, rgb?) ← parseAndValidateTokenLine lineRef line
          if acc.tokens.any (·.ident == nm) then throwErrorAt lineRef s!"duplicate token `{nm}` in style `{styleNm}`"
          return { acc with tokens := acc.tokens.push (.mk lineRef nm (toKebabCase nm) kind cleanVal rgb? none none) }
        else return { acc with cssStxs := acc.cssStxs.push stx }
    | ``cssNestedBlock => do
        let hdrRef := stx.getArg 0; let hdr := stripTrailingColon hdrRef; let kids := (stx.getArg 1).getArgs
        if hdr == "dark" then return { acc with darkStxs := acc.darkStxs ++ kids }
        else if hdr.startsWith "reset " then
          let sel := (hdr.drop 6).toString.trimmed
          if sel.isEmpty then throwErrorAt hdrRef "empty selector in `reset <selector>:`"
          return { acc with resetBlocks := acc.resetBlocks.push (sel, kids) }
        else if hdr.startsWith "@keyframes " then
          let kfRaw := (hdr.drop 11).toString.trimmed
          unless !kfRaw.isEmpty && kfRaw.toList.all Qed.isSafeCssIdentChar do throwErrorAt hdrRef s!"invalid `@keyframes` name `{kfRaw}`"
          return { acc with kfBlocks := acc.kfBlocks.push (Qed.sanitizeCssIdent kfRaw, kids) }
        else return { acc with cssStxs := acc.cssStxs.push stx }
    | k => throwErrorAt stx s!"unexpected syntax in `style` block ({k})"

private def applyDarkOverrides (tokens : Array StyleTokEntry) (darkStxs : Array Syntax) : CoreM (Array StyleTokEntry) :=
  foldlCore darkStxs.toList tokens fun acc dStx => do
    unless dStx.getKind == ``cssSimpleDecl do throwErrorAt dStx "expected `<kind> <name> = <value>` inside `dark:`"
    let (kind, nm, cleanVal, rgb?) ← parseAndValidateTokenLine (dStx.getArg 0) (atomText (dStx.getArg 0)).trimmed
    let some idx := acc.findIdx? (·.ident == nm) | throwErrorAt (dStx.getArg 0) s!"dark override for unknown token `{nm}` (declare it in light mode first)"
    let prev := acc[idx]!
    unless prev.kind == kind do throwErrorAt (dStx.getArg 0) s!"dark override kind mismatch for `{nm}`: declared as `{prev.kind}`, overridden as `{kind}`"
    return acc.set! idx { prev with darkCss? := some cleanVal, darkRgb? := rgb? }

@[noinline] def elabStyleDef (doc? : Option (TSyntax ``Lean.Parser.Command.docComment)) (nameId : Ident) (extendsIds : Array Ident)
    (bodyStxs : Array Syntax) : CommandElabM Unit := do
  let styleNm := nameId.getId; let (currNs, openDecls) := (← getCurrNamespace, (← getScope).openDecls); let styleDecl := currNs ++ styleNm
  let parsed ← liftCoreM <| partitionStyleBody styleNm bodyStxs
  let entries ← liftCoreM <| applyDarkOverrides parsed.tokens parsed.darkStxs
  let strictTokens := parsed.invs.any fun | .strictTokens => true | _ => false
  let localToks := (← Qed.Lang.mapCmd entries (emitOneStyleToken styleNm styleDecl)).toList
  let ctx1 : CssCtx := { env := ← getEnv, currNs, openDecls, localToks }
  let (kfRules, kfToks, kfDeps) ← Qed.Lang.foldlCmd parsed.kfBlocks (([] : List String), ([] : List String), ([] : List Name)) fun (rs, ts, ds) (kfName, stepStxs) => do
    let (steps, sToks, sDeps) ← Qed.Lang.foldlCmd stepStxs (([] : List (String × List Qed.Item)), ([] : List String), ([] : List Name)) fun (ss, st, sd) stepStx => do
      unless stepStx.getKind == ``cssNestedBlock do throwErrorAt stepStx "expected keyframe stop (`from:`, `to:`, or `50%:`)"
      let c ← liftCoreM <| compileCssBlockItems ctx1 false (stepStx.getArg 1).getArgs
      return (ss ++ [(stripTrailingColon (stepStx.getArg 0), c.items)], st ++ c.usedTokens, sd ++ c.depStyles)
    let rule := Qed.Style.keyframesRule kfName steps
    modifyEnv fun e =>
      let e1 := keyframesMetaRegistry.addEntry e (.mk (styleDecl ++ Name.mkSimple kfName) kfName rule)
      let pfx := styleDecl.getPrefix
      if pfx != styleDecl then keyframesMetaRegistry.addEntry e1 (.mk (pfx ++ Name.mkSimple kfName) kfName rule) else e1
    return (rs ++ [rule], ts ++ sToks, ds ++ sDeps)
  let ctx2 : CssCtx := { env := ← getEnv, currNs, openDecls, localToks }
  let compiled ← liftCoreM <| compileCssBlockItems ctx2 strictTokens parsed.cssStxs
  let (resets, resetToks, resetExtra, resetDeps) ← liftCoreM <| foldlCore parsed.resetBlocks.toList (([] : List Qed.Item), ([] : List String), ([] : List String), ([] : List Name)) fun (rs, ts, ex, ds) (sel, kids) => do
    let c ← compileCssBlockItems ctx2 strictTokens kids
    return (rs ++ [.nest sel c.items], ts ++ c.usedTokens, ex ++ c.extraRules, ds ++ c.depStyles)
  let styleReg := styleMetaRegistry.getState ctx2.env
  let baseMetas ← Qed.Lang.mapCmd extendsIds fun bId => do
    match ctx2.resolve styleReg bId.getId.toString with
    | some bm => pure bm
    | none => throwErrorAt bId s!"unknown style `{bId.getId}` in `extends` (declare it with `style {bId.getId}:`)"
  let baseL := baseMetas.toList
  let finalItems := Qed.Item.mergeItems (baseMetas.foldl (fun acc bm => Qed.Item.mergeItems acc bm.items) []) compiled.items
  let esL := entries.toList; let darkEs := esL.filter (·.darkCss?.isSome)
  let lightDecls := esL.map fun e => Qed.Item.decl ("--" ++ e.cssName) e.lightCss
  let darkDecls  := darkEs.map fun e => Qed.Item.decl ("--" ++ e.cssName) (e.darkCss?.getD "")
  let globalParts := Qed.Style.renderGlobalParts lightDecls darkDecls resets
  let palette := esL.filterMap fun e => if e.kind == "color" then e.lightRgb.map fun l => ⟨e.cssName, l, e.darkRgb?⟩ else none
  let allToks := (baseL.flatMap (·.usedTokens) ++ compiled.usedTokens ++ resetToks ++ kfToks ++ Qed.collectItemTokens finalItems).eraseDups
  let baseGlobalDeps := baseL.filterMap fun bm => if bm.hasGlobal then some bm.fullName else none
  let allDeps := ((compiled.depStyles ++ resetDeps ++ kfDeps ++ baseL.flatMap (·.depStyles) ++ baseGlobalDeps).filter (· != styleDecl)).eraseDups
  let clean := Qed.sanitizeCssIdent styleNm.getString!
  let (isGlobal, cls, rawCss, extraHead, extraTail) :=
    if finalItems.isEmpty then
      (true, s!"__qed_style_{Qed.sanitizeCssIdent styleDecl.toString}", Qed.Style.renderGlobal lightDecls darkDecls resets, [], [])
    else
      let raw := Qed.Item.renderList finalItems
      (false, s!"qed-{if clean.isEmpty then "" else clean ++ "-"}{Qed.shortHexHash (Qed.cssHash raw)}", raw, globalParts, compiled.extraRules)
  let allExtra := (parsed.layerRules.toList ++ extraHead ++ kfRules ++ baseL.flatMap (·.extraRules) ++ extraTail ++ resetExtra).eraseDups
  let baked : Qed.Style := {
    className := cls, raw := rawCss, items := finalItems, usedTokens := allToks, extraRules := allExtra,
    isGlobal, colorChecks := Qed.collectStyleColorChecks none none false "" finalItems,
    themePalette := palette, definedTokens := esL.map (·.cssName), darkTokens := darkEs.map (·.cssName)
  }
  let palExpr? ← if palette.isEmpty then pure none else do
    let palId := mkIdentFrom nameId (styleNm ++ `_palette)
    addClosedDef none palId (mkApp (mkConst ``List [Level.zero]) (mkConst ``Qed.ThemeColorEntry)) (toExpr palette)
    pure (some (Lean.mkConst (styleDecl ++ `_palette)))
  addClosedDef doc? nameId (mkConst ``Qed.Style) (toStyleExpr baked palExpr?)
  modifyEnv fun e => styleMetaRegistry.addEntry e (.mk styleDecl finalItems allToks allExtra allDeps (!globalParts.isEmpty || !palette.isEmpty) palette)
  let ctx3 : CssCtx := { env := ← getEnv, currNs, openDecls, localToks }
  let _ ← Qed.Lang.foldlCmd parsed.invs (0 : Nat) fun unnamedIdx inv => do
    let mkThmName (invName? : Option String) : Name × String × Nat := match invName? with
      | some nm => (styleDecl ++ Name.mkSimple nm, nm, unnamedIdx)
      | none => let suf := if unnamedIdx == 0 then "_contrast" else s!"_contrast_{unnamedIdx}"; (styleDecl.appendAfter suf, s!"{styleNm}{suf}", unnamedIdx + 1)
    match inv with
    | .strictTokens => return unnamedIdx
    | .pairContrast ref invName? fgRaw bgRaw minX100 =>
        let (thmDecl, invLabel, nextIdx) := mkThmName invName?
        verifyPairContrast ctx3 ref thmDecl invLabel fgRaw bgRaw minX100; return nextIdx
    | .selfContrast ref invName? minX100 bgRaw? =>
        let (thmDecl, _, nextIdx) := mkThmName invName?
        verifySelfContrast ctx3 ref minX100 bgRaw? allDeps styleDecl thmDecl baked nameId; return nextIdx

def extractStyleExtends (optStx : Syntax) : Array Ident := if optStx.getNumArgs == 1 then ((optStx.getArg 0).getArg 1).getSepArgs.map (⟨·⟩) else #[]

@[noinline] def elabStyleCmd : CommandElab := fun stx =>
  Qed.Lang.withQedPublicScope false stx do
    elabStyleDef (Qed.Lang.extractOptDoc (stx.getArg 0)) ⟨stx.getArg 2⟩ (extractStyleExtends (stx.getArg 3)) (stx.getArg 5).getArgs

initialize do
  Qed.Diag.addBuiltinCat `cssBlockItem
  Qed.Diag.addBuiltinLead `cssBlockItem ``cssNestedBlock cssNestedBlock
  Qed.Diag.addBuiltinLead `cssBlockItem ``cssSimpleDecl cssSimpleDecl
  Qed.Diag.addBuiltinLead `command ``styleCmd styleCmd
  Command.commandElabAttribute.addBuiltin ``styleCmd ``elabStyleCmd elabStyleCmd

end Qed.StyleDsl

end
