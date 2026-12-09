module
prelude
public import Cli.Common
public import Cli.Setup
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

public section
open System (FilePath)

namespace Qed.Cli

-- Keyword/marker bitmask flags:
-- 1=interp0, 2=interp1, 4=interp2, 8=syntaxDecl, 16=nonRuleDecl, 32=declMod,
-- 64=syntaxGen, 128=localAstGen, 256=parserDef, 512=parserChoice, 1024=cmdSynKw, 2048=interpStr
private def kwFlags : Std.HashMap String UInt32 :=
  [(1,    ["s!", "f!", "dbg_trace", "println!", "m!", "throwError", "logInfo", "logWarning", "logError",
           "reportIssue!", "reportDbgIssue!", "reportEMatchIssue!", "v!"]),
   (2,    ["throwErrorAt", "logInfoAt", "logWarningAt", "logErrorAt", "throwNamedError", "logNamedWarning", "logNamedError"]),
   (4,    ["throwNamedErrorAt", "logNamedWarningAt", "logNamedErrorAt"]),
   (8,    ["syntax", "macro", "notation", "prefix", "infix", "infixl", "infixr", "postfix", "elab"]),
   (16,   ["def", "theorem", "example", "structure", "inductive", "class", "instance", "namespace", "section", "end",
           "open", "import", "variable", "universe", "axiom", "opaque", "abbrev", "where", "macro_rules", "elab_rules",
           "attribute", "private", "protected", "partial", "unsafe", "noncomputable", "mutual", "set_option", "export",
           "deriving", "initialize", "builtin_initialize", "declare_syntax_cat"]),
   (32,   ["local", "scoped", "private", "protected", "in"]),
   (64,   ["mkAtom", "addToken", "register_parser_alias"]),
   (128,  ["mkStrLit", "elabCommand", "elabCommandTopLevel", "mkStr3", "mkStr4", "mkStr5"]),
   (256,  ["symbol", "symbolNoAntiquot", "nonReservedSymbol", "nonReservedSymbolNoAntiquot",
           "unicodeSymbol", "unicodeSymbolNoAntiquot", "leading_parser", "trailing_parser"]),
   (512,  ["optional", "many", "many1", "sepBy", "sepBy1"]),
   (1024, ["syntax", "notation", "macro", "mixfix", "elab"]),
   (2048, ["interpolatedStr", "interpolatedStrNoAntiquot", "interpolatedStrFn"])
  ].foldl (init := {}) fun m (bit, ws) => ws.foldl (init := m) fun acc w => acc.insert w ((acc.getD w 0) ||| bit)

private def builtinQedFStrLine : String :=
  "def qedFStr        : Parser := leading_parser:maxPrec atomic (kw \"f\" >> checkNoWsBefore \"\") >> interpolatedStr (categoryParser `qedExpr 0)"

private structure DelimBalance where (seen : Bool := false) (cur minD : Int := 0)

private def DelimBalance.step (b : DelimBalance) (openCh closeCh : Char) (s : String) : DelimBalance :=
  s.foldl (init := b) fun acc ch =>
    if ch == openCh then { acc with seen := true, cur := acc.cur + 1 }
    else if ch == closeCh then let c := acc.cur - 1; { seen := true, cur := c, minD := min acc.minD c } else acc

@[inline] private def DelimBalance.isUnbalanced (b : DelimBalance) (hasChoice : Bool) : Bool := b.cur != 0 || b.minD < 0 || (b.seen && hasChoice)

private structure SyntaxScanInfo where
  (headerTokens allLexerStrings : Array String := #[]) (interpCount qedFStrInterpMatches : Nat := 0)
  (hasAtInterpMacro hasSyntaxGen hasUnbalancedBrace hasUnbalancedDelim : Bool := false)
deriving Inhabited

private structure CustomTokenMap where
  (byPair : Std.HashMap (Char × Char) (Array (Array Char × Bool)) := {}) (pairMask : Array UInt64 := #[])
  (hasNonAscii hasSingleCloseGuillemet hasExactDocOpener hasCloseBraceToken : Bool := false)

/-! ### Shared Lean 4 Lexical Primitives -/

private partial def sliceStrGo (cs : Array Char) (e k : Nat) (out : String) : String :=
  if k < e then sliceStrGo cs e (k + 1) (out.push cs[k]!) else out
private def sliceStr (cs : Array Char) (s e : Nat) : String := sliceStrGo cs e s ""
@[inline] private def at2 (cs : Array Char) (n i : Nat) (a b : Char) : Bool := i + 1 < n && cs[i]! == a && cs[i + 1]! == b
private partial def skipLine (cs : Array Char) (n i : Nat) : Nat := if i < n && cs[i]! != '\n' then skipLine cs n (i + 1) else i
private partial def scanIdentEnd (cs : Array Char) (n i : Nat) : Nat := if i < n && Lean.isIdRest cs[i]! then scanIdentEnd cs n (i + 1) else i
private partial def skipDigits (cs : Array Char) (n i : Nat) (alnum : Bool) : Nat :=
  if i < n && (if alnum then cs[i]!.isAlphanum || cs[i]! == '_' else cs[i]!.isDigit) then skipDigits cs n (i + 1) alnum else i
private partial def countHashes (cs : Array Char) (n pos k : Nat) : Nat := if pos + k < n && cs[pos + k]! == '#' then countHashes cs n pos (k + 1) else k
private def rawStrHashesAt (cs : Array Char) (n pos : Nat) : Option Nat :=
  if pos >= n || cs[pos]! != 'r' then none else let k := countHashes cs n (pos + 1) 0; if pos + 1 + k < n && cs[pos + 1 + k]! == '"' then some k else none
private def isRawStrStart (cs : Array Char) (n i : Nat) (prevIdent : Bool) : Bool :=
  cs[i]! == 'r' && !prevIdent && (i == 0 || (cs[i - 1]! != '.' && cs[i - 1]! != '`')) && (rawStrHashesAt cs n i).isSome

private partial def skipBlockComment (cs : Array Char) (n j ln ls depth : Nat) : Nat × Nat × Nat :=
  if j >= n || depth == 0 then (j, ln, ls)
  else if cs[j]! == '\n' then skipBlockComment cs n (j + 1) (ln + 1) (j + 1) depth
  else if at2 cs n j '/' '-' then skipBlockComment cs n (j + 2) ln ls (depth + 1)
  else if at2 cs n j '-' '/' then skipBlockComment cs n (j + 2) ln ls (depth - 1)
  else skipBlockComment cs n (j + 1) ln ls depth
private def enterBlockComment (cs : Array Char) (n i ln ls : Nat) : Nat × Nat × Nat :=
  if i + 2 < n then if cs[i + 2]! == '\n' then skipBlockComment cs n (i + 3) (ln + 1) (i + 3) 1 else skipBlockComment cs n (i + 3) ln ls 1 else (n, ln, ls)

private partial def scanRawStrLoop (cs : Array Char) (n k bs j ln ls : Nat) : Nat × Nat × Nat × Nat × Nat :=
  if j >= n then (j, bs, n, ln, ls)
  else if cs[j]! == '\n' then scanRawStrLoop cs n k bs (j + 1) (ln + 1) (j + 1)
  else if cs[j]! == '"' && j + k < n && countHashes cs n (j + 1) 0 >= k then (j + 1 + k, bs, j, ln, ls)
  else scanRawStrLoop cs n k bs (j + 1) ln ls
private def scanRawStr (cs : Array Char) (n i ln ls : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let k := (rawStrHashesAt cs n i).getD 0; scanRawStrLoop cs n k (i + 2 + k) (i + 2 + k) ln ls

private partial def scanCharEscEnd (cs : Array Char) (stop j fallback : Nat) : Nat :=
  if j < stop && cs[j]! != '\n' then if cs[j]! == '\'' then j + 1 else scanCharEscEnd cs stop (j + 1) fallback else fallback
private def scanCharLit (cs : Array Char) (n i : Nat) : Nat :=
  let j := i + 1
  if j < n && cs[j]! == '\\' then scanCharEscEnd cs (min n (i + 10)) (j + 2) (i + 1)
  else if j + 1 < n && cs[j]! != '\n' && cs[j]! != '\'' && cs[j + 1]! == '\'' then j + 2
  else i + 1
private partial def scanGuillemetLoop (cs : Array Char) (n j ln ls : Nat) : Nat × Nat × Nat × Nat :=
  if j >= n || cs[j]! == '»' then (j, if j < n then j + 1 else j, ln, ls)
  else if cs[j]! == '\n' then scanGuillemetLoop cs n (j + 1) (ln + 1) (j + 1) else scanGuillemetLoop cs n (j + 1) ln ls

private def matchWordList (cs : Array Char) (k : Nat) : List Char → Bool
  | [] => true | c :: rest => cs[k]! == c && matchWordList cs (k + 1) rest
private def matchWord (cs : Array Char) (s e : Nat) (w : String) : Bool := e - s == w.length && matchWordList cs s w.toList
private def forbiddenAt? (cs : Array Char) (s e : Nat) : Option String := match e - s, cs[s]! with
  | 5, 's' => if cs[s+1]! == 'o' && cs[s+2]! == 'r' && cs[s+3]! == 'r' && cs[s+4]! == 'y' then some "sorry" else none
  | 5, 'a' => if cs[s+1]! == 'd' && cs[s+2]! == 'm' && cs[s+3]! == 'i' && cs[s+4]! == 't' then some "admit" else none
  | 7, 's' => if cs[s+1]! == 'o' && cs[s+2]! == 'r' && cs[s+3]! == 'r' && cs[s+4]! == 'y' && cs[s+5]! == 'A' && cs[s+6]! == 'x' then some "sorryAx" else none
  | 13, 'n' => if matchWord cs s e "native_decide" then some "native_decide" else none | _, _ => none
private def hasForbiddenSubstr (s : String) : Bool := s.contains "sorry" || s.contains "admit" || s.contains "native_decide" || s.contains "#guard"
private partial def skipSpaces (cs : Array Char) (stop i : Nat) : Nat := if i < stop && (cs[i]! == ' ' || cs[i]! == '\t') then skipSpaces cs stop (i + 1) else i

private partial def decodeLeanStrLoop (cs : Array Char) (stop : Nat) (stopAtQuote : Bool) (i ls : Nat) (out : String) : String × Nat × Nat :=
  if i >= stop then (out, i, ls)
  else
    let ch := cs[i]!
    if ch == '\\' && i + 1 < stop then
      let nxt := cs[i + 1]!
      if nxt == '\n' || (nxt == '\r' && i + 2 < stop && cs[i + 2]! == '\n') then
        let i' := i + (if nxt == '\r' then 3 else 2)
        decodeLeanStrLoop cs stop stopAtQuote (skipSpaces cs stop i') i' out
      else if nxt == 'x' && i + 3 < stop then
        match Qed.unhexNat? cs[i + 2]!, Qed.unhexNat? cs[i + 3]! with
        | some a, some b => decodeLeanStrLoop cs stop stopAtQuote (i + 4) ls (out.push (Char.ofNat (a * 16 + b)))
        | _, _           => decodeLeanStrLoop cs stop stopAtQuote (i + 2) ls (out.push nxt)
      else if nxt == 'u' && i + 5 < stop then
        match Qed.unhexNat? cs[i + 2]!, Qed.unhexNat? cs[i + 3]!, Qed.unhexNat? cs[i + 4]!, Qed.unhexNat? cs[i + 5]! with
        | some a, some b, some d, some e => decodeLeanStrLoop cs stop stopAtQuote (i + 6) ls (out.push (Char.ofNat (((a * 16 + b) * 16 + d) * 16 + e)))
        | _, _, _, _                     => decodeLeanStrLoop cs stop stopAtQuote (i + 2) ls (out.push nxt)
      else decodeLeanStrLoop cs stop stopAtQuote (i + 2) ls (out.push (match nxt with | 'n' => '\n' | 'r' => '\r' | 't' => '\t' | _ => nxt))
    else if stopAtQuote && ch == '"' then (out, i + 1, ls)
    else decodeLeanStrLoop cs stop stopAtQuote (i + 1) (if ch == '\n' then i + 1 else ls) (out.push ch)

private def isOpenDelim (c : Char) : Bool := c == '(' || c == '[' || c == '{'
private def isCloseDelim (c : Char) : Bool := c == ')' || c == ']' || c == '}'
private def isChoiceOp (c : Char) : Bool := c == '?' || c == '*' || c == '+' || c == '<'
private def isAtPrefix (c : Char) : Bool := c == '$' || c == '@' || c == '↑' || c == '⇑' || c == '↥' || c == '`'
private def isOpenGrp (c : Char) : Bool := c == '(' || c == '[' || c == '⟨'
private def isCloseGrp (c : Char) : Bool := c == ')' || c == ']' || c == '⟩'

private partial def hasCustomTokSpecial (cs : Array Char) (n k : Nat) (hasSp : Bool) : Bool × Bool :=
  if k >= n then (true, hasSp)
  else
    let c := cs[k]!
    if c == '\n' || c == '\r' then (false, false)
    else
      let sp := hasSp || c == '"' || c == '\'' || c == '«' || c == '»' ||
        (n > 1 && (isOpenDelim c || isCloseDelim c || c == '⟨' || c == '⟩')) ||
        (k + 1 < n && ((c == '-' && (cs[k+1]! == '-' || cs[k+1]! == '/')) || (c == '/' && cs[k+1]! == '-')))
      hasCustomTokSpecial cs n (k + 1) sp
private partial def trimEndHashes (cs : Array Char) (m : Nat) : Nat := if m > 0 && cs[m - 1]! == '#' then trimEndHashes cs (m - 1) else m

private def strToChars (s : String) : Array Char :=
  s.foldl (init := Array.mkEmpty s.utf8ByteSize) Array.push

private def isLexerCustomToken (tok : String) : Bool :=
  let cs := strToChars tok; let n := cs.size
  if n == 0 || tok == "/-" || (rawStrHashesAt cs n 0).isSome then false
  else let c0 := cs[0]!; if c0 == '"' || c0 == '\'' || c0 == '«' then false
  else match hasCustomTokSpecial cs n 0 false with
    | (false, _) => false | (true, true) => true
    | (true, false) => let m := trimEndHashes cs n; m >= 2 && cs[m - 1]! == 'r' && !Lean.isIdRest cs[m - 2]!

private def prepareCustomTokens (toks : Array String) : CustomTokenMap :=
  (toks.qsort (·.length > ·.length)).foldl (init := { pairMask := Array.replicate 256 0 }) fun st s =>
    let { byPair, pairMask, hasNonAscii, hasSingleCloseGuillemet, hasExactDocOpener, hasCloseBraceToken } := st
    let arr := strToChars s
    if arr.size == 1 && arr[0]! == '»' then
      { byPair, pairMask, hasNonAscii, hasSingleCloseGuillemet := true, hasExactDocOpener, hasCloseBraceToken }
    else if arr.size >= 2 then
      let (c0, c1) := (arr[0]!, arr[1]!)
      let (pm, nonAsc) := if c0.toNat < 128 && c1.toNat < 128 then
          let idx := (c0.toNat <<< 7) ||| c1.toNat; let word := idx >>> 6
          (pairMask.set! word (pairMask[word]! ||| (1 <<< (idx &&& 63).toUInt64)), hasNonAscii)
        else (pairMask, true)
      let item := (arr, arr.all Lean.isIdRest)
      { byPair := byPair.insert (c0, c1) ((byPair.getD (c0, c1) #[]).push item), pairMask := pm, hasNonAscii := nonAsc, hasSingleCloseGuillemet,
        hasExactDocOpener := hasExactDocOpener || (arr.size == 3 && c0 == '/' && c1 == '-' && (arr[2]! == '-' || arr[2]! == '!')),
        hasCloseBraceToken := hasCloseBraceToken || c0 == '}' }
    else { byPair, pairMask, hasNonAscii, hasSingleCloseGuillemet, hasExactDocOpener, hasCloseBraceToken }

private partial def matchTokTail (cs tok : Array Char) (pos m k : Nat) : Bool :=
  if k >= m then true else cs[pos + k]! == tok[k]! && matchTokTail cs tok pos m (k + 1)

private def matchCustomTokenAt (cs : Array Char) (n : Nat) (toks : CustomTokenMap)
    (pos : Nat) (prevIdent prevIdentEnd : Bool) (blockCloseBrace : Bool := false) : Option Nat :=
  if pos >= n then none
  else
    let c0 := cs[pos]!
    let fallback := if toks.hasSingleCloseGuillemet && c0 == '»' then some 1 else none
    if toks.byPair.isEmpty then fallback
    else if blockCloseBrace && c0 == '}' then none
    else if pos + 1 < n then
      let c1 := cs[pos + 1]!
      let mayMatch := if c0.toNat < 128 && c1.toNat < 128 then
          let idx := (c0.toNat <<< 7) ||| c1.toNat; ((toks.pairMask[idx >>> 6]! >>> (idx &&& 63).toUInt64) &&& 1) != 0
        else toks.hasNonAscii
      if !mayMatch then fallback
      else match toks.byPair.get? (c0, c1) with
        | none => fallback
        | some bucket =>
            if (c0 == '.' && prevIdentEnd && (Lean.isIdFirst c1 || c1 == '«')) ||
               (c0 == '`' && let after := if c1 == '`' then pos + 2 else pos + 1; after < n && (Lean.isIdFirst cs[after]! || cs[after]! == '«')) ||
               (Lean.isIdFirst c0 && (prevIdent || (pos > 0 && (cs[pos - 1]! == '.' || cs[pos - 1]! == '`')))) then none
            else (bucket.findSome? fun (tok, allIdRest) =>
              let m := tok.size
              if pos + m <= n && !(Lean.isIdFirst c0 && allIdRest && pos + m < n && Lean.isIdRest cs[pos + m]!) && matchTokTail cs tok pos m 2 then some m else none).orElse fun _ => fallback
    else fallback

private partial def scanBackWhile (cs : Array Char) (p : Char → Bool) (s : Nat) : Nat :=
  if s > 0 && p cs[s - 1]! then scanBackWhile cs p (s - 1) else s
private def prevQualifierAt (cs : Array Char) (tokStart : Nat) : Option String :=
  if tokStart == 0 || cs[tokStart - 1]! != '.' then none
  else
    let e := tokStart - 1
    if e > 0 && cs[e - 1]! == '»' then
      let s := scanBackWhile cs (· != '«') (e - 1)
      if s > 0 && cs[s - 1]! == '«' then some (sliceStr cs s (e - 1)) else none
    else let s := scanBackWhile cs Lean.isIdRest e; if s < e then some (sliceStr cs s e) else none

private def isDocCommentOverridden (cs : Array Char) (n i : Nat) (toks : CustomTokenMap)
    (prevIdent prevIdentEnd treatDoc : Bool) : Bool :=
  i + 2 < n && (cs[i + 2]! == '-' || cs[i + 2]! == '!') &&
  match matchCustomTokenAt cs n toks i prevIdent prevIdentEnd with | some m => m >= 4 || (treatDoc && m == 3) | none => false

private partial def countNewlinesGo (cs : Array Char) (i stop cur : Nat) (asLineStart : Bool) : Nat :=
  if i >= stop then cur else countNewlinesGo cs (i + 1) stop (if cs[i]! == '\n' then (if asLineStart then i + 1 else cur + 1) else cur) asLineStart
private def countNewlines (cs : Array Char) (i len ls : Nat) (asLineStart : Bool) : Nat := countNewlinesGo cs i (i + len) ls asLineStart

private inductive LexSkip where
  | newline (ni : Nat) | trivia (ni nln nls : Nat) | rawStr (ni bs be nln nls : Nat) | custom (cLen : Nat) | other

@[noinline] private def stepLexSkip (cs : Array Char) (n i ln ls : Nat) (toks : CustomTokenMap) (prevId prevEnd treatDoc blockCb : Bool) : LexSkip :=
  let c := cs[i]!
  if c == '\n' then .newline (i + 1)
  else if c == ' ' || c == '\t' || c == '\r' || c.isWhitespace then .trivia (i + 1) ln ls
  else if at2 cs n i '-' '-' then .trivia (skipLine cs n (i + 2)) ln ls
  else if at2 cs n i '/' '-' && !isDocCommentOverridden cs n i toks prevId prevEnd treatDoc then let (ni, nl, nls) := enterBlockComment cs n i ln ls; .trivia ni nl nls
  else if isRawStrStart cs n i prevId then let (ni, bs, be, nl, nls) := scanRawStr cs n i ln ls; .rawStr ni bs be nl nls
  else if let some cLen := matchCustomTokenAt cs n toks i prevId prevEnd blockCb then .custom cLen else .other

/-! ### Pass A: Tail-Recursive Register-Pure Syntax & Custom Token Extractor -/

private structure ExtractCtx where (cs : Array Char) (n : Nat) (known : CustomTokenMap) (ignoreDelim : Bool)
private structure ExtractAcc where
  (headerTokens allLexerStrings : Array String := #[]) (headerSet allLexerSet : Std.HashSet String := {}) (hdrB hdrK hdrP : DelimBalance := {})

private def pushDedup (raw : String) (acc : Array String) (seen : Std.HashSet String) : Array String × Std.HashSet String :=
  let t := raw.cliTrim; if !seen.contains t && isLexerCustomToken t then (acc.push t, seen.insert t) else (acc, seen)

-- `fl : UInt32`: 1=prevId, 2=prevEnd, 4=inRuleHdr, 8=atStmtStart, 16=atDeclPrefix, 32=hasAtInterp,
-- 64=hasSynGen, 128=hasLocalAst, 256=hasCmdStr, 512=hasSynKwStr, 1024=hasParserDef,
-- 2048=hasUB, 4096=hasUD, 8192=fileHasBrace, 16384=hdrHasChoice
@[noinline] private def flushHdr (fl : UInt32) (acc : ExtractAcc) : UInt32 × ExtractAcc :=
  if (fl &&& 4) == 0 then (fl, acc)
  else
    let ch := (fl &&& 16384) != 0
    let ub := acc.hdrB.isUnbalanced ch; let ud := ub || acc.hdrK.isUnbalanced ch || acc.hdrP.isUnbalanced ch
    ((fl &&& ~~~16384) ||| (if ub then 2048 else 0) ||| (if ud then 4096 else 0), { acc with hdrB := {}, hdrK := {}, hdrP := {} })

private def recordStr (fl : UInt32) (acc : ExtractAcc) (s : String) : UInt32 × ExtractAcc :=
  let trimmed := s.cliTrim; let inHdr := (fl &&& 4) != 0
  let (al1, as1) := pushDedup s acc.allLexerStrings acc.allLexerSet
  let (al', as') := if trimmed.length >= 2 && trimmed.startsWith "\"" && trimmed.endsWith "\"" then
      let tcs := strToChars trimmed; pushDedup (decodeLeanStrLoop tcs (tcs.size - 1) false 1 0 "").1 al1 as1
    else (al1, as1)
  let (ht', hs') := if inHdr then pushDedup s acc.headerTokens acc.headerSet else (acc.headerTokens, acc.headerSet)
  let fl' := fl ||| (if trimmed == "{" || trimmed == "}" then 8192 else 0) |||
    (if !inHdr && trimmed == "Command" then 256 else 0) ||| (if !inHdr && (kwFlags.getD trimmed 0 &&& 8) != 0 then 512 else 0)
  (fl', {
    headerTokens := ht', headerSet := hs', allLexerStrings := al', allLexerSet := as',
    hdrB := if inHdr then acc.hdrB.step '{' '}' trimmed else acc.hdrB,
    hdrK := if inHdr then acc.hdrK.step '[' ']' trimmed else acc.hdrK,
    hdrP := if inHdr then acc.hdrP.step '(' ')' trimmed else acc.hdrP })

@[noinline] private def stepExtractIdent (ctx : ExtractCtx) (i ls ic qm delimD quoteD : Nat) (fl0 : UInt32) (acc : ExtractAcc) :
    Nat × Nat × Nat × Nat × UInt32 × ExtractAcc :=
  let (cs, n) := (ctx.cs, ctx.n); let c := cs[i]!; let isGuil := c == '«'
  let (tokS, tokE, ni, nls) := if isGuil then let (ge, ni, _, nls) := scanGuillemetLoop cs n (i + 1) 0 ls; (i + 1, ge, ni, nls)
    else let ni := scanIdentEnd cs n (i + 1); (i, ni, ni, ls)
  let len := tokE - tokS; let flBase := (fl0 &&& ~~~24) ||| (if isGuil then 2 else 3)
  let maybeP := (fl0 &&& 1024) == 0 && len >= 7 && cs[tokE - 1]! == 'r' && cs[tokE - 7]! == '_'
  let shortSkip := !isGuil && ((len == 2 && cs[tokS + 1]! != '!' && !(c == 'i' && cs[tokS + 1]! == 'n')) || (len == 3 && c != 'd' && c != 'e'))
  if len < 2 || shortSkip || (!isGuil && !('a' ≤ c && c ≤ 'z') && !maybeP) then (ni, nls, ic, qm, flBase, acc)
  else
    let tok := sliceStr cs tokS tokE; let kw := kwFlags.getD tok 0
    let (ic', qm') := if (kw &&& 2048) != 0 then
        (ic + 1, qm + (if (sliceStr cs nls (skipLine cs n nls)).cliTrim == builtinQedFStrLine then 1 else 0)) else (ic, qm)
    let fl1 := flBase ||| (if (kw &&& 6) != 0 then 32 else 0) |||
      (if (kw &&& 256) != 0 || (maybeP && tok.endsWith "_parser") then 1024 else 0) |||
      (if (flBase &&& 64) == 0 && ((kw &&& 64) != 0 || ((kw &&& 1024) != 0 && prevQualifierAt cs i == some "Command")) then 64 else 0) |||
      (if (flBase &&& 128) == 0 && ((kw &&& 128) != 0 || ((tok == "atom" || tok == "mkStrLit") && prevQualifierAt cs i == some "Syntax")) then 128 else 0)
    if isGuil || (i > 0 && (cs[i - 1]! == '.' || cs[i - 1]! == '`')) then (ni, nls, ic', qm', fl1, acc)
    else
      let fl2 := if (fl1 &&& 4) != 0 && (kw &&& 512) != 0 then fl1 ||| 16384 else fl1
      let (tokAtStmt, tokAtDecl) := ((fl0 &&& 8) != 0, (fl0 &&& 16) != 0)
      if quoteD > 0 && (kw &&& 8) != 0 then (ni, nls, ic', qm', fl2 ||| 64, acc)
      else if (delimD == 0 || (quoteD == 0 && (tokAtDecl || ctx.ignoreDelim))) && (kw &&& 8) != 0 then
        let (fl3, acc') := flushHdr fl2 acc; (ni, nls, ic', qm', fl3 ||| 4, acc')
      else if (delimD == 0 || quoteD == 0) && tokAtStmt && (kw &&& 16) != 0 then
        let (fl3, acc') := flushHdr fl2 acc; (ni, nls, ic', qm', (fl3 &&& ~~~4) ||| (if (kw &&& 32) != 0 then 16 else 0), acc')
      else (ni, nls, ic', qm', if tok == "in" || (tokAtDecl && (kw &&& 32) != 0) then fl2 ||| 16 else fl2, acc)

private partial def extractLoop (ctx : ExtractCtx) (i ls ic qm attrD delimD quoteD : Nat)
    (fl : UInt32) (qp : Array Bool) (acc : ExtractAcc) : SyntaxScanInfo :=
  let (cs, n) := (ctx.cs, ctx.n)
  if i >= n then
    let (fl, acc) := flushHdr fl acc
    let hasSynGen := (fl &&& 64) != 0 || ((fl &&& 128) != 0 && (fl &&& 256) != 0 && (fl &&& 512) != 0)
    let hasPDef := (fl &&& 1024) != 0
    let ht := if hasPDef || (fl &&& 128) != 0 then
        (acc.allLexerStrings.foldl (init := (acc.headerTokens, acc.headerSet)) fun (a, s) t =>
          if s.contains t then (a, s) else (a.push t, s.insert t)).1
      else acc.headerTokens
    { headerTokens := ht, allLexerStrings := acc.allLexerStrings, interpCount := ic, qedFStrInterpMatches := qm,
      hasAtInterpMacro := (fl &&& 32) != 0, hasSyntaxGen := hasSynGen,
      hasUnbalancedBrace := (fl &&& 2048) != 0 || ((hasSynGen || hasPDef) && (fl &&& 8192) != 0),
      hasUnbalancedDelim := (fl &&& 4096) != 0 }
  else
    let c := cs[i]!; let prevId := (fl &&& 1) != 0; let prevEnd := (fl &&& 2) != 0; let fl0 := fl &&& ~~~3; let flClr := fl0 &&& ~~~24
    match stepLexSkip cs n i 0 ls ctx.known prevId prevEnd false false with
    | .newline ni => extractLoop ctx ni ni ic qm attrD delimD quoteD (fl0 ||| 24) qp acc
    | .trivia ni _ nls => extractLoop ctx ni nls ic qm attrD delimD quoteD fl0 qp acc
    | .rawStr ni bs be _ nls =>
      let (fl', acc') := recordStr flClr acc (sliceStr cs bs be)
      extractLoop ctx ni nls ic qm attrD delimD quoteD fl' qp acc'
    | .custom cLen => extractLoop ctx (i + cLen) (countNewlines cs i cLen ls true) ic qm attrD delimD quoteD flClr qp acc
    | .other =>
      if c == '"' then
        let (s, ni, nls) := decodeLeanStrLoop cs n true (i + 1) ls ""; let (fl', acc') := recordStr flClr acc s
        extractLoop ctx ni nls ic qm attrD delimD quoteD fl' qp acc'
      else if isOpenDelim c then
        let isQ := c == '(' && i > 0 && cs[i - 1]! == '`'
        extractLoop ctx (i + 1) ls ic qm (if c == '[' && attrD > 0 then attrD + 1 else attrD) (delimD + 1)
          (if isQ then quoteD + 1 else quoteD) flClr (if c == '(' then qp.push isQ else qp) acc
      else if isCloseDelim c then
        let (qp', qd') := if c == ')' && !qp.isEmpty then (qp.pop, if qp.back! then quoteD - 1 else quoteD) else (qp, quoteD)
        let (ad', fl') := if c == ']' && attrD > 0 then (attrD - 1, if attrD == 1 then (fl0 &&& ~~~8) ||| 16 else flClr) else (attrD, flClr)
        extractLoop ctx (i + 1) ls ic qm ad' (if delimD > 0 then delimD - 1 else 0) qd' fl' qp' acc
      else if isChoiceOp c then
        let mark := (fl0 &&& 4) != 0 && (c != '<' || (i + 2 < n && cs[i + 1]! == '|' && cs[i + 2]! == '>'))
        extractLoop ctx (i + 1) ls ic qm attrD delimD quoteD ((if mark then fl0 ||| 16384 else fl0) &&& ~~~24) qp acc
      else if c == '«' || Lean.isIdFirst c then
        let (ni, nls, ic', qm', fl', acc') := stepExtractIdent ctx i ls ic qm delimD quoteD fl0 acc
        extractLoop ctx ni nls ic' qm' attrD delimD quoteD fl' qp acc'
      else match c with
        | '=' =>
          if i + 1 < n && cs[i + 1]! == '>' then
            let (fl', acc') := if delimD == 0 || quoteD == 0 then let (fl2, a2) := flushHdr flClr acc; (if delimD == 0 || ctx.ignoreDelim then fl2 &&& ~~~4 else fl2, a2) else (flClr, acc)
            extractLoop ctx (i + 2) ls ic qm attrD delimD quoteD fl' qp acc'
          else extractLoop ctx (i + 1) ls ic qm attrD delimD quoteD flClr qp acc
        | '@' =>
          let isAttr := i + 1 < n && cs[i + 1]! == '[' && (fl0 &&& 16) != 0
          extractLoop ctx (i + if isAttr then 2 else 1) ls ic qm (if isAttr then 1 else attrD) (if isAttr then delimD + 1 else delimD) quoteD flClr qp acc
        | ';' => extractLoop ctx (i + 1) ls ic qm attrD delimD quoteD (fl0 ||| 24) qp acc
        | '\'' => extractLoop ctx (if !prevId && i + 1 < n && cs[i + 1]! != '\'' then scanCharLit cs n i else i + 1) ls ic qm attrD delimD quoteD flClr qp acc
        | '#' =>
          let (fl', acc') := if (fl0 &&& 8) != 0 && (delimD == 0 || quoteD == 0) then let (fl2, a2) := flushHdr flClr acc; (fl2 &&& ~~~4, a2) else (flClr, acc)
          extractLoop ctx (i + 1) ls ic qm attrD delimD quoteD fl' qp acc'
        | _ => extractLoop ctx (i + 1) ls ic qm attrD delimD quoteD flClr qp acc

/-! ### Pass B: Tail-Recursive Register-Pure Forbidden Token Scanner -/

private structure ScanCtx where
  (cs : Array Char) (n : Nat) (incInterp : Bool) (toks : CustomTokenMap) (allInterp treatDoc : Bool) (braceMode : Nat) (allowCb : Bool)

-- `ic : UInt32`: bit 0=prevInterp, bit 1=afterTrace, bit 2=inAtRefTail, bit 3=inAtField, bits 4..31=pendingAtArgs
@[inline] private def mkIc (p : UInt32 := 0) (prev after tail field : Bool := false) : UInt32 :=
  (p <<< 4) ||| (if prev then 1 else 0) ||| (if after then 2 else 0) ||| (if tail then 4 else 0) ||| (if field then 8 else 0)
@[inline] private def consumeAtArg (ic : UInt32) : UInt32 :=
  let p := ic >>> 4; if p > 0 then mkIc (p - 1) (prev := p == 1) (tail := true) else 0
@[inline] private def finishAtField (ic : UInt32) : UInt32 :=
  let p := ic >>> 4; mkIc p (prev := p == 0) (tail := true)

private def pushGroup (gs : Array (Char × UInt32)) (closeCh : Char) (ic : UInt32) (forBracket : Bool := false) : Array (Char × UInt32) :=
  let p := ic >>> 4
  if forBracket && (ic &&& 4) != 0 then gs.push (']', mkIc p (prev := p == 0) (tail := true))
  else if forBracket && (ic &&& 2) != 0 then gs.push (']', 1)
  else if p > 0 then gs.push (closeCh, mkIc (p - 1) (prev := p == 1) (tail := true))
  else if !gs.isEmpty then gs.push (closeCh, 0) else gs

private partial def scanStrLoop (cs : Array Char) (n : Nat) (interp : Bool) (k ln : Nat) : Nat × Nat × Bool :=
  if k >= n then (k, ln, false)
  else
    let ch := cs[k]!
    if ch == '\\' then scanStrLoop cs n interp (min (k + 2) n) (if k + 1 < n && cs[k + 1]! == '\n' then ln + 1 else ln)
    else if ch == '"' then (k + 1, ln, false)
    else if interp && ch == '{' then (k + 1, ln, true)
    else scanStrLoop cs n interp (k + 1) (if ch == '\n' then ln + 1 else ln)

private partial def popToSize (gs : Array (Char × UInt32)) (sz : Nat) : Array (Char × UInt32) :=
  if gs.size > sz then popToSize gs.pop sz else gs

@[noinline] private def stepScanIdent (cs : Array Char) (n i line : Nat) (inc : Bool) (ic : UInt32) (hits : Array (Nat × String)) :
    Nat × UInt32 × Array (Nat × String) :=
  let c := cs[i]!; let ni := scanIdentEnd cs n (i + 1)
  let hits' := match forbiddenAt? cs i ni with | some f => hits.push (line, f) | none => hits
  let ic' : UInt32 := if !inc then 0
    else if (ic &&& 8) != 0 then finishAtField ic
    else if (ic >>> 4) > 0 then consumeAtArg ic
    else if i >= 6 && cs[i - 1]! == '.' && matchWord cs i ni "trace" && matchWord cs (i - 6) (i - 1) "Macro" && (i == 6 || !Lean.isIdRest cs[i - 7]!) then 2
    else if i > 0 && (cs[i - 1]! == '.' || cs[i - 1]! == '`') then 0
    else if c == 'f' && ni == i + 1 && ni < n && cs[ni]! == '"' then 1
    else if ni - i >= 2 && 'a' ≤ c && c ≤ 'z' then
      let tok := sliceStr cs i ni; let kw := kwFlags.getD tok 0
      if (kw &&& 4) != 0 then mkIc 2 else if (kw &&& 2) != 0 then mkIc 1
      else mkIc (prev := (kw &&& 1) != 0) (after := tok == "trace" || tok == "trace_goal")
    else 0
  (ni, ic', hits')

-- `sfl : UInt32`: bit 0=prevWasIdent, bit 1=prevIdentEnd, bit 2=inInterpStr
private partial def scanForbiddenLoop (ctx : ScanCtx) (i line : Nat) (sfl ic : UInt32)
    (gs : Array (Char × UInt32)) (ib : Array (Nat × Nat)) (hits : Array (Nat × String)) : Array (Nat × String) :=
  let (cs, n, inc) := (ctx.cs, ctx.n, ctx.incInterp)
  if i >= n then hits
  else if (sfl &&& 4) != 0 then
    let (ni, nl, enterB) := scanStrLoop cs n true i line
    scanForbiddenLoop ctx ni nl 0 0 gs (if enterB then ib.push (0, gs.size) else ib) hits
  else
    let c := cs[i]!; let prevId := (sfl &&& 1) != 0; let prevEnd := (sfl &&& 2) != 0
    match stepLexSkip cs n i line 0 ctx.toks prevId prevEnd ctx.treatDoc (!ctx.allowCb && !ib.isEmpty && ib.back!.1 == 0) with
    | .newline ni => scanForbiddenLoop ctx ni (line + 1) 0 (ic &&& ~~~4) gs ib hits
    | .trivia ni nl _ => scanForbiddenLoop ctx ni nl 0 (ic &&& ~~~4) gs ib hits
    | .rawStr ni _ _ nl _ => scanForbiddenLoop ctx ni nl 0 0 gs ib hits
    | .custom cLen => scanForbiddenLoop ctx (i + cLen) (countNewlines cs i cLen line false) 0 (if inc then consumeAtArg ic else 0) gs ib hits
    | .other =>
      if isAtPrefix c then scanForbiddenLoop ctx (i + 1) line 0 (if inc && (ic >>> 4) > 0 then ic &&& ~~~15 else 0) gs ib hits
      else if isOpenGrp c then
        let gs' := if inc then pushGroup gs (if c == '(' then ')' else if c == '[' then ']' else '⟩') ic (c == '[') else gs
        scanForbiddenLoop ctx (i + 1) line 0 0 gs' ib hits
      else if isCloseGrp c then
        let (gs', ic') := if inc && !gs.isEmpty && gs.back!.1 == c then (gs.pop, gs.back!.2) else (gs, 0)
        scanForbiddenLoop ctx (i + 1) line 0 ic' gs' ib hits
      else if c == '!' || c == '?' then
        let ic' := if !inc then 0
          else if c == '!' && (ic >>> 4) > 0 && (ic &&& 4) == 0 then ic &&& ~~~15
          else if (ic &&& 4) != 0 then (if (ic >>> 4) == 0 then ic ||| 1 else ic &&& ~~~1) else 0
        scanForbiddenLoop ctx (i + 1) line 0 ic' gs ib hits
      else if Lean.isIdFirst c then
        let (ni, ic', hits') := stepScanIdent cs n i line inc ic hits
        scanForbiddenLoop ctx ni line 3 ic' gs ib hits'
      else match c with
        | '«' =>
          let ic' := if !inc then 0 else if (ic &&& 8) != 0 then finishAtField ic else consumeAtArg ic
          let (ge, ni, nl, _) := scanGuillemetLoop cs n (i + 1) line 0
          scanForbiddenLoop ctx ni nl 2 ic' gs ib (match forbiddenAt? cs (i + 1) ge with | some f => hits.push (line, f) | none => hits)
        | ':' =>
          let ic' := if inc && (ic &&& 4) != 0 && i + 1 < n && (Lean.isIdFirst cs[i + 1]! || cs[i + 1]! == '«') then mkIc (ic >>> 4) (field := true) else 0
          scanForbiddenLoop ctx (i + 1) line 0 ic' gs ib hits
        | '.' =>
          let ic' := if inc && ((ic &&& 4) != 0 || (ic >>> 4) > 0) then mkIc (if (ic &&& 4) != 0 then ic >>> 4 else (ic >>> 4) - 1) (field := true) else 0
          scanForbiddenLoop ctx (i + 1) line 0 ic' gs ib hits
        | '#' =>
          if inc && i + 1 < n && cs[i + 1]! == '[' then scanForbiddenLoop ctx (i + 2) line 0 0 (pushGroup gs ']' ic) ib hits
          else if i + 6 <= n && matchWord cs i (i + 6) "#guard" && (i + 6 >= n || !Lean.isIdRest cs[i + 6]!) then
            scanForbiddenLoop ctx (i + 6) line 0 0 gs ib (hits.push (line, "#guard"))
          else scanForbiddenLoop ctx (i + 1) line 0 0 gs ib hits
        | '{' =>
          let (gs', ib') := if !ib.isEmpty && ctx.braceMode >= 2 then (gs, ib)
            else (if inc then pushGroup gs '}' ic else gs, if !ib.isEmpty && ctx.braceMode == 0 then let (top, savedGs) := ib.back!; ib.pop.push (top + 1, savedGs) else ib)
          scanForbiddenLoop ctx (i + 1) line 0 0 gs' ib' hits
        | '}' =>
          if !ib.isEmpty && ctx.braceMode >= 2 then scanForbiddenLoop ctx (i + 1) line 0 0 gs ib hits
          else if !ib.isEmpty && ib.back!.1 == 0 then scanForbiddenLoop ctx (i + 1) line 4 0 (popToSize gs ib.back!.2) ib.pop hits
          else
            let (gs', ic') := if inc && !gs.isEmpty && gs.back!.1 == '}' then (gs.pop, gs.back!.2) else (gs, 0)
            let ib' := if !ib.isEmpty then let (top, savedGs) := ib.back!; ib.pop.push (top - 1, savedGs) else ib
            scanForbiddenLoop ctx (i + 1) line 0 ic' gs' ib' hits
        | '"' =>
          if ctx.braceMode >= 2 && !ib.isEmpty then
            let (ni, nl, _) := if ctx.braceMode == 2 then (0, 0, false) else scanStrLoop cs n false (i + 1) line
            if ctx.braceMode >= 3 && ni <= n && ni > i + 1 && cs[ni - 1]! == '"' && (ctx.braceMode == 4 || nl == line) then scanForbiddenLoop ctx ni nl 0 0 gs ib hits
            else scanForbiddenLoop ctx (i + 1) line 0 0 (popToSize gs ib.back!.2) ib.pop hits
          else
            let (ni, nl, enterB) := scanStrLoop cs n (inc && (ctx.allInterp || (ic &&& 1) != 0)) (i + 1) line
            scanForbiddenLoop ctx ni nl 0 0 gs (if enterB then ib.push (0, gs.size) else ib) hits
        | '\'' => scanForbiddenLoop ctx (if !prevId && i + 1 < n && cs[i + 1]! != '\'' then scanCharLit cs n i else i + 1) line 0 0 gs ib hits
        | _ =>
          if inc && (ic &&& 8) != 0 && c.isDigit then scanForbiddenLoop ctx (skipDigits cs n (i + 1) false) line 0 (finishAtField ic) gs ib hits
          else if inc && (ic >>> 4) > 0 && c.isDigit then scanForbiddenLoop ctx (skipDigits cs n (i + 1) true) line 0 (consumeAtArg ic) gs ib hits
          else scanForbiddenLoop ctx (i + 1) line 0 0 gs ib hits

private def mergeHits (a b : Array (Nat × String)) : Array (Nat × String) :=
  if b.isEmpty then a else if a.isEmpty then b else b.foldl (init := a) fun acc h => if acc.contains h then acc else acc.push h

private def findForbiddenTokensWith (cs : Array Char) (toks : CustomTokenMap)
    (allStringsInterp : Bool) (unbalancedBrace : Bool := false) : Array (Nat × String) :=
  let runForDoc (treatDoc : Bool) :=
    let runs := [(false, false, 0, false), (true, allStringsInterp, 0, false)] ++
      (if toks.hasCloseBraceToken then [(true, allStringsInterp, 0, true)] else []) ++
      (if unbalancedBrace then [1, 2, 3, 4].map (true, allStringsInterp, ·, false) else [])
    runs.foldl (init := #[]) fun acc (incInterp, allInterp, braceMode, allowCb) =>
      mergeHits acc (scanForbiddenLoop { cs, n := cs.size, incInterp, toks, allInterp, treatDoc, braceMode, allowCb } 0 1 0 0 #[] #[] #[])
  let base := runForDoc false
  if toks.hasExactDocOpener then mergeHits base (runForDoc true) else base

private def isBuiltinQedFStrOnly (inRepo : Bool) (f : FilePath) (info : SyntaxScanInfo) : Bool :=
  inRepo && (f.toString == "QedElab/Lang.lean" || f.toString == "./QedElab/Lang.lean") && info.interpCount == 1 && info.qedFStrInterpMatches == 1

private def addAllUnique (src arr : Array String) (seen : Std.HashSet String) : Array String × Std.HashSet String × Bool :=
  src.foldl (init := (arr, seen, false)) fun (a, s, ch) t => if s.contains t then (a, s, ch) else (a.push t, s.insert t, true)

@[noinline] private def scanFixpoint (fileData : Array (FilePath × String × Array Char)) (inRepo : Bool) :
    Nat → Array String → Std.HashSet String → CustomTokenMap → Bool → Bool → Bool → Bool →
    Array (FilePath × String × Array Char × SyntaxScanInfo) →
    (Array (FilePath × String × Array Char × SyntaxScanInfo) × CustomTokenMap × Bool × Bool)
  | 0, _, _, prepared, projInterp, _, projUB, _, loaded => (loaded, prepared, projInterp, projUB)
  | fuel + 1, known, knownSet, prepared, _, projSynGen, projUB, projUD, _ =>
      let (extracted, allHdr, _, allLex, _, hasInterp, hasSynGen, hasUB, hasUD) :=
        fileData.foldl
          (init := (Array.mkEmpty fileData.size, #[], ({} : Std.HashSet String), #[], ({} : Std.HashSet String), false, projSynGen, projUB, projUD))
          fun (ex, ah, hs, al, ls, hi, hsg, hub, hud) (f, src, cs) =>
            let info := extractLoop { cs, n := cs.size, known := prepared, ignoreDelim := projUD } 0 0 0 0 0 0 0 24 #[] {}
            let (ah', hs', _) := addAllUnique info.headerTokens ah hs
            let (al', ls', _) := addAllUnique info.allLexerStrings al ls
            (ex.push (f, src, cs, info), ah', hs', al', ls', hi || (info.interpCount > 0 && !isBuiltinQedFStrOnly inRepo f info), hsg || info.hasSyntaxGen, hub || info.hasUnbalancedBrace, hud || info.hasUnbalancedDelim)
      let (k', ks', added) := addAllUnique (if hasSynGen then allLex else allHdr) known knownSet
      if !added && !(!projUD && hasUD) then (extracted, prepared, hasInterp, hasUB)
      else scanFixpoint fileData inRepo fuel k' ks' (if added then prepareCustomTokens k' else prepared) hasInterp hasSynGen hasUB hasUD extracted

@[noinline] private def scanFilesForbidden (fileSrcs : Array (FilePath × String)) (inRepo : Bool) : Array (FilePath × Nat × String) :=
  if !fileSrcs.any (fun (_, s) => hasForbiddenSubstr s) then #[]
  else
    let maxIters := max 64 (max (fileSrcs.size * 8) ((fileSrcs.foldl (init := 0) fun a (_, s) => a + s.length) / 8))
    let fileData := fileSrcs.map fun (f, src) => (f, src, strToChars src)
    let (loaded, prepared, projInterp, projUB) := scanFixpoint fileData inRepo maxIters #[] {} {} false false false false #[]
    loaded.foldl (init := #[]) fun acc (f, src, cs, info) =>
      if !hasForbiddenSubstr src then acc
      else
        let useAllInterp := projInterp || info.hasAtInterpMacro || (info.interpCount > 0 && !isBuiltinQedFStrOnly inRepo f info)
        (findForbiddenTokensWith cs prepared useAllInterp projUB).foldl (init := acc) fun a (ln, tok) => a.push (f, ln, tok)

def findForbiddenTokens (src : String) : Array (Nat × String) :=
  (scanFilesForbidden #[(⟨""⟩, src)] false).map fun (_, ln, tok) => (ln, tok)

@[noinline] private def grepForbidden : IO Bool := do
  let inRepo ← isInRepo
  let skip := [".lake", ".qed", "dist", "scratch", "toolchains", "node_modules", ".git", "scripts", "Cli", "editors", "packages"]
  let leanFiles := (← collect "." "lean" skip).filter (·.fileName != some "Cli.lean")
  let qedFiles ← collect "." "qed" skip
  let files := leanFiles ++ qedFiles
  let hits := scanFilesForbidden (← files.mapM fun f => return (f, ← IO.FS.readFile f)) inRepo
  hits.forM fun (f, ln, tok) => IO.eprintln (red s!"  forbidden token `{tok}` in {f}:{ln}")
  return hits.isEmpty

/-! ### Axiom, Effect, Build-Graph, Kernel-Env & Extern Gates -/

private def axiomClean (leanPath? : Option String := none) : IO Bool := do
  if !(← axiomsManifest.pathExists) then return true
  let (code, out) ← match leanPath? with
    | some lp => shOut "lean" #["--root=.", axiomsManifest.toString] #[("LEAN_PATH", some lp)]
    | none    => shOut "lake" #["env", "lean", "--root=.", axiomsManifest.toString]
  let clean := code == 0 && !["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"].any (out.contains ·)
  if !clean then IO.eprint out
  return clean

@[noinline] def effectsCovered : IO Bool := do
  let qh ← frameworkHome; let (qedDir, hostPath) := (qh / "Qed", qh / "runtime" / "qed_host.mjs")
  unless ← andB (← qedDir.pathExists) hostPath.pathExists do return true
  let after (marker close src : String) : List String :=
    match src.splitOn marker with | _ :: rest => rest.map fun c => (c.splitOn close).headD "" | [] => []
  let markers := [".fx \"", ".fxResult \"", "Dom.effect \"", "Dom.effectResult \""]
  let (emitted, _) ← (← collect qedDir "lean").foldlM (init := ((#[] : Array String), ({} : Std.HashSet String))) fun acc f => do
    let src ← IO.FS.readFile f
    return markers.foldl (init := acc) fun a m =>
      (after m "\"" src).foldl (init := a) fun (arr, seen) k =>
        if k != "" && !seen.contains k then (arr.push k, seen.insert k) else (arr, seen)
  let handled : Std.HashSet String := (after "case '" "'" (← IO.FS.readFile hostPath)).foldl (·.insert ·) {}
  let missing := emitted.filter (!handled.contains ·)
  missing.forM fun k => IO.eprintln (red s!"  effect kind \"{k}\" is emitted by a Cmd but no qed_host.mjs case handles it")
  return missing.isEmpty

private partial def reachesGraph (adj : Std.HashMap String (Array String)) (target : String) : List String → Std.HashSet String → Bool
  | [], _ => false
  | cur :: rest, vis =>
      if vis.contains cur then reachesGraph adj target rest vis
      else
        let deps := adj.getD cur #[]
        if deps.any fun dep => dep == target || (target == "Lean" && dep.startsWith "Lean.") then true
        else
          let vis' := vis.insert cur
          reachesGraph adj target (deps.foldl (init := rest) fun s dep => if !vis'.contains dep && adj.contains dep then dep :: s else s) vis'

private def parseHeaderInfo (src : String) : Bool × Bool × Array (Bool × Bool × String) :=
  let rec go (depth : Nat) (hasMod hasPrel seenImp : Bool) (imps : Array (Bool × Bool × String)) :
      List String → Bool × Bool × Array (Bool × Bool × String)
    | [] => (hasMod, hasPrel, imps)
    | raw :: rest =>
        let opens := (raw.splitOn "/-").length - 1
        let closes := (raw.splitOn "-/").length - 1
        if depth > 0 then go (depth + opens - closes) hasMod hasPrel seenImp imps rest
        else
          let t := raw.cliTrim
          if t.isEmpty || t.startsWith "--" then go 0 hasMod hasPrel seenImp imps rest
          else if t.startsWith "/-" then go (opens - closes) hasMod hasPrel seenImp imps rest
          else match tokenizeCodeLine raw with
            | [] => go 0 hasMod hasPrel seenImp imps rest
            | ["module"] => if !seenImp && !hasPrel then go 0 true hasPrel false imps rest else (hasMod, hasPrel, imps)
            | ["prelude"] => if !seenImp then go 0 hasMod true false imps rest else (hasMod, hasPrel, imps)
            | toks => match parseImportSpec toks with
                | some (_, isPub, isMeta, ds) =>
                    let imps' := (ds.takeWhile (!·.startsWith "/-")).foldl (init := imps) fun acc d =>
                      let m := takeIdentChars d; if m.isEmpty then acc else acc.push (isPub, isMeta, m)
                    go 0 hasMod hasPrel true imps' rest
                | none => (hasMod, hasPrel, imps)
  go 0 false false false #[] (src.splitOn "\n")

private def extractPrivDefName : List String → Option String
  | "private" :: rest =>
      let rec skipMod : List String → Option String
        | "partial" :: r | "noncomputable" :: r | "unsafe" :: r | "meta" :: r => skipMod r
        | "def" :: nm :: _ =>
            let c := (nm.takeWhile fun ch => Lean.isIdRest ch || ch == '.').toString
            if c.isEmpty then none else some c
        | _ => none
      skipMod rest
  | _ => none

private partial def collectPrivDefCands (cs : Array Char) (n i line attrD : Nat) (atStart prevAttr curAttr : Bool)
    (cands : Array (Nat × String × String)) : Array (Nat × String × String) :=
  if i >= n then cands
  else
    let c := cs[i]!
    if c == '\n' then
      collectPrivDefCands cs n (i + 1) (line + 1) attrD true (if attrD == 0 then curAttr else false) (attrD > 0) cands
    else if c == ' ' || c == '\t' || c == '\r' then
      collectPrivDefCands cs n (i + 1) line attrD atStart prevAttr curAttr cands
    else if at2 cs n i '-' '-' then
      collectPrivDefCands cs n (skipLine cs n (i + 2)) line attrD atStart prevAttr curAttr cands
    else if at2 cs n i '/' '-' then
      let (ni, nln, _) := enterBlockComment cs n i line 0
      let nl := nln > line
      collectPrivDefCands cs n ni nln attrD (if nl then true else atStart) (if nl then false else prevAttr) (if nl then attrD > 0 else curAttr) cands
    else if isRawStrStart cs n i (i > 0 && Lean.isIdRest cs[i - 1]!) then
      let (ni, _, _, nln, _) := scanRawStr cs n i line 0
      collectPrivDefCands cs n ni nln attrD false false (attrD > 0) cands
    else if c == '"' then
      let (ni, nln, _) := scanStrLoop cs n false (i + 1) line
      collectPrivDefCands cs n ni nln attrD false false (attrD > 0) cands
    else if c == '\'' then
      collectPrivDefCands cs n (if i + 1 < n && cs[i + 1]! != '\'' then scanCharLit cs n i else i + 1) line attrD false prevAttr (attrD > 0) cands
    else if attrD > 0 then
      let attrD' := if c == '[' then attrD + 1 else if c == ']' then attrD - 1 else attrD
      collectPrivDefCands cs n (i + 1) line attrD' false prevAttr true cands
    else if (atStart || curAttr) && at2 cs n i '@' '[' then
      collectPrivDefCands cs n (i + 2) line 1 false prevAttr true cands
    else if Lean.isIdFirst c then
      let ni := scanIdentEnd cs n (i + 1)
      let cands' := if atStart && !prevAttr && !curAttr && matchWord cs i ni "private" then
          match extractPrivDefName (tokenizeCodeLine (sliceStr cs i (skipLine cs n i))) with
          | some full =>
              let leaf := (full.splitOn ".").getLastD full
              if !full.startsWith "_" && !leaf.startsWith "_" then cands.push (line, full, leaf) else cands
          | none => cands
        else cands
      collectPrivDefCands cs n ni line 0 false prevAttr false cands'
    else collectPrivDefCands cs n (i + 1) line 0 false prevAttr false cands

private def bumpCand (cs : Array Char) (lenMask : UInt64) (i ni : Nat) (counts : Std.HashMap String Nat) : Std.HashMap String Nat :=
  if ((lenMask >>> (min (ni - i) 63).toUInt64) &&& 1) != 0 then
    let tok := sliceStr cs i ni
    match counts.get? tok with | some k => counts.insert tok (k + 1) | none => counts
  else counts

private partial def countCandRefs (cs : Array Char) (n : Nat) (lenMask : UInt64) (i : Nat) (inStr : Bool)
    (counts : Std.HashMap String Nat) : Std.HashMap String Nat :=
  if i >= n then counts
  else
    let c := cs[i]!
    if inStr then
      if c == '\\' then countCandRefs cs n lenMask (min (i + 2) n) true counts
      else if c == '"' then countCandRefs cs n lenMask (i + 1) false counts
      else if Lean.isIdFirst c then let ni := scanIdentEnd cs n (i + 1); countCandRefs cs n lenMask ni true (bumpCand cs lenMask i ni counts)
      else countCandRefs cs n lenMask (i + 1) true counts
    else if at2 cs n i '-' '-' then countCandRefs cs n lenMask (skipLine cs n (i + 2)) false counts
    else if at2 cs n i '/' '-' then countCandRefs cs n lenMask (enterBlockComment cs n i 0 0).1 false counts
    else if isRawStrStart cs n i (i > 0 && Lean.isIdRest cs[i - 1]!) then countCandRefs cs n lenMask (scanRawStr cs n i 0 0).1 false counts
    else if c == '"' then countCandRefs cs n lenMask (i + 1) true counts
    else if c == '\'' then countCandRefs cs n lenMask (if i + 1 < n && cs[i + 1]! != '\'' then scanCharLit cs n i else i + 1) false counts
    else if Lean.isIdFirst c then let ni := scanIdentEnd cs n (i + 1); countCandRefs cs n lenMask ni false (bumpCand cs lenMask i ni counts)
    else countCandRefs cs n lenMask (i + 1) false counts

private def findDeadPrivateDefs (src : String) : Array (Nat × String) :=
  let cs := strToChars src
  let cands := collectPrivDefCands cs cs.size 0 1 0 true false false #[]
  if cands.isEmpty then #[]
  else
    let (mask, init) := cands.foldl (init := ((0 : UInt64), ({} : Std.HashMap String Nat))) fun (m, mp) (_, _, leaf) =>
      (m ||| (1 <<< (min leaf.length 63).toUInt64), mp.insert leaf 0)
    let counts := countCandRefs cs cs.size mask 0 false init
    cands.foldl (init := #[]) fun acc (ln, full, leaf) => if counts.getD leaf 0 <= 1 then acc.push (ln, full) else acc

private partial def scanAttrBlock (cs : Array Char) (n i ln depth : Nat) (hasSimp hasInline : Bool) :
    Nat × Nat × Bool × Bool :=
  if i >= n then (i, ln, hasSimp, hasInline)
  else
    let c := cs[i]!
    if c == '\n' then scanAttrBlock cs n (i + 1) (ln + 1) depth hasSimp hasInline
    else if c == '[' then scanAttrBlock cs n (i + 1) ln (depth + 1) hasSimp hasInline
    else if c == ']' then
      if depth <= 1 then (i + 1, ln, hasSimp, hasInline)
      else scanAttrBlock cs n (i + 1) ln (depth - 1) hasSimp hasInline
    else if Lean.isIdFirst c then
      let ni := scanIdentEnd cs n (i + 1)
      let hs := hasSimp || (depth == 1 && matchWord cs i ni "simp")
      let hi := hasInline || (depth == 1 && matchWord cs i ni "inline")
      scanAttrBlock cs n ni ln depth hs hi
    else scanAttrBlock cs n (i + 1) ln depth hasSimp hasInline

private partial def nextDeclIsDef (cs : Array Char) (n i : Nat) : Bool :=
  if i >= n then false
  else
    let c := cs[i]!
    if c == ' ' || c == '\t' || c == '\r' || c == '\n' then nextDeclIsDef cs n (i + 1)
    else if at2 cs n i '-' '-' then nextDeclIsDef cs n (skipLine cs n (i + 2))
    else if at2 cs n i '/' '-' then nextDeclIsDef cs n (enterBlockComment cs n i 0 0).1
    else if at2 cs n i '@' '[' then
      let (ni, _, _, _) := scanAttrBlock cs n (i + 2) 0 1 false false
      nextDeclIsDef cs n ni
    else if Lean.isIdFirst c then
      let ni := scanIdentEnd cs n (i + 1)
      if matchWord cs i ni "def" then true
      else if matchWord cs i ni "private" || matchWord cs i ni "protected" || matchWord cs i ni "noncomputable" ||
              matchWord cs i ni "partial" || matchWord cs i ni "unsafe" || matchWord cs i ni "meta" then
        nextDeclIsDef cs n ni
      else false
    else false

private partial def findSynthSimpDefsGo (cs : Array Char) (n i ln : Nat) (acc : Array Nat) : Array Nat :=
  if i >= n then acc
  else
    let c := cs[i]!
    if c == '\n' then findSynthSimpDefsGo cs n (i + 1) (ln + 1) acc
    else if at2 cs n i '-' '-' then findSynthSimpDefsGo cs n (skipLine cs n (i + 2)) ln acc
    else if at2 cs n i '/' '-' then
      let (ni, nln, _) := enterBlockComment cs n i ln 0
      findSynthSimpDefsGo cs n ni nln acc
    else if isRawStrStart cs n i (i > 0 && Lean.isIdRest cs[i - 1]!) then
      let (ni, _, _, nln, _) := scanRawStr cs n i ln 0
      findSynthSimpDefsGo cs n ni nln acc
    else if c == '"' then
      let (ni, nln, _) := scanStrLoop cs n false (i + 1) ln
      findSynthSimpDefsGo cs n ni nln acc
    else if c == '\'' then
      findSynthSimpDefsGo cs n (if i + 1 < n && cs[i + 1]! != '\'' then scanCharLit cs n i else i + 1) ln acc
    else if at2 cs n i '@' '[' then
      let (ni, nln, hasSimp, hasInline) := scanAttrBlock cs n (i + 2) ln 1 false false
      let acc' := if hasSimp && !hasInline && nextDeclIsDef cs n ni then acc.push ln else acc
      findSynthSimpDefsGo cs n ni nln acc'
    else findSynthSimpDefsGo cs n (i + 1) ln acc

private def findSynthSimpDefs (src : String) : Array Nat :=
  let cs := strToChars src
  findSynthSimpDefsGo cs cs.size 0 1 #[]

private partial def pubConeGo (pubAdj : Std.HashMap String (Array String)) : List String → Std.HashSet String → Std.HashSet String
  | [], vis => vis
  | cur :: rest, vis =>
      if vis.contains cur then pubConeGo pubAdj rest vis
      else
        let vis' := vis.insert cur
        let next := (pubAdj.getD cur #[]).foldl (init := rest) fun s dep => if !vis'.contains dep then dep :: s else s
        pubConeGo pubAdj next vis'

private def collectRepoLeanFiles (qh : FilePath) : IO (Array (FilePath × String × String)) := do
  let pref := dirPrefix qh
  let mut raw : Array FilePath := #[]
  for d in #["Qed", "QedElab", "Js", "Cli", "Examples", "QedTests"] do
    let dp := qh / d
    if ← dp.pathExists then
      raw := raw ++ (← collect dp "lean")
      if d == "Examples" then raw := raw ++ (← collect dp "qed")
  for top in #["Qed.lean", "QedElab.lean", "Cli.lean"] do
    let fp := qh / top
    if ← fp.pathExists then raw := raw.push fp
  return raw.foldl (init := #[]) fun acc f =>
    let s := f.toString
    let rel := if s.startsWith pref then (s.drop pref.length).toString else s
    match stripSrcExt? rel with
    | some stem => acc.push (f, rel, stem.replace "/" ".")
    | none => acc

private def isBannedUmbrellaImp (dep : String) : Bool :=
  dep == "Init.Grind" || dep == "Init.Sym" ||
  dep == "Init.Data.BitVec" || dep.startsWith "Init.Data.BitVec." ||
  dep == "Init.Control.Lawful" || dep.startsWith "Init.Control.Lawful."

private def isForbiddenProofConeDep (rootMod dep : String) (isDirect : Bool) : Bool :=
  if dep.startsWith "Qed.Proofs." || dep == "Qed.Style.Proofs" || dep == "Qed.Cloud.Proofs" || dep == "Js.Proofs" then true
  else if !dep.endsWith ".Proofs" then false
  else if rootMod == "Qed.Prelude" then true
  else if rootMod == "Qed.Client" then isDirect || (dep != "Qed.Json.Proofs" && dep != "Qed.Proto.Proofs")
  else dep != "Qed.Json.Proofs" && dep != "Qed.Proto.Proofs" && dep != "Qed.Speculative.Proofs"

@[noinline] private def buildGraphClean : IO Bool := do
  let qh ← frameworkHome
  unless ← (qh / "Qed").pathExists do return true
  let files ← collectRepoLeanFiles qh
  let (adj, pubAdj, okFiles) ← files.foldlM
    (init := (({} : Std.HashMap String (Array String)), ({} : Std.HashMap String (Array String)), true))
    fun (mAll, mPub, ok) (f, rel, mod) => do
      let rawSrc ← IO.FS.readFile f
      let src := if rel.endsWith ".qed" then (translateQedSource rawSrc).1 else rawSrc
      let (hasMod, hasPrel, rawImps) := parseHeaderInfo src
      let mut ok' := ok
      if !hasMod then
        IO.eprintln (red s!"  module ratchet: `{rel}` is missing a top-level `module` header"); ok' := false
      let needsPrel := ((mod == "Qed" || mod.startsWith "Qed.") && !(mod.startsWith "Qed.Proofs." || mod.endsWith ".Proofs")) ||
        mod.startsWith "Examples." || mod == "Cli" || mod.startsWith "Cli."
      if needsPrel && !hasPrel then
        IO.eprintln (red s!"  prelude ratchet: `{rel}` is missing a `prelude` header"); ok' := false
      for (isPub, _, dep) in rawImps do
        if dep == "Lean" then
          IO.eprintln (red s!"  import ratchet: `{mod}` imports umbrella `Lean` (use specific `Lean.*` modules)"); ok' := false
        if dep == "Std.Data.HashSet" || dep == "Std.Data.HashMap" then
          IO.eprintln (red s!"  import ratchet: `{mod}` imports umbrella `{dep}` (use `{dep}.Basic`)"); ok' := false
        if isPub && (dep == "Std.Data.HashSet.Lemmas" || dep == "Std.Data.HashMap.Lemmas") then
          IO.eprintln (red s!"  import ratchet: `{mod}` publicly imports `{dep}` (keep `.Lemmas` private)"); ok' := false
      if mod == "Qed" || mod.startsWith "Qed." || mod == "QedElab" || mod.startsWith "QedElab." ||
         mod.startsWith "Js." || mod == "Cli" || mod.startsWith "Cli." then
        for (ln, nm) in findDeadPrivateDefs src do
          IO.eprintln (red s!"  dead private def `{nm}` in {rel}:{ln}"); ok' := false
      if mod == "QedElab" || mod.startsWith "QedElab." then
        for ln in findSynthSimpDefs src do
          IO.eprintln (red s!"  elab ratchet: `{rel}:{ln}` uses `@[simp] def` (triggers `getEqnsFor?` blowup on `match`/`if` bodies); register delta unfolding via `Qed.Verify.Core.addSimpToUnfold` instead"); ok' := false
      let allImps := (if mod == "QedElab" then rawImps.filter (!·.2.1) else rawImps).map (·.2.2)
      let pubImps := (rawImps.filter fun (isPub, isMeta, _) => isPub && !isMeta).map (·.2.2)
      return (mAll.insert mod allImps, mPub.insert mod pubImps, ok')
  let reaches (start target : String) : Bool := reachesGraph adj target [start] {}
  let ok1 ← adj.toList.foldlM (init := okFiles) fun ok (mod, _) => do
    if (mod == "Qed" || mod == "QedElab" || mod.startsWith "Qed.") && reaches mod "Lean" then
      IO.eprintln (red s!"  build-graph regression: pure module `{mod}` transitively imports `Lean`"); return false
    else return ok
  let ok2 ← #[
      ("QedElab.Style.Syntax", "Qed.Style.Proofs"), ("QedElab.Component.Speculative", "Qed.Speculative.Proofs"),
      ("Qed.Server.Core", "Qed.Json.Proofs"), ("Qed.Socket.Basic", "Qed.Json.Proofs"),
      ("QedElab.Server.Syntax", "Qed.Server.Core"), ("QedElab.Server.FnElab", "QedElab.Server.Invariant"),
      ("QedElab.Server.FnElab", "QedElab.Server.External"), ("QedElab.Invariant.State", "Qed.Runtime.App"),
      ("QedElab.Invariant.View", "Qed.Runtime.App"), ("QedElab.Invariant.ForEach", "Qed.Runtime.App"),
      ("QedElab.Invariant.View", "QedElab.Invariant.State"), ("QedElab.Schema", "QedElab.Runtime.Verify"),
      ("QedElab.Component.Rewrite", "QedElab.Runtime.Verify"),
      ("Js.Main", "QedElab.Cloud.Elab"), ("Js.Main", "QedElab.Verify.Core")].foldlM (init := ok1) fun ok (src, dst) => do
    if adj.contains src && reaches src dst then
      IO.eprintln (red s!"  build-graph regression: `{src}` reaches forbidden dependency `{dst}`"); return false
    else return ok
  let mut ok3 := ok2
  for (rootMod, cap?) in #[("Qed.Prelude", none), ("Qed.Client", some 112), ("Qed", some 130)] do
    if adj.contains rootMod then
      let direct := adj.getD rootMod #[]
      for dep in direct do
        if isBannedUmbrellaImp dep || isForbiddenProofConeDep rootMod dep true then
          IO.eprintln (red s!"  import-cone regression: `{rootMod}` directly imports forbidden `{dep}`"); ok3 := false
      let cone := pubConeGo pubAdj (pubAdj.getD rootMod #[]).toList {}
      let mut localInit := 0
      for dep in cone do
        if isBannedUmbrellaImp dep || isForbiddenProofConeDep rootMod dep false then
          IO.eprintln (red s!"  import-cone regression: `{rootMod}` publicly reaches forbidden `{dep}`"); ok3 := false
        if pubAdj.contains dep || dep == "Init" || dep.startsWith "Init." then localInit := localInit + 1
      if let some cap := cap? then
        if localInit > cap then
          IO.eprintln (red s!"  import-cone regression: `{rootMod}` has {localInit} local+Init public imports (budget <= {cap})"); ok3 := false
  let lockPath := qh / "rust" / "qed_server" / "Cargo.lock"
  if ← lockPath.pathExists then
    let lockSrc ← IO.FS.readFile lockPath
    let pkgCount := (lockSrc.splitOn "\n[[package]]\n").length - 1 + (if lockSrc.startsWith "[[package]]\n" then 1 else 0)
    if pkgCount > 50 then IO.eprintln (red s!"  build-graph regression: rust/qed_server/Cargo.lock has {pkgCount} packages (budget <= 50)"); return false
  return ok3

private def fmtMiB (bytes : Nat) : String :=
  let h := (bytes * 100 + 524288) / 1048576
  s!"{h / 100}.{if h % 100 < 10 then "0" else ""}{h % 100}"

private def fileBytes (p : FilePath) : IO Nat := do
  return ((← fileStamp p).map (·.2.toNat)).getD 0

@[noinline] private def artifactSizesClean : IO Bool := do
  let qh ← frameworkHome
  let oleanRoot := qh / ".lake" / "build" / "lib" / "lean"
  let irRoot := qh / ".lake" / "build" / "ir"
  unless ← oleanRoot.pathExists do return true
  let files ← collectRepoLeanFiles qh
  let mut qedBytes := 0; let mut cliBytes := 0; let mut ok := true
  for (_, rel, mod) in files do
    let stem := (stripSrcExt? rel).getD rel
    let ob ← fileBytes (oleanRoot / (stem ++ ".olean"))
    if mod == "Qed" || mod.startsWith "Qed." then qedBytes := qedBytes + ob
    else if mod == "Cli" || mod.startsWith "Cli." then cliBytes := cliBytes + ob
    else if mod.startsWith "Examples." then
      if ob > 3145728 then
        IO.eprintln (red s!"  artifact budget: `{mod}.olean` is {fmtMiB ob} MiB (budget <= 3.00 MiB)"); ok := false
      let cb ← fileBytes (irRoot / (stem ++ ".c"))
      if cb > 2097152 then
        IO.eprintln (red s!"  artifact budget: `{mod}.c` is {fmtMiB cb} MiB (budget <= 2.00 MiB)"); ok := false
  if qedBytes > 68157440 then
    IO.eprintln (red s!"  artifact budget: `Qed/` public .olean total is {fmtMiB qedBytes} MiB (budget <= 65.00 MiB)"); ok := false
  if cliBytes > 2621440 then
    IO.eprintln (red s!"  artifact budget: `Cli/` public .olean total is {fmtMiB cliBytes} MiB (budget <= 2.50 MiB)"); ok := false
  return ok

private def ensureQedjsEnv (q? : Option QedjsEnv) (needBuild : Bool := true) : IO (Option QedjsEnv) :=
  match q? with | some e => pure (some e) | none => resolveQedjsEnv (needBuild := needBuild)

private def addUniq (xs : Array String) (m : String) : Array String := if xs.contains m then xs else xs.push m

def kernelVerifyTarget (targetMod? : Option String := none) : IO (Array String) := do
  let (root, hasExamples) := (← webRoot, ← isInRepo)
  if hasExamples then
    return targetMod?.elim id (fun tm ms => addUniq ms tm) (addUniq #[
      "Qed", "Qed.Style.Proofs", "Qed.Ui", "Qed.Driver", "Qed.Server.Native", "Qed.Server.Db.Migrate", "Qed.Server.Db.MigrateExec", "Qed.Cloud.Proofs", "Qed.Cloud.GcpApi", "Qed.Cloud.Executor",
      "Qed.Proofs.DomArena", "Qed.Proofs.ViewPatch", "Qed.Proofs.KeyedReconcile", "Qed.Proofs.Hydration", "Js.Backend", "Js.Proofs",
      "Examples.Counter", "Examples.Todo", "Examples.Signup", "Examples.Chat", "Examples.Bookshelf", "Examples.CloudBooks", "Examples.LiveRoom",
      "QedTests.ServerChecks", "QedTests.DbChecksCore", "QedTests.DbChecksPolicies", "QedTests.DbChecks", "QedTests.SpeculativeChecks", "QedTests.JsGate", "QedTests.VerificationChecks", "QedTests.CloudChecks"] root)
  else if let some tm := targetMod? then
    return #[tm]
  else
    let jsMod ← jsRoot; let mut mods := #[root]
    if ← (← resolveModLeanPath jsMod).pathExists then mods := addUniq mods jsMod
    return mods

@[noinline] private def kernelEnvClean (q? : Option QedjsEnv := none) (alreadyBuilt : Bool := false) (targetMod? : Option String := none)
    (noVerifyCache : Bool := false) : IO Bool := do
  let mods ← kernelVerifyTarget targetMod?
  let external := !(← isInRepo)
  let some q ← ensureQedjsEnv q? external | return false
  if external && !alreadyBuilt then if (← shLakeBuildFast mods (noCache := noVerifyCache)) != 0 then return false
  let cacheArgs := if noVerifyCache then #["--no-verify-cache"] else #[]
  q.run (cacheArgs ++ #["--verify-env"] ++ mods) (quiet := true)

@[noinline] private def externsCovered (q? : Option QedjsEnv := none) (alreadyBuilt : Bool := false) (noVerifyCache : Bool := false)
    (targetMod? : Option String := none) : IO Bool := do
  let rtPath ← runtimeFile "qed_rt.mjs"
  unless ← rtPath.pathExists do return true
  let (mod, hasExamples) := (← targetMod?.elim jsRoot pure, ← isInRepo)
  let mut mods : Array String := #[]; let mut entries : Array String := #[]
  if ← (← resolveModLeanPath mod).pathExists then
    if !alreadyBuilt && !hasExamples then
      if mod != (← webRoot) then if (← shLakeBuildFast #[mod] (noCache := noVerifyCache)) != 0 then return false
    let (m, e) := match ← resolveAppMode mod with
      | .fullstack fs => (#[mod, "Qed.Driver"], #[s!"{fs}.clientApp", "Qed.run"] ++ driverEntriesNoMain)
      | .ssr a        => (#[mod], driverEntries ++ #[s!"{a}:app", "Qed.App.ssrStep:ssrStep"])
      | .component a  => (#[mod, "Qed.Driver"], #["Qed.run"] ++ driverEntriesNoMain ++ #[s!"{a}:app", "Qed.App.ssrStep:ssrStep"])
      | .server _     => (#[], #[])
      | .raw          => (#[mod], driverEntries)
    mods := m; entries := e
  if hasExamples then
    mods := mods.push "QedTests.JsGate"
    entries := entries ++ #["JsGate.run", "JsGate.counts", "JsGate.probeCount", "JsGate.names"]
  if entries.isEmpty then return true
  let some q ← ensureQedjsEnv q? | return false
  let cacheArgs := if noVerifyCache then #["--no-verify-cache"] else #[]
  q.run (cacheArgs ++ #["--check-externs", rtPath.toString] ++ mods ++ #["--"] ++ entries) (quiet := true)

private def spawnIf (cond : Bool) (act : IO Bool) : IO (Task (Except IO.Error Bool)) := IO.asTask (if cond then act else pure true)

@[noinline] def startVerifyPostBuild (checkExterns : Bool := true) (extraLakeTargets : Array String := #[]) (targetMod? : Option String := none)
    (strictBaseline : Bool := true) (baselineCheck? : Option (QedjsEnv → String → Bool → Bool → IO Bool) := none)
    (noVerifyCache : Bool := false) :
    IO (Option (Option QedjsEnv × List (Task (Except IO.Error Bool)))) := do
  if !(← ensureProjectSdkLink) then return none
  syncQedSources
  step "verifying proofs & axioms"
  let hasExamples ← isInRepo
  let tGrep ← IO.asTask grepForbidden; let tEff ← spawnIf hasExamples effectsCovered
  let tGraph ← spawnIf hasExamples buildGraphClean; let tLp ← IO.asTask (if hasExamples then lakeEnvLeanPath else pure none)
  let base ← if hasExamples then pure #["QedElab", "Qed", "Qed.Style.Proofs", "Qed.Ui", "Qed.Driver", "QedServer", "QedProofs", "JsProofs", "qedjs", "Examples", "QedTests"]
    else match targetMod? with
      | some tm => pure #[tm]
      | none => do let (root, jsMod) := (← webRoot, ← jsRoot); pure (if checkExterns && jsMod != root then #[root, jsMod] else #[root])
  let extra := targetMod?.elim extraLakeTargets (addUniq extraLakeTargets ·)
  let buildOk := (← shLakeBuildFast (base ++ extra.filter (!base.contains ·)) (noCache := noVerifyCache)) == 0
  if !buildOk then
    discard <| waitAllOk [tGrep, tEff, tGraph]; discard <| IO.wait tLp; return none
  let lp? := (← IO.wait tLp).toOption.join
  let q? ← match ← resolveQedjsBin (needBuild := !hasExamples), lp? with
    | some bin, some leanPath => pure (some { bin, leanPath : QedjsEnv }) | _, _ => resolveQedjsEnv (needBuild := !hasExamples)
  let tAxiom ← IO.asTask (axiomClean (q?.map (·.leanPath)))
  let tExt ← spawnIf checkExterns (externsCovered q? (alreadyBuilt := true) (noVerifyCache := noVerifyCache) (targetMod? := targetMod?))
  let tArt ← spawnIf hasExamples artifactSizesClean
  let tBaseline ← spawnIf (q?.isSome && baselineCheck?.isSome) do
    let (some q, some checkFn) := (q?, baselineCheck?) | return true
    let checkMod ← match targetMod? with | some tm => pure tm | none => jsRoot
    checkFn q checkMod strictBaseline noVerifyCache
  return some (q?, [tGrep, tEff, tGraph, tAxiom, tExt, tArt, tBaseline])

@[noinline] def verify (checkExterns : Bool := true) (extraLakeTargets : Array String := #[]) (targetMod? : Option String := none)
    (strictBaseline : Bool := true) (baselineCheck? : Option (QedjsEnv → String → Bool → Bool → IO Bool) := none)
    (noVerifyCache : Bool := false) : IO Bool := do
  let some (q?, postTasks) ← startVerifyPostBuild checkExterns extraLakeTargets targetMod? strictBaseline baselineCheck? noVerifyCache | return false
  let okKernel ← kernelEnvClean q? (alreadyBuilt := true) (targetMod? := targetMod?) (noVerifyCache := noVerifyCache)
  return (← waitAllOk postTasks) && okKernel

end Qed.Cli
end
