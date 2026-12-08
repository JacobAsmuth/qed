module
prelude
public import Cli.Common
public import Cli.Setup
import Std.Data.HashSet.Basic
import Std.Sync.Mutex

public section
open System (FilePath)

namespace Qed.Cli.Lsp

/-! ### Minimal JSON Helpers over `Qed.Json` -/

private def jSet (j : Qed.Json) (k : String) (v : Qed.Json) : Qed.Json :=
  match j with
  | .obj ms =>
      if ms.any (·.1 == k) then .obj (ms.map fun (ek, ev) => if ek == k then (k, v) else (ek, ev))
      else .obj (ms ++ [(k, v)])
  | other => other

private def jNat? : Qed.Json → Option Nat
  | .num n => n.toInt?.bind fun i => if i >= 0 then some i.toNat else none
  | _ => none

private def jNat (n : Nat) : Qed.Json := .num ⟨Int.ofNat n, 0⟩

private def jIdKey? (j : Qed.Json) : Option String :=
  match j.get? "id" with
  | some (.num n) => n.toInt?.map (s!"n:{·}")
  | some (.str s) => some s!"s:{s}"
  | _ => none

/-! ### File URI Helpers -/

private def percentDecode (s : String) : String :=
  let rec go (acc : List Char) : List Char → String
    | '%' :: a :: b :: rest =>
        match Qed.unhexNat? a, Qed.unhexNat? b with
        | some hi, some lo => go (Char.ofNat (hi * 16 + lo) :: acc) rest
        | _, _ => go ('%' :: acc) (a :: b :: rest)
    | c :: rest => go (c :: acc) rest
    | [] => String.ofList acc.reverse
  go [] s.toList

private def percentEncodePath (s : String) : String :=
  let hex : Array Char := #['0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F']
  let bytes := s.toUTF8
  let rec go (i : Nat) (acc : String) : String :=
    if h : i < bytes.size then
      let b := bytes.get! i
      let c := Char.ofNat b.toNat
      let safe := c.isAlphanum || c == '/' || c == '-' || c == '_' || c == '.' || c == '~' || c == ':'
      let acc' := if safe then acc.push c
        else acc.push '%' |>.push hex[(b.toNat >>> 4) &&& 0xF]! |>.push hex[b.toNat &&& 0xF]!
      go (i + 1) acc'
    else acc
  go 0 ""

def uriToPath? (uri : String) : Option String :=
  if uri.startsWith "file://" then some (percentDecode (uri.drop 7).toString) else none

def pathToUri (path : String) : String := "file://" ++ percentEncodePath path

/-! ### LSP Coordinate & Semantic-Token Remapping -/

private def remapPos (toLean : Bool) (m : QedLineMap) (pos : Qed.Json) : Qed.Json :=
  match pos.natAt? "line", pos.natAt? "character" with
  | some ln, some ch =>
      let (ln', ch') := if toLean then (m.qedToLeanLine ln, m.qedToLeanCol ln ch) else (m.leanToQedLine ln, m.leanToQedCol ln ch)
      jSet (jSet pos "line" (jNat ln')) "character" (jNat ch')
  | _, _ => pos

private def remapRange (toLean : Bool) (m : QedLineMap) (rng : Qed.Json) : Qed.Json :=
  let r1 := match rng.get? "start" with | some p => jSet rng "start" (remapPos toLean m p) | none => rng
  match r1.get? "end" with | some p => jSet r1 "end" (remapPos toLean m p) | none => r1

def remapSemanticTokensData (m : QedLineMap) (data : List Qed.Json) : List Qed.Json :=
  let rec decode (prevL prevC : Nat) (acc : Array (Nat × Nat × Nat × Nat × Nat)) : List Qed.Json → Array (Nat × Nat × Nat × Nat × Nat)
    | dl :: dc :: len :: tt :: tm :: rest =>
        match jNat? dl, jNat? dc, jNat? len, jNat? tt, jNat? tm with
        | some dln, some dch, some l, some t, some md =>
            let absL := prevL + dln
            let absC := if dln == 0 then prevC + dch else dch
            let acc' := if absL < m.preLines || m.openInsertAt == some absL then acc
              else acc.push (m.leanToQedLine absL, m.leanToQedCol absL absC, l, t, md)
            decode absL absC acc' rest
        | _, _, _, _, _ => acc
    | _ => acc
  let (_, _, out) := (decode 0 0 #[] data).foldl (init := (0, 0, ([] : List Qed.Json))) fun (pL, pC, acc) (ln, ch, len, tt, md) =>
    let dL := ln - pL
    let dC := if dL == 0 then ch - pC else ch
    (ln, ch, jNat md :: jNat tt :: jNat len :: jNat dC :: jNat dL :: acc)
  out.reverse

/-! ### Instant Qed Document Symbols -/

private def mkLspRange (l0 c0 l1 c1 : Nat) : Qed.Json :=
  .obj [("start", .obj [("line", jNat l0), ("character", jNat c0)]),
        ("end", .obj [("line", jNat l1), ("character", jNat c1)])]

private def mkDocSymbol (name detail : String) (kind : Nat) (l0 c0 l1 c1 selEndCol : Nat) (children : List Qed.Json := []) : Qed.Json :=
  let base := [("name", .str name), ("detail", .str detail), ("kind", jNat kind),
    ("range", mkLspRange l0 c0 l1 c1), ("selectionRange", mkLspRange l0 c0 l0 selEndCol)]
  .obj (if children.isEmpty then base else base ++ [("children", .arr children)])

private def topDeclKind? : String → Option Nat
  | "component" | "server" | "service" | "database" | "fullstack" => some 5
  | "schema" | "enum" | "router" | "external" | "auth" | "deploy" => some 23
  | "style" | "tokens" => some 15
  | "fn" => some 12
  | "invariant" | "const" | "field" => some 14
  | _ => none

private def clauseKind? : String → Option Nat
  | "state" | "ephemeral" | "prop" | "bind" | "collection" | "session" | "key" | "port" | "route" | "table" => some 7
  | "action" | "fn" | "rpc" | "get" | "post" | "put" | "patch" | "delete" | "ws" | "channel" | "query" | "subscribe" | "view" => some 6
  | "invariant" | "policy" | "example" | "rejects" | "style" => some 14
  | _ => none

private def extractDeclPair (kw : String) (rest : List String) : String × String :=
  match kw, rest with
  | "view", _ => ("view", "view")
  | "policy", _ => ("policy", "policy")
  | _, nm :: _ => let c := takeIdentChars nm; (if c.isEmpty then kw else c, kw)
  | _, [] => (kw, kw)

def extractQedDocumentSymbols (src : String) : Qed.Json :=
  let lines := (src.splitOn "\n").toArray
  let rec go (i depth : Nat) (curTop? : Option (String × String × Nat × Nat × Nat × Nat × Array Qed.Json))
      (tops : Array Qed.Json) : Array Qed.Json :=
    let flush (t? : Option (String × String × Nat × Nat × Nat × Nat × Array Qed.Json)) (endLn : Nat) (acc : Array Qed.Json) :=
      match t? with
      | none => acc
      | some (nm, det, kind, sLn, sCol, selEnd, kids) =>
          let eLn := max sLn (if endLn > 0 then endLn - 1 else 0)
          acc.push (mkDocSymbol nm det kind sLn sCol eLn (lines[eLn]?.map (·.length) |>.getD 0) selEnd kids.toList)
    if h : i < lines.size then
      let raw := lines[i]
      let opens := (raw.splitOn "/-").length - 1
      let closes := (raw.splitOn "-/").length - 1
      if depth > 0 then go (i + 1) (depth + opens - closes) curTop? tops
      else
        let t := raw.cliTrim
        if t.isEmpty || t.startsWith "--" then go (i + 1) 0 curTop? tops
        else if t.startsWith "/-" then go (i + 1) (opens - closes) curTop? tops
        else
          let ind := raw.length - raw.trimAsciiStart.toString.length
          let toks' := match tokenizeCodeLine raw with | "private" :: r | "mut" :: r => r | r => r
          if ind == 0 then
            match toks' with
            | rawKw :: rest =>
                let kw := takeIdentChars rawKw
                match topDeclKind? kw with
                | some k =>
                    let (nm, det) := extractDeclPair kw rest
                    go (i + 1) 0 (some (nm, det, k, i, ind, raw.length, #[])) (flush curTop? i tops)
                | none => go (i + 1) 0 (if kw == "end" then none else curTop?) (if kw == "end" then flush curTop? i tops else tops)
            | [] => go (i + 1) 0 curTop? tops
          else if ind <= 4 then
            match curTop?, toks' with
            | some (tnm, tdet, tk, tsLn, tsCol, tSel, kids), rawKw :: rest =>
                let kw := takeIdentChars rawKw
                match clauseKind? kw with
                | some ck =>
                    let (cnm, cdet) := extractDeclPair kw rest
                    let kid := mkDocSymbol cnm cdet ck i ind i raw.length raw.length
                    go (i + 1) 0 (some (tnm, tdet, tk, tsLn, tsCol, tSel, kids.push kid)) tops
                | none => go (i + 1) 0 curTop? tops
            | _, _ => go (i + 1) 0 curTop? tops
          else go (i + 1) 0 curTop? tops
    else flush curTop? lines.size tops
  .arr (go 0 0 none #[]).toList

/-! ### LSP Framing over `IO.FS.Stream` -/

private partial def readExactStream (s : IO.FS.Stream) (want : Nat) (acc : ByteArray) : IO (Option ByteArray) := do
  if acc.size >= want then return some acc
  let chunk ← s.read (want - acc.size).toUSize
  if chunk.size == 0 then return none
  readExactStream s want (acc ++ chunk)

private partial def readHeadersLoop (s : IO.FS.Stream) (contentLen? : Option Nat) : IO (Option Nat) := do
  let line ← s.getLine
  if line.isEmpty then return none
  let t := line.cliTrim
  if t.isEmpty then return contentLen?
  let len' := if t.toLower.startsWith "content-length:" then (t.drop 15).toString.cliTrim.toNat? else contentLen?
  readHeadersLoop s len'

private def maxLspFrameBytes : Nat := 64 * 1024 * 1024

private def readLspFrame (s : IO.FS.Stream) : IO (Option String) := do
  let some len ← readHeadersLoop s none | return none
  if len > maxLspFrameBytes then return none
  let some bytes ← readExactStream s len ByteArray.empty | return none
  return String.fromUTF8? bytes

private def writeLspFrame (lock : Std.Mutex Unit) (s : IO.FS.Stream) (payload : String) : IO Unit := do
  let body := payload.toUTF8
  let frame := s!"Content-Length: {body.size}\r\n\r\n".toUTF8 ++ body
  lock.atomically do s.write frame; s.flush

/-! ### Stateful LSP Bridge (`qed lsp`) -/

private structure OpenQedDoc where
  qedUri   : String
  leanUri  : String
  leanPath : FilePath
  qedText  : String
  lineMap  : QedLineMap

private structure PendingReq where
  method  : String
  qedUri? : Option String
  pos?    : Option (Nat × Nat) := none

private structure BridgeState where
  rootReal  : String
  byQedUri  : Std.HashMap String OpenQedDoc := {}
  byLeanUri : Std.HashMap String String := {}
  pending   : Std.HashMap String PendingReq := {}

def qedUriToLeanTarget (rootReal qedUri : String) : Option (String × FilePath) := do
  let rawPath ← uriToPath? qedUri
  guard (rawPath.endsWith ".qed")
  let pfx := if rootReal.endsWith "/" then rootReal else rootReal ++ "/"
  guard (rawPath.startsWith pfx)
  let rel := (rawPath.drop pfx.length).toString
  guard (isSafeRelPath rel && !rel.any fun c => c.toNat < 32 || c.toNat == 127)
  let leanPath := FilePath.mk rootReal / qedSrcDir / ((rel.dropEnd 4).toString ++ ".lean")
  some (pathToUri leanPath.toString, leanPath)

def qedUriToLeanTargetIO (rootReal qedUri : String) : IO (Option (String × FilePath)) := do
  if let some hit := qedUriToLeanTarget rootReal qedUri then return some hit
  let some rawPath := uriToPath? qedUri | return none
  if !rawPath.endsWith ".qed" || rawPath.any (fun c => c == '\\' || c.toNat < 32 || c.toNat == 127) then return none
  if (rawPath.splitOn "/").any (fun seg => seg == "." || seg == "..") then return none
  let fp := FilePath.mk rawPath
  let rp? ← realPath? fp
  let resolved? : Option String ← match rp? with
    | some rp => pure (some rp.toString)
    | none =>
        match fp.parent, fp.fileName with
        | some par, some fn =>
            let parRp? ← realPath? par
            pure (parRp?.map fun rp => (rp / fn).toString)
        | _, _ => pure none
  return resolved?.bind fun rp => qedUriToLeanTarget rootReal (pathToUri rp)

private def writeStagedLspSource (rootReal : String) (lPath : FilePath) (content : String) : IO Bool := do
  let dstRoot := FilePath.mk rootReal / qedSrcDir
  let rel := relFromRoot dstRoot lPath
  if rel == lPath.toString then return false
  try
    match ← writeStagedRelFile dstRoot rel content with
    | .ok () => return true
    | .error _ => return false
  catch _ => return false

private def lookupLineMapByLeanUri (st : BridgeState) (leanUri : String) : IO (Option (String × QedLineMap)) := do
  if let some qUri := st.byLeanUri.get? leanUri then
    if let some doc := st.byQedUri.get? qUri then return some (qUri, doc.lineMap)
  match uriToPath? leanUri >>= stagedLeanToQedCandidate? with
  | some (qedCand, _) =>
      if ← (FilePath.mk qedCand).pathExists then
        let (_, lm) := translateQedSource (← IO.FS.readFile (FilePath.mk qedCand))
        return some (pathToUri qedCand, lm)
      else return none
  | none => return none

private def remapLocationLike (st : BridgeState) (loc : Qed.Json) : IO Qed.Json := do
  if let some uri := loc.strAt? "uri" then
    match ← lookupLineMapByLeanUri st uri with
    | some (qUri, lm) =>
        let l1 := jSet loc "uri" (.str qUri)
        return match l1.get? "range" with | some r => jSet l1 "range" (remapRange false lm r) | none => l1
    | none => return loc
  else if let some uri := loc.strAt? "targetUri" then
    match ← lookupLineMapByLeanUri st uri with
    | some (qUri, lm) =>
        let l1 := jSet loc "targetUri" (.str qUri)
        let l2 := match l1.get? "targetRange" with | some r => jSet l1 "targetRange" (remapRange false lm r) | none => l1
        return match l2.get? "targetSelectionRange" with | some r => jSet l2 "targetSelectionRange" (remapRange false lm r) | none => l2
    | none => return loc
  else return loc

private def remapLocResult (st : BridgeState) (res : Qed.Json) : IO Qed.Json := do
  match res with | .arr xs => return .arr (← xs.mapM (remapLocationLike st)) | .obj _ => remapLocationLike st res | other => return other

private def rewriteUnaryTypeApp (s ctor suffix : String) : String :=
  let pat := ctor ++ " "
  match s.splitOn pat with
  | [] | [_] => s
  | first :: rest =>
      rest.foldl (init := first) fun acc part =>
        let id := takeIdentChars part
        let prevChar := acc.toList.getLast?
        let boundaryOk := match prevChar with
          | none => true
          | some c => !(c.isAlphanum || c == '_' || c == '.')
        let tail := (part.drop id.length).toString
        if boundaryOk && !id.isEmpty && [' ', ')', ']', ',', '\n', '\r', '`', ':'].contains (tail.toList.headD ' ') then
          acc ++ id ++ suffix ++ tail
        else acc ++ pat ++ part

private def lspAsciiPairs : Array (String × String) := #[
  ("_qed_s.", ""), ("_s0.", ""), ("_s1.", ""),
  ("Qed.Lang.QedVal.val ", ""), ("Lang.QedVal.val ", ""), ("Qed.Lang.QedVal ", ""),
  ("Qed.Field ", ""), ("Qed.Ensured ", ""),
  ("ℕ", "Nat"), ("ℤ", "Int"), (" ≤ ", " <= "), (" ≥ ", " >= "), (" ≠ ", " != "),
  (" ∧ ", " and "), (" ∨ ", " or "), (" → ", " -> "), (" ↔ ", " <-> "),
  ("≤", "<="), ("≥", ">="), ("≠", "!="), ("¬(", "not ("), ("¬", "not "), ("∀ ", "all "), ("∃ ", "any ")]

def cleanHoverText (s : String) : String :=
  let s1 := lspAsciiPairs.foldl (fun acc (a, b) => acc.replace a b) s
  rewriteUnaryTypeApp (rewriteUnaryTypeApp s1 "Array" "[]") "Option" "?"

private def cleanHoverContents (v : Qed.Json) : Qed.Json :=
  match v with
  | .str s => .str (cleanHoverText s)
  | .obj _ => match v.strAt? "value" with | some s => jSet v "value" (.str (cleanHoverText s)) | none => v
  | .arr xs => .arr (xs.map cleanHoverContents)
  | other => other

private def cleanPlainGoalResult (res : Qed.Json) : Qed.Json :=
  let r1 := match res.strAt? "rendered" with | some s => jSet res "rendered" (.str (cleanHoverText s)) | none => res
  let r2 := match r1.strAt? "goal" with | some s => jSet r1 "goal" (.str (cleanHoverText s)) | none => r1
  match r2.get? "goals" with
  | some (.arr gs) => jSet r2 "goals" (.arr (gs.map fun g => match g with | .str s => .str (cleanHoverText s) | x => x))
  | _ => r2

/-! ### Qed-Aware Completions, Formatting & Quick Fixes -/

private def mkCompItem (label detail : String) (kind : Nat) (insertText? : Option String := none) : Qed.Json :=
  let base := [("label", .str label), ("detail", .str detail), ("kind", jNat kind)]
  .obj (match insertText? with | some ins => base ++ [("insertText", .str ins)] | none => base)

private def isIdentCharSimple (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '-'

private def trailingWord (s : String) : String :=
  let rec go (acc : List Char) : List Char → String
    | [] => String.ofList acc
    | c :: rest => if isIdentCharSimple c then go (c :: acc) rest else String.ofList acc
  go [] s.toList.reverse

private def enclosingQedBlock (lines : Array String) (curLine curIndent : Nat) : String :=
  let rec go : Nat → String
    | 0 => ""
    | idx + 1 =>
        let raw := lines[idx]!
        let t := raw.cliTrim
        if t.isEmpty || t.startsWith "--" then go idx
        else
          let ind := raw.length - raw.trimAsciiStart.toString.length
          if ind < curIndent then
            match tokenizeCodeLine raw with
            | "private" :: kw :: _ | kw :: _ => takeIdentChars kw
            | [] => go idx
          else go idx
  go (min curLine lines.size)

private def collectLocalNames (lines : Array String) (kw : String) : List String :=
  lines.foldl (init := []) fun acc raw =>
    match tokenizeCodeLine raw with
    | "private" :: k :: nm :: _ | k :: nm :: _ =>
        if takeIdentChars k == kw then
          let clean := takeIdentChars nm
          if !clean.isEmpty && !acc.contains clean then acc ++ [clean] else acc
        else acc
    | _ => acc

private def stylePropItems : List (String × String) := [
  ("display", "CSS property"), ("flex-direction", "CSS property"), ("align-items", "CSS property"),
  ("justify-content", "CSS property"), ("gap", "CSS property"), ("padding", "CSS property"),
  ("margin", "CSS property"), ("max-width", "CSS property"), ("width", "CSS property"),
  ("height", "CSS property"), ("color", "CSS property"), ("background-color", "CSS property"),
  ("border", "CSS property"), ("border-radius", "CSS property"), ("font-size", "CSS property"),
  ("font-weight", "CSS property"), ("font-family", "CSS property"), ("line-height", "CSS property"),
  ("cursor", "CSS property"), ("text-decoration", "CSS property"), ("opacity", "CSS property"),
  ("box-shadow", "CSS property"), ("position", "CSS property"), ("grid-template-columns", "CSS property"),
  ("invariant contrast >= 4.5", "WCAG AA contrast proof"), ("@media", "responsive rule"),
  ("dark:", "dark theme block"), ("light:", "light theme block"), (":hover:", "hover state"),
  ("Ui.Theme.", "Qed.Ui design token")]

private def jsxTagItems : List (String × String) := [
  ("div", "HTML element"), ("span", "HTML element"), ("main", "HTML element"), ("section", "HTML element"),
  ("header", "HTML element"), ("nav", "HTML element"), ("footer", "HTML element"), ("button", "HTML element"),
  ("input", "HTML element"), ("form", "HTML element"), ("label", "HTML element"), ("ul", "HTML element"),
  ("li", "HTML element"), ("h1", "HTML element"), ("h2", "HTML element"), ("h3", "HTML element"),
  ("p", "HTML element"), ("a", "HTML element"), ("table", "HTML element"), ("Await", "Qed async view"),
  ("Ui.Card", "Qed.Ui component"), ("Ui.Button", "Qed.Ui component"), ("Ui.LinkButton", "Qed.Ui component"),
  ("Ui.Input", "Qed.Ui component"), ("Ui.Badge", "Qed.Ui component"), ("Ui.Alert", "Qed.Ui component"),
  ("Ui.EmptyState", "Qed.Ui component"), ("Ui.Spinner", "Qed.Ui component"), ("Ui.Modal", "Qed.Ui component"),
  ("Ui.Select", "Qed.Ui component"), ("Ui.Tabs", "Qed.Ui component")]

private def jsxAttrItems : List (String × String) := [
  ("style", "scoped style"), ("class", "CSS class"), ("onClick", "click handler"), ("onInput", "input handler"),
  ("onChange", "change handler"), ("onSubmit", "submit handler"), ("bind:value", "two-way state bind"),
  ("disabled", "disabled flag"), ("placeholder", "input placeholder"), ("testId", "view invariant testId"),
  ("key", "reconciliation key"), ("href", "typed route or Url"), ("aria-label", "accessibility label")]

private def topLevelKeywords : List (String × String) := [
  ("component", "verified UI component"), ("server", "verified native server"), ("database", "verified PostgreSQL database"),
  ("schema", "validated schema + codecs"), ("enum", "tagged union enum"), ("router", "typed URL router"),
  ("style", "scoped CSS style block"), ("tokens", "design token palette"), ("external", "typed external API client"),
  ("auth", "OIDC authentication block"), ("fullstack", "paired server + client app"), ("deploy", "deployment config"),
  ("fn", "pure Qed function"), ("invariant", "compile-time invariant"), ("const", "typed constant"),
  ("field", "refined field alias"), ("namespace", "module namespace"), ("import", "import module")]

private def memberKeywordsFor (blk : String) : List (String × String) :=
  match blk with
  | "component" => [
      ("state", "persistent component state"), ("ephemeral", "client-only state"), ("prop", "component input prop"),
      ("bind", "two-way bound prop"), ("collection", "keyed child collection"), ("session", "authenticated session"),
      ("route", "active route handler"), ("query", "read-only reactive RPC query"), ("subscribe", "WebSocket subscription"),
      ("action", "state transition action"), ("invariant", "state or view invariant"), ("example", "behavioral trace check"),
      ("rejects", "negative trace check"), ("view:", "JSX view template"), ("style", "component-scoped style")]
  | "server" | "service" => [
      ("state", "server state"), ("use", "bind database handle"), ("rpc", "Protobuf RPC handler"),
      ("get", "HTTP GET route"), ("post", "HTTP POST route"), ("put", "HTTP PUT route"), ("patch", "HTTP PATCH route"),
      ("delete", "HTTP DELETE route"), ("channel", "multiplexed WebSocket channel"), ("invariant", "server state invariant"),
      ("requires", "handler precondition"), ("ensures", "handler postcondition"), ("atomic:", "transactional state block"),
      ("origins:", "CORS origins"), ("csp", "Content-Security-Policy"), ("rateLimit:", "rate limit rules")]
  | "database" => [
      ("url", "PostgreSQL connection URL"), ("dev local", "auto-managed local Postgres 19"),
      ("table", "database table"), ("policy", "row-level security policy"), ("invariant", "column/transition invariant")]
  | _ => [
      ("requires", "precondition"), ("ensures", "postcondition"), ("invariant", "compile-time invariant"),
      ("prove:", "Lean tactic proof block"), ("atomic:", "transactional state block"), ("return", "return value")]

private def hasUnclosedOpenTag (pfx : String) : Bool :=
  let rec go (inStr : Bool) (inTag : Bool) : List Char → Bool
    | [] => inTag
    | '"' :: rest => go (!inStr) inTag rest
    | '\\' :: _ :: rest => if inStr then go inStr inTag rest else go inStr inTag rest
    | '<' :: c :: rest => if !inStr && c.isAlpha then go false true rest else go inStr inTag (c :: rest)
    | '>' :: rest => if !inStr then go false false rest else go inStr inTag rest
    | _ :: rest => go inStr inTag rest
  go false false pfx.toList

def qedCompletionsAt (src : String) (line col : Nat) : List Qed.Json :=
  let lines := (src.splitOn "\n").toArray
  let raw := lines.getD line ""
  let pfx := (raw.take col).toString
  let trimmed := pfx.trimAsciiStart.toString
  let ind := pfx.length - trimmed.length
  let blk := enclosingQedBlock lines line ind
  let w := trailingWord pfx
  let filterPrefix (xs : List (String × String)) (kind : Nat) (makeIns : String → Option String := fun _ => none) : List Qed.Json :=
    let wl := w.toLower
    xs.filterMap fun (lbl, det) =>
      if wl.isEmpty || lbl.toLower.startsWith wl then some (mkCompItem lbl det kind (makeIns lbl)) else none
  let beforeWord := (pfx.dropEnd w.length).toString
  let isDotVariant :=
    if w.startsWith "." then
      match beforeWord.toList.getLast? with
      | none => true
      | some c => !(c.isAlphanum || c == '_' || c == ')' || c == ']')
    else pfx.endsWith "." && match (pfx.dropEnd 1).toString.toList.getLast? with
      | none => true
      | some c => !(c.isAlphanum || c == '_' || c == ')' || c == ']')
  if isDotVariant then
    let stem := if w.startsWith "." then (w.drop 1).toString else ""
    let actions := collectLocalNames lines "action"
    let stdVariants := ["primary", "secondary", "ghost", "danger", "success", "warning", "info", "neutral",
      "sm", "md", "lg", "idle", "loading", "ok", "failed"]
    let allNames := (actions ++ stdVariants).foldl (init := []) fun acc nm => if acc.contains nm then acc else acc ++ [nm]
    let sl := stem.toLower
    allNames.filterMap fun nm =>
      if sl.isEmpty || nm.toLower.startsWith sl then some (mkCompItem nm "Qed variant" 20 (some nm)) else none
  else if blk == "style" || blk == "tokens" then
    filterPrefix stylePropItems 10
  else if beforeWord.endsWith "<" then
    let localComps := (collectLocalNames lines "component").map (·, "local component")
    filterPrefix (localComps ++ jsxTagItems) 7
  else if hasUnclosedOpenTag pfx && !pfx.contains '{' then
    filterPrefix jsxAttrItems 10
  else if !trimmed.contains ' ' && !trimmed.contains '(' && !trimmed.contains '.' then
    if ind == 0 then filterPrefix topLevelKeywords 14
    else filterPrefix (memberKeywordsFor blk) 14
  else []

private def mergeCompletions (leanRes : Qed.Json) (qedItems : List Qed.Json) : Qed.Json :=
  if qedItems.isEmpty then leanRes
  else
    let addMissing (existing : List Qed.Json) : List Qed.Json :=
      let seen : Std.HashSet String := existing.foldl (init := {}) fun s it =>
        match it.strAt? "label" with | some l => s.insert l | none => s
      existing ++ qedItems.filter fun it => match it.strAt? "label" with | some l => !seen.contains l | none => true
    match leanRes with
    | .arr xs => .arr (addMissing xs)
    | .obj _ => match leanRes.get? "items" with
        | some (.arr xs) => jSet leanRes "items" (.arr (addMissing xs))
        | _ => leanRes
    | .null => .arr qedItems
    | other => other

private def extractRootsHint? (msg : String) : Option String :=
  match msg.splitOn "add `roots = [" with
  | _ :: rest :: _ =>
      match rest.splitOn "]`" with
      | inner :: _ => some s!"roots = [{inner}]"
      | _ => none
  | _ => none

private def buildLakefileRootsAction (rootReal : String) (rootsLine : String) : IO (Option Qed.Json) := do
  let lfPath := FilePath.mk rootReal / "lakefile.toml"
  if !(← lfPath.pathExists) then return none
  let src ← IO.FS.readFile lfPath
  let lines := (src.splitOn "\n").toArray
  let mut inLib := false
  let mut hasQedSrc := false
  let mut insertAt? : Option (Nat × Bool) := none
  for (line, i) in lines.zipIdx do
    let t := stripTomlComment line
    if t.startsWith "[" then
      if inLib && hasQedSrc && insertAt?.isNone then insertAt? := some (i, false)
      inLib := t == "[[lean_lib]]"; hasQedSrc := false
    else if inLib then
      if (tomlStrVal? line "srcDir").any (fun v => v == ".qed/src" || v == ".qed/src/") then hasQedSrc := true
      else if t.startsWith "roots" && t.contains '=' then
        if hasQedSrc then insertAt? := some (i, true)
  if inLib && hasQedSrc && insertAt?.isNone then insertAt? := some (lines.size, false)
  let some (ln, isReplace) := insertAt? | return none
  let edit := if isReplace then
      .obj [("range", mkLspRange ln 0 ln lines[ln]!.length), ("newText", .str rootsLine)]
    else
      .obj [("range", mkLspRange ln 0 ln 0), ("newText", .str (rootsLine ++ "\n"))]
  let lfUri := pathToUri lfPath.toString
  return some <| .obj [
    ("title", .str s!"Add `{rootsLine}` to lakefile.toml"),
    ("kind", .str "quickfix"),
    ("edit", .obj [("changes", .obj [(lfUri, .arr [edit])])])]

private def extractFailingAction? (msg : String) : Option String :=
  match msg.splitOn "action `" with
  | _ :: rest :: _ =>
      match rest.splitOn "`" with
      | act :: _ => if act.isEmpty then none else some act
      | _ => none
  | _ => none

def qedCodeActionsFor (rootReal qedUri qedText : String) (diags : List Qed.Json) : IO (List Qed.Json) := do
  let lines := (qedText.splitOn "\n").toArray
  let mut actions : List Qed.Json := []
  let mut addedRoots := false
  let mut addedProveLines : Std.HashSet Nat := {}
  for d in diags do
    let msg := (d.strAt? "message").getD ""
    if !addedRoots then
      if let some rootsLine := extractRootsHint? msg then
        if let some act ← buildLakefileRootsAction rootReal rootsLine then
          actions := actions ++ [act]; addedRoots := true
    if msg.contains "Invariant `" || msg.contains "must satisfy:" || msg.contains "must prove:" then
      let startLn := (d.get? "range" >>= (·.get? "start") >>= (·.natAt? "line")).getD 0
      if startLn < lines.size && !addedProveLines.contains startLn then
        let lnTxt := lines[startLn]!
        let nextTxt := lines.getD (startLn + 1) ""
        if !lnTxt.contains "prove:" && !nextTxt.cliTrim.startsWith "prove:" then
          let ind := lnTxt.length - lnTxt.trimAsciiStart.toString.length
          let pInd := spaces (ind + 2)
          let tInd := spaces (ind + 4)
          let body := match extractFailingAction? msg with
            | some act => s!"case {act}: omega"
            | none => "omega"
          let edit := .obj [
            ("range", mkLspRange startLn lnTxt.length startLn lnTxt.length),
            ("newText", .str s!"\n{pInd}prove:\n{tInd}{body}")]
          actions := actions ++ [.obj [
            ("title", .str "Insert `prove:` tactic block"),
            ("kind", .str "quickfix"),
            ("edit", .obj [("changes", .obj [(qedUri, .arr [edit])])])]]
          addedProveLines := addedProveLines.insert startLn
  return actions

private def formatDocEdits (qedText : String) : Qed.Json :=
  let formatted := formatQedSource qedText
  if formatted == qedText then .arr []
  else
    let lines := (qedText.splitOn "\n").toArray
    let lastLn := if lines.size == 0 then 0 else lines.size - 1
    let lastCol := (lines.getD lastLn "").length
    .arr [.obj [("range", mkLspRange 0 0 lastLn lastCol), ("newText", .str formatted)]]

private def remapTextEdit (lm : QedLineMap) (te : Qed.Json) : Qed.Json :=
  match te.get? "range" with | some r => jSet te "range" (remapRange false lm r) | none => te

private def remapCompletionItem (lm : QedLineMap) (item : Qed.Json) : Qed.Json :=
  let i1 := match item.get? "textEdit" with | some te => jSet item "textEdit" (remapTextEdit lm te) | none => item
  match i1.get? "additionalTextEdits" with
  | some (.arr es) => jSet i1 "additionalTextEdits" (.arr (es.map (remapTextEdit lm)))
  | _ => i1

private def forceFullSyncCapabilities (msg : Qed.Json) : Qed.Json :=
  match msg.get? "result" with
  | some res =>
      let caps := (res.get? "capabilities").getD (.obj [])
      let syncObj := match caps.get? "textDocumentSync" with
        | some (.obj ms) => jSet (.obj ms) "change" (jNat 1)
        | _ => .obj [("openClose", .bool true), ("change", jNat 1), ("save", .bool true)]
      let c1 := jSet (jSet caps "textDocumentSync" syncObj) "documentSymbolProvider" (.bool true)
      let c2 := jSet (jSet c1 "documentFormattingProvider" (.bool true)) "codeActionProvider" (.bool true)
      jSet msg "result" (jSet res "capabilities" c2)
  | none => msg

private def withLeanDocUri (params : Qed.Json) (leanUri : String) : Qed.Json :=
  jSet params "textDocument" (jSet ((params.get? "textDocument").getD (.obj [])) "uri" (.str leanUri))

private def sendDirectResult (clientOutLock : Std.Mutex Unit) (clientOut : IO.FS.Stream)
    (msg : Qed.Json) (result : Qed.Json) : IO Unit := do
  let resp : Qed.Json := .obj [("jsonrpc", .str "2.0"), ("id", (msg.get? "id").getD .null), ("result", result)]
  writeLspFrame clientOutLock clientOut (Qed.Json.render resp)

private def handleClientMsg (stateM : Std.Mutex BridgeState) (clientOutLock : Std.Mutex Unit)
    (clientOut : IO.FS.Stream) (raw : String) : IO (Option String × Bool) := do
  let .ok msg := Qed.Json.parse raw | return (some raw, false)
  let method := (msg.strAt? "method").getD ""
  let isExit := method == "exit"
  let params := (msg.get? "params").getD (.obj [])
  let tdUri? := (params.get? "textDocument").bind (·.strAt? "uri")
  if let some idKey := jIdKey? msg then
    if method == "textDocument/documentSymbol" || method == "textDocument/formatting" || method == "textDocument/codeAction" then
      if let some qUri := tdUri? then
        let (rootReal, doc?) ← stateM.atomically do let s ← get; return (s.rootReal, s.byQedUri.get? qUri)
        if let some doc := doc? then
          let directRes ← match method with
            | "textDocument/documentSymbol" => pure (extractQedDocumentSymbols doc.qedText)
            | "textDocument/formatting" => pure (formatDocEdits doc.qedText)
            | _ =>
                let diags := match params.get? "context" with | some ctx => ctx.arrAt "diagnostics" | none => []
                .arr <$> qedCodeActionsFor rootReal qUri doc.qedText diags
          sendDirectResult clientOutLock clientOut msg directRes
          return (none, false)
    let pos? := (params.get? "position").bind fun p =>
      match p.natAt? "line", p.natAt? "character" with
      | some ln, some ch => some (ln, ch)
      | _, _ => none
    stateM.atomically do modify fun st => { st with pending := st.pending.insert idKey { method, qedUri? := tdUri?, pos? } }
  if method == "workspace/didChangeWatchedFiles" then
    let changes := params.arrAt "changes"
    let rootReal ← stateM.atomically do return (← get).rootReal
    if changes.any (fun c => (c.strAt? "uri").any (·.endsWith ".qed")) then
      try syncQedSources (FilePath.mk rootReal) catch _ => pure ()
    let remapped ← changes.mapM fun c => do
      match c.strAt? "uri" with
      | some u =>
          match ← qedUriToLeanTargetIO rootReal u with
          | some (lUri, _) => return jSet c "uri" (.str lUri)
          | none => return c
      | none => return c
    return (some (Qed.Json.render (jSet msg "params" (jSet params "changes" (.arr remapped)))), isExit)
  if method == "textDocument/didOpen" then
    let some td := params.get? "textDocument" | return (some raw, isExit)
    let some qUri := td.strAt? "uri" | return (some raw, isExit)
    let some text := td.strAt? "text" | return (some raw, isExit)
    let rootReal ← stateM.atomically do return (← get).rootReal
    let some (lUri, lPath) ← qedUriToLeanTargetIO rootReal qUri | return (some raw, isExit)
    let (leanSrc, lmap) := translateQedSource text
    if !(← writeStagedLspSource rootReal lPath leanSrc) then return (some raw, isExit)
    stateM.atomically do
      modify fun st =>
        { st with
          byQedUri := st.byQedUri.insert qUri { qedUri := qUri, leanUri := lUri, leanPath := lPath, qedText := text, lineMap := lmap },
          byLeanUri := st.byLeanUri.insert lUri qUri }
    let td' := jSet (jSet (jSet td "uri" (.str lUri)) "languageId" (.str "lean4")) "text" (.str leanSrc)
    return (some (Qed.Json.render (jSet msg "params" (jSet params "textDocument" td'))), isExit)
  else if method == "textDocument/didChange" then
    let some qUri := tdUri? | return (some raw, isExit)
    let some doc ← stateM.atomically (do return (← get).byQedUri.get? qUri) | return (some raw, isExit)
    let some newText := (params.arrAt "contentChanges").head?.bind (·.strAt? "text") | return (some raw, isExit)
    let (leanSrc, lmap) := translateQedSource newText
    stateM.atomically do modify fun st => { st with byQedUri := st.byQedUri.insert qUri { doc with qedText := newText, lineMap := lmap } }
    let p' := jSet (withLeanDocUri params doc.leanUri) "contentChanges" (.arr [.obj [("text", .str leanSrc)]])
    return (some (Qed.Json.render (jSet msg "params" p')), isExit)
  else if method == "textDocument/didSave" then
    let some qUri := tdUri? | return (some raw, isExit)
    let some doc ← stateM.atomically (do return (← get).byQedUri.get? qUri) | return (some raw, isExit)
    let rootReal ← stateM.atomically do return (← get).rootReal
    let (leanSrc, _) := translateQedSource doc.qedText
    discard <| writeStagedLspSource rootReal doc.leanPath leanSrc
    let p0 := withLeanDocUri params doc.leanUri
    let p' := match p0.get? "text" with | some _ => jSet p0 "text" (.str leanSrc) | none => p0
    return (some (Qed.Json.render (jSet msg "params" p')), isExit)
  else if method == "textDocument/didClose" then
    let some qUri := tdUri? | return (some raw, isExit)
    let doc? ← stateM.atomically do
      let st ← get
      match st.byQedUri.get? qUri with
      | some doc => set { st with byQedUri := st.byQedUri.erase qUri, byLeanUri := st.byLeanUri.erase doc.leanUri }; return some doc
      | none => return none
    let some doc := doc? | return (some raw, isExit)
    return (some (Qed.Json.render (jSet msg "params" (withLeanDocUri params doc.leanUri))), isExit)
  else if let some qUri := tdUri? then
    let some doc ← stateM.atomically (do return (← get).byQedUri.get? qUri) | return (some raw, isExit)
    let p1 := withLeanDocUri params doc.leanUri
    let p2 := match p1.get? "position" with | some pos => jSet p1 "position" (remapPos true doc.lineMap pos) | none => p1
    let p3 := match p2.get? "range" with | some rng => jSet p2 "range" (remapRange true doc.lineMap rng) | none => p2
    return (some (Qed.Json.render (jSet msg "params" p3)), isExit)
  else return (some raw, isExit)

private def handleServerMsg (stateM : Std.Mutex BridgeState) (raw : String) : IO String := do
  let .ok msg := Qed.Json.parse raw | return raw
  let method := (msg.strAt? "method").getD ""
  if method == "textDocument/publishDiagnostics" then
    let some params := msg.get? "params" | return raw
    let some lUri := params.strAt? "uri" | return raw
    let st ← stateM.atomically get
    let some (qUri, lm) ← lookupLineMapByLeanUri st lUri | return raw
    let remapped ← (params.arrAt "diagnostics").filterMapM fun d => do
      if (d.strAt? "message").any isNoisyPlumbingMsg then return none
      let d1 := match d.get? "range" with | some r => jSet d "range" (remapRange false lm r) | none => d
      let d1 := match d1.get? "fullRange" with | some r => jSet d1 "fullRange" (remapRange false lm r) | none => d1
      let d1 ← match d1.strAt? "message" with
        | some m => match ← unrootedQedHint? m with
            | some hint => pure (jSet d1 "message" (.str (m ++ "\n\n" ++ hint)))
            | none => pure d1
        | none => pure d1
      let d2 ← match d1.get? "relatedInformation" with
        | some (.arr ris) => do
            let ris' ← ris.mapM fun ri => do
              match ri.get? "location" with
              | some loc => return jSet ri "location" (← remapLocationLike st loc)
              | none => return ri
            return jSet d1 "relatedInformation" (.arr ris')
        | _ => pure d1
      return some d2
    return Qed.Json.render (jSet msg "params" (jSet (jSet params "uri" (.str qUri)) "diagnostics" (.arr remapped)))
  if let some idKey := jIdKey? msg then
    let (req?, st) ← stateM.atomically do
      let s ← get
      match s.pending.get? idKey with
      | some r => set { s with pending := s.pending.erase idKey }; return (some r, s)
      | none => return (none, s)
    let some req := req? | return raw
    if req.method == "initialize" then return Qed.Json.render (forceFullSyncCapabilities msg)
    let some res := msg.get? "result" | return raw
    let doc? := req.qedUri?.bind st.byQedUri.get?
    if req.method == "textDocument/completion" then
      let res1 := match doc?, res with
        | some doc, .arr items => .arr (items.map (remapCompletionItem doc.lineMap))
        | some doc, .obj _ => match res.get? "items" with
            | some (.arr items) => jSet res "items" (.arr (items.map (remapCompletionItem doc.lineMap)))
            | _ => res
        | _, other => other
      let qedExtra := match doc?, req.pos? with
        | some doc, some (ln, ch) => qedCompletionsAt doc.qedText ln ch
        | _, _ => []
      return Qed.Json.render (jSet msg "result" (mergeCompletions res1 qedExtra))
    if res matches .null then return raw
    let res' ← match req.method with
      | "textDocument/hover" =>
          let r1 := match doc?, res.get? "range" with
            | some doc, some rng => jSet res "range" (remapRange false doc.lineMap rng)
            | _, _ => res
          pure (match r1.get? "contents" with | some c => jSet r1 "contents" (cleanHoverContents c) | none => r1)
      | "$/lean/plainGoal" | "$/lean/plainTermGoal" =>
          pure (cleanPlainGoalResult res)
      | "textDocument/definition" | "textDocument/declaration" | "textDocument/typeDefinition" | "textDocument/references" =>
          remapLocResult st res
      | "textDocument/semanticTokens/full" | "textDocument/semanticTokens/range" =>
          match doc?, res.get? "data" with
          | some doc, some (.arr arr) => pure (jSet res "data" (.arr (remapSemanticTokensData doc.lineMap arr)))
          | _, _ => pure res
      | _ => pure res
    return Qed.Json.render (jSet msg "result" res')
  return raw

private partial def pumpClientToServer (stateM : Std.Mutex BridgeState) (clientIn srvOut clientOut : IO.FS.Stream)
    (srvLock clientLock : Std.Mutex Unit) : IO Unit := do
  match ← readLspFrame clientIn with
  | none => return ()
  | some raw =>
      let (outMsg?, isExit) ← handleClientMsg stateM clientLock clientOut raw
      if let some outMsg := outMsg? then writeLspFrame srvLock srvOut outMsg
      if isExit then return ()
      pumpClientToServer stateM clientIn srvOut clientOut srvLock clientLock

private partial def pumpServerToClient (stateM : Std.Mutex BridgeState) (srvIn clientOut : IO.FS.Stream)
    (clientLock : Std.Mutex Unit) : IO Unit := do
  match ← readLspFrame srvIn with
  | none => return ()
  | some raw =>
      writeLspFrame clientLock clientOut (← handleServerMsg stateM raw)
      pumpServerToClient stateM srvIn clientOut clientLock

@[noinline] private def runClientPump (stateM : Std.Mutex BridgeState) (clientIn : IO.FS.Stream)
    (srvStdin : IO.FS.Handle) (clientOut : IO.FS.Stream) (srvLock clientLock : Std.Mutex Unit) : IO Unit :=
  pumpClientToServer stateM clientIn (IO.FS.Stream.ofHandle srvStdin) clientOut srvLock clientLock

@[noinline] def cmdLsp : IO UInt32 := do
  if !(← ensureProjectSdkLink) then return 1
  syncQedSources
  let rootReal := (← realPath? ".").map FilePath.toString |>.getD "."
  let child0 ← IO.Process.spawn {
    cmd := "lake", args := #["serve"], env := ← withMimallocDefaults,
    stdin := .piped, stdout := .piped, stderr := .inherit }
  let (srvStdin, child) ← child0.takeStdin
  let clientIn ← IO.getStdin
  let clientOut ← IO.getStdout
  let stateM ← Std.Mutex.new { rootReal : BridgeState }
  let clientLock ← Std.Mutex.new ()
  let srvLock ← Std.Mutex.new ()
  let tSrv ← IO.asTask (prio := .dedicated) (pumpServerToClient stateM (IO.FS.Stream.ofHandle child.stdout) clientOut clientLock)
  try
    runClientPump stateM clientIn srvStdin clientOut srvLock clientLock
  finally
    discard <| IO.wait tSrv
  child.wait

end Qed.Cli.Lsp
end
