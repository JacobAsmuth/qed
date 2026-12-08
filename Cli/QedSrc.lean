module
prelude
public import Qed.Prelude
import Std.Data.HashSet.Basic

public section
open System (FilePath)

def String.cliTrim (s : String) : String := s.trimAscii.toString

namespace Qed.Cli

def qedVersion : String := "0.2.1"
def qedSrcDir : FilePath := ".qed" / "src"

private def qedSkipDirs : List String :=
  [".lake", ".qed", "dist", ".git", "toolchains", "target", "scratch", "node_modules", "editors", "packages"]

def takeIdentChars (s : String) : String :=
  (s.takeWhile fun c => c.isAlphanum || c == '.' || c == '_' || c == '\'').toString

def tokenizeCodeLine (raw : String) : List String :=
  ((((raw.splitOn "--").headD raw).cliTrim).replace "\t" " ").splitOn " " |>.filter (!·.isEmpty)

@[noinline] partial def collect (dir : FilePath) (ext : String) (skipDirs : List String := []) : IO (Array FilePath) := do
  if !(← dir.pathExists) then return #[]
  (← try dir.readDir catch _ => pure #[]).foldlM (init := #[]) fun acc entry => do
    let p := entry.path
    let some md ← try some <$> p.symlinkMetadata catch _ => pure none | return acc
    if md.type == .symlink then return acc
    if md.type == .dir then
      if (p.fileName.getD "") ∉ skipDirs then return acc ++ (← collect p ext skipDirs) else return acc
    else if md.type == .file && p.extension == some ext then return acc.push p else return acc

def isSafeRelPath (rel : String) : Bool :=
  !rel.isEmpty && !rel.startsWith "/" && !rel.endsWith "/" && !rel.contains '\\' && !rel.contains '\x00' &&
  (rel.splitOn "/").all fun seg => !seg.isEmpty && seg != "." && seg != ".."

def writeIfChanged (path : FilePath) (content : String) : IO Bool := do
  if let some md ← try some <$> path.symlinkMetadata catch _ => pure none then
    if md.type == .symlink then throw (IO.userError s!"refusing to write through symlink `{path}`")
    if md.type == .file then if (← IO.FS.readFile path) == content then return false
  if let some parent := path.parent then IO.FS.createDirAll parent
  IO.FS.writeFile path content; return true

structure QedLineMap where
  preLines             : Nat := 0
  openInsertAt         : Option Nat := none
  rewrittenImportLines : Array Nat := #[]
  totalQedLines        : Nat := 0
deriving Repr, BEq, Inhabited

def QedLineMap.qedToLeanLine (m : QedLineMap) (qLine : Nat) : Nat :=
  let l := qLine + m.preLines
  match m.openInsertAt with
  | some k => if l >= k then l + 1 else l
  | none => l

def QedLineMap.leanToQedLine (m : QedLineMap) (lLine : Nat) : Nat :=
  let maxQ := if m.totalQedLines == 0 then 0 else m.totalQedLines - 1
  match m.openInsertAt with
  | some k =>
      if lLine == k then min (k - m.preLines) maxQ
      else min ((if lLine > k then lLine - 1 else lLine) - m.preLines) maxQ
  | none => min (lLine - m.preLines) maxQ

def QedLineMap.qedToLeanCol (m : QedLineMap) (qLine col : Nat) : Nat :=
  if m.rewrittenImportLines.contains qLine then col + 7 else col

def QedLineMap.leanToQedCol (m : QedLineMap) (lLine col : Nat) : Nat :=
  if lLine < m.preLines || m.openInsertAt == some lLine then col
  else if m.rewrittenImportLines.contains (m.leanToQedLine lLine) then col - 7
  else col

def parseImportSpec (toks : List String) : Option (Bool × Bool × Bool × List String) :=
  let dropAll : List String → List String | "all" :: r => r | r => r
  match toks with
  | "import" :: ds => some (true, false, false, dropAll ds)
  | "public" :: "import" :: ds => some (false, true, false, dropAll ds)
  | "private" :: "import" :: ds => some (false, false, false, dropAll ds)
  | "meta" :: "import" :: ds => some (false, false, true, dropAll ds)
  | "public" :: "meta" :: "import" :: ds => some (false, true, true, dropAll ds)
  | "private" :: "meta" :: "import" :: ds => some (false, false, true, dropAll ds)
  | _ => none

private def isFullQedKeyword (tok : String) : Bool :=
  ["server", "service", "database", "external", "auth", "fullstack", "deploy"].contains tok

private def rewriteBareImport (line : String) : String :=
  let trimmed := line.trimAsciiStart.toString
  let ws := (line.take (line.length - trimmed.length)).toString
  if trimmed.startsWith "import " || trimmed.startsWith "import\t" then ws ++ "public " ++ trimmed else line

private def scanHeaderPass (lines : Array String) : Bool × Nat × Bool × Bool × Array Nat :=
  let rec go (i depth : Nat) (seenFirst isMod : Bool) (lastImp : Option Nat) (hasQed hasUi : Bool) (rewritten : Array Nat) :
      Bool × Nat × Bool × Bool × Array Nat :=
    if h : i < lines.size then
      let raw := lines[i]
      let opens := (raw.splitOn "/-").length - 1
      let closes := (raw.splitOn "-/").length - 1
      if depth > 0 then go (i + 1) (depth + opens - closes) seenFirst isMod lastImp hasQed hasUi rewritten
      else
        let t := raw.cliTrim
        if t.isEmpty || t.startsWith "--" then go (i + 1) 0 seenFirst isMod lastImp hasQed hasUi rewritten
        else if t.startsWith "/-" && !t.startsWith "/--" && !t.startsWith "/-!" then
          go (i + 1) (opens - closes) seenFirst isMod lastImp hasQed hasUi rewritten
        else
          let toks := tokenizeCodeLine raw
          if !seenFirst && toks == ["module"] then (true, 0, true, true, #[])
          else match parseImportSpec toks with
            | some (isBare, _, _, ds) =>
                let qedHit := hasQed || ds.any fun d => let m := takeIdentChars d; m == "Qed" || m == "Qed.Client" || m == "Qed.Prelude"
                let uiHit := hasUi || ds.any fun d => let m := takeIdentChars d; m == "Qed.Ui" || m == "Qed.Prelude"
                go (i + 1) 0 true isMod (some i) qedHit uiHit (if isBare then rewritten.push i else rewritten)
            | none => (isMod, lastImp.elim 0 (· + 1), hasQed, hasUi, rewritten)
    else (isMod, lastImp.elim 0 (· + 1), hasQed, hasUi, rewritten)
  go 0 0 false false none false false #[]

private def scanBodyPass (lines : Array String) (startIdx : Nat) : Bool × Bool :=
  let rec go (i depth : Nat) (needsFull hasOpen : Bool) : Bool × Bool :=
    if h : i < lines.size then
      let raw := lines[i]
      let opens := (raw.splitOn "/-").length - 1
      let closes := (raw.splitOn "-/").length - 1
      if depth > 0 then go (i + 1) (depth + opens - closes) needsFull hasOpen
      else
        let t := raw.cliTrim
        if t.isEmpty || t.startsWith "--" then go (i + 1) 0 needsFull hasOpen
        else if t.startsWith "/-" then go (i + 1) (opens - closes) needsFull hasOpen
        else
          let atCol0 := !raw.startsWith " " && !raw.startsWith "\t"
          let toks := tokenizeCodeLine raw
          let full' := needsFull || (atCol0 && match toks with
            | k :: _ => isFullQedKeyword k || (k == "private" && match toks.drop 1 with | k2 :: _ => isFullQedKeyword k2 | [] => false)
            | [] => false)
          let open' := hasOpen || (atCol0 && match toks with | "open" :: rest => rest.any (takeIdentChars · == "Qed") | _ => false)
          go (i + 1) 0 full' open'
    else (needsFull, hasOpen)
  go startIdx 0 false false

def translateQedSource (src : String) : String × QedLineMap :=
  let lines := (src.splitOn "\n").toArray
  let (hasModule, bodyStart, hasQedImp, hasUiImp, rewritten) := scanHeaderPass lines
  if hasModule then
    (src, { preLines := 0, openInsertAt := none, rewrittenImportLines := #[], totalQedLines := lines.size })
  else
    let (needsFull, hasOpen) := scanBodyPass lines bodyStart
    let pre : Array String :=
      #["module", "prelude"] ++
      (if hasQedImp then #[] else #[if needsFull then "public import Qed" else "public import Qed.Client"]) ++
      (if hasUiImp then #[] else #["public import Qed.Ui"])
    let preLines := pre.size
    let headLines := (Array.range bodyStart).map fun idx =>
      let ln := lines[idx]!
      if rewritten.contains idx then rewriteBareImport ln else ln
    let (openLines, openAt) := if hasOpen then (#[], none) else (#["open Qed"], some (preLines + bodyStart))
    let outLines := pre ++ headLines ++ openLines ++ lines.extract bodyStart lines.size
    ("\n".intercalate outLines.toList,
      { preLines, openInsertAt := openAt, rewrittenImportLines := rewritten, totalQedLines := lines.size })

def relFromRoot (root p : FilePath) : String :=
  let rs := root.toString
  let pfx := if rs == "." then "./" else if rs.endsWith "/" then rs else rs ++ "/"
  let s := p.toString
  if s.startsWith pfx then (s.drop pfx.length).toString
  else if rs == "." && s.startsWith "./" then (s.drop 2).toString
  else s

def writeStagedRelFile (dstRoot : FilePath) (rel content : String) : IO (Except String Unit) := do
  if !isSafeRelPath rel then return .error s!"refusing unsafe relative source path `{rel}`"
  if let some md ← try some <$> dstRoot.symlinkMetadata catch _ => pure none then
    if md.type != .dir then return .error s!"refusing to stage into symlink or non-directory `{dstRoot}`"
  else
    IO.FS.createDirAll dstRoot
  let dstReal ← IO.FS.realPath dstRoot
  let dstPfx := if dstReal.toString.endsWith "/" then dstReal.toString else dstReal.toString ++ "/"
  let mut cur := dstRoot
  for seg in (rel.splitOn "/").dropLast do
    cur := cur / seg
    if let some md ← try some <$> cur.symlinkMetadata catch _ => pure none then
      if md.type != .dir then return .error s!"refusing to traverse symlink or non-directory `{cur}`"
    else
      IO.FS.createDir cur
    let curReal ← IO.FS.realPath cur
    if curReal != dstReal && !curReal.toString.startsWith dstPfx then
      return .error s!"refusing to traverse directory outside `{dstRoot}`: `{rel}`"
  discard <| writeIfChanged (dstRoot / rel) content
  return .ok ()

def stripTomlComment (s : String) : String :=
  let rec go (inDq inSq esc : Bool) (out : String) : List Char → String
    | [] => out
    | c :: rest =>
        if esc then go inDq inSq false (out.push c) rest
        else if inDq then go (c != '"') false (c == '\\') (out.push c) rest
        else if inSq then go false (c != '\'') false (out.push c) rest
        else if c == '#' then out
        else go (c == '"') (c == '\'') false (out.push c) rest
  (go false false false "" s.toList).cliTrim

def tomlStrVal? (line key : String) : Option String :=
  match (stripTomlComment line).splitOn "=" with
  | lhs :: rhs :: rest =>
      if lhs.cliTrim != key then none
      else
        let v := ("=".intercalate (rhs :: rest)).cliTrim
        if v.length >= 2 && ((v.startsWith "\"" && v.endsWith "\"") || (v.startsWith "'" && v.endsWith "'")) then
          some ((v.drop 1).dropEnd 1).toString
        else none
  | _ => none

def splitTomlBlocks (src : String) : List (List String) :=
  let finish (cur : List String) (acc : List (List String)) :=
    let b := (cur.dropWhile (·.cliTrim.isEmpty)).reverse
    if b.isEmpty then acc else b :: acc
  let rec go (cur : List String) (acc : List (List String)) : List String → List (List String)
    | [] => (finish cur acc).reverse
    | ln :: rest =>
        if (stripTomlComment ln).startsWith "[" then go [ln] (finish cur acc) rest
        else go (ln :: cur) acc rest
  go [] [] (src.splitOn "\n")

def parseIdentArrayAfter (joined sep : String) : Array String :=
  match joined.splitOn sep with
  | _ :: rest :: _ =>
      (((rest.splitOn "]").headD "").splitOn ",").foldl (init := #[]) fun acc raw =>
        let t := raw.cliTrim
        let t' := if t.startsWith "\"" || t.startsWith "'" || t.startsWith "`" then (t.drop 1).toString else t
        let m := takeIdentChars t'
        if m.isEmpty then acc else acc.push m
  | _ => #[]

def stripSrcExt? (rel : String) : Option String :=
  if rel.endsWith ".lean" then some (rel.dropEnd 5).toString
  else if rel.endsWith ".qed" then some (rel.dropEnd 4).toString
  else none

def stagedLeanRoots? (lakeTomlSrc : String) : Option (Array String) :=
  let hasQedSrcDir (blk : List String) : Bool :=
    blk.any fun l => (tomlStrVal? l "srcDir").any fun v => v == ".qed/src" || v == ".qed/src/"
  let blocks := splitTomlBlocks lakeTomlSrc
  let hasTopSrcDir := blocks.any fun blk =>
    !blk.head?.any (fun l => (stripTomlComment l).startsWith "[") && hasQedSrcDir blk
  if hasTopSrcDir then none
  else
    let roots := blocks.foldl (init := #[]) fun acc blk =>
      let hdr := blk.head?.map stripTomlComment |>.getD ""
      if (hdr != "[[lean_lib]]" && hdr != "[[lean_exe]]") || !hasQedSrcDir blk then acc
      else
        let joined := " ".intercalate ((blk.drop 1).map stripTomlComment)
        let explicit := parseIdentArrayAfter joined "roots = ["
        let globs := (parseIdentArrayAfter joined "globs = [").map fun g =>
          if g.endsWith "." then (g.dropEnd 1).toString else g
        let base :=
          if !explicit.isEmpty then explicit
          else
            let r? := if hdr == "[[lean_exe]]" then
                (blk.findSome? (tomlStrVal? · "root")).orElse fun _ => blk.findSome? (tomlStrVal? · "name")
              else blk.findSome? (tomlStrVal? · "name")
            r?.elim #[] (#[·])
        (base ++ globs).foldl (init := acc) fun a r => if r.isEmpty || a.contains r then a else a.push r
    if roots.isEmpty then none else some roots

def syncQedSources (root : FilePath := ".") : IO Unit := do
  let qedFiles ← collect root "qed" qedSkipDirs
  let lf := root / "lakefile.toml"
  let lakeToml? ← if ← lf.pathExists then some <$> IO.FS.readFile lf else pure none
  let usesSrcDir := !qedFiles.isEmpty || lakeToml?.any (·.contains ".qed/src")
  if !usesSrcDir then return ()
  let dstRoot := root / qedSrcDir
  let safeWrite (rel content : String) : IO Unit := do
    match ← writeStagedRelFile dstRoot rel content with
    | .ok () => pure ()
    | .error e => throw (IO.userError e)
  let mut expected : Std.HashSet String := {}
  for qf in qedFiles do
    let rel := relFromRoot root qf
    if rel.endsWith ".qed" then
      let leanRel := (rel.dropEnd 4).toString ++ ".lean"
      if ← (root / FilePath.mk leanRel).pathExists then
        throw (IO.userError s!"conflicting source files `{rel}` and `{leanRel}` (both map to the same module); remove one")
      expected := expected.insert leanRel
      let (translated, _) := translateQedSource (← IO.FS.readFile qf)
      safeWrite leanRel translated
  let leanFiles : Array FilePath ← match lakeToml?.bind stagedLeanRoots? with
    | none => collect root "lean" qedSkipDirs
    | some roots =>
        roots.foldlM (init := #[]) fun acc r => do
          let rPath := r.replace "." "/"
          let single := root / FilePath.mk (rPath ++ ".lean")
          let acc1 ← match ← try some <$> single.symlinkMetadata catch _ => pure none with
            | some md => pure (if md.type == .file then acc.push single else acc)
            | none => pure acc
          return acc1 ++ (← collect (root / rPath) "lean" qedSkipDirs)
  for lf in leanFiles do
    let rel := relFromRoot root lf
    if rel != "lakefile.lean" && !expected.contains rel then
      expected := expected.insert rel
      safeWrite rel (← IO.FS.readFile lf)
  for ef in ← collect dstRoot "lean" [] do
    if !expected.contains (relFromRoot dstRoot ef) then
      try IO.FS.removeFile ef catch _ => pure ()

def stagedLeanToQedCandidate? (path : String) : Option (String × String) :=
  let marker := ".qed/src/"
  if !path.endsWith ".lean" then none
  else match path.splitOn marker with
    | pfx :: rest :: more =>
        let stem := ((marker.intercalate (rest :: more)).dropEnd 5).toString
        some (pfx ++ stem ++ ".qed", pfx ++ stem ++ ".lean")
    | _ => none

def remapLeanDiagPath (path : String) (ln col : Nat) : IO (String × Nat × Nat) := do
  match stagedLeanToQedCandidate? path with
  | none => return (path, ln, col)
  | some (qedCand, leanCand) =>
      if ← (FilePath.mk qedCand).pathExists then
        let (_, lmap) := translateQedSource (← IO.FS.readFile (FilePath.mk qedCand))
        let ln0 := if ln == 0 then 0 else ln - 1
        return (qedCand, lmap.leanToQedLine ln0 + 1, lmap.leanToQedCol ln0 col)
      else if ← (FilePath.mk leanCand).pathExists then return (leanCand, ln, col)
      else return (path, ln, col)

def collectQedFiles (root : FilePath := ".") : IO (Array FilePath) :=
  collect root "qed" qedSkipDirs

/-! ### `.qed` Source Formatter (`qed fmt` & LSP `textDocument/formatting`) -/

private def measureLeadingIndent (line : String) : Nat × String :=
  let rec go (cols : Nat) : List Char → Nat × String
    | ' ' :: rest => go (cols + 1) rest
    | '\t' :: rest => go (cols + 4) rest
    | rest => (cols, String.ofList rest)
  go 0 line.toList

private def trimRightWs (s : String) : String :=
  s.trimAsciiEnd.toString

private def splitLineComment (s : String) : String × String :=
  let rec go (inStr esc inChar : Bool) (acc : List Char) : List Char → String × String
    | [] => (String.ofList acc.reverse, "")
    | c :: rest =>
        if inStr then
          go (if esc then true else c != '"') (if esc then false else c == '\\') false (c :: acc) rest
        else if inChar then
          go false (if esc then false else c == '\\') (if esc then true else c != '\'') (c :: acc) rest
        else if c == '"' then
          go true false false (c :: acc) rest
        else if c == '\'' && match rest with | '\\' :: _ => true | _ :: '\'' :: _ => true | _ => false then
          go false false true (c :: acc) rest
        else if c == '-' && rest.head? == some '-' then
          (String.ofList acc.reverse, String.ofList (c :: rest))
        else
          go false false false (c :: acc) rest
  go false false false [] s.toList

private def isCssPropIdent (s : String) : Bool :=
  match s.toList with
  | c :: rest => ('a' ≤ c && c ≤ 'z') && rest.all fun ch => ('a' ≤ ch && ch ≤ 'z') || ('0' ≤ ch && ch ≤ '9') || ch == '-'
  | [] => false

private def stripTrailingSpacesBeforeColon (code : String) : String :=
  let t := trimRightWs code
  if !t.endsWith ":" then t
  else
    let before := trimRightWs (t.dropEnd 1).toString
    if before.isEmpty || before.endsWith ":" || before.endsWith "=" then t
    else before ++ ":"

private def formatStyleCodeLine (trimmed : String) : String :=
  let (rawCode, cmt) := splitLineComment trimmed
  let code := trimRightWs rawCode
  let formatted :=
    if code.isEmpty || code.startsWith "@" || code.startsWith ":" || code.startsWith "invariant " ||
       code.startsWith "dark:" || code.startsWith "light:" || code.startsWith "reset:" ||
       code.startsWith "from:" || code.startsWith "to:" then
      stripTrailingSpacesBeforeColon code
    else
      match code.splitOn ":" with
      | lhs :: rhs :: rest =>
          let prop := lhs.cliTrim
          let val := (":".intercalate (rhs :: rest)).cliTrim
          if isCssPropIdent prop && !val.isEmpty then s!"{prop}: {val}"
          else stripTrailingSpacesBeforeColon code
      | _ => code
  if cmt.isEmpty then formatted
  else if formatted.isEmpty then trimRightWs cmt
  else formatted ++ " " ++ trimRightWs cmt

private def dropLeadingSpaces : List Char → List Char
  | [] => []
  | c :: r => if c == ' ' || c == '\t' then dropLeadingSpaces r else c :: r

private theorem dropLeadingSpaces_length_le : ∀ xs, (dropLeadingSpaces xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | c :: r => by
      dsimp only [dropLeadingSpaces]
      split
      · exact Nat.le_trans (dropLeadingSpaces_length_le r) (Nat.le_succ _)
      · exact Nat.le_refl _

private def dropTrailingSpacesRev : List Char → List Char
  | ' ' :: r | '\t' :: r => dropTrailingSpacesRev r
  | xs => xs

private def formatInlineCode (code : String) : String :=
  let rec go (inStr esc inChar : Bool) (out : List Char) (xs : List Char) : String :=
    match xs with
    | [] => String.ofList out.reverse
    | c :: rest =>
        if inStr then
          go (if esc then true else c != '"') (if esc then false else c == '\\') false (c :: out) rest
        else if inChar then
          go false (if esc then false else c == '\\') (if esc then true else c != '\'') (c :: out) rest
        else if c == '"' then
          go true false false (c :: out) rest
        else if c == '\'' && match rest with | '\\' :: _ => true | _ :: '\'' :: _ => true | _ => false then
          go false false true (c :: out) rest
        else if c == ',' then
          let out1 := ',' :: dropTrailingSpacesRev out
          let rest' := dropLeadingSpaces rest
          let out2 := match rest' with
            | [] => out1
            | nxt :: _ => if nxt == ')' || nxt == ']' || nxt == '}' || nxt == ',' || nxt == ':' then out1 else ' ' :: out1
          go false false false out2 rest'
        else if c == '-' && rest.head? == some '>' then
          let out0 := dropTrailingSpacesRev out
          let out1 := match out0 with
            | [] => out0
            | prev :: _ => if prev == '(' || prev == '[' then out0 else ' ' :: out0
          let rest' := dropLeadingSpaces (rest.drop 1)
          let out2 := '>' :: '-' :: out1
          let out3 := if rest'.isEmpty then out2 else ' ' :: out2
          go false false false out3 rest'
        else if c == '(' || c == '[' then
          let rest' := dropLeadingSpaces rest
          go false false false (c :: out) rest'
        else if c == ')' || c == ']' then
          let out1 := if out.isEmpty then out else dropTrailingSpacesRev out
          go false false false (c :: out1) rest
        else
          go false false false (c :: out) rest
    termination_by xs.length
    decreasing_by
      all_goals
        have h1 := dropLeadingSpaces_length_le rest
        have h2 := dropLeadingSpaces_length_le (rest.drop 1)
        simp only [List.length_cons, List.length_drop] at *
        omega
  stripTrailingSpacesBeforeColon (go false false false [] code.toList)

private def formatQedCodeLine (trimmed : String) : String :=
  let (rawCode, cmt) := splitLineComment trimmed
  let code := trimRightWs rawCode
  let gapLen := rawCode.length - code.length
  let formatted := formatInlineCode code
  if cmt.isEmpty then formatted
  else if formatted.isEmpty then trimRightWs cmt
  else formatted ++ String.ofList (List.replicate (max 1 gapLen) ' ') ++ trimRightWs cmt

private def scanLineDelims (code : String) (initDepth : Int) (initInTag : Bool) : Int × Bool × Bool :=
  let rec go (inStr esc inChar inTag seenCloseTag : Bool) (depth : Int) (xs : List Char) : Int × Bool × Bool :=
    match xs with
    | [] => (depth, inTag, seenCloseTag)
    | c :: rest =>
        if inStr then
          go (if esc then true else c != '"') (if esc then false else c == '\\') false inTag seenCloseTag depth rest
        else if inChar then
          go false (if esc then false else c == '\\') (if esc then true else c != '\'') inTag seenCloseTag depth rest
        else if c == '"' then
          go true false false inTag seenCloseTag depth rest
        else if c == '\'' && match rest with | '\\' :: _ => true | _ :: '\'' :: _ => true | _ => false then
          go false false true inTag seenCloseTag depth rest
        else if c == '(' || c == '[' || c == '{' then
          go false false false inTag seenCloseTag (depth + 1) rest
        else if c == ')' || c == ']' || c == '}' then
          go false false false inTag seenCloseTag (if depth > 0 then depth - 1 else 0) rest
        else if depth == 0 && c == '<' then
          match rest.head? with
          | some '/' => go false false false false true depth rest
          | some nxt =>
              if nxt.isAlpha then go false false false true false depth rest
              else go false false false inTag seenCloseTag depth rest
          | none => go false false false inTag seenCloseTag depth rest
        else if depth == 0 && inTag && c == '/' && rest.head? == some '>' then
          go false false false false true depth (rest.drop 1)
        else if depth == 0 && inTag && c == '>' then
          go false false false false false depth rest
        else
          go false false false inTag seenCloseTag depth rest
    termination_by xs.length
    decreasing_by all_goals (simp only [List.length_cons, List.length_drop]; omega)
  go false false false initInTag false initDepth code.toList

private def popIndentStack (stk : Array (Nat × Nat)) (orig : Nat) : Array (Nat × Nat) :=
  let rec go (s : Array (Nat × Nat)) : Array (Nat × Nat) :=
    if _h : s.size > 1 then
      if s.back!.1 > orig then go s.pop else s
    else s
    termination_by s.size
    decreasing_by simp only [Array.size_pop]; omega
  go stk

private def isBlockHeaderStart (toks : List String) (kw : String) : Bool :=
  match toks with
  | k :: _ => takeIdentChars k == kw
  | [] => false

private def isJsxMarkupLine (trimmed : String) (inView : Bool) (inTag : Bool) : Bool :=
  trimmed.startsWith "<" || inTag ||
    (inView && !trimmed.startsWith "{" && !trimmed.startsWith "--" && !trimmed.startsWith "case " &&
      !trimmed.startsWith "else" && !trimmed.startsWith "elif " && !trimmed.startsWith "if " &&
      !trimmed.startsWith "match " && !trimmed.startsWith "for ")

def formatQedSource (src : String) : String :=
  let normalized := (src.replace "\r\n" "\n").replace "\r" "\n"
  let lines := (normalized.splitOn "\n").toArray
  let rec go (i blockDepth : Nat) (inStyle inProve inView : Option Nat)
      (stk : Array (Nat × Nat)) (delimD : Int) (inTag prevColon prevJsxOpen prevBlank : Bool)
      (out : Array String) : Array String :=
    if h : i < lines.size then
      let raw := lines[i]
      if blockDepth > 0 then
        let opens := (raw.splitOn "/-").length - 1
        let closes := (raw.splitOn "-/").length - 1
        go (i + 1) (blockDepth + opens - closes) inStyle inProve inView stk delimD inTag prevColon prevJsxOpen false (out.push (trimRightWs raw))
      else
        let (orig, rest) := measureLeadingIndent raw
        let trimmed := trimRightWs rest
        if trimmed.isEmpty then
          if out.isEmpty || prevBlank then
            go (i + 1) 0 inStyle inProve inView stk delimD inTag prevColon prevJsxOpen true out
          else
            go (i + 1) 0 inStyle inProve inView stk delimD inTag prevColon prevJsxOpen true (out.push "")
        else if trimmed.startsWith "/-" then
          let opens := (trimmed.splitOn "/-").length - 1
          let closes := (trimmed.splitOn "-/").length - 1
          let stk1 := popIndentStack stk orig
          let top := stk1.back!
          let tgt := if orig > top.1 then top.2 + 2 else top.2
          let lineOut := String.ofList (List.replicate tgt ' ') ++ trimmed
          go (i + 1) (opens - closes) inStyle inProve inView stk delimD inTag prevColon prevJsxOpen false (out.push lineOut)
        else if trimmed.startsWith "--" then
          let stk1 := popIndentStack stk orig
          let top := stk1.back!
          let tgt := if orig > top.1 then top.2 + 2 else top.2
          let lineOut := String.ofList (List.replicate tgt ' ') ++ trimmed
          go (i + 1) 0 inStyle inProve inView stk delimD inTag prevColon prevJsxOpen false (out.push lineOut)
        else
          let stk1 := popIndentStack stk orig
          let top := stk1.back!
          let (tgt, stk2) :=
            if orig == top.1 then (top.2, stk1)
            else if orig > top.1 then
              let nextTgt :=
                if prevColon || prevJsxOpen then top.2 + 2
                else if inTag || delimD > 0 then top.2 + (orig - top.1)
                else top.2 + 2
              (nextTgt, stk1.push (orig, nextTgt))
            else (top.2, stk1)
          let dropScope (s? : Option Nat) : Option Nat := s?.bind fun b => if tgt <= b then none else some b
          let inStyle' := dropScope inStyle
          let inProve' := dropScope inProve
          let inView' := dropScope inView
          let (rawCode, _) := splitLineComment trimmed
          let codeTrim := trimRightWs rawCode
          let toks := tokenizeCodeLine trimmed
          let isStyleLine := inStyle'.isSome
          let isProveLine := inProve'.isSome
          let isJsxLine := isJsxMarkupLine trimmed inView'.isSome inTag
          let body :=
            if isProveLine then trimmed
            else if isStyleLine then formatStyleCodeLine trimmed
            else if isJsxLine then trimmed
            else formatQedCodeLine trimmed
          let (delimD', inTag', closedTag) :=
            if isStyleLine || isProveLine then (0, false, false)
            else scanLineDelims codeTrim delimD inTag
          let endsColon := !isProveLine && (stripTrailingSpacesBeforeColon codeTrim).endsWith ":"
          let endsJsxOpen := !isStyleLine && !isProveLine && !inTag' && !closedTag &&
            codeTrim.endsWith ">" && !codeTrim.endsWith "/>" && (codeTrim.startsWith "<" || inTag)
          let nextStyle :=
            if inStyle'.isSome then inStyle'
            else if endsColon && (isBlockHeaderStart toks "style" || isBlockHeaderStart toks "tokens") then some tgt
            else none
          let nextProve :=
            if inProve'.isSome then inProve'
            else if endsColon && isBlockHeaderStart toks "prove" then some tgt
            else none
          let nextView :=
            if inView'.isSome then inView'
            else if endsColon && isBlockHeaderStart toks "view" then some tgt
            else none
          let lineOut := String.ofList (List.replicate tgt ' ') ++ body
          go (i + 1) 0 nextStyle nextProve nextView stk2 delimD' inTag' endsColon endsJsxOpen false (out.push lineOut)
    else
      let rec dropEndBlanks (a : Array String) : Array String :=
        if _h : a.size > 0 then
          if a.back!.isEmpty then dropEndBlanks a.pop else a
        else a
        termination_by a.size
        decreasing_by simp only [Array.size_pop]; omega
      dropEndBlanks out
  let outLines := go 0 0 none none none #[(0, 0)] 0 false false false false #[]
  if outLines.isEmpty then "" else "\n".intercalate outLines.toList ++ "\n"

end Qed.Cli
end
