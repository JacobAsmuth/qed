module
prelude
public import Qed.Prelude
import Std.Data.HashSet.Basic

public section
open System (FilePath)

def String.cliTrim (s : String) : String := s.trimAscii.toString

namespace Qed.Cli

def qedVersion : String := "0.1.0"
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

private def scanHeaderPass (lines : Array String) : Bool × Nat × Bool × Array Nat :=
  let rec go (i depth : Nat) (seenFirst isMod : Bool) (lastImp : Option Nat) (hasQed : Bool) (rewritten : Array Nat) :
      Bool × Nat × Bool × Array Nat :=
    if h : i < lines.size then
      let raw := lines[i]
      let opens := (raw.splitOn "/-").length - 1
      let closes := (raw.splitOn "-/").length - 1
      if depth > 0 then go (i + 1) (depth + opens - closes) seenFirst isMod lastImp hasQed rewritten
      else
        let t := raw.cliTrim
        if t.isEmpty || t.startsWith "--" then go (i + 1) 0 seenFirst isMod lastImp hasQed rewritten
        else if t.startsWith "/-" && !t.startsWith "/--" && !t.startsWith "/-!" then
          go (i + 1) (opens - closes) seenFirst isMod lastImp hasQed rewritten
        else
          let toks := tokenizeCodeLine raw
          if !seenFirst && toks == ["module"] then (true, 0, true, #[])
          else match parseImportSpec toks with
            | some (isBare, _, _, ds) =>
                let qedHit := hasQed || ds.any fun d => let m := takeIdentChars d; m == "Qed" || m == "Qed.Client" || m == "Qed.Prelude"
                go (i + 1) 0 true isMod (some i) qedHit (if isBare then rewritten.push i else rewritten)
            | none => (isMod, lastImp.elim 0 (· + 1), hasQed, rewritten)
    else (isMod, lastImp.elim 0 (· + 1), hasQed, rewritten)
  go 0 0 false false none false #[]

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
  let (hasModule, bodyStart, hasQedImp, rewritten) := scanHeaderPass lines
  if hasModule then
    (src, { preLines := 0, openInsertAt := none, rewrittenImportLines := #[], totalQedLines := lines.size })
  else
    let (needsFull, hasOpen) := scanBodyPass lines bodyStart
    let pre : Array String :=
      if hasQedImp then #["module", "prelude"]
      else #["module", "prelude", if needsFull then "public import Qed" else "public import Qed.Client"]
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

def syncQedSources (root : FilePath := ".") : IO Unit := do
  let qedFiles ← collect root "qed" qedSkipDirs
  let usesSrcDir ← do
    if !qedFiles.isEmpty then pure true
    else
      let lf := root / "lakefile.toml"
      if ← lf.pathExists then pure ((← IO.FS.readFile lf).contains ".qed/src") else pure false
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
      expected := expected.insert leanRel
      let (translated, _) := translateQedSource (← IO.FS.readFile qf)
      safeWrite leanRel translated
  for lf in ← collect root "lean" qedSkipDirs do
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

end Qed.Cli
end
