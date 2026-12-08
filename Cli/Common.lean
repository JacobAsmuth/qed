module
prelude
public import Std.Data.HashMap.Basic
public import Qed.Json.Basic
public import Cli.QedSrc
public import Init.Data.Array.QSort
public import Init.System.Platform
import Qed.Server.Prim

public section
open System (FilePath)

namespace Qed.Cli

def devDir : FilePath := ".qed" / "dev"
def distDir : FilePath := "dist"
def devPort : String := "8000"
def axiomsManifest : FilePath := "scripts" / "axioms.lean"

def env (k : String) : IO (Option String) := IO.getEnv k
def nonEmptyEnv (k : String) : IO (Option String) := do return (← env k).bind fun s => let t := s.cliTrim; if t.isEmpty then none else some t
def optOrEnv (o : Option String) (k : String) : IO (Option String) := o.elim (nonEmptyEnv k) (pure ∘ some)
private def homeDir? : IO (Option FilePath) := do return (← nonEmptyEnv "HOME").map FilePath.mk
def qedCacheHome? : IO (Option FilePath) := do
  if let some d ← nonEmptyEnv "QED_CACHE_DIR" then return some (FilePath.mk d)
  return (← homeDir?).map (· / ".qed")
def cachedSdkDir? : IO (Option FilePath) := do return (← qedCacheHome?).map (· / "sdk" / qedVersion)
def isInRepo : IO Bool := do
  if ← (FilePath.mk "Qed" / "Server" / "Native.lean").pathExists then (FilePath.mk "Examples").pathExists else pure false
def frameworkHome : IO FilePath := do
  if let some h ← nonEmptyEnv "QED_HOME" then return FilePath.mk h
  if ← isInRepo then return FilePath.mk "."
  if let some sdk ← cachedSdkDir? then
    if ← (sdk / "lakefile.toml").pathExists then return sdk
  if let some qh ← qedCacheHome? then
    let legacy := qh / "qed"
    if ← (legacy / "lakefile.toml").pathExists then return legacy
  return FilePath.mk "."
def runtimeFile (name : String) : IO FilePath := return (← frameworkHome) / "runtime" / name
def resolveModLeanPath (mod : String) : IO FilePath := do
  let rel := (mod.replace "." "/") ++ ".lean"
  let staged := qedSrcDir / rel
  if ← staged.pathExists then return staged
  return FilePath.mk rel
def modOleanPath (mod : String) : FilePath := FilePath.mk ".lake" / "build" / "lib" / "lean" / ((mod.replace "." "/") ++ ".olean")
def dirPrefix (realDir : FilePath) : String := let s := realDir.toString; if s.endsWith "/" then s else s ++ "/"
def realPath? (p : FilePath) : IO (Option FilePath) := try some <$> IO.FS.realPath p catch _ => pure none
def realCwdStr : IO String := do match ← realPath? "." with | some r => pure r.toString | none => (·.toString) <$> IO.currentDir
def symlinkMetadata? (p : FilePath) : IO (Option IO.FS.Metadata) := try some <$> p.symlinkMetadata catch _ => pure none
def symlinkType? (p : FilePath) : IO (Option IO.FS.FileType) := return (← symlinkMetadata? p).map (·.type)
def removeIfExists (p : FilePath) : IO Unit := do if ← p.pathExists then try IO.FS.removeFile p catch _ => pure ()
@[inline] def andB [Monad m] (a : Bool) (b : m Bool) : m Bool := if a then b else pure false
@[inline] def orB [Monad m] (a : Bool) (b : m Bool) : m Bool := if a then pure true else b
def waitAllOk (tasks : List (Task (Except IO.Error Bool))) : IO Bool :=
  tasks.foldlM (init := true) fun ok t => return ((← IO.wait t).toOption.getD false) && ok

private def hex64 (v : UInt64) : String :=
  let hex : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  String.ofList <| (List.range 16).map fun i => hex[((v >>> UInt64.ofNat ((15 - i) * 4)) &&& 0xF).toNat]!

def shortContentHash (bytes : ByteArray) : String :=
  let h : UInt64 := bytes.data.foldl (init := 14695981039346656037) fun acc b => (acc ^^^ b.toUInt64) * 1099511628211
  ((hex64 h).drop 4).toString

def fileHash? (p : FilePath) : IO (Option String) := do
  if !(← p.pathExists) then return none else try return some (shortContentHash (← IO.FS.readBinFile p)) catch _ => return none

def writeBytesInsideDir (realOutDir : FilePath) (fileName : String) (bytes : ByteArray) : IO (Except String FilePath) := do
  let dst := realOutDir / fileName
  if let some ty ← symlinkType? dst then
    if ty != .file then return .error s!"refusing to overwrite symlink or non-regular file `{dst}`"
    let dstReal ← try IO.FS.realPath dst catch e => return .error s!"failed to canonicalize `{dst}`: {e}"
    if !dstReal.toString.startsWith (dirPrefix realOutDir) then return .error s!"refusing to write `{dst}` resolving outside `{realOutDir}`"
  IO.FS.writeBinFile dst bytes; return .ok dst

def writeFileInsideDir (realOutDir : FilePath) (fileName content : String) : IO (Except String FilePath) :=
  writeBytesInsideDir realOutDir fileName content.toUTF8

def redactArg (s : String) : String := match s.splitOn "=" with | k :: _ :: _ => s!"{k}=<redacted>" | _ => s

inductive CliFlagSpec (σ : Type) where
  | bool (names : List String) (update : σ → σ) | val (names : List String) (update : σ → String → Except String σ) | passThroughVal (names : List String)

def CliFlagSpec.valOk {σ : Type} (names : List String) (f : σ → String → σ) : CliFlagSpec σ := .val names fun s v => .ok (f s v)

structure CliParseConfig (σ : Type) where
  flags      : List (CliFlagSpec σ)
  allowEq    : Bool := true
  allowPos   : Bool := true
  passDash   : Bool := false
  unknownErr : String → String
  missingErr : String → String := fun f => s!"missing value for `{f}`"

@[noinline, nospecialize] def CliParseConfig.forCmd {σ : Type} (cmdName : String) (flags : List (CliFlagSpec σ)) (allowPos : Bool) : CliParseConfig σ :=
  { flags, allowEq := true, allowPos,
    unknownErr := fun f => s!"unknown `{cmdName}` flag: `{redactArg f}`",
    missingErr := fun f => s!"missing argument for `{cmdName}` flag: `{redactArg f}`" }

@[noinline, nospecialize] def parseCliFlags {σ : Type} (cfg : CliParseConfig σ) (init : σ) (args : List String) : Except String (σ × List String) :=
  let findBool (a : String) := cfg.flags.findSome? fun | .bool ns u => if ns.contains a then some u else none | _ => none
  let findVal (a : String) := cfg.flags.findSome? fun | .val ns u => if ns.contains a then some u else none | _ => none
  let findValEq (a : String) := if !cfg.allowEq then none else cfg.flags.findSome? fun
    | .val ns u => ns.findSome? fun nm => let pfx := nm ++ "="; if a.startsWith pfx then some (u, (a.drop pfx.length).toString) else none
    | _ => none
  let isPassVal (a : String) := cfg.flags.any fun | .passThroughVal ns => ns.contains a | _ => false
  let rec go (st : σ) (pos : List String) : List String → Except String (σ × List String)
    | [] => .ok (st, pos.reverse)
    | a :: rest =>
        if let some u := findBool a then go (u st) pos rest
        else if let some u := findVal a then match rest with | v :: r => u st v >>= fun st' => go st' pos r | [] => .error (cfg.missingErr a)
        else if let some (u, v) := findValEq a then u st v >>= fun st' => go st' pos rest
        else if isPassVal a then match rest with | v :: r => go st (v :: a :: pos) r | [] => go st (a :: pos) []
        else if !cfg.allowPos || (!cfg.passDash && a.startsWith "-") then .error (cfg.unknownErr a)
        else go st (a :: pos) rest
  go init [] args

private def firstExistingMod : List (FilePath × String) → IO String
  | [] => pure "App"
  | (p, m) :: rest => do if ← p.pathExists then pure m else firstExistingMod rest

def webRoot : IO String :=
  firstExistingMod [
    (FilePath.mk "Web.qed", "Web"), (FilePath.mk "Web.lean", "Web"),
    (FilePath.mk "App.qed", "App"), (FilePath.mk "App.lean", "App"),
    (FilePath.mk "Examples" / "Counter.qed", "Examples.Counter"),
    (FilePath.mk "Examples" / "Counter.lean", "Examples.Counter")]

def jsRoot : IO String := webRoot
def readTrimmed? (p : FilePath) : IO (Option String) := do if !(← p.pathExists) then return none else return some (← IO.FS.readFile p).cliTrim
def nonEmptyLines (s : String) : List String := (s.splitOn "\n").map String.cliTrim |>.filter (!·.isEmpty)
def splitWords (s : String) : List String := ((s.replace "\n" " ").splitOn " ").filter (!·.isEmpty)
def parsePort (s : String) (default : Nat := 8000) : UInt16 := (s.toNat?.getD default).toUInt16

def parseLeanImports (src : String) : Array String :=
  (src.splitOn "\n").foldl (init := #[]) fun imps raw =>
    match parseImportSpec (tokenizeCodeLine raw) with
    | none => imps
    | some (_, _, _, ds) => ds.foldl (init := imps) fun acc d => let m := takeIdentChars d; if m.isEmpty then acc else acc.push m

private partial def readImportHeaderLoop (h : IO.FS.Handle) (depth : Nat) (acc : Array String) : IO (Array String) := do
  let raw ← h.getLine
  if raw.isEmpty then return acc
  let opens := (raw.splitOn "/-").length - 1
  let closes := (raw.splitOn "-/").length - 1
  if depth > 0 then
    readImportHeaderLoop h (depth + opens - closes) acc
  else
    let t := raw.cliTrim
    if t.isEmpty || t.startsWith "--" then readImportHeaderLoop h 0 acc
    else if t.startsWith "/-" then readImportHeaderLoop h (opens - closes) acc
    else
      let toks := tokenizeCodeLine raw
      match toks with
      | [] | ["module"] | ["prelude"] => readImportHeaderLoop h 0 acc
      | _ => match parseImportSpec toks with
          | some (_, _, _, ds) =>
              let acc' := ds.foldl (init := acc) fun a d => let m := takeIdentChars d; if m.isEmpty then a else a.push m
              readImportHeaderLoop h 0 acc'
          | none => return acc

@[noinline] private def readLeanHeaderImports (path : FilePath) : IO (Array String) := do
  let h ← IO.FS.Handle.mk path .read
  readImportHeaderLoop h 0 #[]

inductive AppMode where | fullstack (fsName : String) | ssr (appName : String) | component (appName : String) | server (srvName : String) | raw

private def scanAppModeLines (depth : Nat) (nsStack : List String) (lastTop lastAny lastSrv : Option String) :
    List String → Option String × Option String × Option String × Option String
  | [] => (none, lastTop, lastAny, lastSrv)
  | raw :: rest =>
      let nextDepth := depth + ((raw.splitOn "/-").length - 1) - ((raw.splitOn "-/").length - 1)
      if depth > 0 then scanAppModeLines nextDepth nsStack lastTop lastAny lastSrv rest
      else
        let isTopCol := !raw.startsWith " " && !raw.startsWith "\t"
        let nextSrv (rawName : String) : Option String :=
          let sName := takeIdentChars rawName
          if sName.isEmpty || !isTopCol || !raw.contains ':' then lastSrv else some (".".intercalate (nsStack.reverse ++ [sName]))
        match tokenizeCodeLine raw with
        | "namespace" :: ns :: _ => let c := takeIdentChars ns; scanAppModeLines nextDepth (if c.isEmpty then nsStack else c :: nsStack) lastTop lastAny lastSrv rest
        | "end" :: _ => scanAppModeLines nextDepth (nsStack.drop 1) lastTop lastAny lastSrv rest
        | "fullstack" :: rawName :: _ =>
            let fs := takeIdentChars rawName
            if !fs.isEmpty && isTopCol then (some (".".intercalate (nsStack.reverse ++ [fs])), lastTop, lastAny, lastSrv)
            else scanAppModeLines nextDepth nsStack lastTop lastAny lastSrv rest
        | "component" :: rawName :: _ =>
            let cName := takeIdentChars rawName
            if cName.isEmpty || !isTopCol then scanAppModeLines nextDepth nsStack lastTop lastAny lastSrv rest
            else scanAppModeLines nextDepth nsStack (if nsStack.isEmpty then some s!"{cName}.app" else lastTop) (some (".".intercalate (nsStack.reverse ++ [cName, "app"]))) lastSrv rest
        | "server" :: "stateless" :: rawName :: _ | "server" :: rawName :: _ =>
            scanAppModeLines nextDepth nsStack lastTop lastAny (nextSrv rawName) rest
        | _ => scanAppModeLines nextDepth nsStack lastTop lastAny lastSrv rest

def resolveAppMode (mod : String) : IO AppMode := do
  let qedPath : FilePath := FilePath.mk ((mod.replace "." "/") ++ ".qed")
  let leanPath ← resolveModLeanPath mod
  let path ← if ← qedPath.pathExists then pure qedPath
    else if ← leanPath.pathExists then pure leanPath
    else return .raw
  let src ← IO.FS.readFile path
  match scanAppModeLines 0 [] none none none (src.splitOn "\n") with
  | (some fs, _, _, _) => return .fullstack fs
  | (none, lastTop, lastAny, lastSrv) =>
      if let _ :: rest :: _ := src.splitOn "Qed.run " then
        let name := takeIdentChars (rest.dropWhile (· == ' ')).toString; if !name.isEmpty then return .ssr name
      match lastTop.orElse fun _ => lastAny with
      | some c => return .component c
      | none => return lastSrv.elim .raw .server

def driverEntries : Array String := #[
  "main:__main", "Qed.qedInit:qed_init", "Qed.qedDispatch:qed_dispatch", "Qed.qedDispatchStr:qed_dispatch_str",
  "Qed.qedStreamChunk:qed_stream_chunk", "Qed.qedStreamDone:qed_stream_done", "Qed.qedHttpDone:qed_http_done",
  "Qed.qedHttpBytesDone:qed_http_bytes_done", "Qed.qedUrlChanged:qed_url_changed", "Qed.qedLocalDispatch:qed_local_dispatch",
  "Qed.qedLocalDispatchStr:qed_local_dispatch_str", "Qed.qedLocalSnapshot:qed_local_snapshot", "Qed.qedLocalRestore:qed_local_restore",
  "Qed.qedDehydrate:qed_dehydrate", "Qed.qedEffectDone:qed_effect_done", "Qed.qedPortRecv:qed_port_recv",
  "Qed.qedWsOpen:qed_ws_open", "Qed.qedWsBytes:qed_ws_bytes", "Qed.qedWsText:qed_ws_text", "Qed.qedWsClose:qed_ws_close"]

def driverEntriesNoMain : Array String := driverEntries.filter (!·.startsWith "main:")

private def paint (enabled : Bool) (code s : String) : String := if enabled then s!"\x1b[{code}m{s}\x1b[0m" else s
def bold (s : String) : String := paint true "1" s
def green (s : String) : String := paint true "32" s
def red (s : String) : String := paint true "31" s
def yellow (s : String) : String := paint true "33" s
def step (s : String) : IO Unit := do IO.println (bold s!"▸ {s}"); (← IO.getStdout).flush
def runExceptCmd (act : ExceptT String IO UInt32) : IO UInt32 := do match ← act.run with | .ok c => return c | .error e => IO.eprintln (red s!"✗ {e}"); return 1
def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

private def parseLeanDiagLine (line : String) : Option (String × String × Nat × Nat × String) := do
  let parseLoc (sev rest : String) : Option (String × String × Nat × Nat × String) := do
    let path :: lnS :: colS :: msgParts := rest.splitOn ":" | none
    some (sev, path.cliTrim, ← lnS.cliTrim.toNat?, ← colS.cliTrim.toNat?, (":".intercalate msgParts).cliTrim)
  if line.startsWith "error(" then
    let _ :: restParts := line.splitOn "): " | failure
    return ← parseLoc "error" ("): ".intercalate restParts)
  if line.startsWith "error:" then if let some r := parseLoc "error" (line.drop 6).toString.cliTrim then return r
  if line.startsWith "warning:" then if let some r := parseLoc "warning" (line.drop 8).toString.cliTrim then return r
  let path :: lnS :: colS :: sevS :: msgParts := line.splitOn ":" | failure
  let sev := sevS.cliTrim; guard (path.endsWith ".lean" && (sev == "error" || sev == "warning"))
  parseLoc sev (":".intercalate (path :: lnS :: colS :: msgParts))

private def readSourceSnippet (path : String) (ln col : Nat) (color : Bool) : IO String := do
  let fp : FilePath := path; if ← orB (ln == 0) ((!·) <$> fp.pathExists) then return ""
  try
    let lines := ((← IO.FS.readFile fp).splitOn "\n").toArray; if ln > lines.size then return ""
    let w := max 3 (toString ln).length; let bar := paint color "2" "|"
    let pad (n : Nat) := let s := toString n; spaces (w - s.length) ++ s
    let prevRow := if ln >= 2 && !lines[ln - 2]!.cliTrim.isEmpty then [s!"  {paint color "2" (pad (ln - 1))} {bar} {paint color "2" lines[ln - 2]!}"] else []
    return "\n".intercalate (prevRow ++ [s!"  {paint color "1" (pad ln)} {bar} {lines[ln - 1]!}", s!"  {spaces w} {bar} {spaces col}{paint color "1;31" "^"}"])
  catch _ => return ""

initialize lastBuildErrorRef : IO.Ref String ← IO.mkRef ""
def clearLastBuildError : IO Unit := lastBuildErrorRef.set ""
def getLastBuildError : IO String := lastBuildErrorRef.get

def isNoisyPlumbingMsg (msg : String) : Bool :=
  ["hvalid", "valid_view", "hview", "hpres"].any fun p =>
    msg.contains s!"could not synthesize default value for parameter '{p}' using tactics"

private structure LakeDiagState where
  skipBullets : Bool := false
  hasPretty   : Bool := false
  hasDiag     : Bool := false

private def stripCrLf (s : String) : String :=
  let s1 := if s.endsWith "\n" then (s.dropEnd 1).toString else s
  if s1.endsWith "\r" then (s1.dropEnd 1).toString else s1

private def extractUnknownModName? (text : String) : Option String :=
  let takeAfter (marker : String) (close : Char) : Option String :=
    match text.splitOn marker with
    | _ :: rest :: _ =>
        let nm := (rest.takeWhile (· != close)).toString
        if !nm.isEmpty && isSafeRelPath (nm.replace "." "/") then some nm else none
    | _ => none
  (takeAfter "unknown module prefix '" '\'').orElse fun _ =>
    (takeAfter "unknown target `" '`').orElse fun _ =>
      takeAfter "unknown module `" '`'

def unrootedQedHint? (text : String) : IO (Option String) := do
  let some mod := extractUnknownModName? text | return none
  let top := (mod.splitOn ".").headD mod
  let qedFile : FilePath := FilePath.mk (top ++ ".qed")
  let qedDir : FilePath := FilePath.mk top
  let hasQedFile ← qedFile.pathExists
  let hasQedDir ← if hasQedFile then pure false else
    if ← qedDir.isDir then pure !(← collect qedDir "qed").isEmpty else pure false
  if !hasQedFile && !hasQedDir then return none
  let some lfSrc ← readTrimmed? "lakefile.toml" | return none
  let some roots := stagedLeanRoots? lfSrc | return none
  if roots.contains top then return none
  let found := if hasQedFile then s!"`{top}.qed`" else s!"`{top}/`"
  let primary := roots[0]?.getD "App"
  let rootList := ", ".intercalate ((roots.push top).toList.map (s!"\"{·}\""))
  let moveTip := if hasQedFile then s!"move it to `{primary}/{top}.qed` (and `import {primary}.{top}`)"
    else s!"move it under `{primary}/{top}/` (and `import {primary}.{top}.*`)"
  return some s!"Hint: Found {found} at the project root, but `lakefile.toml` only exposes `{", ".intercalate roots.toList}`. Either {moveTip}, or add `roots = [{rootList}]` to `[[lean_lib]]` in `lakefile.toml`."

private def fmtHintLine (useColor : Bool) (h : String) : String :=
  s!"  {paint useColor "1;36" "Hint:"}{(h.drop 5).toString}"

@[noinline] private def formatLakeDiagLine (color includeProgress : Bool) (st : LakeDiagState) (line : String) :
    IO (LakeDiagState × Array String × Array String) := do
  let t := line.cliTrim
  if ["error: Lean exited with code 1", "error: build failed", "info: stderr:"].contains t || t.startsWith "trace: .>" then
    return (st, #[], #[])
  if t == "Some required targets logged failures:" then
    return ({ st with skipBullets := true }, #[], #[])
  if st.skipBullets && t.startsWith "- " then
    return (st, #[], #[])
  if ["✔ [", "⚠ [", "✖ [", "ℹ [", "Build completed successfully"].any (t.startsWith ·) then
    let termLines := if includeProgress then #[s!"  {t}"] else #[]
    return ({ st with skipBullets := false, hasPretty := false }, termLines, #[])
  match parseLeanDiagLine line with
  | some (sev, path, ln, col, msg) =>
      if isNoisyPlumbingMsg msg then return ({ st with skipBullets := false }, #[], #[])
      let (rPath, rLn, rCol) ← remapLeanDiagPath path ln col
      let hint? ← unrootedQedHint? msg
      let mk (useColor : Bool) : IO (Array String) := do
        let snippet ← readSourceSnippet rPath rLn rCol useColor
        let hdr := s!"{paint useColor (if sev == "error" then "1;31" else "1;33") sev}: {paint useColor "1" s!"{rPath}:{rLn}:{rCol}"}"
        let mut arr := if st.hasDiag then #["", hdr] else #[hdr]
        if !snippet.isEmpty then arr := arr.push snippet
        if !msg.isEmpty then arr := arr.push s!"  {msg}"
        if let some h := hint? then arr := arr.push (fmtHintLine useColor h)
        return arr
      let termLines ← mk color
      let plainLines ← if color then mk false else pure termLines
      return ({ skipBullets := false, hasPretty := true, hasDiag := true }, termLines, plainLines)
  | none =>
      if t.isEmpty then return ({ st with skipBullets := false }, #[], #[])
      let hint? ← unrootedQedHint? t
      let mk (useColor : Bool) : Array String :=
        let base :=
          if t.startsWith "Hint:" then fmtHintLine useColor t
          else if t.startsWith "• " then s!"    {paint useColor "1;31" "•"} {(t.drop 2).toString}"
          else if st.hasPretty then s!"  {line}" else line
        match hint? with | some h => #[base, fmtHintLine useColor h] | none => #[base]
      let termLines := mk color
      let plainLines := if color then mk false else termLines
      return ({ st with skipBullets := false, hasDiag := true }, termLines, plainLines)

@[noinline] private def formatLakeDiagnostics (raw : String) (allowColor : Bool := true) : IO String := do
  let color ← andB allowColor ((fun v => (v.getD "").isEmpty) <$> env "NO_COLOR")
  let (_, out) ← (raw.splitOn "\n").foldlM (init := (({} : LakeDiagState), (#[] : Array String))) fun (st, acc) line => do
    let (st', ls, _) ← formatLakeDiagLine color false st line
    return (st', acc ++ ls)
  let formatted := "\n".intercalate out.toList
  return if formatted.cliTrim.isEmpty then raw else formatted ++ "\n"

def withMimallocDefaults (extraEnv : Array (String × Option String) := #[]) : IO (Array (String × Option String)) := do
  let mut e := extraEnv
  for (k, v) in #[("MIMALLOC_PURGE_DELAY", "0"), ("MIMALLOC_ARENA_EAGER_COMMIT", "0")] do
    if !e.any (·.1 == k) then
      if (← IO.getEnv k).isNone then e := e.push (k, some v)
  if !e.any (·.1 == "PATH") then
    if let some home ← homeDir? then
      let elanBin := (home / ".elan" / "bin").toString
      if ← (FilePath.mk elanBin).pathExists then
        let cur := (← IO.getEnv "PATH").getD ""
        if !(cur.splitOn ":").contains elanBin then
          e := e.push ("PATH", some (if cur.isEmpty then elanBin else s!"{elanBin}:{cur}"))
  return e

def sh (cmd : String) (args : Array String) (extraEnv : Array (String × Option String) := #[]) : IO UInt32 := do
  (← IO.Process.spawn { cmd, args, env := ← withMimallocDefaults extraEnv, stdin := .inherit, stdout := .inherit, stderr := .inherit }).wait
def shOut (cmd : String) (args : Array String) (extraEnv : Array (String × Option String) := #[]) : IO (UInt32 × String) := do
  let o ← IO.Process.output { cmd, args, env := ← withMimallocDefaults extraEnv }; return (o.exitCode, o.stdout ++ o.stderr)
private def shCapture (diag : Bool) (cmd : String) (args : Array String) (extraEnv : Array (String × Option String) := #[]) : IO UInt32 := do
  let (code, out) ← shOut cmd args extraEnv
  if code != 0 then
    if diag then IO.eprint (← formatLakeDiagnostics out true); lastBuildErrorRef.set (← formatLakeDiagnostics out false) else IO.eprint out
  return code
def shQuiet (cmd : String) (args : Array String) (extraEnv : Array (String × Option String) := #[]) : IO UInt32 := shCapture false cmd args extraEnv

private def emitLakeStreamLine (color : Bool) (acc : LakeDiagState × Array String × Array String × Bool) (rawLine : String) :
    IO (LakeDiagState × Array String × Array String × Bool) := do
  let (st, plainAcc, rawAcc, printed) := acc
  let line := stripCrLf rawLine
  let (st', termLines, plainLines) ← formatLakeDiagLine color true st line
  let printed' ← if termLines.isEmpty then pure printed else do
    let err ← IO.getStderr
    for l in termLines do err.putStrLn l
    err.flush
    pure true
  return (st', plainAcc ++ plainLines, rawAcc.push line, printed')

private partial def streamLakeStdout (h : IO.FS.Handle) (color : Bool)
    (acc : LakeDiagState × Array String × Array String × Bool) : IO (LakeDiagState × Array String × Array String × Bool) := do
  let raw ← h.getLine
  if raw.isEmpty then return acc
  streamLakeStdout h color (← emitLakeStreamLine color acc raw)

@[noinline] def shLakeBuild (args : Array String) : IO UInt32 := do
  let color ← (fun v => (v.getD "").isEmpty) <$> env "NO_COLOR"
  let child ← IO.Process.spawn { cmd := "lake", args, env := ← withMimallocDefaults, stdin := .inherit, stdout := .piped, stderr := .piped }
  let tErr ← IO.asTask child.stderr.readToEnd
  let acc0 ← streamLakeStdout child.stdout color ({}, #[], #[], false)
  let errOut := (← IO.wait tErr).toOption.getD ""
  let (_, plain, raw, printed) ← if errOut.isEmpty then pure acc0 else (errOut.splitOn "\n").foldlM (emitLakeStreamLine color) acc0
  let code ← child.wait
  if code != 0 then
    let plainText := "\n".intercalate plain.toList
    if plainText.cliTrim.isEmpty then
      let rawText := "\n".intercalate raw.toList
      if !printed && !rawText.cliTrim.isEmpty then IO.eprintln rawText; (← IO.getStderr).flush
      lastBuildErrorRef.set rawText
    else
      lastBuildErrorRef.set (plainText ++ "\n")
  return code

def shLean (leanPath : String) (args : Array String) : IO UInt32 := shCapture true "lean" args #[("LEAN_PATH", some leanPath)]
def onPath (cmd : String) : IO Bool := do
  if cmd.isEmpty || cmd.contains '\x00' then return false
  return (← shOut "bash" #["-c", "command -v -- \"$1\" >/dev/null 2>&1", "_", cmd]).1 == 0

def writeDevStatusJson (outDir : FilePath) (status : String) (kind : String := "hmr")
    (errText : String := "") (durationMs : Nat := 0) (bumpId : Bool := true) (sseUrl : String := "") (rootDir : String := "") : IO String := do
  IO.FS.createDirAll outDir; let buildIdPath := outDir / "__build_id"
  let idStr ← if ← orB bumpId ((!·) <$> buildIdPath.pathExists) then
      let id := toString (← IO.monoMsNow); IO.FS.writeFile buildIdPath id; pure id
    else pure (← IO.FS.readFile buildIdPath).cliTrim
  let json := Qed.Json.render (.obj ([("id", .str idStr), ("status", .str status), ("kind", .str kind),
    ("durationMs", .num ⟨Int.ofNat durationMs, 0⟩), ("error", .str errText)] ++
    (if sseUrl.isEmpty then [] else [("sseUrl", .str sseUrl)]) ++
    (if rootDir.isEmpty then [] else [("root", .str rootDir)]))) ++ "\n"
  let tmp := outDir / "__dev_status.tmp"; IO.FS.writeFile tmp json; IO.FS.rename tmp (outDir / "__dev_status"); return json

initialize leanPathCache : IO.Ref (Option String) ← IO.mkRef none
initialize toolchainInfoCache : IO.Ref (Option (Option (String × String))) ← IO.mkRef none

private def isSafeAbsCachePath (p : String) : Bool :=
  p.startsWith "/" && !p.contains ".." && !p.contains '\n' && !p.contains '\r' && !p.contains '\x00'

@[noinline] def writeFileAtomicChecked (path : FilePath) (content dirLabel fileLabel : String) : ExceptT String IO Unit := do
  if let some dir := path.parent then
    if !dir.toString.isEmpty then
      if (← symlinkType? dir) == some .symlink then
        throw s!"refusing to use symlinked {dirLabel} directory `{dir}`"
      try IO.FS.createDirAll dir catch e => throw s!"failed to create {dirLabel} directory `{dir}`: {e}"
      try IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
      catch e => throw s!"failed to set mode 0700 on `{dir}`: {e}"
  if let some ty ← symlinkType? path then
    if ty != .file then throw s!"refusing to overwrite symlink or non-regular {fileLabel} `{path}`"
  let tmp : FilePath := path.toString ++ s!".{← IO.monoNanosNow}.tmp"
  if (← symlinkType? tmp).isSome then throw s!"refusing to overwrite existing temp file `{tmp}`"
  try
    IO.FS.writeFile tmp ""
    IO.setAccessRights tmp { user := { read := true, write := true } }
    IO.FS.writeFile tmp content
    IO.FS.rename tmp path
  catch e =>
    removeIfExists tmp
    throw s!"failed to securely write {fileLabel} `{path}`: {e}"

private def writeFileAtomic (path : FilePath) (content : String) : IO Unit := do
  discard <| (writeFileAtomicChecked path content "target" "file").run

private def ensurePrivateCacheDir (dir : FilePath) : IO Bool := do
  if let some ty ← symlinkType? dir then
    if ty != .dir then return false
  else
    try IO.FS.createDirAll dir catch _ => return false
  try IO.setAccessRights dir { user := { read := true, write := true, execution := true } } catch _ => pure ()
  return true

def qedCacheFile (name : String) : IO (Option FilePath) := do
  let some qh ← qedCacheHome? | return none
  if (← symlinkType? qh) == some .symlink then return none
  let dir := qh / "cache"
  if !(← ensurePrivateCacheDir dir) then return none
  let p := dir / name
  if (← symlinkType? p) == some .symlink then return none
  return some p

@[noinline] private def resolveToolchainPrefixAndLibdir : IO (Option (String × String)) := do
  if let some cached ← toolchainInfoCache.get then return cached
  let tc? ← readTrimmed? "lean-toolchain"
  let cachePath? ← qedCacheFile "qed_toolchain_cache.txt"
  let res? ← do
    if let (some tc, some cp) := (tc?, cachePath?) then
      if let some raw ← readTrimmed? cp then
        if let [cTc, pfx, libd] := nonEmptyLines raw then
          if cTc == tc && isSafeAbsCachePath pfx && isSafeAbsCachePath libd then
            if ← andB (← (FilePath.mk pfx / "bin" / "leanc").pathExists) (FilePath.mk libd).pathExists then
              return some (pfx, libd)
    let o ← IO.Process.output { cmd := "lean", args := #["--print-prefix"], env := ← withMimallocDefaults }
    let pfx := o.stdout.cliTrim
    if o.exitCode == 0 && !pfx.isEmpty then
      let libd := (FilePath.mk pfx / "lib" / "lean").toString
      let libd' ← if ← (FilePath.mk libd).pathExists then pure libd else do
        let o2 ← IO.Process.output { cmd := "lean", args := #["--print-libdir"], env := ← withMimallocDefaults }
        pure (if o2.exitCode == 0 then o2.stdout.cliTrim else "")
      if !libd'.isEmpty then
        if let (some tc, some cp) := (tc?, cachePath?) then writeFileAtomic cp s!"{tc}\n{pfx}\n{libd'}\n"
        pure (some (pfx, libd'))
      else pure none
    else pure none
  toolchainInfoCache.set (some res?); return res?

def resolveLeancBin : IO (Option String) := do
  let some (pfx, _) ← resolveToolchainPrefixAndLibdir | return none
  let p : FilePath := FilePath.mk pfx / "bin" / "leanc"
  return if ← p.pathExists then some p.toString else none

initialize serverLinkerCache : IO.Ref (Option (Option (String × Array String × Array String))) ← IO.mkRef none

@[noinline] def resolveServerLinker : IO (Option (String × Array String × Array String)) := do
  if let some cached ← serverLinkerCache.get then return cached
  let res? ← do
    let some leanc ← resolveLeancBin | pure none
    let cacheKey := s!"v2|{(← readTrimmed? "lean-toolchain").getD ""}|{leanc}|{(← env "LEAN_CC").getD ""}"; let cachePath? ← qedCacheFile "qed_linker_cache.txt"
    if let some cp := cachePath? then
      if let some raw ← readTrimmed? cp then
        if let [k, cc, preS, postS] := raw.splitOn "\n" then
          if ← andB (k == cacheKey && isSafeAbsCachePath cc) (FilePath.mk cc).pathExists then
            return some (cc, (preS.splitOn "\t").filter (!·.isEmpty) |>.toArray, (postS.splitOn "\t").filter (!·.isEmpty) |>.toArray)
    let o ← IO.Process.output { cmd := leanc, args := #["-v", "-###", "-x", "c", "/dev/null", "-o", "/dev/null"] }
    let toks := (((o.stderr.splitOn "\n").headD "").splitOn " ").filter (!·.isEmpty) |>.toArray
    match toks[0]?, toks.idxOf? "-v", toks.idxOf? "-o" with
    | some cc, some iv, some io =>
        if ← andB (o.exitCode == 0 && io + 2 <= toks.size && toks[io + 1]? == some "/dev/null") (FilePath.mk cc).pathExists then
          let drop := #["-lcadical", "-lLake", "-lLeanExport"]
          let (pre, post) := (toks.extract 1 iv, (toks.extract (io + 2) toks.size).filter (!drop.contains ·))
          if let some cp := cachePath? then writeFileAtomic cp s!"{cacheKey}\n{cc}\n{"\t".intercalate pre.toList}\n{"\t".intercalate post.toList}"
          pure (some (cc, pre, post))
        else pure none
    | _, _, _ => pure none
  serverLinkerCache.set (some res?); return res?

private def pathToModule (base p : FilePath) : Option String :=
  let (s, pref) := (p.toString, base.toString ++ "/")
  let rel := if s.startsWith pref then (s.drop pref.length).toString else s
  (stripSrcExt? rel).map (·.replace "/" ".")

def fileStamp (p : FilePath) : IO (Option (Int × UInt64)) := do
  if !(← p.pathExists) then return none
  try let m ← p.metadata; return some (m.modified.sec * 1000000000 + Int.ofNat m.modified.nsec.toNat, m.byteSize) catch _ => return none

def mtimeNs (p : FilePath) : IO (Option Int) := return (← fileStamp p).map (·.1)

def isUpToDate (out : FilePath) (deps : Array FilePath) : IO Bool := do
  let some outT ← mtimeNs out | return false
  deps.allM fun d => return (← mtimeNs d).any (· ≤ outT)

/-! ### Strictly Sound Lake Mtime & Replay Snapshot Fast-Path -/

private def mixFp (h : UInt64 × UInt64) (s : String) : UInt64 × UInt64 :=
  s.toUTF8.data.foldl (init := (h.1 ^^^ 0x9e3779b97f4a7c15, h.2 ^^^ 0xbf58476d1ce4e5b9)) fun (a, b) c =>
    ((a ^^^ c.toUInt64) * 1099511628211, (b ^^^ (c.toUInt64 + 131)) * 6364136223846793005 + 1442695040888963407)

def findLakefile? (dir : FilePath := ".") : IO (Option FilePath) := do
  let toml := dir / "lakefile.toml"
  if ← toml.pathExists then return some toml
  let lean := dir / "lakefile.lean"
  if ← lean.pathExists then return some lean
  return none

private def hasNonQedRequire (lakePath : FilePath) (src : String) : Bool :=
  if lakePath.extension == some "toml" then
    (splitTomlBlocks src).any fun blk =>
      blk.head?.any (stripTomlComment · == "[[require]]") &&
      !blk.any fun l => tomlStrVal? l "name" == some "qed"
  else
    (src.splitOn "\n").any fun l => let t := l.cliTrim; t.startsWith "require " && !t.startsWith "require qed "

private def extractLakeLibLines (lakeSrc libName : String) : List String :=
  match (splitTomlBlocks lakeSrc).find? fun blk =>
      blk.head?.any (stripTomlComment · == "[[lean_lib]]") &&
      blk.any fun l => tomlStrVal? l "name" == some libName with
  | some blk => blk
  | none => ((lakeSrc.splitOn "\n").dropWhile (!·.startsWith s!"lean_lib {libName}")).takeWhile (!·.cliTrim.isEmpty)

private def parseLakeLibRoots (lakeSrc libName : String) : Array String :=
  let joined := " ".intercalate ((extractLakeLibLines lakeSrc libName).drop 1)
  let r := parseIdentArrayAfter joined "roots = ["
  if !r.isEmpty then r else parseIdentArrayAfter joined "roots := #["

private structure LakeScan where
  memo : Std.HashMap String Bool := {}
  fp   : UInt64 × UInt64 := (14695981039346656037, 0xcbf29ce484222325)

private def LakeScan.mix (st : LakeScan) (s : String) : LakeScan := { st with fp := mixFp st.fp s }

private def resolveModLocations (inRepo : Bool) (qedPkgDir : FilePath) (mod : String) : IO (Option (FilePath × FilePath × FilePath)) := do
  let rel := mod.replace "." "/"
  let stagedLean : FilePath := qedSrcDir / (rel ++ ".lean")
  let localLean : FilePath := FilePath.mk (rel ++ ".lean")
  let chosen? ← if ← stagedLean.pathExists then pure (some stagedLean)
    else if ← localLean.pathExists then pure (some localLean)
    else pure none
  if let some lp := chosen? then
    return some (lp, FilePath.mk ".lake" / "build" / "lib" / "lean" / (rel ++ ".olean"), FilePath.mk ".lake" / "build" / "ir" / rel)
  if !inRepo then
    let pkgLean := qedPkgDir / (rel ++ ".lean")
    if ← pkgLean.pathExists then
      return some (pkgLean, qedPkgDir / ".lake" / "build" / "lib" / "lean" / (rel ++ ".olean"), qedPkgDir / ".lake" / "build" / "ir" / rel)
  return none

private partial def scanMod (inRepo : Bool) (qedPkgDir : FilePath) (needCObj : Bool) (mod : String) (st : LakeScan) : IO (Option LakeScan) := do
  if let some hasCObj := st.memo.get? mod then if !needCObj || hasCObj then return some st
  let some (leanPath, oleanPath, irBase) ← resolveModLocations inRepo qedPkgDir mod | return none
  let some (leanMt, leanSz) ← fileStamp leanPath | return none
  let some (oleanMt, oleanSz) ← fileStamp oleanPath | return none
  let mut cur := st.mix s!"m|{mod}|{leanSz}|{leanMt}|{oleanSz}|{oleanMt}"
  let qedPath : FilePath := FilePath.mk ((mod.replace "." "/") ++ ".qed")
  if let some (qMt, qSz) ← fileStamp qedPath then
    cur := cur.mix s!"q|{mod}|{qSz}|{qMt}"
  for dep in (← readLeanHeaderImports leanPath) do
    if !["Init", "Std", "Lean", "Lake"].contains ((dep.splitOn ".").headD dep) then
      let some cur' ← scanMod inRepo qedPkgDir false dep cur | return none
      cur := cur'
  let mut hasCObj := cur.memo.getD mod false
  if needCObj && !hasCObj then
    let expPath : FilePath := irBase.toString ++ ".c.o.export"
    let oPath : FilePath := if ← expPath.pathExists then expPath else irBase.toString ++ ".c.o"
    let some (cMt, cSz) ← fileStamp (irBase.toString ++ ".c") | return none
    let some (oMt, oSz) ← fileStamp oPath | return none
    cur := cur.mix s!"o|{mod}|{cSz}|{cMt}|{oSz}|{oMt}"
    hasCObj := true
  return some { cur with memo := cur.memo.insert mod hasCObj }

private def scanRustLib (qedPkgDir : FilePath) (st : LakeScan) : IO (Option LakeScan) := do
  let some (libMt, libSz) ← fileStamp (qedPkgDir / ".lake" / "build" / "lib" / "libqed_server.a") | return none
  let mut cur := st.mix s!"r|{libSz}|{libMt}"
  let crateDir := qedPkgDir / "rust" / "qed_server"
  if ← crateDir.pathExists then
    let rs := ((← collect (crateDir / "src") "rs") ++ (← collect (crateDir / "src") "c")).qsort (·.toString < ·.toString)
    for f in #[crateDir / "Cargo.toml", crateDir / "Cargo.lock", crateDir / "build.rs"] ++ rs do
      let some (mt, sz) ← fileStamp f | return none
      cur := cur.mix s!"rf|{f}|{sz}|{mt}"
  return some cur

private def scanStaticLib (inRepo : Bool) (qedPkgDir : FilePath) (lakeSrc libName : String) (st : LakeScan) : IO (Option LakeScan) := do
  let roots := parseLakeLibRoots lakeSrc libName; if roots.isEmpty then return none
  let some (libMt, libSz) ← fileStamp (qedPkgDir / ".lake" / "build" / "lib" / s!"libqed_{libName}.a") | return none
  roots.foldlM (init := some (st.mix s!"sa|{libName}|{libSz}|{libMt}")) fun acc? r => do
    let some cur := acc? | return none
    scanMod inRepo qedPkgDir true r cur

private def scanExe (inRepo : Bool) (qedPkgDir : FilePath) (exeName rootMod : String) (needRust : Bool) (st : LakeScan) : IO (Option LakeScan) := do
  let some (binMt, binSz) ← fileStamp (FilePath.mk ".lake" / "build" / "bin" / exeName) | return none
  let mut cur := st.mix s!"ex|{exeName}|{binSz}|{binMt}"
  if needRust then
    let some cur' ← scanRustLib qedPkgDir cur | return none
    cur := cur'
  let some cur' ← scanMod inRepo qedPkgDir false rootMod cur | return none
  let some (cMt, cSz) ← fileStamp ((FilePath.mk ".lake" / "build" / "ir" / (rootMod.replace "." "/")).toString ++ ".c") | return none
  return some (cur'.mix s!"ec|{exeName}|{cSz}|{cMt}")

@[noinline] private def scanLakeState (targets : Array String) : IO (Option (String × String)) := do
  if targets.isEmpty then return none
  let cwdReal ← realCwdStr
  let inRepo ← isInRepo
  let qedPkgDir : FilePath ← if inRepo then pure "."
    else if (← findLakefile? (".qed" / "sdk")).isSome then pure (".qed" / "sdk")
    else if (← findLakefile? (".lake" / "packages" / "qed")).isSome then pure (".lake" / "packages" / "qed") else return none
  let some userLakePath ← findLakefile? "." | return none
  if !(← (FilePath.mk "lean-toolchain").pathExists) then return none
  if !inRepo then
    let userLake ← IO.FS.readFile userLakePath
    if hasNonQedRequire userLakePath userLake || userLake.contains "globs" then return none
  let cfgFiles : Array FilePath := #[FilePath.mk "lakefile.toml", "lakefile.lean", "lean-toolchain", "lake-manifest.json"] ++
    (if inRepo then #[] else #[qedPkgDir / "lakefile.toml", qedPkgDir / "lakefile.lean", qedPkgDir / "lean-toolchain"])
  let mut st : LakeScan := {}
  for f in cfgFiles do
    match ← fileStamp f with
    | some (mt, sz) => let bs ← IO.FS.readBinFile f; st := st.mix s!"c|{f}|{sz}|{mt}|{shortContentHash bs}"
    | none => st := st.mix s!"c|{f}|-"
  let some qedLakePath ← findLakefile? qedPkgDir | return none
  let some lakeSrc ← readTrimmed? qedLakePath | return none
  for t in targets do
    let next? : Option LakeScan ←
      if t == "qed/libqed_server" then scanRustLib qedPkgDir st
      else if t == "qed/QedRuntime:static" || t == "QedRuntime:static" then scanStaticLib inRepo qedPkgDir lakeSrc "QedRuntime" st
      else if t == "qed/QedServer:static" || t == "QedServer:static" then scanStaticLib inRepo qedPkgDir lakeSrc "QedServer" st
      else if t == "qedjs" && inRepo then scanExe inRepo qedPkgDir "qedjs" "Js.Main" true st
      else if t == "qedtest" && inRepo then scanExe inRepo qedPkgDir "qedtest" "QedTests.Runner" true st
      else if t.startsWith "+" && t.endsWith ":c.o" then scanMod inRepo qedPkgDir true ((t.drop 1).dropEnd 4).toString st
      else if inRepo && (t == "Examples" || t == "QedTests" || t == "Cli") then do
        let files := (← collect t "lean") ++ (← collect t "qed")
        let sortedMods := (files.filterMap (pathToModule "." ·)).qsort (· < ·)
        let mods := sortedMods.foldl (init := #[]) fun acc m => if acc.back? == some m then acc else acc.push m
        if mods.isEmpty then pure none else mods.foldlM (init := some (st.mix s!"g|{t}|{mods.size}")) fun a? mod => do
          let some cur := a? | return none
          scanMod inRepo qedPkgDir false mod cur
      else if ["QedServer", "QedProofs", "JsProofs", "Js", "QedRuntime"].contains t then do
        let roots := parseLakeLibRoots lakeSrc t
        if roots.isEmpty then pure none else roots.foldlM (init := some st) fun a? r => do
          let some cur := a? | return none
          scanMod inRepo qedPkgDir false r cur
      else scanMod inRepo qedPkgDir false t st
    match next? with | some st' => st := st' | none => return none
  return some (s!"{cwdReal}|{" ".intercalate targets.toList}", hex64 st.fp.1 ++ hex64 st.fp.2)

private def readLakeStampMatch (key fp : String) : IO Bool := do
  let some sp ← qedCacheFile "qed_lake_fast.stamp" | return false
  return (← readTrimmed? sp).any fun raw => (nonEmptyLines raw).contains s!"{key}\t{fp}"

private def writeLakeStamp (targets : Array String) : IO Unit := do
  let some (key, fp) ← scanLakeState targets | return ()
  let some sp ← qedCacheFile "qed_lake_fast.stamp" | return ()
  let prev := (← readTrimmed? sp).map nonEmptyLines |>.getD []
  let next := (prev.filter (!·.startsWith (key ++ "\t"))).take 15 ++ [s!"{key}\t{fp}"]
  writeFileAtomic sp ("\n".intercalate next ++ "\n")

@[noinline] private def lakeBuildUpToDate (targets : Array String) : IO Bool := do
  let some (key, fp) ← scanLakeState targets | return false
  readLakeStampMatch key fp

private def manifestQedDir? : IO (Option FilePath) := do
  let some raw ← readTrimmed? "lake-manifest.json" | return none
  let .ok (.obj fs) := Qed.Json.parse raw | return none
  let some (.arr pkgs) := fs.lookup "packages" | return none
  for pkg in pkgs do
    if let .obj pfs := pkg then
      if let some (.str "qed") := pfs.lookup "name" then
        match pfs.lookup "type" with
        | some (.str "path") =>
            if let some (.str dir) := pfs.lookup "dir" then
              if !dir.isEmpty then return ← realPath? (FilePath.mk dir)
        | some (.str "git") =>
            let p := FilePath.mk ".lake" / "packages" / "qed"
            if ← p.pathExists then return some p
        | _ => pure ()
  return none

private def lakefilePathQedDir? : IO (Option FilePath) := do
  let some lfPath ← findLakefile? "." | return none
  let some raw ← readTrimmed? lfPath | return none
  if lfPath.extension == some "toml" then
    for blk in splitTomlBlocks raw do
      if blk.head?.any (stripTomlComment · == "[[require]]") &&
         blk.any (tomlStrVal? · "name" == some "qed") then
        if let some dir := blk.findSome? (tomlStrVal? · "path") then
          if !dir.isEmpty then return ← realPath? (FilePath.mk dir)
  else
    for ln in raw.splitOn "\n" do
      let t := ln.cliTrim
      if t.startsWith "require qed from \"" then
        let rest := (t.drop 18).toString
        if let dir :: _ := rest.splitOn "\"" then
          if !dir.isEmpty then return ← realPath? (FilePath.mk dir)
  return none

private def resolveQedPkgDir : IO FilePath := do
  if ← isInRepo then return FilePath.mk "."
  if let some d ← manifestQedDir? then return d
  if let some d ← lakefilePathQedDir? then return d
  let pkg := FilePath.mk ".lake" / "packages" / "qed"
  if ← pkg.pathExists then return pkg
  frameworkHome

def singlePathQedDir? : IO (Option FilePath) := do
  let some raw ← readTrimmed? "lake-manifest.json" | return none
  let .ok (.obj fs) := Qed.Json.parse raw | return none
  let some (.str ".lake") := fs.lookup "lakeDir" | return none
  let some (.arr [.obj pfs]) := fs.lookup "packages" | return none
  let some (.str "path") := pfs.lookup "type" | return none
  let some (.str "qed") := pfs.lookup "name" | return none
  let some (.str dir) := pfs.lookup "dir" | return none
  if dir.isEmpty then return none
  if let some lfPath ← findLakefile? "." then
    if let some lf ← readTrimmed? lfPath then
      if lf.contains "buildDir" || lf.contains "leanLibDir" || hasNonQedRequire lfPath lf then return none
  let some qedReal ← realPath? (FilePath.mk dir) | return none
  if ← andB (← (qedReal / ".lake" / "build" / "lib" / "lean").pathExists) (FilePath.mk ".lake" / "build" / "lib" / "lean").pathExists then
    return some qedReal
  return none

private def targetsNeedRustLib (targets : Array String) : Bool :=
  targets.any fun t =>
    t == "qed/libqed_server" || t == "libqed_server" || t == "qedtest" || t == "qed" ||
    t == "qedjs" || t == "qed/qedjs" ||
    t == "QedServer" || t == "qed/QedServer:static" || t == "QedServer:static"

@[noinline] def ensureRustServerLib (qedPkgDir? : Option FilePath := none) : IO UInt32 := do
  let qedPkgDir ← match qedPkgDir? with
    | some d => pure d
    | none => resolveQedPkgDir
  let crateDir := qedPkgDir / "rust" / "qed_server"
  if !(← (crateDir / "Cargo.toml").pathExists) then return 0
  let libFile := qedPkgDir / ".lake" / "build" / "lib" / "libqed_server.a"
  let rs := (← collect (crateDir / "src") "rs") ++ (← collect (crateDir / "src") "c")
  let deps := #[crateDir / "Cargo.toml", crateDir / "Cargo.lock", crateDir / "build.rs"] ++ rs
  if ← isUpToDate libFile deps then return 0
  let some (pfx, _) ← resolveToolchainPrefixAndLibdir | do IO.eprintln (red "✗ could not resolve Lean toolchain prefix"); return 1
  let rc ← shCapture true "cargo" #["build", "--release", "--manifest-path", (crateDir / "Cargo.toml").toString]
    #[("LEAN_INCLUDE_DIR", some (FilePath.mk pfx / "include").toString)]
  if rc != 0 then return rc
  if let some parent := libFile.parent then IO.FS.createDirAll parent
  IO.FS.writeBinFile libFile (← IO.FS.readBinFile (crateDir / "target" / "release" / "libqed_server.a"))
  discard <| IO.Process.output { cmd := "strip", args := #["-S", libFile.toString] }
  return 0

private def withLakeBuildLock {α : Type} (act : IO α) : IO α := do
  IO.FS.createDirAll ".lake"
  let lockPath := ".lake/build.lock"
  let fd? : Option UInt64 ← match ← Qed.Server.Prim.fileLock lockPath 1 with
    | .ok fd => pure (some fd)
    | .error "busy" =>
        IO.eprintln (yellow s!"▸ waiting for another lake build to finish ({lockPath})")
        match ← Qed.Server.Prim.fileLock lockPath 0 with
        | .ok fd => pure (some fd)
        | .error _ => pure none
    | .error _ => pure none
  try act
  finally if let some fd := fd? then Qed.Server.Prim.fileUnlock fd

@[noinline] def shLakeBuildFast (targets : Array String) (noCache : Bool := false) : IO UInt32 := do
  if targets.isEmpty then return 0
  withLakeBuildLock do
    let needRust := targetsNeedRustLib targets
    if needRust then
      let rrc ← ensureRustServerLib
      if rrc != 0 then return rrc
    if !noCache then
      if ← lakeBuildUpToDate targets then return 0
    let preLibReady ← if !needRust then pure true else ((← resolveQedPkgDir) / ".lake" / "build" / "lib" / "libqed_server.a").pathExists
    if !preLibReady then
      let (rc, out) ← shOut "lake" (#["build"] ++ targets)
      if rc == 0 then
        if !noCache then writeLakeStamp targets
        return 0
      let pkg ← resolveQedPkgDir
      let hasCrate ← (pkg / "rust" / "qed_server" / "Cargo.toml").pathExists
      let hasLib ← (pkg / ".lake" / "build" / "lib" / "libqed_server.a").pathExists
      if hasCrate && !hasLib then
        let rrc ← ensureRustServerLib (some pkg)
        if rrc != 0 then return rrc
        let rc2 ← shLakeBuild (#["build"] ++ targets)
        if rc2 == 0 && !noCache then writeLakeStamp targets
        return rc2
      if !out.isEmpty then IO.eprint out; lastBuildErrorRef.set out
      return rc
    let rc ← shLakeBuild (#["build"] ++ targets)
    if rc == 0 && !noCache then writeLakeStamp targets
    return rc

@[noinline] def lakeEnvLeanPath : IO (Option String) := do
  if let some lp ← leanPathCache.get then return some lp
  let cache (lp : String) : IO (Option String) := do leanPathCache.set (some lp); return some lp
  if let some lp ← nonEmptyEnv "LEAN_PATH" then return ← cache lp
  if ← andB (← isInRepo) ((!·) <$> (FilePath.mk ".lake" / "packages").pathExists) then
    if let some (_, sysLib) ← resolveToolchainPrefixAndLibdir then
      return ← cache s!"{(← IO.currentDir) / ".lake" / "build" / "lib" / "lean"}:{sysLib}"
  else if let some qedReal ← singlePathQedDir? then
    if let some (_, sysLib) ← resolveToolchainPrefixAndLibdir then
      return ← cache s!"{qedReal / ".lake" / "build" / "lib" / "lean"}:{(← IO.currentDir) / ".lake" / "build" / "lib" / "lean"}:{sysLib}"
  let o ← IO.Process.output { cmd := "lake", args := #["env", "printenv", "LEAN_PATH"], env := ← withMimallocDefaults }
  if o.exitCode != 0 then IO.eprint (o.stdout ++ o.stderr); return none
  cache o.stdout.cliTrim

def lakeQueryPaths (targets : Array String) : IO (Option (Array String)) := do
  let o ← IO.Process.output { cmd := "lake", args := #["query"] ++ targets, env := ← withMimallocDefaults }
  if o.exitCode != 0 then IO.eprint (o.stdout ++ o.stderr); return none
  return some (nonEmptyLines o.stdout).toArray

def resolveQedjsBin (needBuild : Bool := true) (prebuilt : Bool := false) : IO (Option FilePath) := do
  let (qh, inRepo) := (← frameworkHome, ← isInRepo); let prebuiltPath := qh / ".lake" / "build" / "bin" / "qedjs"
  if ← prebuiltPath.pathExists then
    if inRepo && (!needBuild || prebuilt) then return some prebuiltPath
    if !inRepo then if let (some a, some b) := (← readTrimmed? "lean-toolchain", ← readTrimmed? (qh / "lean-toolchain")) then if a == b then return some prebuiltPath
  let target := if inRepo then "qedjs" else "qed/qedjs"
  if needBuild then
    if (← shLakeBuildFast #[target]) != 0 then return none
  if ← andB inRepo prebuiltPath.pathExists then return some prebuiltPath
  return (← lakeQueryPaths #[target]).bind (·[0]?.map FilePath.mk)

structure QedjsEnv where
  bin      : FilePath
  leanPath : String

def resolveQedjsEnv (needBuild : Bool := true) (prebuilt : Bool := false) : IO (Option QedjsEnv) := do
  let some bin ← resolveQedjsBin needBuild prebuilt | return none
  let some leanPath ← lakeEnvLeanPath | return none
  return some { bin, leanPath }

private def QedjsEnv.envWith (q : QedjsEnv) (extraPath : Option String) : Array (String × Option String) :=
  #[("LEAN_PATH", some (extraPath.elim q.leanPath (s!"{·}:{q.leanPath}")))]

def QedjsEnv.run (q : QedjsEnv) (args : Array String) (quiet : Bool := false) (extraPath : Option String := none) : IO Bool := do
  let e := q.envWith extraPath; return (← if quiet then shQuiet q.bin.toString args e else sh q.bin.toString args e) == 0

def QedjsEnv.runOut (q : QedjsEnv) (args : Array String) (quiet : Bool := false) (extraPath : Option String := none) : IO (Bool × String) := do
  let (code, out) ← shOut q.bin.toString args (q.envWith extraPath)
  if code != 0 then IO.eprint out; lastBuildErrorRef.set out
  else if !quiet then
    (out.splitOn "\n").forM fun line => let t := line.cliTrim; if !t.isEmpty && !t.startsWith "HAS_CSS:" && !t.startsWith "STYLESHEET:" then IO.println line else pure ()
  return (code == 0, out)

@[noinline] def QedjsEnv.runTempJson (q : QedjsEnv) (dir : FilePath) (fileName errPrefix jsonErrPrefix : String)
    (mkArgs : FilePath → Array String) : ExceptT String IO Qed.Json := do
  IO.FS.createDirAll dir
  let dirReal ← IO.FS.realPath dir
  let outPath := dir / fileName
  if ← outPath.pathExists then throw s!"unexpected existing temp file `{outPath}`"
  let ioAct : IO (Except String Qed.Json) := try
    let (code, out) ← shOut q.bin.toString (mkArgs outPath) (q.envWith none)
    if code != 0 then pure (.error s!"{errPrefix}: {out.cliTrim}")
    else do
      let realOut ← IO.FS.realPath outPath
      if !realOut.toString.startsWith (dirPrefix dirReal) then
        pure (.error s!"temp file resolved outside `{dirReal}`")
      else
        pure <| (Qed.Json.parse (← IO.FS.readFile realOut).cliTrim).mapError (s!"{jsonErrPrefix}: {·}")
  finally removeIfExists outPath
  ExceptT.mk ioAct

end Qed.Cli
end
