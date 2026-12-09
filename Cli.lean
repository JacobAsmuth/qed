module
prelude
public import Qed.Prelude
import Cli.Common
import Cli.Setup
import Cli.Lsp
import Cli.Verify
import Cli.Build
import Cli.Cloud
import Cli.Deploy
import Cli.Migrate
import Cli.Scaffold

open Qed.Cli
open System (FilePath)

private def defaultBaselineCheck (q : QedjsEnv) (mod : String) (strict noVerifyCache : Bool) : IO Bool := do
  if !(← defaultBaselinePath.pathExists) then return true
  checkBaselineCompat q mod defaultBaselinePath (strict := strict) (noVerifyCache := noVerifyCache)

private def defaultBuildHooks : BuildHooks := {
  startVerify? := some fun mod extraLakeTargets prod noVerifyCache => do
    let some (q?, post) ← startVerifyPostBuild (checkExterns := false) (extraLakeTargets := extraLakeTargets) (targetMod? := some mod) (strictBaseline := prod) (baselineCheck? := some defaultBaselineCheck) (noVerifyCache := noVerifyCache) | return none
    let vMods ← kernelVerifyTarget (some mod)
    return some (q?, vMods, post),
  migrateDev? := some fun mod => (· == 0) <$> cmdMigrate ["--skip-build", "--env", "dev", "--mod", mod],
  onDevReload := do if ← isInRepo then discard effectsCovered
}

private def hasQedTestExe : IO Bool := do
  if ← (FilePath.mk "lakefile.toml").pathExists then
    let src ← IO.FS.readFile "lakefile.toml"
    return (splitTomlBlocks src).any fun blk =>
      blk.head?.any (stripTomlComment · == "[[lean_exe]]") &&
      blk.any (tomlStrVal? · "name" == some "qedtest")
  if ← (FilePath.mk "lakefile.lean").pathExists then
    let src ← IO.FS.readFile "lakefile.lean"
    return (src.splitOn "\n").any fun l =>
      let t := l.cliTrim
      t.startsWith "lean_exe qedtest" || t.startsWith "lean_exe «qedtest»"
  return false

private def discoverUserTestMods (rootMod : String) : IO (Array String) := do
  let lfSrc? ← readTrimmed? "lakefile.toml"
  let roots := (lfSrc?.bind stagedLeanRoots?).getD #[rootMod]
  let mut mods : Array String := #[]
  let addMod (m : String) (arr : Array String) : Array String :=
    if m == rootMod || arr.contains m then arr else arr.push m
  for r in roots do
    let rDir := r.replace "." "/"
    for stem in #[s!"{rDir}/Tests", s!"{rDir}/Test"] do
      if ← orB (← (FilePath.mk (stem ++ ".qed")).pathExists) ((FilePath.mk (stem ++ ".lean")).pathExists) then
        mods := addMod (stem.replace "/" ".") mods
    if r == "Tests" || r == "Test" then
      if ← orB (← (FilePath.mk (r ++ ".qed")).pathExists) ((FilePath.mk (r ++ ".lean")).pathExists) then
        mods := addMod r mods
      let subDir := FilePath.mk r
      if ← subDir.isDir then
        for f in (← collect subDir "qed") ++ (← collect subDir "lean") do
          if let some st := stripSrcExt? (relFromRoot "." f) then
            mods := addMod (st.replace "/" ".") mods
  return mods

private def cmdCheck (runMem : Bool := false) (noVerifyCache : Bool := false) (mod? : Option String := none) : IO UInt32 := do
  if !(← verify (checkExterns := true) (targetMod? := mod?) (strictBaseline := false) (baselineCheck? := some defaultBaselineCheck) (noVerifyCache := noVerifyCache)) then
    IO.eprintln (red "✗ verification failed"); return 1
  if runMem then
    let script := (← frameworkHome) / "scripts" / "check_mem.py"
    if ← script.pathExists then
      step "running memory canaries"
      let rc ← sh "python3" #[script.toString]
      if rc != 0 then IO.eprintln (red "✗ memory canary failed"); return rc
  IO.println (green "✓ verified"); return 0

private def cmdTest (testArgs : List String := []) : IO UInt32 := do
  if testArgs == ["--help"] || testArgs == ["-h"] then return ← showCmdHelp "test"
  let inRepo ← isInRepo
  let hasExe ← if inRepo then pure true else hasQedTestExe
  if hasExe then
    let targets := #["qedtest", "qed/QedServer:static", "qed/QedRuntime:static", "qed/libqed_server"] ++
      (if inRepo then #["+QedTests.AuthChecks:c.o",
        "+QedTests.DbChecksCore:c.o", "+QedTests.WebEssentialsFixture:c.o", "+Examples.CloudBooks:c.o", "+Examples.LiveRoom:c.o"] else #[])
    if !(← verify (extraLakeTargets := targets) (strictBaseline := false) (baselineCheck? := some defaultBaselineCheck)) then
      IO.eprintln (red "✗ verification failed"); return 1
    step "running tests"
    let some lp ← lakeEnvLeanPath | return 1
    return ← sh (FilePath.mk ".lake" / "build" / "bin" / "qedtest").toString testArgs.toArray #[("LEAN_PATH", some lp)]
  match parseCliFlags (σ := Bool × Bool × Option String) (.forCmd "qed test" [
    .bool ["--no-verify-cache"] (fun (_, h, m) => (true, h, m)),
    .bool ["--help", "-h"] (fun (nvc, _, m) => (nvc, true, m)),
    validModFlagSpec (fun (nvc, h, _) v => (nvc, h, some v))] false) (false, false, none) testArgs with
  | .error e => IO.eprintln (red s!"✗ {e}"); return 1
  | .ok ((noVerifyCache, showHelp, mod?), _) =>
      if showHelp then return ← showCmdHelp "test"
      let rootMod ← mod?.elim jsRoot pure
      let extraMods ← discoverUserTestMods rootMod
      if !(← verify (checkExterns := true) (extraLakeTargets := extraMods) (targetMod? := some rootMod)
          (strictBaseline := false) (baselineCheck? := some defaultBaselineCheck) (noVerifyCache := noVerifyCache)) then
        IO.eprintln (red "✗ tests/verification failed"); return 1
      let allMods := #[rootMod] ++ extraMods
      IO.println (green s!"✓ verified proofs & examples in {", ".intercalate allMods.toList}")
      return 0

private def parsePortVal (v : String) : Except String String :=
  match v.toNat? with
  | some n => if 1 ≤ n && n ≤ 65535 then .ok (toString n) else .error s!"invalid port `{redactArg v}` (expected 1..65535)"
  | none => .error s!"invalid port `{redactArg v}` (expected 1..65535)"

private def parseHostVal (v : String) : Except String String :=
  if !v.isEmpty && !v.startsWith "-" && !Qed.Cloud.Env.hasCtrlOrWs v "" then .ok v
  else .error s!"invalid `--host` value `{redactArg v}`"

private def parseDevExtFlag (raw : String) : Except String String :=
  match raw.splitOn "=" with
  | svc :: rest@(_ :: _) =>
      let url := "=".intercalate rest
      if !svc.isEmpty && Qed.Cloud.isLoopbackOrigin url then .ok raw
      else .error s!"invalid `--dev-ext` override `{redactArg raw}` (expected `<Service>=<loopback-origin>`, e.g. `Stripe=http://127.0.0.1:4010`)"
  | _ => .error s!"invalid `--dev-ext` override `{redactArg raw}` (expected `<Service>=<loopback-origin>`)"

private structure BuildCliOpts where
  (dev noVerify prebuilt sourceMap noVerifyCache showHelp : Bool := false)
  (mod? outDir? : Option String := none)

public def main (args : List String) : IO UInt32 := do
  let unknown : IO UInt32 := do IO.eprintln s!"unknown command: {" ".intercalate args}"; discard usage; return 1
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] => usage
  | ["help", sub] =>
      if sub == "migrate" then cmdMigrate ["--help"] else showCmdHelp sub
  | [cmd, "--help"] | [cmd, "-h"] =>
      if cmd == "migrate" then cmdMigrate ["--help"]
      else if (cmdHelp? cmd).isSome then showCmdHelp cmd
      else unknown
  | ["--version"] | ["-V"] => do IO.println s!"qed {qedVersion}"; return 0
  | ["clean"]      => cmdClean
  | ["doctor"]     => cmdDoctor
  | ["lsp"]        => Lsp.cmdLsp
  | ["new", dir]   => cmdNew dir
  | ["new"]        => IO.eprintln "missing project directory: usage: qed new <dir>"; return 1
  | cmd :: rest =>
      if let some act := cloudCmds.lookup cmd then runExceptCmd (act rest)
      else match cmd with
        | "fmt" => cmdFmt rest
        | "dev" =>
            match parseCliFlags (σ := DevCliOpts × Bool) (.forCmd "qed dev" [
              validModFlagSpec (fun (o, h) v => ({ o with mod? := some v }, h)),
              .val ["--port", "-p"] (fun (o, h) v => (parsePortVal v).map fun p => ({ o with port? := some p }, h)),
              .val ["--host"] (fun (o, h) v => (parseHostVal v).map fun host => ({ o with host? := some host }, h)),
              .val ["--dev-ext"] (fun (o, h) v => (parseDevExtFlag v).map fun p => ({ o with devExts := o.devExts.push p }, h)),
              .bool ["--help", "-h"] (fun (o, _) => (o, true))] false) ({}, false) rest with
            | .ok ((opts, showHelp), _) => if showHelp then showCmdHelp "dev" else cmdDev defaultBuildHooks opts
            | .error e => IO.eprintln (red s!"✗ {e}"); return 1
        | "start" => cmdStart rest
        | "test" => cmdTest rest
        | "check" =>
            match parseCliFlags (σ := Bool × Bool × Bool × Option String) (.forCmd "qed check" [
              .bool ["--mem"] (fun (_, nvc, h, m) => (true, nvc, h, m)),
              .bool ["--no-verify-cache"] (fun (rm, _, h, m) => (rm, true, h, m)),
              .bool ["--help", "-h"] (fun (rm, nvc, _, m) => (rm, nvc, true, m)),
              validModFlagSpec (fun (rm, nvc, h, _) v => (rm, nvc, h, some v))] false) (false, false, false, none) rest with
            | .ok ((runMem, noVerifyCache, showHelp, mod?), _) =>
                if showHelp then showCmdHelp "check" else cmdCheck (runMem := runMem) (noVerifyCache := noVerifyCache) (mod? := mod?)
            | .error e => IO.eprintln (red s!"✗ {e}"); return 1
        | "build" =>
            match parseCliFlags (σ := BuildCliOpts) (.forCmd "qed build" [
              .bool ["--dev"] ({ · with dev := true }),
              .bool ["--no-verify"] ({ · with noVerify := true }),
              .bool ["--prebuilt"] ({ · with prebuilt := true }),
              .bool ["--sourcemap"] ({ · with sourceMap := true }),
              .bool ["--no-verify-cache"] ({ · with noVerifyCache := true }),
              .bool ["--help", "-h"] ({ · with showHelp := true }),
              validModFlagSpec (fun o v => { o with mod? := some v }),
              .val ["--out"] (fun o v =>
                if !v.isEmpty && !v.startsWith "-" then .ok { o with outDir? := some v }
                else .error s!"invalid `--out` directory `{redactArg v}`")] false) {} rest with
            | .ok (o, _) =>
                if o.showHelp then showCmdHelp "build"
                else if (!o.noVerify && !o.prebuilt && o.outDir?.isNone) || o.dev then
                  cmdBuild defaultBuildHooks (prod := !o.dev) (skipVerify := o.noVerify) (sourceMap := o.sourceMap)
                    (mod? := o.mod?) (outDir? := o.outDir?.map FilePath.mk) (prebuilt := o.prebuilt) (noVerifyCache := o.noVerifyCache)
                else
                  IO.eprintln (red "✗ `--no-verify`, `--prebuilt`, and `--out` require `--dev`"); return 1
            | .error e => IO.eprintln (red s!"✗ {e}"); return 1
        | "deploy"    => cmdDeploy rest fun mod outDir noVerifyCache => cmdBuild defaultBuildHooks (prod := true) (mod? := some mod) (outDir? := some outDir) (noVerifyCache := noVerifyCache)
        | "migrate"   => cmdMigrate rest
        | "setup"     => cmdSetup rest
        | _           => unknown
