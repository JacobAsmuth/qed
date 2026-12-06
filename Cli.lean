module
prelude
public import Qed.Prelude
import Cli.Common
import Cli.Setup
import Cli.Lsp
import Cli.Verify
import Cli.Build
import Cli.DevAuth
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
    let (vMods, skipFw) ← kernelVerifyTarget (some mod)
    return some (q?, vMods, skipFw, post),
  migrateDev? := some fun mod => (· == 0) <$> cmdMigrate ["--skip-build", "--env", "dev", "--mod", mod],
  onDevReload := do if ← isInRepo then discard effectsCovered
}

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
  let targets := #["qedtest", "qed/QedServer:static", "qed/QedRuntime:static", "qed/libqed_server"] ++
    (if ← isInRepo then #["+QedTests.AuthChecks:c.o",
      "+QedTests.DbChecks:c.o", "+QedTests.WebEssentialsFixture:c.o", "+Examples.CloudBooks:c.o", "+Examples.LiveRoom:c.o"] else #[])
  if !(← verify (extraLakeTargets := targets) (strictBaseline := false) (baselineCheck? := some defaultBaselineCheck)) then
    IO.eprintln (red "✗ verification failed"); return 1
  step "running tests"
  let some lp ← lakeEnvLeanPath | return 1
  sh (FilePath.mk ".lake" / "build" / "bin" / "qedtest").toString testArgs.toArray #[("LEAN_PATH", some lp)]

private def cmdDevAuth (args : List String) : IO UInt32 := do
  let port := parsePort (args.getD 0 "8001") 8001
  IO.println (green s!"qed dev-auth → http://127.0.0.1:{port}   (local ES256 OIDC IdP)")
  DevAuth.runDevAuthServer port

private structure BuildCliOpts where
  (dev noVerify prebuilt sourceMap noVerifyCache : Bool := false)
  (mod? outDir? : Option String := none)

private def modFlagSpec {σ : Type} (set : σ → String → σ) : CliFlagSpec σ :=
  .val ["--mod"] fun o v =>
    if Qed.Cloud.Protocol.isValidModuleName v then .ok (set o v)
    else .error s!"invalid `--mod` module name `{redactArg v}`"

public def main (args : List String) : IO UInt32 := do
  let unknown : IO UInt32 := do IO.eprintln s!"unknown command: {" ".intercalate args}"; discard usage; return 1
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] => usage
  | ["start"] | ["preview"] => cmdStart
  | ["clean"]      => cmdClean
  | ["doctor"]     => cmdDoctor
  | ["lsp"]        => Lsp.cmdLsp
  | ["new", dir]   => cmdNew dir
  | ["new"]        => IO.eprintln "missing project directory: usage: qed new <dir>"; return 1
  | cmd :: rest =>
      if let some act := cloudCmds.lookup cmd then runExceptCmd (act rest)
      else match cmd with
        | "dev" =>
            match parseCliFlags (σ := Option String) {
              flags := [modFlagSpec fun _ v => some v],
              allowPos := false,
              unknownErr := fun f => s!"unknown `qed dev` flag: `{redactArg f}`",
              missingErr := fun f => s!"missing argument for `qed dev` flag: `{redactArg f}`" } none rest with
            | .ok (mod?, _) => cmdDev defaultBuildHooks mod?
            | .error e => IO.eprintln (red s!"✗ {e}"); return 1
        | "client" => cmdClient rest
        | "test" => cmdTest rest
        | "check" =>
            match parseCliFlags (σ := Bool × Bool × Option String) {
              flags := [
                .bool ["--mem"] (fun (_, nvc, m) => (true, nvc, m)),
                .bool ["--no-verify-cache"] (fun (rm, _, m) => (rm, true, m)),
                modFlagSpec (fun (rm, nvc, _) v => (rm, nvc, some v))],
              allowPos := false,
              unknownErr := fun f => s!"unknown `qed check` flag: `{redactArg f}`",
              missingErr := fun f => s!"missing argument for `qed check` flag: `{redactArg f}`" } (false, false, none) rest with
            | .ok ((runMem, noVerifyCache, mod?), _) => cmdCheck (runMem := runMem) (noVerifyCache := noVerifyCache) (mod? := mod?)
            | .error e => IO.eprintln (red s!"✗ {e}"); return 1
        | "build" =>
            match parseCliFlags (σ := BuildCliOpts) {
              flags := [
                .bool ["--dev"] ({ · with dev := true }),
                .bool ["--no-verify"] ({ · with noVerify := true }),
                .bool ["--prebuilt"] ({ · with prebuilt := true }),
                .bool ["--sourcemap"] ({ · with sourceMap := true }),
                .bool ["--no-verify-cache"] ({ · with noVerifyCache := true }),
                modFlagSpec (fun o v => { o with mod? := some v }),
                .val ["--out"] (fun o v =>
                  if !v.isEmpty && !v.startsWith "-" then .ok { o with outDir? := some v }
                  else .error s!"invalid `--out` directory `{redactArg v}`")],
              allowPos := false,
              unknownErr := fun f => s!"unknown `qed build` flag: `{redactArg f}`",
              missingErr := fun f => s!"missing argument for `qed build` flag: `{redactArg f}`" } {} rest with
            | .ok (o, _) =>
                if (!o.noVerify && !o.prebuilt && o.outDir?.isNone) || o.dev then
                  cmdBuild defaultBuildHooks (prod := !o.dev) (skipVerify := o.noVerify) (sourceMap := o.sourceMap)
                    (mod? := o.mod?) (outDir? := o.outDir?.map FilePath.mk) (prebuilt := o.prebuilt) (noVerifyCache := o.noVerifyCache)
                else
                  IO.eprintln (red "✗ `--no-verify`, `--prebuilt`, and `--out` require `--dev`"); return 1
            | .error e => IO.eprintln (red s!"✗ {e}"); return 1
        | "serve"     => cmdServe rest
        | "manifest"  => cmdManifest rest
        | "deploy"    => cmdDeploy rest fun mod outDir noVerifyCache => cmdBuild defaultBuildHooks (prod := true) (mod? := some mod) (outDir? := some outDir) (noVerifyCache := noVerifyCache)
        | "migrate"   => cmdMigrate rest
        | "dev-auth"  => cmdDevAuth rest
        | "setup"     => cmdSetup rest
        | "stage-sdk" => cmdStageSdk rest
        | _           => unknown
