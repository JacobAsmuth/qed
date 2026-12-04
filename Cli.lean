module
prelude
public import Qed.Prelude
import Cli.Common
import Cli.Verify
import Cli.Build
import Cli.DevAuth
import Cli.Cloud
import Cli.Deploy
import Cli.Migrate
import Cli.Scaffold

open Qed.Cli
open System (FilePath)

private def defaultBaselineCheck (q : QedjsEnv) (mod : String) (strict : Bool) : IO Bool := do
  if !(← defaultBaselinePath.pathExists) then return true
  checkBaselineCompat q mod defaultBaselinePath (strict := strict)

private def defaultBuildHooks : BuildHooks := {
  startVerify? := some fun mod extraLakeTargets prod => do
    let some (q?, post) ← startVerifyPostBuild (checkExterns := false) (extraLakeTargets := extraLakeTargets) (targetMod? := some mod) (strictBaseline := prod) (baselineCheck? := some defaultBaselineCheck) | return none
    let (vMods, skipFw) ← kernelVerifyTarget (some mod)
    return some (q?, vMods, skipFw, post),
  onDevReload := do if ← isInRepo then discard effectsCovered
}

private def cmdCheck (runMem : Bool := false) : IO UInt32 := do
  if !(← verify (checkExterns := true) (strictBaseline := false) (baselineCheck? := some defaultBaselineCheck)) then
    IO.eprintln (red "✗ verification failed"); return 1
  if runMem then
    let script := (← frameworkHome) / "scripts" / "check_mem.py"
    if ← script.pathExists then
      step "running memory canaries"
      let rc ← sh "python3" #[script.toString]
      if rc != 0 then IO.eprintln (red "✗ memory canary failed"); return rc
  IO.println (green "✓ verified"); return 0

private def cmdTest : IO UInt32 := do
  let targets := #["qedtest", "qed/QedServer:static", "qed/QedRuntime:static", "qed/libqed_server"] ++
    (if ← isInRepo then #["+QedTests.AuthChecks:c.o",
      "+QedTests.DbChecks:c.o", "+QedTests.WebEssentialsFixture:c.o", "+Examples.CloudBooks:c.o", "+Examples.LiveRoom:c.o"] else #[])
  if !(← verify (extraLakeTargets := targets) (strictBaseline := false) (baselineCheck? := some defaultBaselineCheck)) then
    IO.eprintln (red "✗ verification failed"); return 1
  step "running tests"
  let some lp ← lakeEnvLeanPath | return 1
  sh (FilePath.mk ".lake" / "build" / "bin" / "qedtest").toString #[] #[("QED_SKIP_VERIFY", some "1"), ("QED_PREBUILT", some "1"), ("LEAN_PATH", some lp)]

private def cmdDevAuth (args : List String) : IO UInt32 := do
  let port := parsePort (args.getD 0 "8001") 8001
  IO.println (green s!"qed dev-auth → http://127.0.0.1:{port}   (local ES256 OIDC IdP)")
  DevAuth.runDevAuthServer port

public def main (args : List String) : IO UInt32 := do
  let unknown : IO UInt32 := do IO.eprintln s!"unknown command: {" ".intercalate args}"; discard usage; return 1
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] => usage
  | ["dev"]        => cmdDev defaultBuildHooks
  | ["start"] | ["preview"] => cmdStart
  | ["test"]       => cmdTest
  | ["check"]          => cmdCheck
  | ["check", "--mem"] => cmdCheck (runMem := true)
  | ["clean"]      => cmdClean
  | ["doctor"]     => cmdDoctor
  | ["new", dir]   => cmdNew dir
  | ["new"]        => IO.eprintln "missing project directory: usage: qed new <dir>"; return 1
  | cmd :: rest =>
      if let some act := cloudCmds.lookup cmd then runExceptCmd (act rest)
      else match cmd with
        | "build" =>
            match parseCliFlags (σ := Bool × Bool × Bool × Option String) {
              flags := [
                .bool ["--dev"] (fun (_, nv, sm, m) => (true, nv, sm, m)),
                .bool ["--no-verify"] (fun (d, _, sm, m) => (d, true, sm, m)),
                .bool ["--sourcemap"] (fun (d, nv, _, m) => (d, nv, true, m)),
                .val ["--mod"] (fun (d, nv, sm, _) v =>
                  if Qed.Cloud.Protocol.isValidModuleName v then .ok (d, nv, sm, some v)
                  else .error s!"invalid `--mod` module name `{redactArg v}`")],
              allowPos := false,
              unknownErr := fun f => s!"unknown `qed build` flag: `{redactArg f}`" } (false, false, false, none) rest with
            | .ok ((dev, noVerify, sourceMap, mod?), _) =>
                if !noVerify || dev then cmdBuild defaultBuildHooks (prod := !dev) (skipVerify := noVerify) (sourceMap := sourceMap) (mod? := mod?)
                else unknown
            | .error e => IO.eprintln (red s!"✗ {e}"); return 1
        | "serve"     => cmdServe rest
        | "manifest"  => cmdManifest rest
        | "deploy"    => cmdDeploy rest fun mod outDir => cmdBuild defaultBuildHooks (prod := true) (mod? := some mod) (outDir? := some outDir)
        | "migrate"   => cmdMigrate rest
        | "dev-auth"  => cmdDevAuth rest
        | "stage-sdk" => cmdStageSdk rest
        | _           => unknown
