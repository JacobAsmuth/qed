module
prelude
public import Cli.Common
public import Cli.Setup

public section
open System (FilePath)

namespace Qed.Cli

private def checkLocalPg : IO (Bool × String) := do
  if let some qh ← qedCacheHome? then
    let cached := qh / "pg" / "19.0.0" / "bin" / "pg_ctl"
    if ← cached.pathExists then return (true, s!"cached ({cached})")
  if ← onPath "pg_ctl" then return (true, "on PATH")
  return (false, "not cached yet (auto-downloaded on first `dev local` DB run)")

def cmdDoctor : IO UInt32 := do
  IO.println s!"qed doctor (v{qedVersion}):"
  let mut healthy := true
  let hasLean ← onPath "lean"
  let hasLake ← onPath "lake"
  if !hasLean || !hasLake then healthy := false
  let leanVer ← if hasLean then do
      let (rc, out) ← shOut "lean" #["--version"]
      pure (if rc == 0 then ((out.splitOn "\n").headD "").cliTrim else "")
    else pure ""
  let tc? ← readTrimmed? "lean-toolchain"
  let tcWarn := match tc? with
    | some tc =>
        let want := ((tc.splitOn ":").getLastD tc).trimAscii.toString
        let wantNum := if want.startsWith "v" then (want.drop 1).toString else want
        if hasLean && !leanVer.isEmpty && !wantNum.isEmpty && !leanVer.contains wantNum then
          s!" (mismatch with lean-toolchain `{tc}`)"
        else ""
    | none => ""
  IO.println s!"  {if hasLean then green "✓" else red "✗"} lean{if leanVer.isEmpty then "" else s!" ({leanVer})"}{if tcWarn.isEmpty then "" else yellow tcWarn}"
  IO.println s!"  {if hasLake then green "✓" else red "✗"} lake"
  let fw ← frameworkHome
  let hasSdk ← sdkHasArtifacts fw
  if !hasSdk then healthy := false
  IO.println s!"  {if hasSdk then green "✓" else red "✗"} qed-sdk ({fw})"
  if ← (FilePath.mk "lakefile.toml").pathExists then
    let lf ← IO.FS.readFile "lakefile.toml"
    if lf.contains ".qed/sdk" then
      let linkOk ← (FilePath.mk ".qed" / "sdk" / "lakefile.toml").pathExists
      IO.println s!"  {if linkOk then green "✓" else yellow "·"} .qed/sdk symlink ({if linkOk then "ok" else "run `qed check` or `qed dev` to link"})"
  let hasLeanc := (← resolveLeancBin).isSome
  IO.println s!"  {if hasLeanc then green "✓" else yellow "·"} leanc (C linker for native servers)"
  let (hasPg, pgNote) ← checkLocalPg
  IO.println s!"  {if hasPg then green "✓" else yellow "·"} postgres 19 ({pgNote})"
  let hasSha ← orB (← onPath "sha256sum") (onPath "shasum")
  let hasCurl ← onPath "curl"
  let hasTar ← onPath "tar"
  IO.println s!"  {if hasCurl && hasTar && hasSha then green "✓" else yellow "·"} archive tools (curl/tar/sha256)"
  IO.println s!"  {if ← onPath "cargo" then green "✓" else yellow "·"} cargo (optional; only needed when building Qed from source)"
  return if healthy then 0 else 1

def cmdClean : IO UInt32 := do discard <| sh "lake" #["clean"]; discard <| sh "rm" #["-rf", distDir.toString, ".qed"]; IO.println (green "✓ cleaned"); return 0

def cmdNew (dir : String) : IO UInt32 := do
  if dir.isEmpty || dir.startsWith "-" then
    IO.eprintln (red s!"✗ invalid project directory `{redactArg dir}`: usage: qed new <dir>"); return 1
  let root : FilePath := dir
  if ← root.pathExists then IO.eprintln (red s!"{dir} already exists"); return 1
  if !(← isInRepo) then
    if !(← ensureElanInstalled) then return 1
  let some sdk ← ensureSdkReady | return 1
  step s!"scaffolding {dir}"; IO.FS.createDirAll root
  IO.FS.writeFile (root / "lean-toolchain") (← IO.FS.readFile (sdk / "lean-toolchain"))
  IO.FS.writeFile (root / ".gitignore") ".lake/\n.qed/\ndist/\n"
  IO.FS.writeFile (root / "lakefile.toml")
    "name = \"app\"\ndefaultTargets = [\"App\"]\n\n[[require]]\nname = \"qed\"\npath = \".qed/sdk\"\n\n[[lean_lib]]\nname = \"App\"\nsrcDir = \".qed/src\"\n"
  IO.FS.writeFile (root / "App.qed")
    "component Quantity:\n  state quantity = 1\n  action increase:\n    if quantity < 10: quantity += 1\n  action decrease:\n    if quantity > 1: quantity -= 1\n  invariant inRange: 1 <= quantity <= 10\n  view:\n    <div>\n      <button onClick={.decrease}>-</button>\n      <span>{quantity}</span>\n      <button onClick={.increase}>+</button>\n    </div>\n"
  if !(← ensureProjectSdkLink root) then return 1
  IO.println (green s!"✓ created {dir}/"); IO.println s!"  next:  cd {dir} && qed dev"; return 0

private partial def readAllStdinLoop (stdin : IO.FS.Stream) (acc : ByteArray) : IO String := do
  let chunk ← stdin.read 65536
  if chunk.size == 0 then return (String.fromUTF8? acc).getD ""
  else readAllStdinLoop stdin (acc ++ chunk)

private def readAllStdin : IO String := do
  readAllStdinLoop (← IO.getStdin) ByteArray.empty

def cmdHelp? : String → Option String
  | "new" => some "Usage: qed new <dir>\n\nScaffold a new standalone .qed project linked to the cached Qed SDK.\n"
  | "dev" => some "Usage: qed dev [options]\n\nWatch .qed/.lean/.css sources, rebuild on save, and serve with HMR.\n\nOptions:\n  --mod <module>            Root module (default: auto-detected)\n  -p, --port <port>         HTTP port (default: $PORT or 8000)\n  --host <host>             Bind host (default: $HOST or 127.0.0.1)\n  --dev-ext <Svc=URL>       Override an `external` base URL with a loopback mock (repeatable)\n  -h, --help                Show this help\n"
  | "build" => some "Usage: qed build [options]\n\nCompile and verify production JS bundle, CSS, and native server into dist/.\n\nOptions:\n  --mod <module>            Root module (default: auto-detected)\n  --sourcemap               Emit production .mjs.map source maps\n  --no-verify-cache         Ignore verifier and toolchain caches\n  --dev                     Build unminified dev bundle into .qed/dev/\n  --no-verify               Skip verification gates (requires --dev)\n  --prebuilt                Reuse existing .olean/object files (requires --dev)\n  --out <dir>               Custom output directory (requires --dev)\n  -h, --help                Show this help\n"
  | "start" => some "Usage: qed start [dir] [port]\n\nServe a built production bundle or native server (default: dist/, $PORT or 8000).\n"
  | "check" => some "Usage: qed check [options]\n\nVerify all proofs, forbidden-tactic rules, axioms, externs, and isolation gates.\n\nOptions:\n  --mod <module>            Verify a specific root module\n  --mem                     Also run scripts/check_mem.py memory canaries (in-repo)\n  --no-verify-cache         Ignore verifier and toolchain caches\n  -h, --help                Show this help\n"
  | "test" => some "Usage: qed test [options] [suite...]\n\nVerify proofs and example traces in user projects, or run the native `qedtest` suite if configured.\n\nOptions:\n  --mod <module>            Root module to verify (user projects)\n  --no-verify-cache         Ignore verifier caches\n  --timing                  Print per-check timing (in-repo qedtest)\n  --jobs <n>                Max concurrent test suites (in-repo qedtest)\n  --list                    List available test suites (in-repo qedtest)\n  -h, --help                Show this help\n"
  | "fmt" => some "Usage: qed fmt [options] [path...]\n\nFormat .qed source files to canonical 2-space indentation and spacing.\n\nOptions:\n  --check                   Check formatting without modifying files (exit 1 if changes needed)\n  --stdin                   Read .qed source from stdin and write formatted output to stdout\n  -h, --help                Show this help\n"
  | "clean" => some "Usage: qed clean\n\nRemove Lake build artifacts, dist/, and .qed/ caches.\n"
  | "lsp" => some "Usage: qed lsp\n\nStart the Qed Language Server over stdio JSON-RPC (wrapping `lake serve`).\n"
  | "setup" => some "Usage: qed setup [--force] [--sdk-url <url>]\n\nInstall elan if missing and download/verify the prebuilt Qed SDK into ~/.qed/.\n"
  | "doctor" => some "Usage: qed doctor\n\nInspect Lean, Lake, Qed SDK, C linker, local PostgreSQL 19, and archive tool health.\n"
  | "deploy" => some "Usage: qed deploy [options]\n\nDeploy to hosted Qed Cloud (or pass `--local-gcp` for direct GCP Cloud Run deploy).\n\nHosted options:\n  --app <slug>  --env <env>  --pr <n>  --mod <module>  --deploy <name>  --no-wait\n"
  | "login" => some "Usage: qed login [--api <url>]\n\nAuthenticate this CLI with Qed Cloud via browser device flow.\n"
  | "logout" => some "Usage: qed logout [--api <url>]\n\nRevoke token and remove stored Qed Cloud credentials.\n"
  | "whoami" => some "Usage: qed whoami [--api <url>] [--token <tok>]\n\nShow the currently authenticated Qed Cloud account.\n"
  | "status" => some "Usage: qed status [app] [--api <url>] [--token <tok>]\n\nShow deployed Qed Cloud apps, statuses, and URLs.\n"
  | "logs" => some "Usage: qed logs <deployment-id> [-f|--follow]\n       qed logs <app-slug> --runtime [--env prod|staging|preview] [--pr <N>] [--severity info|warn|error|debug] [--search <q>] [-f]\n"
  | "cancel" => some "Usage: qed cancel <deployment-id> [--api <url>] [--token <tok>]\n\nCancel a queued or in-progress deployment.\n"
  | "secrets" => some "Usage: qed secrets list <app> [--env ...]\n       qed secrets set <app> <NAME|KEY=VALUE> [--env ...] [--value <val>]\n       qed secrets delete <app> <NAME> [--env ...]\n"
  | "rollback" => some "Usage: qed rollback <app> <deployment-id> [--api <url>] [--token <tok>]\n\nRoll back an app to a previous deployment.\n"
  | _ => none

def showCmdHelp (cmd : String) : IO UInt32 := do
  match cmdHelp? cmd with
  | some txt => IO.print txt; return 0
  | none => IO.eprintln (red s!"✗ unknown command `{redactArg cmd}`"); return 1

def cmdFmt (args : List String) : IO UInt32 := do
  match parseCliFlags (σ := Bool × Bool × Bool) (.forCmd "qed fmt" [
    .bool ["--check"] (fun (_, st, h) => (true, st, h)),
    .bool ["--stdin"] (fun (ck, _, h) => (ck, true, h)),
    .bool ["--help", "-h"] (fun (ck, st, _) => (ck, st, true))] true) (false, false, false) args with
  | .error e => IO.eprintln (red s!"✗ {e}"); return 1
  | .ok ((checkOnly, useStdin, showHelp), pos) =>
      if showHelp then return ← showCmdHelp "fmt"
      if useStdin then
        if !pos.isEmpty then
          IO.eprintln (red "✗ `--stdin` cannot be combined with file paths"); return 1
        let raw ← readAllStdin
        let formatted := formatQedSource raw
        if checkOnly then return if formatted == raw then 0 else 1
        IO.print formatted
        return 0
      let mut files : Array FilePath := #[]
      if pos.isEmpty then
        files := (← collectQedFiles ".").qsort (·.toString < ·.toString)
      else
        for arg in pos do
          let p : FilePath := arg
          if !(← p.pathExists) then
            IO.eprintln (red s!"✗ path not found: `{arg}`"); return 1
          if ← p.isDir then
            let sub := (← collectQedFiles p).qsort (·.toString < ·.toString)
            for f in sub do if !files.contains f then files := files.push f
          else if p.extension == some "qed" then
            if !files.contains p then files := files.push p
          else
            IO.eprintln (red s!"✗ expected a `.qed` file or directory, got `{arg}`"); return 1
      if files.isEmpty then
        IO.println (yellow "no .qed files found"); return 0
      let mut changed := 0
      for f in files do
        let raw ← IO.FS.readFile f
        let formatted := formatQedSource raw
        if formatted != raw then
          changed := changed + 1
          if checkOnly then
            IO.eprintln (yellow s!"would format {relFromRoot "." f}")
          else
            discard <| writeIfChanged f formatted
            IO.println s!"  formatted {relFromRoot "." f}"
      if checkOnly then
        if changed > 0 then
          IO.eprintln (red s!"✗ {changed} of {files.size} .qed file(s) need formatting (run `qed fmt`)"); return 1
        IO.println (green s!"✓ all {files.size} .qed file(s) formatted"); return 0
      if changed == 0 then
        IO.println (green s!"✓ {files.size} .qed file(s) already formatted")
      else
        IO.println (green s!"✓ formatted {changed} of {files.size} .qed file(s)")
      return 0

private def renderUsageSection (title : String) (rows : List (String × String)) : String :=
  s!"{title}:\n" ++ String.join (rows.map fun (c, d) => s!"  {c}{spaces (15 - c.length)}{d}\n")

def usage : IO UInt32 := do
  IO.print <| s!"qed v{qedVersion}, a verified full-stack web toolchain\n\nUsage: qed <command> [--help]\n\n" ++
    "\n".intercalate [
      renderUsageSection "Core" [
        ("new <dir>", "scaffold a new .qed app"),
        ("dev", "watch + rebuild + serve with live-reload"),
        ("build", "production build → dist/ (JS client + native server, verified)"),
        ("start [dir]", "serve the production build (default: dist/)"),
        ("check", "verify proofs + no-sorry + axioms"),
        ("test", "verify proofs/examples or run native test suite"),
        ("fmt [path]", "format .qed files (--check, --stdin)"),
        ("migrate", "diff, plan, verify, or migrate Postgres DB (online, atomic, or --from/--to)"),
        ("clean", "remove build outputs")],
      renderUsageSection "Cloud" [
        ("login", "authenticate this CLI with Qed Cloud (browser device flow)"),
        ("logout", "revoke token and remove stored Qed Cloud credentials"),
        ("whoami", "show the logged-in Qed Cloud account"),
        ("deploy", "deploy to hosted Qed Cloud (or `--local-gcp` for direct GCP deploy)"),
        ("status [app]", "show deployed apps, statuses, and URLs"),
        ("logs <target>", "view or follow (`-f`) deployment or `--runtime` logs"),
        ("cancel <id>", "cancel a queued or in-progress deployment"),
        ("secrets", "manage app secrets (`list` | `set` | `delete`)"),
        ("rollback", "roll back an app to a previous deployment")],
      renderUsageSection "Tooling" [
        ("lsp", "start the Qed Language Server (stdio JSON-RPC over lake serve)"),
        ("setup", "download & cache Lean (elan) and the prebuilt Qed SDK"),
        ("doctor", "report which dependencies are present")]]
  return 0

end Qed.Cli
end
