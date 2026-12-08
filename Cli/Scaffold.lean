module
prelude
public import Cli.Common
public import Cli.Setup

public section
open System (FilePath)

namespace Qed.Cli

def cmdDoctor : IO UInt32 := do
  IO.println s!"qed doctor (v{qedVersion}):"
  for c in ["lean", "lake"] do IO.println s!"  {if ← onPath c then green "✓" else red "✗"} {c}"
  let fw ← frameworkHome
  let hasSdk ← sdkHasArtifacts fw
  IO.println s!"  {if hasSdk then green "✓" else red "✗"} qed-sdk ({fw})"
  IO.println s!"  {if ← onPath "cargo" then green "✓" else yellow "·"} cargo (optional; only needed when building Qed from source)"
  return 0

def cmdClean : IO UInt32 := do discard <| sh "lake" #["clean"]; discard <| sh "rm" #["-rf", distDir.toString, ".qed"]; IO.println (green "✓ cleaned"); return 0

def cmdNew (dir : String) : IO UInt32 := do
  let root : FilePath := dir
  if ← root.pathExists then IO.eprintln (red s!"{dir} already exists"); return 1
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

private def renderUsageSection (title : String) (rows : List (String × String)) : String :=
  s!"{title}:\n" ++ String.join (rows.map fun (c, d) => s!"  {c}{spaces (15 - c.length)}{d}\n")

def usage : IO UInt32 := do
  IO.print <| s!"qed v{qedVersion}, a verified full-stack web toolchain\n\nUsage: qed <command>\n\n" ++
    "\n".intercalate [
      renderUsageSection "Core" [
        ("new <dir>", "scaffold a new .qed app"),
        ("dev", "watch + rebuild + serve with live-reload"),
        ("build", "production build → dist/ (JS client + native server, verified)"),
        ("start [dir]", "serve the production build (default: dist/)"),
        ("check", "verify proofs + no-sorry + axioms"),
        ("test", "run the native test suite (if present)"),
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
