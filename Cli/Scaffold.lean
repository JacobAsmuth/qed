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

private def copyFileRaw (src dst : FilePath) (exec : Bool := false) : IO Unit := do
  if let some parent := dst.parent then IO.FS.createDirAll parent
  IO.FS.writeBinFile dst (← IO.FS.readBinFile src)
  if exec then
    let rx : IO.AccessRight := { read := true, execution := true }
    IO.setAccessRights dst { user := { read := true, write := true, execution := true }, group := rx, other := rx }

private def copyFileIfExists (src dst : FilePath) (exec : Bool := false) : IO Unit := do if ← src.pathExists then copyFileRaw src dst exec

private partial def copyTree (src dst : FilePath) : IO Unit := do
  let md ← src.metadata
  if md.type == .dir then IO.FS.createDirAll dst; for entry in ← src.readDir do copyTree entry.path (dst / entry.fileName)
  else if md.type == .file then copyFileRaw src dst

private def copyTreeIfExists (src dst : FilePath) : IO Unit := do if ← src.pathExists then copyTree src dst
private def copyWithSufs (srcDir dstDir : FilePath) (base : String) (sufs : List String) : IO Unit := do
  for suf in sufs do copyFileIfExists (srcDir / (base ++ suf)) (dstDir / (base ++ suf))

private def extractLeanLibBlock (lakeSrc libName : String) : Except String String :=
  let block := extractLakeLibLines lakeSrc libName
  if block.isEmpty then .error s!"could not find `lean_lib {libName}` block in source lakefile.toml"
  else .ok ("\n".intercalate block)

def renderStagedLakefile (lakeSrc : String) : Except String String := do
  let elabBlock ← extractLeanLibBlock lakeSrc "QedElab"
  let rtBlock ← extractLeanLibBlock lakeSrc "QedRuntime"
  let srvBlock ← extractLeanLibBlock lakeSrc "QedServer"
  pure <| "name = \"qed\"\ndefaultTargets = [\"Qed\"]\n\n[[input_file]]\nname = \"libqed_server\"\npath = \".lake/build/lib/libqed_server.a\"\n\n[[lean_lib]]\nname = \"Qed\"\n\n" ++ elabBlock ++ "\n\n" ++ rtBlock ++ "\n\n" ++ srvBlock ++ "\n"

def cmdStageSdk (args : List String) : IO UInt32 := do
  let (flags, pos) := args.partition (·.startsWith "-")
  unless flags.all (fun f => f == "--no-bins" || f == "--strip") && pos.length == 1 do
    IO.eprintln "usage: qed stage-sdk <dir> [--no-bins] [--strip]"; return 1
  let (dst, home) := (FilePath.mk pos[0]!, ← frameworkHome)
  let some lakePath ← findLakefile? home | do IO.eprintln (red s!"cannot find Qed framework lakefile.toml at `{home}` (set QED_HOME)"); return 1
  let libDir := home / ".lake" / "build" / "lib"
  let shExt := if System.Platform.isOSX then "dylib" else "so"
  for req in [libDir / "libqed_server.a", libDir / "libqed_QedRuntime.a", libDir / "libqed_QedServer.a",
      libDir / s!"libqed_QedRuntime.{shExt}", libDir / s!"libqed_QedElab.{shExt}",
      libDir / "lean" / "Qed.olean", libDir / "lean" / "QedElab.olean"] do
    unless ← req.pathExists do IO.eprintln (red s!"missing prebuilt artifact `{req}`; run `./scripts/qed check && lake build QedRuntime:static QedServer:static` first"); return 1
  let stagedLake ← match renderStagedLakefile (← IO.FS.readFile lakePath) with | .ok s => pure s | .error e => IO.eprintln (red e); return 1
  step s!"staging prebuilt Qed SDK into {dst}"; IO.FS.createDirAll dst; IO.FS.writeFile (dst / "lakefile.toml") stagedLake
  for rel in [FilePath.mk "lean-toolchain", "Qed.lean", "QedElab.lean", FilePath.mk "scripts" / "axioms.lean"] do copyFileIfExists (home / rel) (dst / rel)
  for dir in ["Qed", "QedElab", "runtime"] do copyTreeIfExists (home / dir) (dst / dir)
  let dstLib := dst / ".lake" / "build" / "lib"
  for base in ["libqed_server.a", "libqed_Qed.a", "libqed_QedRuntime.a", "libqed_QedServer.a",
      s!"libqed_Qed.{shExt}", s!"libqed_QedRuntime.{shExt}", s!"libqed_QedElab.{shExt}"] do
    copyWithSufs libDir dstLib base ["", ".hash", ".rsp", ".trace"]
  for (sub, sufs) in [(FilePath.mk "lib" / "lean", [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig", ".ilean", ".trace"]),
      (FilePath.mk "ir", [".c", ".c.o", ".c.o.export", ".c.o.noexport", ".setup.json", ".trace", ".c.trace"])] do
    let (sDir, dDir) := (home / ".lake" / "build" / sub, dst / ".lake" / "build" / sub)
    for root in ["Qed", "QedElab"] do
      copyWithSufs sDir dDir root sufs; copyTreeIfExists (sDir / root) (dDir / root)
  if !flags.contains "--no-bins" then
    for b in ["qed", "qedjs"] do
      let dstBin := dst / ".lake" / "build" / "bin" / b
      copyFileIfExists (home / ".lake" / "build" / "bin" / b) dstBin (exec := true)
      if flags.contains "--strip" then
        if ← dstBin.pathExists then
          let stripArgs := if b == "qedjs" then #["-S", dstBin.toString]
            else if System.Platform.isOSX then #["-x", dstBin.toString] else #["-s", dstBin.toString]
          discard <| shOut "strip" stripArgs
  IO.println (green s!"✓ staged prebuilt Qed SDK at {dst}/"); return 0

def usage : IO UInt32 := do
  IO.print <| s!"qed v{qedVersion}, a verified full-stack web toolchain\n\nUsage: qed <command>\n\n" ++ String.join ([
    ("dev", "watch + rebuild + serve with live-reload"),
    ("build", "production build → dist/ (JS client + native server, verified)"),
    ("client [out]", "generate a typed client SDK (`--lang ts`, `--mod`, `--server`)"),
    ("start|preview", "serve the build"), ("serve <dir>", "serve a static directory natively"),
    ("lsp", "start the Qed Language Server (stdio JSON-RPC over lake serve)"),
    ("setup", "download & cache Lean (elan) and the prebuilt Qed SDK"),
    ("manifest", "emit & validate qed_deploy.json infrastructure manifest"),
    ("login", "authenticate this CLI with Qed Cloud (browser device flow)"),
    ("logout", "revoke token and remove stored Qed Cloud credentials"),
    ("whoami", "show the logged-in Qed Cloud account"),
    ("deploy", "deploy to hosted Qed Cloud (or `--local-gcp` for direct GCP deploy)"),
    ("migrate", "diff, plan, verify, or migrate Postgres DB (online, atomic, or --from/--to)"),
    ("status [app]", "show deployed apps, statuses, and URLs"),
    ("logs <target>", "view or follow (`-f`) deployment or `--runtime` logs"),
    ("cancel <id>", "cancel a queued or in-progress deployment"),
    ("secrets", "manage app secrets (`list` | `set` | `delete`)"),
    ("rollback", "roll back an app to a previous deployment"),
    ("dev-auth [p]", "run local ES256 OIDC dev identity provider"),
    ("stage-sdk <d>", "stage prebuilt Qed SDK (`Qed`, `QedRuntime`, `QedServer`, `libqed_server.a`) for containers"),
    ("test", "run the native test suite (if present)"), ("check", "verify proofs + no-sorry + axioms"),
    ("clean", "remove build outputs"), ("new <dir>", "scaffold a new .qed app"),
    ("doctor", "report which dependencies are present")].map fun (c, d) => s!"  {c}{spaces (15 - c.length)}{d}\n")
  return 0

end Qed.Cli
end
