module
prelude
public import Qed.Prelude
import QedTests.Native.Harness
import Cli.Build
import Cli.DevAuth
import Cli.Lsp
import Cli.Setup
import Cli.Watch
import Js.Backend
open System (FilePath)
open Qed.Server Qed.Cli.Watch

namespace QedTests.Native.CliScaffold

private def isHashedMjs (prefixStr s : String) : Bool :=
  s.startsWith s!"/{prefixStr}." && s.endsWith ".mjs" && s.length == prefixStr.length + 18

private def checkSourceMapJson (c : TestChecker) (tag : String) (mapPath : FilePath) (wantFile : String) (checkDetails : Bool := false) : IO Unit := do
  let existsF ← mapPath.pathExists; c.check s!"{tag} .mjs.map exists" existsF
  if !existsF then return
  let raw ← IO.FS.readFile mapPath
  c.expectOk s!"{tag} sourcemap valid JSON" (Qed.Json.parse raw) fun sm => do
    c.checkJsonInt s!"{tag} sourcemap version == 3" sm "version" 3
    c.checkJsonStr s!"{tag} sourcemap file == {wantFile}" sm "file" wantFile
    if checkDetails then
      c.checkJsonArr s!"{tag} sourcemap lists App.lean in sources" sm "sources" (fun xs => !xs.isEmpty && xs.any (·.str? == some "App.lean")) raw
      c.checkJsonArr s!"{tag} sourcemap has non-empty names" sm "names" (!·.isEmpty)
      c.checkJsonPath s!"{tag} sourcemap has non-empty VLQ mappings" sm "mappings" fun | .str m => !m.isEmpty && m.contains ";" | _ => false

private def extractExportedSpecSym? (line : String) : Option String :=
  if !line.startsWith "LEAN_EXPORT " || !line.contains "_spec__" then none
  else
    let before := (line.splitOn "(").headD ""
    let tok := ((before.splitOn " ").filter (!·.isEmpty)).getLastD ""
    if tok.startsWith "lp_qed_" then some tok else none

private def runSpecShimContractChecks (c : TestChecker) (root : FilePath) (scratch : String) : IO Unit := do
  let rtLib := root / ".lake" / "build" / "lib" / "libqed_QedRuntime.a"
  let srvLib := root / ".lake" / "build" / "lib" / "libqed_QedServer.a"
  let rtSyms ← Qed.Cli.readArchiveDefinedSyms #[rtLib, srvLib]
  c.checkAll [
    ("ar symtab reads >5000 symbols from QedRuntime + QedServer", rtSyms.size > 5000),
    ("ar symtab contains runtime Qed.Server.Core init", rtSyms.contains "initialize_qed_Qed_Server_Core"),
    ("ar symtab contains Qed.Server.Native init", rtSyms.contains "initialize_qed_Qed_Server_Native"),
    ("ar symtab excludes unlinked QedElab.Schema init", !rtSyms.contains "initialize_qed_QedElab_Schema")]
  let irDir := root / ".lake" / "build" / "ir"
  let diagLines := ((← IO.FS.readFile (irDir / "QedElab" / "Diag.c")).splitOn "\n").toArray
  let dbElabLines := ((← IO.FS.readFile (irDir / "QedElab" / "Server" / "Db" / "Elab.c")).splitOn "\n").toArray
  let diagSpec? := diagLines.findSome? fun l =>
    if l.contains "stripStatePrefixes_spec__" && l.cliTrim.endsWith "{" then extractExportedSpecSym? l else none
  let dbElabSpec? := dbElabLines.findSome? fun l =>
    if l.contains "renderSqlLit_x3f_spec__" && l.cliTrim.endsWith "{" then extractExportedSpecSym? l else none
  let closedSpec? := diagLines.findSome? fun l =>
    if l.contains "rewriteNotEqAtom_spec__" && l.cliTrim.endsWith "{" then extractExportedSpecSym? l else none
  let eagerInitSym? := diagLines.findSome? fun l =>
    let t := l.cliTrim
    if t.startsWith "lp_qed_" && t.contains "_spec__" && t.contains " = _init_" then some ((t.splitOn " = ").headD "").cliTrim else none
  let mut targets : Array String := #[]
  for sym? in #[diagSpec?, dbElabSpec?, closedSpec?, eagerInitSym?] do
    if let some s := sym? then if !targets.contains s then targets := targets.push s
  c.check "discovered real _spec__ symbols in Diag.c + Db/Elab.c (incl. eager _init_)"
    (diagSpec?.isSome && dbElabSpec?.isSome && closedSpec?.isSome && eagerInitSym?.isSome)
    s!"diag={diagSpec?} db={dbElabSpec?} closed={closedSpec?} eager={eagerInitSym?}"
  if targets.isEmpty then return
  let (shimC, initLines) ← Qed.Cli.extractSpecShimsC targets rtSyms {} irDir
  c.checkAll [
    ("extractSpecShimsC emits all discovered _spec__ defs", targets.all fun s => shimC.contains s!" {s}(" || shimC.contains s!" {s};"),
    ("extractSpecShimsC extracts eager _init_ statement for initialize_qed_Qed", !initLines.isEmpty)]
  let rtInitSrc := Qed.Cli.qedRuntimeInitCSrc #["initialize_qed_QedElab_Schema", "initialize_qed_QedElab_Server_Elab"] #["initialize_app_MetaHelper"] shimC initLines
  c.checkAll [
    ("qedRuntimeInitCSrc stubs unlinked Qed submodule inits via initialize_qed_Qed", rtInitSrc.contains "initialize_qed_QedElab_Schema(uint8_t b) { return initialize_qed_Qed(b); }"),
    ("qedRuntimeInitCSrc wires extracted eager _init_ into initialize_qed_Qed", initLines.all (rtInitSrc.contains ·))]
  let shimDir := FilePath.mk scratch / "shim_contract"
  IO.FS.createDirAll shimDir
  let initC := shimDir / "QedRuntimeInit.c"; let mainC := shimDir / "main.c"; let outBin := shimDir / "shim_test"
  IO.FS.writeFile initC rtInitSrc
  let refDecls := "\n".intercalate (targets.toList.map fun s => s!"extern void* {s};")
  let refArr := ", ".intercalate (targets.toList.map fun s => s!"(void*)&{s}")
  IO.FS.writeFile mainC s!"#include <lean/lean.h>\nextern lean_object* initialize_qed_QedElab_Schema(uint8_t);\n{refDecls}\nvoid* volatile _qed_refs[] = \{ {refArr}, (void*)initialize_qed_QedElab_Schema };\nint main(void) \{ return _qed_refs[0] == 0; }\n"
  match ← Qed.Cli.resolveServerLinker with
  | none => c.check "resolveServerLinker available for shim C compile check" false
  | some (cc, pre, post) =>
      let platFlags := if System.Platform.isOSX then #["-Wl,-undefined,dynamic_lookup"] else #["-Wl,--allow-shlib-undefined"]
      let (rc, out, err) ← runCmd cc (pre ++ #["-O0", initC.toString, mainC.toString, srvLib.toString, rtLib.toString, "-pthread"] ++ platFlags ++ #["-o", outBin.toString] ++ post)
      c.check "extracted C shims + QedRuntimeInit.c compile and link cleanly against QedRuntime + QedServer" (rc == 0) (out ++ err)

private def runTrustBoundaryChecks (c : TestChecker) (root : FilePath) (scratch qedjs : String) : IO Unit := do
  -- 1. Zero evalConst anywhere in Js/
  let jsMainSrc ← IO.FS.readFile (root / "Js" / "Main.lean")
  let jsVerifySrc ← IO.FS.readFile (root / "Js" / "VerifyEnv.lean")
  let jsDecodeSrc ← IO.FS.readFile (root / "Js" / "VerifyEnv" / "EnvDecode.lean")
  c.checkAll [
    ("Js/ has zero evalConst calls", !jsMainSrc.contains "evalConst" && !jsVerifySrc.contains "evalConst" && !jsDecodeSrc.contains "evalConst"),
    ("elan version is pinned (not latest) with 64-hex SHA-256 digests for all 4 triples",
      Qed.Cli.elanVersion == "v4.5.0" && !((Qed.Cli.elanArchiveUrl "x86_64-unknown-linux-gnu").contains "latest") &&
      ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu", "aarch64-apple-darwin", "x86_64-apple-darwin"].all (fun t =>
        (Qed.Cli.elanSha256ForTriple? t).any (·.length == 64)) &&
      (Qed.Cli.elanSha256ForTriple? "riscv64-unknown-linux-gnu").isNone),
    ("validateTarEntryPath & validateTarListingSafe allow safe paths (incl. leading ./) and reject traversal/absolute/symlinks",
      Qed.Cli.validateTarEntryPath "./" (some ["elan-init"]) && Qed.Cli.validateTarEntryPath "elan-init" (some ["elan-init"]) && Qed.Cli.validateTarEntryPath "./elan-init" (some ["elan-init"]) &&
      !Qed.Cli.validateTarEntryPath "other-bin" (some ["elan-init"]) &&
      ["/", "../escape", "/etc/passwd", "a/../../b", "a\\b", "./../x"].all (!Qed.Cli.validateTarEntryPath ·) &&
      (Qed.Cli.validateTarListingSafe "./\n./elan-init\n" "drwxr-xr-x 0/0 0 2026-01-01 00:00 ./\n-rwxr-xr-x 0/0 123 2026-01-01 00:00 ./elan-init\n" (some ["elan-init"])).isOk &&
      !(Qed.Cli.validateTarListingSafe "elan-init\n" "lrwxrwxrwx 0/0 0 2026-01-01 00:00 elan-init -> /bin/sh\n" (some ["elan-init"])).isOk &&
      !(Qed.Cli.validateTarListingSafe "elan-init\n" "hrwxr-xr-x 0/0 0 2026-01-01 00:00 elan-init link to /bin/sh\n" (some ["elan-init"])).isOk),
    ("validateSdkBaseUrl allows HTTPS and strict loopback HTTP while blocking remote HTTP/file/userinfo/traversal",
      (Qed.Cli.validateSdkBaseUrl "https://github.com/JacobAsmuth/qed/releases/download/v0.1.0").isOk &&
      (Qed.Cli.validateSdkBaseUrl "http://127.0.0.1:8080").isOk &&
      ["http://evil.com/sdk", "file:///etc/passwd", "https://user@evil.com/sdk", "https://github.com/../etc", "http://127.0.0.1:@evil.com"].all fun u => !(Qed.Cli.validateSdkBaseUrl u).isOk),
    ("Cli.Lsp.qedUriToLeanTarget rejects path traversal, encoded dotdot, and backslashes",
      (Qed.Cli.Lsp.qedUriToLeanTarget "/repo" "file:///repo/App.qed").isSome &&
      ["file:///repo/../../tmp/pwn.qed", "file:///repo/%2e%2e/pwn.qed", "file:///repo/sub/../../pwn.qed", "file:///repo/a%5cb.qed"].all fun u => (Qed.Cli.Lsp.qedUriToLeanTarget "/repo" u).isNone),
    ("Cli.DevAuth.isAllowedDevRedirectUri rejects @-host bypass, subdomains, non-http, and CRLF",
      ["http://127.0.0.1:8000/cb", "http://localhost:3000/auth/callback?x=1", "http://[::1]:8000/cb"].all Qed.Cli.DevAuth.isAllowedDevRedirectUri &&
      ["http://127.0.0.1:@evil.com/", "http://localhost:8000@evil.com/", "http://localhost.evil.com:8000/", "https://127.0.0.1:8000/", "http://127.0.0.1:8000\r\nX: 1"].all (!Qed.Cli.DevAuth.isAllowedDevRedirectUri ·))]
  -- 2. onPath must safely reject shell metacharacters without executing them, and writeStagedRelFile blocks ancestor symlinks
  let injMarker := FilePath.mk s!"{scratch}/onpath_inj_marker"
  let shFound ← Qed.Cli.onPath "sh"
  let injFound ← Qed.Cli.onPath s!"nonexistent_bin; touch {injMarker}"
  c.check "onPath finds `sh` and never interprets shell metacharacters" (shFound && !injFound && !(← injMarker.pathExists))
  let stageRoot := FilePath.mk s!"{scratch}/stage_root"
  let stageOut := FilePath.mk s!"{scratch}/stage_outside"
  IO.FS.createDirAll stageRoot; IO.FS.createDirAll stageOut
  withSymlink stageOut.toString (stageRoot / "symdir").toString do
    let symRes ← Qed.Cli.writeStagedRelFile stageRoot "symdir/nested/pwn.lean" "def x := 1\n"
    c.check "writeStagedRelFile rejects ancestor symlink before creating subdirs outside dstRoot"
      (!symRes.isOk && !(← (stageOut / "nested").pathExists))
  -- 3. verifyElanArchive rejects a real archive with mismatched SHA-256
  let fakeElanDir := FilePath.mk s!"{scratch}/fake_elan"
  IO.FS.createDirAll fakeElanDir
  IO.FS.writeFile (fakeElanDir / "elan-init") "#!/bin/sh\nexit 0\n"
  let fakeTgz := FilePath.mk s!"{scratch}/fake_elan.tar.gz"
  discard <| runCmd "tar" #["-czf", fakeTgz.toString, "-C", fakeElanDir.toString, "elan-init"]
  match ← Qed.Cli.verifyElanArchive fakeTgz "x86_64-unknown-linux-gnu" with
  | .error e => c.check "verifyElanArchive rejects tampered elan archive with SHA-256 mismatch" (e.contains "SHA-256 mismatch") e
  | .ok () => c.check "verifyElanArchive rejects tampered elan archive with SHA-256 mismatch" false "unexpectedly accepted fake elan archive"
  -- 4. Pure EnvDecode DbConfig & CSS extraction (zero evalConst) with --no-verify-cache
  let lp ← getLeanPath
  let (rCode, rOut, rErr) ← runCmd qedjs #["--no-verify-cache", "--emit-db-schema", "-", "QedTests.DbChecks", "--skip-verify", "--db", "RoadmapDb"] (cwd := some root) (env := #[("LEAN_PATH", some lp)])
  let (tCode, tOut, tErr) ← runCmd qedjs #["--no-verify-cache", "--emit-db-schema", "-", "QedTests.DbChecks", "--skip-verify", "--db", "TwoRoleCloudDb"] (cwd := some root) (env := #[("LEAN_PATH", some lp)])
  let cssOut := FilePath.mk s!"{scratch}/bookshelf_decode.css"
  let jsOut := FilePath.mk s!"{scratch}/bookshelf_decode.mjs"
  let (cCode, cOut, cErr) ← runCmd qedjs #["--no-verify-cache", "--skip-verify", "--css", cssOut.toString, "Bookshelf.app", jsOut.toString, "Examples.Bookshelf", "--", "Bookshelf.app:app"] (cwd := some root) (env := #[("LEAN_PATH", some lp)])
  let cssTxt ← if ← cssOut.pathExists then IO.FS.readFile cssOut else pure ""
  c.checkAll [
    ("pure EnvDecode extracts RoadmapDb schema + backfill without evalConst", rCode == 0 && rOut.contains "\"RoadmapDb\"" && rOut.contains "migrated"),
    ("pure EnvDecode extracts TwoRoleCloudDb two-role RLS + rlsFns without evalConst", tCode == 0 && tOut.contains "\"TwoRoleCloudDb\"" && tOut.contains "\"rlsFns\""),
    ("pure EnvDecode extracts Bookshelf.app CSS + Theme tokens without evalConst", cCode == 0 && cOut.contains "HAS_CSS:1" && cssTxt.contains ":root" && cssTxt.contains "bookRow")]
  if rCode != 0 then IO.eprintln s!"  RoadmapDb decode stderr: {rErr}"
  if tCode != 0 then IO.eprintln s!"  TwoRoleCloudDb decode stderr: {tErr}"
  if cCode != 0 then IO.eprintln s!"  Bookshelf CSS decode stderr: {cErr}"

private def runPureVlqAndWatcherChecks (c : TestChecker) (root : FilePath) (scratch qedjs : String) : IO Unit := do
  forList [(0, "A"), (1, "C"), (-1, "D"), (16, "gB"), (-16, "hB"), (123, "2H")] fun (n, want) => c.checkEq s!"VLQ encode {n}" (Js.encodeVlqInt n) want
  let (seenIds, _, idsClean) := (List.range 400).foldl (init := (({} : Std.HashSet String), 0, true)) fun (seen, idx, ok) _ =>
    let (nm, nextIdx) := Js.nextShortIdent Js.jsMinReservedSet idx
    (seen.insert nm, nextIdx, ok && !seen.contains nm && !Js.jsMinReservedSet.contains nm && !nm.startsWith "$" && !nm.startsWith "_")
  c.checkAll [
    ("VLQ encode/decode round-trip on all samples", [0, 1, -1, 15, -15, 16, -16, 123, -123, 1024, -1024, 99999, -99999].all fun v => Js.decodeVlqInt (Js.encodeVlqInt v) == some v),
    ("400 generated short identifiers are unique and skip reserved words/$", seenIds.size == 400 && idsClean)]
  -- Pure `.qed` translation, line-map, and LSP helper unit checks
  let sampleClient := "component Demo:\n  state x = 1\n  view:\n    <span>{x}</span>\n"
  let (trClient, lmClient) := Qed.Cli.translateQedSource sampleClient
  let sampleImp := "-- comment\nimport Qed.Ui\n\nserver Api:\n  rpc ping() -> Nat:\n    return 1\n"
  let (trImp, lmImp) := Qed.Cli.translateQedSource sampleImp
  let sampleMod := "module\nprelude\npublic import Qed.Client\n"
  let (trMod, lmMod) := Qed.Cli.translateQedSource sampleMod
  let tokRemapped := Qed.Cli.Lsp.remapSemanticTokensData lmClient
    (#[0, 0, 6, 0, 0, 4, 0, 9, 1, 0, 1, 2, 5, 2, 0].toList.map fun n => Qed.Json.num ⟨Int.ofNat n, 0⟩)
  let symsJson := Qed.Json.render (Qed.Cli.Lsp.extractQedDocumentSymbols sampleClient)
  c.checkAll [
    ("translateQedSource client-only imports Qed.Client + open Qed",
      trClient.startsWith "module\nprelude\npublic import Qed.Client\nopen Qed\ncomponent Demo:"),
    ("translateQedSource client line round-trip",
      (List.range 4).all fun i => lmClient.leanToQedLine (lmClient.qedToLeanLine i) == i),
    ("translateQedSource server upgrades to Qed + rewrites bare import",
      trImp.contains "public import Qed\n" && trImp.contains "public import Qed.Ui\n" && lmImp.rewrittenImportLines == #[1]),
    ("translateQedSource server line/col round-trip",
      (List.range 6).all (fun i => lmImp.leanToQedLine (lmImp.qedToLeanLine i) == i) &&
      lmImp.leanToQedCol (lmImp.qedToLeanLine 1) (lmImp.qedToLeanCol 1 7) == 7),
    ("translateQedSource preserves explicit module header verbatim",
      trMod == sampleMod && lmMod.preLines == 0 && lmMod.openInsertAt.isNone),
    ("remapSemanticTokensData drops header tokens and shifts body lines",
      tokRemapped.length == 10 && Qed.Json.render (.arr tokRemapped) == "[0,0,9,1,0,1,2,5,2,0]"),
    ("extractQedDocumentSymbols extracts component + state + view",
      symsJson.contains "\"Demo\"" && symsJson.contains "\"x\"" && symsJson.contains "\"view\"")]
  runTasks [
    (runSpecShimContractChecks c root scratch),
    (runTrustBoundaryChecks c root scratch qedjs),
    (do
      let (watchRoot, watchRt) := (FilePath.mk scratch / "watch_proj", FilePath.mk scratch / "watch_rt")
      IO.FS.createDirAll (watchRoot / ".lake"); IO.FS.createDirAll watchRt
      -- Write fixture files from a short-lived child so concurrent `IO.Process.spawn` calls in sibling suites cannot inherit non-CLOEXEC writable FDs and emit delayed Linux `IN_CLOSE_WRITE` events.
      let writeInChild (path content : String) : IO Unit := discard <| runCmd "sh" #["-c", "printf '%s' \"$1\" > \"$2\"", "--", content, path]
      forList [(watchRoot / "Demo.lean", "def x := 1\n"), (watchRoot / "App.qed", "component A:\n  view:\n    <div/>\n"), (watchRoot / "site.css", "body{}\n"), (watchRt / "qed_dev.mjs", "// v1\n")] fun (p, s) => writeInChild p.toString s
      c.expectOk "OS file watcher opens cleanly" (← FileWatcher.open watchRoot.toString watchRt.toString #[".lake", ".git"]) fun w => do
        try
          writeInChild (watchRoot / ".lake" / "ignored.lean").toString "-- ignore\n"
          let evSkip ← w.wait 80; c.check "OS watcher ignores skipped .lake/ directory" (!evSkip.any && !evSkip.error) (reprStr evSkip)
          forList [(".lean", watchRoot / "Demo.lean", "def x := 2\n", fun (e : WatchEvents) => e.lean),
              (".qed", watchRoot / "App.qed", "component A:\n  view:\n    <span/>\n", fun e => e.lean),
              (".css", watchRoot / "site.css", "body{color:red}\n", fun e => e.css), ("runtime .mjs", watchRt / "qed_dev.mjs", "// v2\n", fun e => e.runtime)] fun (label, path, content, proj) => do
            let t ← IO.asTask (prio := .dedicated) (w.wait 1500); IO.sleep 30; writeInChild path.toString content
            let ev := (← IO.wait t).toOption.getD { lean := false, css := false, runtime := false, error := true }
            c.check s!"OS watcher detects {label} modification" (proj ev && !ev.error) (reprStr ev)
        finally w.close),
    (do
      c.expectOk "DevSseServer starts on ephemeral port" (← DevSseServer.start 0) fun sse => do
        try
          c.check "DevSseServer bound ephemeral port > 0" (sse.port > 0)
          sse.publish "{\"id\":\"42\",\"status\":\"ok\",\"kind\":\"hmr\",\"durationMs\":9,\"error\":\"\"}"
          c.expectOk "TCP connect to DevSseServer" (← Prim.outboundAcquire 0 "127.0.0.1" sse.port 0 (fun _ => false)) fun (hNat, _) => do
            let h := hNat.toUInt64
            let okW := (← Prim.outboundWriteAll h s!"GET /events HTTP/1.1\r\nHost: 127.0.0.1:{sse.port}\r\nAccept: text/event-stream\r\n\r\n".toUTF8).isOk
            let readStr : IO String := do if !okW then return "" else return ((← Prim.outboundReadSome h 4096).toOption.bind String.fromUTF8?).getD ""
            let body ← readStr; IO.sleep 30
            sse.publish "{\"id\":\"43\",\"status\":\"building\",\"kind\":\"hmr\",\"durationMs\":0,\"error\":\"\"}"
            let pushed ← readStr; Prim.outboundRelease h 0
            c.check "DevSseServer returns 200 text/event-stream with CORS and initial event" (["200 OK", "text/event-stream", "Access-Control-Allow-Origin: *", "data: {\"id\":\"42\",\"status\":\"ok\""].all (body.contains ·)) body
            c.check "DevSseServer pushes live building event to connected client" (pushed.contains "data: {\"id\":\"43\",\"status\":\"building\"") pushed
        finally sse.stop)]

public def run : IO Bool := do
  let c ← mkChecker "cli-scaffold"
  let (root, cli, qedjs) := (← IO.currentDir, ← qedBinPath, ← qedjsBinPath)
  let cleanEnv : Array (String × Option String) := #[("QED_HOME", some root.toString), ("QED_WEB_ROOT", none), ("LEAN_PATH", none), ("QED_CACHE_DIR", none)]
  let runCli (label : String) (cwd : FilePath) (args : Array String) : IO Unit := do
    let t0 ← IO.monoMsNow
    let (code, out, err) ← runCmd cli args (cwd := some cwd) (env := cleanEnv)
    logTiming s!"cli-scaffold: {label}" t0
    c.check label (code == 0) (out ++ err)
  withTempDir "qed-scaffold-test" fun scratch => do
    let tSide ← IO.asTask (prio := .dedicated) (runPureVlqAndWatcherChecks c root scratch qedjs)
    let appDir := FilePath.mk s!"{scratch}/app"
    runCli "qed new succeeds" root #["new", appDir.toString]
    c.checkEq "lean-toolchain matches repo" (← IO.FS.readFile (appDir / "lean-toolchain")) (← IO.FS.readFile (root / "lean-toolchain"))
    let appQed := appDir / "App.qed"
    let validSrc ← IO.FS.readFile appQed
    c.checkAll [
      ("qed new creates App.qed without Lean module boilerplate", (← appQed.pathExists) && !validSrc.contains "module\n" && !validSrc.contains "public import"),
      ("qed new creates .qed/sdk symlink", (← (appDir / ".qed" / "sdk" / "lakefile.toml").pathExists)),
      ("qed new lakefile configures srcDir = .qed/src", (← IO.FS.readFile (appDir / "lakefile.toml")).contains "srcDir = \".qed/src\"")]
    runCli "qed build succeeds" appDir #["build"]
    let distDir := appDir / "dist"; let manifestRaw ← IO.FS.readFile (distDir / "qed_manifest.json")
    let (hostPath, appPath) := (Qed.Json.pathStr manifestRaw "host", Qed.Json.pathStr manifestRaw "app")
    forList [("host", "qed_host", hostPath), ("app", "app", appPath), ("rt", "qed_rt", Qed.Json.pathStr manifestRaw "rt"), ("dom", "qed_dom", Qed.Json.pathStr manifestRaw "dom")] fun (key, pfx, p) =>
      c.check s!"manifest {key} hashed" (isHashedMjs pfx p) p
    forList [("unhashed dist/app.mjs removed", distDir / "app.mjs", false), ("dev client qed_dev.mjs omitted from prod dist", distDir / "qed_dev.mjs", false), ("native dist/server binary built", distDir / "server", true)] fun (lbl, p, want) => do
      c.check lbl ((← p.pathExists) == want)
    let appJs ← IO.FS.readFile (distDir / dropChars appPath)
    c.checkAll [("app bundle contains qed_init", appJs.contains "qed_init"), ("app bundle exports qed_dehydrate for HMR", appJs.contains "qed_dehydrate"),
      ("minified prod app.mjs removes _g0 internal prefix", !appJs.contains "function _g0(" && !appJs.contains "const _g0 "),
      ("minified prod app.mjs strips /* comments */", !appJs.contains "/* "), ("minified prod app.mjs preserves $ runtime calls", appJs.contains "$.")]
    let secretDir := appDir / "dist-secret"; IO.FS.createDirAll secretDir
    IO.FS.writeFile (secretDir / "leak.txt") "TOP_SECRET_SIBLING"
    discard <| runCmd "ln" #["-s", (secretDir / "leak.txt").toString, (distDir / "escape.txt").toString]
    runTasks [
      (withNativeServer c "standalone native server healthy" distDir.toString #[] (dev := false) (k := fun srv => do
        c.checkHttp "SSR GET /" (← httpReq srv.port "GET" "/") (contains := ["<span>1</span>", hostPath])
        c.checkHttp "GET hashed asset" (← httpReq srv.port "GET" appPath) (headers := [("cache-control", some "public, max-age=31536000, immutable"), ("x-content-type-options", some "nosniff")])
        forList [("blocks /../dist-secret/leak.txt", "/../dist-secret/leak.txt"), ("blocks /%2e%2e%2fdist-secret/leak.txt", "/%2e%2e%2fdist-secret/leak.txt"), ("blocks symlink /escape.txt", "/escape.txt")] fun (lbl, p) =>
          c.checkRawNoLeak srv.port lbl p "TOP_SECRET_SIBLING")),
      (do
        let staticPort ← Prim.freePort
        withNativeBin c "qed serve native static server healthy" cli #["serve", distDir.toString, toString staticPort, "--dev"] staticPort cleanEnv fun _ => do
          c.checkStatus "qed serve serves hashed asset 200" (← httpReq staticPort "GET" appPath) 200
          c.checkHttp "qed serve GET /__dev_status" (← httpReq staticPort "GET" "/__dev_status") (contains := ["\"status\":\"ok\""])),
      (do
        let strippedRt := s!"{scratch}/stripped_rt.mjs"
        IO.FS.writeFile strippedRt ((← IO.FS.readFile (root / "runtime" / "qed_rt.mjs")).replace "export const Array_push" "export const Removed_Array_push")
        let tExt ← IO.monoMsNow
        let (cExt, outExt, errExt) ← runCmd "lake" #["env", qedjs, "--check-externs", strippedRt, "App", "--", "Quantity.app:app"] (cwd := some appDir) (env := cleanEnv)
        logTiming "cli-scaffold: --check-externs" tExt
        c.check "stripped qed_rt fails --check-externs" (cExt != 0 && (outExt ++ errExt).contains "Array_push") (outExt ++ errExt)
        runCli "qed build --dev succeeds" appDir #["build", "--dev", "--no-verify"]
        let devOut := appDir / ".qed" / "dev"; let devAppJs ← IO.FS.readFile (devOut / "app.mjs")
        c.checkAll [("dev app.mjs references sourceMappingURL", devAppJs.contains "//# sourceMappingURL=app.mjs.map"),
          ("dev qed_dev.mjs emitted", ← (devOut / "qed_dev.mjs").pathExists)]
        checkSourceMapJson c "dev" (devOut / "app.mjs.map") "app.mjs" (checkDetails := true)
        c.check "minified prod app.mjs is >25% smaller than dev app.mjs" (appJs.length * 4 < devAppJs.length * 3) s!"prod={appJs.length} dev={devAppJs.length}")]
    runCli "qed build --sourcemap succeeds" appDir #["build", "--sourcemap"]
    let appName2 := dropChars (Qed.Json.pathStr (← IO.FS.readFile (distDir / "qed_manifest.json")) "app")
    c.check "prod --sourcemap appends hashed sourceMappingURL" ((← IO.FS.readFile (distDir / appName2)).contains s!"//# sourceMappingURL={appName2}.map")
    checkSourceMapJson c "prod" (distDir / s!"{appName2}.map") appName2
    -- Issue #24 regression: cross-module LCNF specialization reuse from unlinked Qed elaborators,
    -- direct unlinked Qed.* submodule import, and failed-link dist cleanup.
    IO.FS.createDirAll (appDir / "App")
    IO.FS.writeFile (appDir / "App" / "SubmodHelper.lean")
      "import QedElab.Schema\nimport QedElab.Server.Db.Elab\n\nnamespace App.SubmodHelper\ndef filterNonEmpty (xs : List String) : List String := xs.filter (!·.isEmpty)\ndef formatParts (raw : String) : String := \"|\".intercalate (filterNonEmpty (raw.splitOn \",\"))\ndef hasNul (raw : String) : Bool := raw.any (· == '\\x00')\nend App.SubmodHelper\n"
    IO.FS.writeFile (appDir / "App" / "Issue24.lean")
      "import Qed\nimport App.SubmodHelper\nopen Qed\n\ncomponent MiniView:\n  state label = \"ok\"\n  view:\n    <div>{label}</div>\n\nserver MiniApi:\n  rpc ping(raw: String) -> String:\n    let parts = App.SubmodHelper.formatParts(raw)\n    let clean = not App.SubmodHelper.hasNul(raw)\n    let tok = Qed.Server.mintBearerToken(\"user1\", 3600) catch _e: \"err\"\n    return f\"{parts}:{clean and tok.startsWith(\"v3.\")}\"\n\nfullstack MiniApp:\n  server MiniApi\n  client MiniView\n  title \"Issue24\"\n"
    let issue24Env := cleanEnv.map fun (k, v) => if k == "QED_WEB_ROOT" then (k, some "App.Issue24") else (k, v)
    let (i24Code, i24Out, i24Err) ← runCmd cli #["build"] (cwd := some appDir) (env := issue24Env)
    c.check "issue24 external fullstack build links cross-module elab specs + direct QedElab.Schema import" (i24Code == 0) (i24Out ++ i24Err)
    if i24Code == 0 then
      let rtInitC ← IO.FS.readFile (appDir / ".qed" / "gen" / "App.Issue24" / "QedRuntimeInit.c")
      c.checkAll [
        ("issue24 QedRuntimeInit.c stubs direct QedElab.Schema import", rtInitC.contains "initialize_qed_QedElab_Schema(uint8_t b)"),
        ("issue24 QedRuntimeInit.c extracts unlinked List.filter spec shim", rtInitC.contains "List_filterTR_loop___at___00"),
        ("issue24 QedRuntimeInit.c extracts Db.Elab renderSqlLit spec shim", rtInitC.contains "Qed_Server_Db_renderSqlLit_x3f_spec__")]
      withNativeServer c "issue24 fullstack native server healthy" distDir.toString #[("QED_AUTH_SECRET", some "issue24-test-secret")] (dev := false) (k := fun srv => do
        let sameOrig := ("Origin", s!"http://127.0.0.1:{srv.port}")
        c.checkHttp "issue24 RPC executes filterNonEmpty + mintBearerToken"
          (← httpRpc srv.port "MiniApi" "ping" (Qed.Proto.encode "a,,b,,c") none #[sameOrig, ("Sec-Fetch-Site", "same-origin")])
          (contains := ["a|b|c:true"]))
    let badOut := appDir / ".qed" / "bad-link-out"
    let badLinkEnv := cleanEnv.push ("LEAN_CC", some "/nonexistent-qed-cc")
    let (badCode, _, _) ← runCmd cli #["build", "--dev", "--no-verify", "--out", badOut.toString] (cwd := some appDir) (env := badLinkEnv)
    c.checkAll [
      ("failed server link returns non-zero exit code", badCode != 0),
      ("failed server link cleans up stale app.mjs when linkedTmp = false", !(← (badOut / "app.mjs").pathExists))]
    let (nvProdCode, _, nvProdErr) ← runCmd cli #["build", "--no-verify"] (cwd := some appDir) (env := cleanEnv)
    let (pbProdCode, _, pbProdErr) ← runCmd cli #["build", "--prebuilt"] (cwd := some appDir) (env := cleanEnv)
    c.checkAll [
      ("prod `qed build --no-verify` rejected without --dev", nvProdCode != 0 && nvProdErr.contains "--dev"),
      ("prod `qed build --prebuilt` rejected without --dev", pbProdCode != 0 && pbProdErr.contains "--dev")]
    let withBenign :=
      "-- comments mentioning sorry, admit, native_decide must be ignored\n/- nested /- block comment with sorry and admit -/ still comment -/\n" ++
      "@[expose] public def initState : Nat := 1\n@[expose] public def my_handler (n : Nat) : Nat := n\n@[expose] public def my_step (n : Nat) : Nat := n\n@[expose] public def admitted_sorry_msg : String := \"We are sorry, please admit this item\"\n\n" ++
      (validSrc.replace "<span>{quantity}</span>" "<span>{my_handler(my_step(quantity + initState - 1))}</span>\n      <small>{admitted_sorry_msg}</small>")
    let bareImpSrc := "import Qed\n\n" ++ validSrc
    let privImpSrc := "module\nprelude\nimport Qed\nopen Qed\n\n" ++ validSrc
    let brokenInvSrc := validSrc.replace "if quantity > 1: quantity -= 1" "quantity -= 1"
    let stubElabSrc := "import Qed\nimport QedElab.Diag\n\n" ++ validSrc ++ "\npublic def sneakElab : Nat := Qed.Diag.editDistance \"a\" \"b\"\n"
    forList [("benign comments/strings/client helpers pass qed check", withBenign, true, ([] : List String), ([] : List String)),
        ("bare import Qed in .qed passes qed check cleanly", bareImpSrc, true, [], ["warning:"]),
        ("private import Qed in explicit module .qed rejected with guidance", privImpSrc, false, ["public import Qed"], []),
        ("invariant violation in App.qed reports remapped App.qed path", brokenInvSrc, false, ["App.qed:"], [".qed/src/App.lean"]),
        ("real sorry inside interpolated string in App.qed rejected", validSrc ++ "\ndef badInterp : String := s!\"{(by sorry : Nat)}\" -- never emit\n", false, ["forbidden token `sorry`", "App.qed:"], []),
        ("stubbed QedElab constant call rejected by kernel gate", stubElabSrc, false, ["unloaded framework/elaborator constant `Qed.Diag.editDistance`"], []),
        ("repeatM loop rejected by kernel gate", validSrc ++ "\npublic def badRepeat (n : Nat) : Id Nat := repeatM (fun i => if i < n then pure (.inl (i + 1)) else pure (.inr i)) 0\n", false, ["kernel gate: unbounded `while`/`repeat`/`partial_fixpoint` loop inside `badRepeat`"], []),
        ("partial def rejected by kernel gate", validSrc ++ "\nprivate partial def spin (n : Nat) : Nat := spin n\n", false, ["kernel gate: `partial` or `opaque` declaration", "spin"], [])] fun (label, src, wantOk, mustHave, mustLack) => do
      IO.FS.writeFile appQed src
      let t0 ← IO.monoMsNow
      let (code, out, err) ← runCmd cli #["check"] (cwd := some appDir) (env := cleanEnv); let combined := out ++ err
      logTiming s!"cli-scaffold: qed check ({label})" t0
      c.check label ((code == 0) == wantOk && mustHave.all (combined.contains ·) && mustLack.all (!combined.contains ·)) combined
    -- Now App.qed holds `private partial def spin` (already compiled to App.olean by the last check):
    -- 1. Verify-then-link: failed verification must NEVER link dist/server or dist/server.tmp
    try IO.FS.removeFile (distDir / "server") catch _ => pure ()
    try IO.FS.removeFile (distDir / "server.tmp") catch _ => pure ()
    let (vtlCode, _, _) ← runCmd cli #["build"] (cwd := some appDir) (env := cleanEnv)
    c.check "verify-then-link refuses to emit dist/server when kernel verification fails"
      (vtlCode != 0 && !(← (distDir / "server").pathExists) && !(← (distDir / "server.tmp").pathExists))
    -- 2. Untrusted workspace caches + --no-verify-cache cannot bypass verification or hijack linker
    IO.FS.writeFile (appDir / ".qed" / "qed_linker_cache.txt") "v2|poison|/bin/false|\t\n"
    IO.FS.writeFile (appDir / ".qed" / "verify_cache.v1") "poisoned\n"
    let (nvcCode, nvcOut, nvcErr) ← runCmd cli #["check", "--no-verify-cache"] (cwd := some appDir) (env := cleanEnv)
    c.check "qed check --no-verify-cache ignores workspace caches and rejects partial def"
      (nvcCode != 0 && (nvcOut ++ nvcErr).contains "kernel gate:") (nvcOut ++ nvcErr)
    -- 3. `qedjs --verify-env --skip-qed Lean App` cannot bypass private-decl verification in `App`
    let (mixCode, mixOut, mixErr) ← runCmd "lake" #["env", qedjs, "--no-verify-cache", "--verify-env", "--skip-qed", "Lean", "App"] (cwd := some appDir) (env := cleanEnv)
    c.check "qedjs --verify-env Lean App does not bypass private partial decl check in App"
      (mixCode != 0 && (mixOut ++ mixErr).contains "spin") (mixOut ++ mixErr)
    if let .error e ← IO.wait tSide then throw e
  c.finish

end QedTests.Native.CliScaffold
