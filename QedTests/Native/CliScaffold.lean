module
prelude
public import Qed.Prelude
import QedTests.Native.Harness
import Cli.Build
import Cli.DevAuth
import Cli.Lsp
import Cli.Setup
import Cli.Watch
import Qed.Server.Native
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
  let uiC := irDir / "Qed" / "Ui.c"
  let uiHints ← Qed.Cli.hintPathsForSym "lp_qed_Qed_Ui_toneSymbol" irDir
  let uiInitHints ← Qed.Cli.hintPathsForSym "_init_lp_qed_Qed_Ui_hourOptions" irDir
  let (uiShimC, _) ← Qed.Cli.extractSpecShimsC #["lp_qed_Qed_Ui_toneSymbol"] rtSyms {} irDir
  c.checkAll [
    ("hintPathsForSym resolves lp_qed_Qed_Ui_* directly to Qed/Ui.c first", uiHints[0]? == some uiC),
    ("hintPathsForSym resolves _init_lp_qed_Qed_Ui_* directly to Qed/Ui.c first", uiInitHints[0]? == some uiC),
    ("extractSpecShimsC extracts lp_qed_Qed_Ui_toneSymbol cleanly", uiShimC.contains " lp_qed_Qed_Ui_toneSymbol(")]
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
  let (rCode, rOut, rErr) ← runCmd qedjs #["--no-verify-cache", "--emit-db-schema", "-", "QedTests.DbChecksCore", "--skip-verify", "--db", "RoadmapDb"] (cwd := some root) (env := #[("LEAN_PATH", some lp)])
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
  -- 5. Non-`module` `.lean` file reusing `QedElab.*` specializations resolves IR on demand and executes cleanly,
  --    while direct calls to stubbed `QedElab` constants remain blocked by the kernel gate (issue #28).
  let nmDir := FilePath.mk s!"{scratch}/nonmod_elab_spec"
  let nmSrc :=
    "import Qed\nopen Qed\n" ++
    "def testElabSpecs : Bool :=\n" ++
    "  (#[\"a\", \"b\", \"c\"] : Array String).contains \"b\" && !(#[\"a\"] : Array String).contains \"z\" &&\n" ++
    "  ([\"x\", \"y\"] : List String).contains \"y\" && !([\"x\"] : List String).contains \"z\" &&\n" ++
    "  (#[1, 2, 3] : Array Nat).contains 2 &&\n" ++
    "  ([\"a\", \"b\", \"a\"] : List String).eraseDups == [\"a\", \"b\"]\n"
  let (nmComp, nmCompErr) ← compileTempLeanMod nmDir "NonModElabSpec" nmSrc lp
  c.check "non-module Lean file importing Qed compiles" (nmComp == 0) nmCompErr
  if nmComp == 0 then
    IO.FS.writeFile (nmDir / "qed_rt.mjs") (← IO.FS.readFile (root / "runtime" / "qed_rt.mjs"))
    let nmJs := nmDir / "out.mjs"
    let nmEnv := #[("LEAN_PATH", some s!"{nmDir}:{lp}")]
    let (nmCode, nmOut, nmErr) ← runCmd qedjs #["--no-verify-cache", "--verify-mods", "NonModElabSpec", "--rt", (root / "runtime" / "qed_rt.mjs").toString, nmJs.toString, "NonModElabSpec", "--", "testElabSpecs:testElabSpecs"] (cwd := some root) (env := nmEnv)
    c.check "qedjs resolves stubbed QedElab specializations for non-module app" (nmCode == 0) (nmOut ++ nmErr)
    if nmCode == 0 then
      let (nc, no, ne) ← runCmd "node" #["--input-type=module", "-e", s!"import \{ testElabSpecs } from '{nmJs}'; if (testElabSpecs() !== 1) process.exit(1); console.log('OK');"]
      c.check "emitted JS from QedElab specialization fallback executes cleanly in Node" (nc == 0 && no.contains "OK") (no ++ ne)
  let (snComp, snCompErr) ← compileTempLeanMod nmDir "SneakNonModElab" "import Qed\nimport QedElab.Diag\ndef sneak : Nat := Qed.Diag.editDistance \"a\" \"b\"\n" lp
  if snComp == 0 then
    let (sc, so, se) ← runCmd qedjs #["--no-verify-cache", "--skip-verify", (nmDir / "sneak.mjs").toString, "SneakNonModElab", "--", "sneak:sneak"] (cwd := some root) (env := #[("LEAN_PATH", some s!"{nmDir}:{lp}")])
    c.check "non-module direct QedElab call still rejected even with --skip-verify" (sc != 0 && (so ++ se).contains "unloaded framework/elaborator constant") (so ++ se)
  else
    c.check "SneakNonModElab fixture compiles" false snCompErr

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
    (#[0, 0, 6, 0, 0, 5, 0, 9, 1, 0, 1, 2, 5, 2, 0].toList.map fun n => Qed.Json.num ⟨Int.ofNat n, 0⟩)
  let symsJson := Qed.Json.render (Qed.Cli.Lsp.extractQedDocumentSymbols sampleClient)
  let collideDir := FilePath.mk s!"{scratch}/collide_qed"
  IO.FS.createDirAll collideDir
  IO.FS.writeFile (collideDir / "Dup.qed") sampleClient
  IO.FS.writeFile (collideDir / "Dup.lean") "def x := 1\n"
  let collideErr ← try Qed.Cli.syncQedSources collideDir; pure "" catch e => pure e.toString
  -- Formatter idempotency & normalization checks (including all 7 Examples/*.qed)
  let messyQed := "\n\nstyle card :\n    background-color :   #ffffff\n    color: #111827   \n\n\ncomponent Demo :\n\tstate x = 1\n    action inc(a: Nat,b: Nat)->Unit:\n        if x < 10 :\n            x += 1\n    view :\n        <div>\n            <span>{x}</span>\n        </div>\n\n"
  let fmtOnce := Qed.Cli.formatQedSource messyQed
  let fmtTwice := Qed.Cli.formatQedSource fmtOnce
  let exFiles ← Qed.Cli.collectQedFiles (root / "Examples")
  let exIdem ← exFiles.allM fun f => do
    let s ← IO.FS.readFile f
    let f1 := Qed.Cli.formatQedSource s
    return Qed.Cli.formatQedSource f1 == f1
  -- Symlinked workspace LSP URI resolution & Qed hover/completion/codeAction checks
  let symRealDir := FilePath.mk s!"{scratch}/lsp_real"
  let symAliasDir := FilePath.mk s!"{scratch}/lsp_alias"
  IO.FS.createDirAll symRealDir
  IO.FS.writeFile (symRealDir / "App.qed") sampleClient
  let symRealStr := (← IO.FS.realPath symRealDir).toString
  let symLspRef ← IO.mkRef false
  withSymlink symRealStr symAliasDir.toString do
    let hit? ← Qed.Cli.Lsp.qedUriToLeanTargetIO symRealStr (Qed.Cli.Lsp.pathToUri (symAliasDir / "App.qed").toString)
    let trav? ← Qed.Cli.Lsp.qedUriToLeanTargetIO symRealStr (Qed.Cli.Lsp.pathToUri (symAliasDir / ".." / "escape.qed").toString)
    symLspRef.set (hit?.isSome && trav?.isNone)
  let symLspOk ← symLspRef.get
  let cleanHov := Qed.Cli.Lsp.cleanHoverText "_qed_s.items : Array String → Option ℕ ∧ a ≤ b"
  let dotComps := Qed.Cli.Lsp.qedCompletionsAt "component Demo:\n  action increase:\n    pass\n  view:\n    <button onClick={.inc}>+</button>\n" 4 25
  let cssComps := Qed.Cli.Lsp.qedCompletionsAt "style card:\n  back" 1 6
  let jsxComps := Qed.Cli.Lsp.qedCompletionsAt "component Demo:\n  view:\n    <Ui." 2 8
  IO.FS.writeFile (symRealDir / "lakefile.toml") "name = \"app\"\n\n[[lean_lib]]\nname = \"App\"\nsrcDir = \".qed/src\"\n"
  let qActions ← Qed.Cli.Lsp.qedCodeActionsFor symRealStr (Qed.Cli.Lsp.pathToUri (symRealDir / "App.qed").toString)
    "component Q:\n  state x = 1\n  invariant ok: x >= 1\n" [
      .obj [("message", .str "Invariant `Q.ok` failed:\n  • action `dec` must satisfy: x >= 1"),
            ("range", .obj [("start", .obj [("line", .num ⟨2, 0⟩), ("character", .num ⟨2, 0⟩)]),
                            ("end", .obj [("line", .num ⟨2, 0⟩), ("character", .num ⟨20, 0⟩)])])],
      .obj [("message", .str "Hint: Found `Shared.qed` at the project root, add `roots = [\"App\", \"Shared\"]` to `[[lean_lib]]` in `lakefile.toml`.")]]
  let actionsJson := Qed.Json.render (.arr qActions)
  let devStJson ← Qed.Cli.writeDevStatusJson (FilePath.mk s!"{scratch}/devst") "ok" "hmr" "" 5 true "" "/abs/workspace"
  c.checkAll [
    ("translateQedSource client-only imports Qed.Client + Qed.Ui + open Qed",
      trClient.startsWith "module\nprelude\npublic import Qed.Client\npublic import Qed.Ui\nopen Qed\ncomponent Demo:"),
    ("translateQedSource client line round-trip",
      (List.range 4).all fun i => lmClient.leanToQedLine (lmClient.qedToLeanLine i) == i),
    ("translateQedSource server upgrades to Qed + rewrites bare import without duplicating Qed.Ui",
      trImp.contains "public import Qed\n" && (trImp.splitOn "public import Qed.Ui").length == 2 && lmImp.rewrittenImportLines == #[1]),
    ("translateQedSource server line/col round-trip",
      (List.range 6).all (fun i => lmImp.leanToQedLine (lmImp.qedToLeanLine i) == i) &&
      lmImp.leanToQedCol (lmImp.qedToLeanLine 1) (lmImp.qedToLeanCol 1 7) == 7),
    ("translateQedSource preserves explicit module header verbatim",
      trMod == sampleMod && lmMod.preLines == 0 && lmMod.openInsertAt.isNone),
    ("remapSemanticTokensData drops header tokens and shifts body lines",
      tokRemapped.length == 10 && Qed.Json.render (.arr tokRemapped) == "[0,0,9,1,0,1,2,5,2,0]"),
    ("extractQedDocumentSymbols extracts component + state + view",
      symsJson.contains "\"Demo\"" && symsJson.contains "\"x\"" && symsJson.contains "\"view\""),
    ("stagedLeanRoots? scopes mirroring to srcDir = .qed/src targets only",
      Qed.Cli.stagedLeanRoots? "name = \"qed\"\n[[lean_lib]]\nname = \"Qed\"\n[[lean_lib]]\nname = \"Examples\"\nsrcDir = \".qed/src\"\nglobs = [\"Examples.+\"]\n" == some #["Examples"] &&
      Qed.Cli.stagedLeanRoots? "name = \"app\"\nsrcDir = \".qed/src\"\n[[lean_lib]]\nname = \"App\"\n" == none &&
      Qed.Cli.stagedLeanRoots? "[[lean_lib]]\nname = \"Web\"\nsrcDir = \".qed/src\"\nroots = [\"Web\", \"Shared\"]\n" == some #["Web", "Shared"]),
    ("syncQedSources rejects colliding .qed and .lean files at the same path",
      collideErr.contains "conflicting source files `Dup.qed` and `Dup.lean`"),
    ("formatQedSource normalizes 4-space/tabs, CSS colons, commas, arrows, trailing colons, and is idempotent",
      fmtOnce == fmtTwice && fmtOnce.contains "style card:\n  background-color: #ffffff\n" &&
      fmtOnce.contains "component Demo:\n  state x = 1\n  action inc(a: Nat, b: Nat) -> Unit:\n    if x < 10:\n      x += 1\n"),
    ("formatQedSource is idempotent across all Examples/*.qed", !exFiles.isEmpty && exIdem),
    ("qedUriToLeanTargetIO resolves symlinked workspace URI and rejects traversal", symLspOk),
    ("cleanHoverText formats Lean Unicode/Array/Option into Qed ASCII syntax",
      cleanHov == "items : String[] -> Nat? and a <= b"),
    ("qedCompletionsAt provides dot-variant, CSS property, and JSX component completions",
      dotComps.any (·.strAt? "label" == some "increase") &&
      cssComps.any (·.strAt? "label" == some "background-color") &&
      jsxComps.any (·.strAt? "label" == some "Ui.Card")),
    ("qedCodeActionsFor offers prove: stub and lakefile.toml roots quick fix",
      actionsJson.contains "Insert `prove:` tactic block" && actionsJson.contains "case dec: omega" && actionsJson.contains "roots = [\\\"App\\\", \\\"Shared\\\"]"),
    ("writeDevStatusJson emits workspace root for absolute overlay file links",
      devStJson.contains "\"root\":\"/abs/workspace\"")]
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

private def runCliChecked (c : TestChecker) (cli : String) (cleanEnv : Array (String × Option String))
    (label : String) (cwd : FilePath) (args : Array String) : IO Bool := do
  let t0 ← IO.monoMsNow
  let (code, out, err) ← runCmd cli args (cwd := some cwd) (env := cleanEnv)
  logTiming s!"cli-scaffold: {label}" t0
  c.check label (code == 0) (out ++ err)
  return code == 0

private def scaffoldFreshApp (c : TestChecker) (root : FilePath) (cli : String) (cleanEnv : Array (String × Option String))
    (scratch name : String) (label? : Option String := none) : IO FilePath := do
  let appDir := FilePath.mk s!"{scratch}/{name}"
  discard <| runCliChecked c cli cleanEnv (label?.getD s!"qed new ({name}) succeeds") root #["new", appDir.toString]
  return appDir

private def runQedCheckCases (c : TestChecker) (cli : String) (cleanEnv : Array (String × Option String))
    (appDir : FilePath) (cases : List (String × String × Bool × List String × List String)) : IO Unit := do
  let appQed := appDir / "App.qed"
  forList cases fun (label, src, wantOk, mustHave, mustLack) => do
    IO.FS.writeFile appQed src
    let t0 ← IO.monoMsNow
    let (code, out, err) ← runCmd cli #["check"] (cwd := some appDir) (env := cleanEnv); let combined := out ++ err
    logTiming s!"cli-scaffold: qed check ({label})" t0
    c.check label ((code == 0) == wantOk && mustHave.all (combined.contains ·) && mustLack.all (!combined.contains ·)) combined

private def runMainScaffoldApp (c : TestChecker) (root : FilePath) (cli qedjs scratch : String)
    (cleanEnv : Array (String × Option String)) : IO Unit := do
  let runCli := runCliChecked c cli cleanEnv
  let appDir ← scaffoldFreshApp c root cli cleanEnv scratch "app" (label? := some "qed new succeeds")
  c.checkEq "lean-toolchain matches repo" (← IO.FS.readFile (appDir / "lean-toolchain")) (← IO.FS.readFile (root / "lean-toolchain"))
  let appQed := appDir / "App.qed"
  let validSrc ← IO.FS.readFile appQed
  c.checkAll [
    ("qed new creates App.qed without Lean module boilerplate", (← appQed.pathExists) && !validSrc.contains "module\n" && !validSrc.contains "public import"),
    ("qed new creates .qed/sdk symlink", (← (appDir / ".qed" / "sdk" / "lakefile.toml").pathExists)),
    ("qed new lakefile configures srcDir = .qed/src", (← IO.FS.readFile (appDir / "lakefile.toml")).contains "srcDir = \".qed/src\"")]
  if !(← runCli "qed build succeeds" appDir #["build"]) then return
  let distDir := appDir / "dist"; let manifestRaw ← IO.FS.readFile (distDir / "qed_manifest.json")
  let (hostPath, appPath) := (Qed.Json.pathStr manifestRaw "host", Qed.Json.pathStr manifestRaw "app")
  forList [("host", "qed_host", hostPath), ("app", "app", appPath), ("rt", "qed_rt", Qed.Json.pathStr manifestRaw "rt"), ("dom", "qed_dom", Qed.Json.pathStr manifestRaw "dom")] fun (key, pfx, p) =>
    c.check s!"manifest {key} hashed" (isHashedMjs pfx p) p
  forList [("unhashed dist/app.mjs removed", distDir / "app.mjs", false), ("dev client qed_dev.mjs omitted from prod dist", distDir / "qed_dev.mjs", false), ("native dist/server binary built", distDir / "server", true)] fun (lbl, p, want) => do
    c.check lbl ((← p.pathExists) == want)
  let appJsFile := distDir / dropChars appPath
  let appJs ← IO.FS.readFile appJsFile
  c.checkAll [("app bundle contains qed_init", appJs.contains "qed_init"), ("app bundle exports qed_dehydrate for HMR", appJs.contains "qed_dehydrate"),
    ("minified prod app.mjs removes _g0 internal prefix", !appJs.contains "function _g0(" && !appJs.contains "const _g0 "),
    ("minified prod app.mjs strips /* comments */", !appJs.contains "/* "), ("minified prod app.mjs preserves $ runtime calls", appJs.contains "$."),
    ("prod app.mjs does not lower initialize decls to throw new Error('unreachable')", !appJs.contains "$.memo(()=>{throw new Error('unreachable');})")]
  let (bootCode, bootOut, bootErr) ← runCmd "node" #["--input-type=module", "-e",
    s!"const m = await import('{appJsFile}'); m.__main(0); const r = m.qed_dehydrate(0); if (!r || r.t !== 0 || !String(r.f[0]).includes('1')) \{ console.error('bad dehydrate', r); process.exit(1); } console.log('OK:' + r.f[0]);"]
  c.check "external prod app.mjs executes __main(0) and qed_dehydrate(0) cleanly in Node (issue #30)"
    (bootCode == 0 && bootOut.contains "OK:") (bootOut ++ bootErr)
  let secretDir := appDir / "dist-secret"; IO.FS.createDirAll secretDir
  IO.FS.writeFile (secretDir / "leak.txt") "TOP_SECRET_SIBLING"
  discard <| runCmd "ln" #["-s", (secretDir / "leak.txt").toString, (distDir / "escape.txt").toString]
  let diagPortOwner (p : UInt16) : IO String := do
    let (_, lo, _) ← try runCmd "lsof" #["-nP", s!"-iTCP:{p}"] catch _ => pure (1, "", "")
    let (_, ns, _) ← try runCmd "netstat" #["-an", "-p", "tcp"] catch _ => pure (1, "", "")
    let nsLines := (ns.splitOn "\n").filter (fun l => l.contains s!".{p} " || l.contains s!":{p} ")
    return s!"lsof=[{lo.trimAscii}] netstat=[{"; ".intercalate nsLines}]"
  match ← Native.startStaticDir distDir.toString 0 true with
  | .error e => c.check "in-process startStaticDir started cleanly" false e
  | .ok (staticHandle, staticPort) =>
    try
      c.check "in-process startStaticDir bound ephemeral port" (staticPort != 0)
      c.checkStatus "in-process startStaticDir serves hashed asset 200" (← httpReq staticPort "GET" appPath) 200
      c.checkHttp "in-process startStaticDir GET /__dev_status" (← httpReq staticPort "GET" "/__dev_status") (contains := ["\"status\":\"ok\""])
    finally
      Prim.stopNative staticHandle
    -- Verify stopNative released the listener socket immediately so the same port can be rebound.
    -- If another parallel suite's `allocTestPort` already claimed `staticPort`, re-test stop+rebind on a claimed port.
    let rebindPort ← do
      if ← tryClaimTestPort staticPort then pure staticPort
      else
        let p ← allocTestPort
        match ← Native.startStaticDir distDir.toString p true with
        | .ok (ht, _) => Prim.stopNative ht; pure p
        | .error _ => pure p
    match ← Native.startStaticDir distDir.toString rebindPort true with
    | .error e =>
        let diag ← diagPortOwner rebindPort
        c.check "in-process startStaticDir rebinds immediately after stopNative" false s!"{e} ({diag})"
    | .ok (h2, p2) =>
      try c.checkEq "in-process startStaticDir rebinds same port after stopNative" p2 rebindPort
      finally Prim.stopNative h2
  runTasks [
    (withNativeServer c "standalone native server healthy" distDir.toString #[] (dev := false) (k := fun srv => do
      c.checkHttp "SSR GET /" (← httpReq srv.port "GET" "/") (contains := ["<span>1</span>", hostPath])
      c.checkHttp "GET hashed asset" (← httpReq srv.port "GET" appPath) (headers := [("cache-control", some "public, max-age=31536000, immutable"), ("x-content-type-options", some "nosniff")])
      forList [("blocks /../dist-secret/leak.txt", "/../dist-secret/leak.txt"), ("blocks /%2e%2e%2fdist-secret/leak.txt", "/%2e%2e%2fdist-secret/leak.txt"), ("blocks symlink /escape.txt", "/escape.txt")] fun (lbl, p) =>
        c.checkRawNoLeak srv.port lbl p "TOP_SECRET_SIBLING")),
    (do
      let lockPath := s!"{scratch}/test_build.lock"
      match ← Prim.fileLock lockPath 1 with
      | .error e => c.check "Prim.fileLock acquires exclusive lock" false e
      | .ok lfd =>
        try
          c.checkEq "Prim.fileLock non-blocking contention returns busy" (← Prim.fileLock lockPath 1) (.error "busy")
        finally
          Prim.fileUnlock lfd
        match ← Prim.fileLock lockPath 1 with
        | .ok lfd2 => Prim.fileUnlock lfd2; c.check "Prim.fileLock succeeds after fileUnlock" true
        | .error e => c.check "Prim.fileLock succeeds after fileUnlock" false e
      let rawStaticDir := FilePath.mk s!"{scratch}/raw-static"
      IO.FS.createDirAll rawStaticDir
      IO.FS.writeFile (rawStaticDir / "index.html") "<!doctype html><html><body>RAW_STATIC_OK</body></html>"
      let startPort ← allocTestPort
      withNativeBin c "qed start serves static directory in-process" cli #["start", rawStaticDir.toString, toString startPort] startPort cleanEnv fun _ => do
        c.checkHttp "qed start static GET /" (← httpReq startPort "GET" "/") (contains := ["RAW_STATIC_OK"])
      let (hCode, hOut, _) ← runCmd cli #["--help"] (env := cleanEnv)
      c.check "qed --help groups Core/Cloud/Tooling and omits removed commands"
        (hCode == 0 && hOut.contains "Core:" && hOut.contains "Cloud:" && hOut.contains "Tooling:" && hOut.contains "fmt [path]" &&
          ["preview", "client [out]", "manifest", "stage-sdk", "dev-auth", "__serve", "__dev-auth"].all (!hOut.contains ·)) hOut
      forList ["--version", "-V"] fun flag => do
        let (vc, vOut, vErr) ← runCmd cli #[flag] (env := cleanEnv)
        c.check s!"qed {flag} exits 0 and prints version" (vc == 0 && vOut.trimAscii.toString == s!"qed {Qed.Cli.qedVersion}") (vOut ++ vErr)
      forList ["new", "dev", "build", "start", "check", "test", "fmt", "lsp", "setup", "doctor"] fun subCmd => do
        let (sc, sOut, sErr) ← runCmd cli #[subCmd, "--help"] (cwd := some (FilePath.mk scratch)) (env := cleanEnv)
        c.check s!"qed {subCmd} --help exits 0 and prints Usage" (sc == 0 && sOut.contains s!"Usage: qed {subCmd}") (sOut ++ sErr)
      c.check "qed new --help does not create a `--help` directory" (!(← (FilePath.mk s!"{scratch}/--help").pathExists))
      let (hdCode, hdOut, hdErr) ← runCmd cli #["help", "dev"] (env := cleanEnv)
      c.check "qed help dev prints dev options (--port, --dev-ext)" (hdCode == 0 && hdOut.contains "--port" && hdOut.contains "--dev-ext") (hdOut ++ hdErr)
      let (bpCode, _, bpErr) ← runCmd cli #["dev", "--port", "99999"] (cwd := some appDir) (env := cleanEnv)
      let (beCode, _, beErr) ← runCmd cli #["dev", "--dev-ext", "Stripe=https://evil.example.com"] (cwd := some appDir) (env := cleanEnv)
      c.checkAll [
        ("qed dev rejects out-of-range --port", bpCode != 0 && bpErr.contains "invalid port"),
        ("qed dev rejects non-loopback --dev-ext", beCode != 0 && beErr.contains "loopback")]
      -- User-project `qed fmt` & `qed test` end-to-end checks
      let fmtScratch := FilePath.mk s!"{scratch}/fmt_sample.qed"
      IO.FS.writeFile fmtScratch "component Mini :\n    state n = 0\n    action up :\n        n += 1\n    view :\n        <span>{n}</span>\n"
      let (fc1, _, _) ← runCmd cli #["fmt", "--check", fmtScratch.toString] (cwd := some appDir) (env := cleanEnv)
      let (fRun, fOut, fErr) ← runCmd cli #["fmt", fmtScratch.toString] (cwd := some appDir) (env := cleanEnv)
      let (fc2, fc2Out, fc2Err) ← runCmd cli #["fmt", "--check", fmtScratch.toString] (cwd := some appDir) (env := cleanEnv)
      let fmtResult ← IO.FS.readFile fmtScratch
      c.checkAll [
        ("qed fmt --check fails on unformatted .qed file", fc1 != 0),
        ("qed fmt formats unformatted .qed file cleanly", fRun == 0 && fmtResult.contains "component Mini:\n  state n = 0\n  action up:\n    n += 1\n"),
        ("qed fmt --check passes after qed fmt", fc2 == 0 && fc2Out.contains "formatted")]
      if fRun != 0 then IO.eprintln s!"  qed fmt err: {fOut ++ fErr}"
      if fc2 != 0 then IO.eprintln s!"  qed fmt --check err: {fc2Out ++ fc2Err}"
      let (utCode, utOut, utErr) ← runCmd cli #["test"] (cwd := some appDir) (env := cleanEnv)
      c.check "qed test succeeds in user project without qedtest executable"
        (utCode == 0 && utOut.contains "verified proofs & examples in App") (utOut ++ utErr)
      forList ["preview", "client", "manifest", "serve", "stage-sdk", "dev-auth", "__serve", "__dev-auth"] fun removedCmd => do
        let (rc, _, err) ← runCmd cli #[removedCmd] (env := cleanEnv)
        c.check s!"removed command `qed {removedCmd}` exits non-zero" (rc != 0 && err.contains "unknown command") err),
    (do
      let strippedRt := s!"{scratch}/stripped_rt.mjs"
      IO.FS.writeFile strippedRt ((← IO.FS.readFile (root / "runtime" / "qed_rt.mjs")).replace "export const Array_push" "export const Removed_Array_push")
      let tExt ← IO.monoMsNow
      let (cExt, outExt, errExt) ← runCmd "lake" #["env", qedjs, "--check-externs", strippedRt, "App", "--", "Quantity.app:app"] (cwd := some appDir) (env := cleanEnv)
      logTiming "cli-scaffold: --check-externs" tExt
      c.check "stripped qed_rt fails --check-externs" (cExt != 0 && (outExt ++ errExt).contains "Array_push") (outExt ++ errExt)
      if ← runCli "qed build --dev succeeds" appDir #["build", "--dev", "--no-verify"] then
        let devOut := appDir / ".qed" / "dev"; let devAppJs ← IO.FS.readFile (devOut / "app.mjs")
        c.checkAll [("dev app.mjs references sourceMappingURL", devAppJs.contains "//# sourceMappingURL=app.mjs.map"),
          ("dev qed_dev.mjs emitted", ← (devOut / "qed_dev.mjs").pathExists)]
        checkSourceMapJson c "dev" (devOut / "app.mjs.map") "app.mjs" (checkDetails := true)
        c.check "minified prod app.mjs is >25% smaller than dev app.mjs" (appJs.length * 4 < devAppJs.length * 3) s!"prod={appJs.length} dev={devAppJs.length}")]
  if ← runCli "qed build --sourcemap succeeds" appDir #["build", "--sourcemap"] then
    let appName2 := dropChars (Qed.Json.pathStr (← IO.FS.readFile (distDir / "qed_manifest.json")) "app")
    c.check "prod --sourcemap appends hashed sourceMappingURL" ((← IO.FS.readFile (distDir / appName2)).contains s!"//# sourceMappingURL={appName2}.map")
    checkSourceMapJson c "prod" (distDir / s!"{appName2}.map") appName2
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

private def runIssue24App (c : TestChecker) (root : FilePath) (cli scratch : String)
    (cleanEnv : Array (String × Option String)) : IO Unit := do
  -- Issue #24 regression: cross-module LCNF specialization reuse from unlinked Qed elaborators,
  -- direct unlinked Qed.* submodule import, and failed-link dist cleanup.
  let appDir ← scaffoldFreshApp c root cli cleanEnv scratch "app_i24"
  let distDir := appDir / "dist"
  IO.FS.createDirAll (appDir / "App")
  IO.FS.writeFile (appDir / "App" / "SubmodHelper.lean")
    "import QedElab.Schema\nimport QedElab.Server.Db.Elab\n\nnamespace App.SubmodHelper\ndef filterNonEmpty (xs : List String) : List String := xs.filter (!·.isEmpty)\ndef formatParts (raw : String) : String := \"|\".intercalate (filterNonEmpty (raw.splitOn \",\"))\ndef hasNul (raw : String) : Bool := raw.any (· == '\\x00')\nend App.SubmodHelper\n"
  IO.FS.writeFile (appDir / "App" / "Issue24.lean")
    "import Qed\nimport App.SubmodHelper\nopen Qed\n\ncomponent MiniView:\n  state label = \"ok\"\n  view:\n    <div>{label}</div>\n\nserver MiniApi:\n  rpc ping(raw: String) -> String:\n    let parts = App.SubmodHelper.formatParts(raw)\n    let clean = not App.SubmodHelper.hasNul(raw)\n    let tok = Qed.Server.mintBearerToken(\"user1\", 3600) catch _e: \"err\"\n    return f\"{parts}:{clean and tok.startsWith(\"v3.\")}\"\n\nfullstack MiniApp:\n  server MiniApi\n  client MiniView\n  title \"Issue24\"\n"
  let t0 ← IO.monoMsNow
  let (i24Code, i24Out, i24Err) ← runCmd cli #["build", "--mod", "App.Issue24"] (cwd := some appDir) (env := cleanEnv.push ("QED_WEB_ROOT", some "App.NonExistent"))
  logTiming "cli-scaffold: issue24 build" t0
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

private def runHeadlessApiApp (c : TestChecker) (root : FilePath) (cli scratch : String)
    (cleanEnv : Array (String × Option String)) : IO Unit := do
  -- Standalone server (no component/fullstack) + declarative origins/client/static + typed TS client + prod dev-origin stripping
  let appDir ← scaffoldFreshApp c root cli cleanEnv scratch "app_headless"
  let distDir := appDir / "dist"
  IO.FS.createDirAll (appDir / "App")
  IO.FS.writeFile (appDir / "App" / "HeadlessApi.lean") <|
    "import Qed\nopen Qed\n\nnamespace App.HeadlessApi\n\n" ++
    "enum Priority:\n  low\n  medium\n  high = \"urgent\"\n\n" ++
    "enum AuditEv:\n  created(id: Nat, tag: String)\n  deleted(id: Nat, reason: String?)\n\n" ++
    "field Email : String where s => 1 <= s.length <= 100\n\n" ++
    "schema Payload:\n  email  : Email\n  prio   : Priority\n  ev     : AuditEv\n  delta  : Int\n  score  : Float\n  counts : {String: Nat}\n  when   : Date\n  raw    : Bytes\n  note   : String?\n  extra  : Json\n\n" ++
    "server ApiOnly:\n" ++
    "  origins:\n    prod [\"https://app.example.com\"]\n    dev loopback\n" ++
    "  client \".qed/api_client.ts\"\n" ++
    "  static \".qed/external-spa\"\n" ++
    "  rpc echo(p: Payload, ts: Timestamp, id: Uuid, dur: Duration) -> Payload!:\n" ++
    "    if p.delta < 0: return fail(.negativeDelta, \"must be >= 0\")\n" ++
    "    return p\n" ++
    "  get \"/api/ping\": return json({ ok = true })\n\nend App.HeadlessApi\n"
  let ignoredRootEnv := cleanEnv.push ("QED_WEB_ROOT", some "App.DoesNotExist")
  let tChk ← IO.monoMsNow
  let (hcCode, hcOut, hcErr) ← runCmd cli #["check", "--mod", "App.HeadlessApi"] (cwd := some appDir) (env := ignoredRootEnv)
  logTiming "cli-scaffold: headless check" tChk
  c.check "standalone server module passes `qed check --mod` (ignoring QED_WEB_ROOT)" (hcCode == 0) (hcOut ++ hcErr)
  let srvOut := appDir / ".qed" / "headless-dist"
  let tsClientOut := appDir / ".qed" / "api_client.ts"
  let tDev ← IO.monoMsNow
  let (hbCode, hbOut, hbErr) ← runCmd cli #["build", "--dev", "--mod", "App.HeadlessApi", "--out", srvOut.toString] (cwd := some appDir) (env := ignoredRootEnv)
  logTiming "cli-scaffold: headless build --dev" tDev
  c.check "standalone server `qed build --dev` auto-emits declared `client`" (hbCode == 0) (hbOut ++ hbErr)
  if hbCode == 0 then
    c.checkAll [
      ("standalone server build emits native server binary", ← (srvOut / "server").pathExists),
      ("standalone server build omits Qed client app.mjs", !(← (srvOut / "app.mjs").pathExists)),
      ("standalone server build omits Qed index.html", !(← (srvOut / "index.html").pathExists)),
      ("standalone server build auto-emits declared TS client without --client flag", ← tsClientOut.pathExists)]
    let emptyStatic := appDir / ".qed" / "empty-static"; IO.FS.createDirAll emptyStatic
    let apiPort ← allocTestPort
    withNativeBin c "standalone dev API server healthy" (srvOut / "server").toString #[emptyStatic.toString, toString apiPort, "--dev"] apiPort
        (cleanEnv ++ #[("QED_ALLOWED_ORIGINS", some "https://evil.example.com")]) fun _ => do
      c.checkStatus "headless standalone server GET / returns 404 without index.html" (← httpReq apiPort "GET" "/") 404
      c.checkHttp "CORS preflight OPTIONS `dev loopback` allows dynamic localhost:5173 (204)"
        (← httpReq apiPort "OPTIONS" "/_qed/rpc/ApiOnly/echo" #[("Origin", "http://localhost:5173"), ("Access-Control-Request-Method", "POST"), ("Access-Control-Request-Headers", "content-type, authorization")])
        (status? := some 204)
        (headers := [("access-control-allow-origin", some "http://localhost:5173"), ("access-control-allow-credentials", some "true")])
      c.checkHttp "CORS preflight OPTIONS `dev loopback` allows bumped localhost:5174 + 127.0.0.1:3000 (204)"
        (← httpReq apiPort "OPTIONS" "/_qed/rpc/ApiOnly/echo" #[("Origin", "http://localhost:5174"), ("Access-Control-Request-Method", "POST")])
        (status? := some 204)
        (headers := [("access-control-allow-origin", some "http://localhost:5174"), ("access-control-allow-credentials", some "true")])
      c.checkStatus "CORS preflight OPTIONS rejects spoofed localhost.evil.com under `dev loopback` (403)"
        (← httpReq apiPort "OPTIONS" "/_qed/rpc/ApiOnly/echo" #[("Origin", "http://localhost.evil.com:5173"), ("Access-Control-Request-Method", "POST")]) 403
      c.checkStatus "CORS preflight OPTIONS ignores ambient QED_ALLOWED_ORIGINS and returns 403"
        (← httpReq apiPort "OPTIONS" "/_qed/rpc/ApiOnly/echo" #[("Origin", "https://evil.example.com"), ("Access-Control-Request-Method", "POST")]) 403
      c.checkHttp "CORS GET /api/ping includes allow-origin + credentials + vary"
        (← httpReq apiPort "GET" "/api/ping" #[("Origin", "http://localhost:5173")])
        (headers := [("access-control-allow-origin", some "http://localhost:5173"), ("access-control-allow-credentials", some "true"), ("vary", some "Origin")])
        (contains := ["\"ok\":true"])
      let tsDriver := appDir / ".qed" / "headless_ts_driver.mjs"
      IO.FS.writeFile tsDriver <|
        "import assert from 'node:assert/strict';\n" ++
        s!"import \{ createApiOnlyClient } from '{tsClientOut}';\n" ++
        "const client = createApiOnlyClient({ baseUrl: process.argv[2], headers: { Origin: 'http://localhost:5173' } });\n" ++
        "const payload = {\n" ++
        "  email: 'dev@qed.dev', prio: 'urgent', ev: { _tag: 'created', id: 7, tag: 'v1' },\n" ++
        "  delta: 42, score: 3.14159, counts: { a: 1, b: 99 }, when: { year: 2026, month: 12, day: 5 },\n" ++
        "  raw: new Uint8Array([0, 1, 127, 255]), note: 'hi', extra: { nested: [true, null, 'ok'] }\n" ++
        "};\n" ++
        "const r1 = await client.echo(payload, 1733420000123456, '550e8400-e29b-41d4-a716-446655440000', 1500);\n" ++
        "assert.equal(r1.ok, true);\n" ++
        "assert.equal(r1.value.email, 'dev@qed.dev'); assert.equal(r1.value.prio, 'urgent');\n" ++
        "assert.deepEqual(r1.value.ev, { _tag: 'created', id: 7, tag: 'v1' });\n" ++
        "assert.equal(r1.value.delta, 42); assert.ok(Math.abs(r1.value.score - 3.14159) < 1e-12);\n" ++
        "assert.deepEqual(r1.value.counts, { a: 1, b: 99 }); assert.deepEqual(r1.value.when, { year: 2026, month: 12, day: 5 });\n" ++
        "assert.deepEqual([...r1.value.raw], [0, 1, 127, 255]); assert.equal(r1.value.note, 'hi');\n" ++
        "assert.deepEqual(r1.value.extra, { nested: [true, null, 'ok'] });\n" ++
        "const r2 = await client.echo({ ...payload, ev: { _tag: 'deleted', id: 9, reason: null }, note: null }, 0, '550e8400-e29b-41d4-a716-446655440000', 0);\n" ++
        "assert.equal(r2.ok, true); assert.deepEqual(r2.value.ev, { _tag: 'deleted', id: 9, reason: null }); assert.equal(r2.value.note, null);\n" ++
        "const r3 = await client.echo({ ...payload, delta: -5 }, 0, '550e8400-e29b-41d4-a716-446655440000', 0);\n" ++
        "assert.equal(r3.ok, false); assert.equal(r3.tag, 'negativeDelta'); assert.equal(r3.message, 'must be >= 0');\n" ++
        "console.log('TS_HEADLESS_OK');\n"
      let (nc, no, ne) ← runCmd "node" #["--experimental-strip-types", tsDriver.toString, s!"http://127.0.0.1:{apiPort}"]
      c.check "Node 22 round-trips all Qed types & domain errors via generated standalone TS client" (nc == 0 && no.contains "TS_HEADLESS_OK") (no ++ ne)
    let spaDir := appDir / ".qed" / "external-spa"; IO.FS.createDirAll (spaDir / "assets")
    IO.FS.writeFile (spaDir / "index.html") "<!doctype html><html><body><div id=\"root\">EXTERNAL_SPA_SHELL</div></body></html>"
    IO.FS.writeFile (spaDir / "assets" / "bundle.js") "console.log('external-spa-bundle');"
    let tProd ← IO.monoMsNow
    let (hpCode, hpOut, hpErr) ← runCmd cli #["build", "--mod", "App.HeadlessApi"] (cwd := some appDir) (env := ignoredRootEnv)
    logTiming "cli-scaffold: headless build prod" tProd
    c.check "standalone server prod `qed build --mod` succeeds" (hpCode == 0) (hpOut ++ hpErr)
    if hpCode == 0 then
      c.expectOk "standalone prod qed_deploy.json valid" (Qed.Json.parse (← IO.FS.readFile (distDir / "qed_deploy.json"))) fun j => do
        c.checkJsonStr "manifest server.client" j "server.client" ".qed/api_client.ts"
        c.checkJsonStr "manifest server.static" j "server.static" ".qed/external-spa"
        c.checkJsonArr "manifest server.origins.prod" j "server.origins.prod" (·.any (·.str? == some "https://app.example.com"))
      let spaPort ← allocTestPort
      withNativeBin c "standalone prod server uses compiled-in static + prod origins" (distDir / "server").toString #[] spaPort
          (cleanEnv ++ #[("PORT", some (toString spaPort)), ("QED_ALLOWED_ORIGINS", some "http://localhost:5173")]) (cwd? := some appDir) fun _ => do
        c.checkHttp "external SPA GET / serves index.html via compiled-in static" (← httpReq spaPort "GET" "/") (contains := ["EXTERNAL_SPA_SHELL"]) (notContains := ["qed_dev.mjs"])
        c.checkHttp "external SPA GET /dashboard/settings falls back to index.html" (← httpReq spaPort "GET" "/dashboard/settings") (contains := ["EXTERNAL_SPA_SHELL"])
        c.checkHttp "external SPA GET /assets/bundle.js serves JS asset" (← httpReq spaPort "GET" "/assets/bundle.js") (contains := ["external-spa-bundle"])
        c.checkStatus "external SPA GET /assets/missing.js returns 404 (not index.html)" (← httpReq spaPort "GET" "/assets/missing.js") 404
        c.checkHttp "prod CORS preflight allows compiled prod origin"
          (← httpReq spaPort "OPTIONS" "/_qed/rpc/ApiOnly/echo" #[("Origin", "https://app.example.com"), ("Access-Control-Request-Method", "POST")])
          (status? := some 204)
          (headers := [("access-control-allow-origin", some "https://app.example.com"), ("access-control-allow-credentials", some "true")])
        c.checkStatus "prod server rejects dev loopback origin even if QED_ALLOWED_ORIGINS is set"
          (← httpReq spaPort "OPTIONS" "/_qed/rpc/ApiOnly/echo" #[("Origin", "http://localhost:5173"), ("Access-Control-Request-Method", "POST")]) 403
        c.checkHttp "external SPA GET /api/ping hits Qed route with prod CORS"
          (← httpReq spaPort "GET" "/api/ping" #[("Origin", "https://app.example.com")])
          (headers := [("access-control-allow-origin", some "https://app.example.com")])
          (contains := ["\"ok\":true"])
      let (pDevCode, _, pDevErr) ← runCmd (distDir / "server").toString #[spaDir.toString, "18996", "--dev"] (cwd := some appDir) (env := cleanEnv)
      let (pExtCode, _, pExtErr) ← runCmd (distDir / "server").toString #[spaDir.toString, "18995", "--dev-ext", "Api=http://127.0.0.1:9999"] (cwd := some appDir) (env := cleanEnv)
      c.checkAll [
        ("prod binary hard-rejects `--dev` flag with exit code 1", pDevCode != 0 && pDevErr.contains "not allowed in production binaries"),
        ("prod binary hard-rejects `--dev-ext` flag with exit code 1", pExtCode != 0 && pExtErr.contains "not allowed in production binaries")]

private def runPolicyApiApp (c : TestChecker) (root : FilePath) (cli scratch : String)
    (cleanEnv : Array (String × Option String)) : IO Unit := do
  -- Declarative `csp`, `rateLimit`, `proxyHops`, and `external` `dev base` end-to-end test
  let appDir ← scaffoldFreshApp c root cli cleanEnv scratch "app_policy"
  IO.FS.createDirAll (appDir / "App")
  withMockServer c "start policy mock external" (startMockHttpServer fun _ _ _ _ => pure (txtResp 200 "from-dev-base")) (·.2) fun (mockPort, _) => do
    IO.FS.writeFile (appDir / "App" / "PolicyApi.lean") <|
      "import Qed\nopen Qed\n\nnamespace App.PolicyApi\n\n" ++
      s!"external MockEcho:\n  base \"https://api.example.com\"\n  dev base \"http://127.0.0.1:{mockPort}\"\n  get \"/ping\" ping() -> String\n\n" ++
      "server HardenedApi:\n" ++
      "  csp \"default-src 'none'\"\n" ++
      "  rateLimit:\n" ++
      "    2/s burst 2\n" ++
      "    3/m\n" ++
      "  proxyHops 1\n" ++
      "  rpc callEcho() -> String!: return await MockEcho.ping()?\n" ++
      "  get \"/page\": return html(\"<h1>ok</h1>\")\n\nend App.PolicyApi\n"
    let polOut := appDir / ".qed" / "policy-dist"
    let t0 ← IO.monoMsNow
    let (pbCode, pbOut, pbErr) ← runCmd cli #["build", "--dev", "--mod", "App.PolicyApi", "--out", polOut.toString] (cwd := some appDir) (env := cleanEnv)
    logTiming "cli-scaffold: policy build --dev" t0
    c.check "declarative `csp`/`rateLimit`/`proxyHops`/`dev base` build succeeds" (pbCode == 0) (pbOut ++ pbErr)
    if pbCode == 0 then
      c.expectOk "policy qed_deploy.json valid" (Qed.Json.parse (← IO.FS.readFile (polOut / "qed_deploy.json"))) fun j => do
        c.checkJsonStr "manifest csp matches declared server csp" j "csp" "default-src 'none'"
        c.checkJsonArr "manifest server.rateLimits has both 2/s and 3/m rules" j "server.rateLimits" fun xs =>
          xs.length == 2 &&
          ((xs[0]!.atPath "requests").bind (·.num?) |>.bind (·.toInt?)) == some 2 &&
          ((xs[0]!.atPath "windowMs").bind (·.num?) |>.bind (·.toInt?)) == some 1000 &&
          ((xs[0]!.atPath "burst").bind (·.num?) |>.bind (·.toInt?)) == some 2 &&
          ((xs[1]!.atPath "requests").bind (·.num?) |>.bind (·.toInt?)) == some 3 &&
          ((xs[1]!.atPath "windowMs").bind (·.num?) |>.bind (·.toInt?)) == some 60000 &&
          ((xs[1]!.atPath "burst").bind (·.num?) |>.bind (·.toInt?)) == some 3
        c.checkJsonInt "manifest server.proxyHops == 1" j "server.proxyHops" 1
      let polPort ← allocTestPort
      withNativeBin c "policy server healthy" (polOut / "server").toString #[polOut.toString, toString polPort, "--dev"] polPort
          (cleanEnv ++ #[("QED_CSP", some "off"), ("QED_RATE_LIMIT_RPS", some "9999")]) fun _ => do
        -- Req #1 (uses 1/2 of 2/s and 1/3 of 3/m)
        c.checkRpcProto "declarative `external` `dev base` routes to local mock without env var or --dev-ext"
          (← httpRpc polPort "HardenedApi" "callEcho" (Qed.Proto.encode ()) none #[("Origin", s!"http://127.0.0.1:{polPort}")]) "from-dev-base"
        -- Req #2 succeeds (exhausts 2/s, leaves 1/3 of 3/m); Req #3 & #4 rejected by 2/s without burning 3/m
        let r2 ← httpReq polPort "GET" "/page"
        let r3 ← httpReq polPort "GET" "/page"
        let r4 ← httpReq polPort "GET" "/page"
        c.checkHttp "declarative `csp` applied (ignoring QED_CSP=off)" r2 (headers := [("content-security-policy", some "default-src 'none'")])
        let r34 := [r3, r4].filterMap Except.toOption
        c.checkAll [
          ("multi-scale `2/s burst 2` rejects burst excess with 429 (ignoring QED_RATE_LIMIT_RPS=9999)", r34.all (·.status == 429)),
          ("429 response includes Retry-After header", r34.all fun r => (r.header? "retry-after").isSome)]
        -- Wait 1.1s so 2/s refills to full 2/2; Req #5 consumes final 3/m token; Req #6 rejected by 3/m with Retry-After >= 15s
        IO.sleep 1100
        c.checkStatus "after 1.1s refill, 3rd allowed req succeeds (rejected 2/s reqs did not burn 3/m)" (← httpReq polPort "GET" "/page") 200
        c.expectOk "4th req hits slower 3/m scale even while 2/s has tokens left" (← httpReq polPort "GET" "/page") fun r6 => do
          let retryAfter := (r6.header? "retry-after").bind String.toNat? |>.getD 0
          c.checkAll [
            ("slower 3/m scale returns 429", r6.status == 429),
            ("slower 3/m scale returns long Retry-After (>= 15s)", retryAfter >= 15)]

private def runCheckBatchA (c : TestChecker) (root : FilePath) (cli scratch : String)
    (cleanEnv : Array (String × Option String)) : IO Unit := do
  let appDir ← scaffoldFreshApp c root cli cleanEnv scratch "app_chk1"
  let appQed := appDir / "App.qed"
  let validSrc ← IO.FS.readFile appQed
  let withBenign :=
    "-- comments mentioning sorry, admit, native_decide must be ignored\n/- nested /- block comment with sorry and admit -/ still comment -/\n" ++
    "@[expose] public def initState : Nat := 1\n@[expose] public def my_handler (n : Nat) : Nat := n\n@[expose] public def my_step (n : Nat) : Nat := n\n@[expose] public def admitted_sorry_msg : String := \"We are sorry, please admit this item\"\n\n" ++
    (validSrc.replace "<span>{quantity}</span>" "<span>{my_handler(my_step(quantity + initState - 1))}</span>\n      <small>{admitted_sorry_msg}</small>")
  let bareImpSrc := "import Qed\n\n" ++ validSrc
  let privImpSrc := "module\nprelude\nimport Qed\nopen Qed\n\n" ++ validSrc
  let brokenInvSrc := validSrc.replace "if quantity > 1: quantity -= 1" "quantity -= 1"
  runQedCheckCases c cli cleanEnv appDir [
    ("benign comments/strings/client helpers pass qed check", withBenign, true, ([] : List String), ([] : List String)),
    ("bare import Qed in .qed passes qed check cleanly", bareImpSrc, true, [], ["warning:"]),
    ("private import Qed in explicit module .qed rejected with guidance", privImpSrc, false, ["public import Qed"], []),
    ("invariant violation in App.qed reports remapped App.qed path", brokenInvSrc, false, ["App.qed:"], [".qed/src/App.lean"])]
  -- Importing a root-level `.qed` file outside `lakefile.toml` roots emits an actionable hint
  IO.FS.writeFile (appDir / "Shared.qed") "fn double(n: Nat) -> Nat:\n  return n * 2\n"
  IO.FS.writeFile appQed ("import Shared\n\n" ++ validSrc)
  let t0 ← IO.monoMsNow
  let (urCode, urOut, urErr) ← runCmd cli #["check"] (cwd := some appDir) (env := cleanEnv)
  logTiming "cli-scaffold: qed check (unrooted Shared.qed)" t0
  let urCombined := urOut ++ urErr
  c.check "importing unrooted Shared.qed reports actionable lakefile.toml hint"
    (urCode != 0 && urCombined.contains "Found `Shared.qed` at the project root" && urCombined.contains "App/Shared.qed" && urCombined.contains "roots = [\"App\", \"Shared\"]")
    urCombined

private def runCheckBatchB (c : TestChecker) (root : FilePath) (cli qedjs scratch : String)
    (cleanEnv : Array (String × Option String)) : IO Unit := do
  let appDir ← scaffoldFreshApp c root cli cleanEnv scratch "app_chk2"
  let distDir := appDir / "dist"
  let validSrc ← IO.FS.readFile (appDir / "App.qed")
  let stubElabSrc := "import Qed\nimport QedElab.Diag\n\n" ++ validSrc ++ "\npublic def sneakElab : Nat := Qed.Diag.editDistance \"a\" \"b\"\n"
  runQedCheckCases c cli cleanEnv appDir [
    ("real sorry inside interpolated string in App.qed rejected", validSrc ++ "\ndef badInterp : String := s!\"{(by sorry : Nat)}\" -- never emit\n", false, ["forbidden token `sorry`", "App.qed:"], []),
    ("stubbed QedElab constant call rejected by kernel gate", stubElabSrc, false, ["unloaded framework/elaborator constant `Qed.Diag.editDistance`"], []),
    ("repeatM loop rejected by kernel gate", validSrc ++ "\npublic def badRepeat (n : Nat) : Id Nat := repeatM (fun i => if i < n then pure (.inl (i + 1)) else pure (.inr i)) 0\n", false, ["kernel gate: unbounded `while`/`repeat`/`partial_fixpoint` loop inside `badRepeat`"], []),
    ("partial def rejected by kernel gate", validSrc ++ "\nprivate partial def spin (n : Nat) : Nat := spin n\n", false, ["kernel gate: `partial` or `opaque` declaration", "spin"], [])]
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
  -- 3. `qedjs --verify-env Lean App` cannot bypass private-decl verification in `App`
  let (mixCode, mixOut, mixErr) ← runCmd "lake" #["env", qedjs, "--no-verify-cache", "--verify-env", "Lean", "App"] (cwd := some appDir) (env := cleanEnv)
  c.check "qedjs --verify-env Lean App does not bypass private partial decl check in App"
    (mixCode != 0 && (mixOut ++ mixErr).contains "spin") (mixOut ++ mixErr)

public def run : IO Bool := do
  let c ← mkChecker "cli-scaffold"
  let (root, cli, qedjs) := (← IO.currentDir, ← qedBinPath, ← qedjsBinPath)
  let cleanEnv : Array (String × Option String) := #[("QED_HOME", some root.toString), ("QED_WEB_ROOT", none), ("LEAN_PATH", none), ("QED_CACHE_DIR", none)]
  withTempDir "qed-scaffold-test" fun scratch => do
    let tSide ← IO.asTask (prio := .dedicated) (runPureVlqAndWatcherChecks c root scratch qedjs)
    let jobs := if System.Platform.isOSX then 2 else 3
    runTasks [
      runHeadlessApiApp c root cli scratch cleanEnv,
      runMainScaffoldApp c root cli qedjs scratch cleanEnv,
      runCheckBatchB c root cli qedjs scratch cleanEnv,
      runCheckBatchA c root cli scratch cleanEnv,
      runIssue24App c root cli scratch cleanEnv,
      runPolicyApiApp c root cli scratch cleanEnv
    ] (maxConcurrency := jobs)
    if let .error e ← IO.wait tSide then throw e
  c.finish

end QedTests.Native.CliScaffold
