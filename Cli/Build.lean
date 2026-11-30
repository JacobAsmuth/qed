import Cli.Common
import Cli.Watch
import Qed.Deploy
import Qed.Server.Native
open System (FilePath)

namespace Qed.Cli

def indexHtml (dev : Bool) (hasStylesCss : Bool := false) (stylesheets : List String := [])
    (hostScript : String := "/qed_host.mjs") (stylesHref : String := "/styles.css") (sseUrl : String := "") : String :=
  "<!doctype html>\n<html lang=\"en\">\n<head><meta charset=\"utf-8\"><base href=\"/\"><meta name=\"viewport\" content=\"width=device-width, initial-scale=1\"><title>qed</title>" ++
  (if dev && !sseUrl.isEmpty then s!"<meta name=\"qed-dev-sse\" content=\"{Qed.escapeHtml sseUrl}\">" else "") ++
  Qed.renderStylesheetLinks stylesheets ++
  (if hasStylesCss then s!"<link rel=\"stylesheet\" data-qed-styles href=\"{Qed.escapeHtml stylesHref}\">" else "") ++
  s!"</head>\n<body><div id=\"app\">loading…</div>\n{if dev then "<script type=\"module\" src=\"/qed_dev.mjs\"></script>\n" else ""}<script type=\"module\" src=\"{Qed.escapeHtml hostScript}\"></script>\n</body>\n</html>\n"

private def isFrameworkOrStdRoot (m : String) : Bool := ["Init", "Std", "Lean", "Lake", "Qed", "Js", "Cli"].contains ((m.splitOn ".").headD m)
private def runtimeKws : List String := splitWords "def partial unsafe opaque initialize structure inductive class instance component server database service external fullstack schema enum router auth style deploy tokens"
private def metaKws : List String := ["syntax", "macro", "macro_rules", "elab", "elab_rules"]
private def metaAttrs : List String := ["command_parser", "term_parser", "parser", "macro", "command_elab", "term_elab", "tactic"]

private def isCompileTimeOnlyLocalMod (src : String) : Bool :=
  let (hm, hr) := (src.splitOn "\n").foldl (init := (false, false)) fun (hm, hr) raw =>
    let trimmed := (raw.splitOn "--").headD raw
    if trimmed.startsWith " " || trimmed.startsWith "\t" then (hm, hr)
    else
      let ts := tokenizeCodeLine trimmed
      let (attrs, rest) := match ts with
        | t :: _ => if !t.startsWith "@[" then ([], ts) else
            let r := ts.dropWhile (!String.endsWith · "]")
            (ts.takeWhile (!String.endsWith · "]") ++ r.take 1, r.drop 1)
        | [] => ([], [])
      if attrs.any fun w => metaAttrs.contains (((w.replace "@[" "").replace "]" "").replace "," "") then (true, hr)
      else match (match rest with | "noncomputable" :: r | "protected" :: r => r | xs => xs) with
        | "private" :: _ | [] => (hm, hr)
        | k :: _ => (hm || metaKws.contains k, hr || runtimeKws.contains k)
  hm && !hr

private def readLocalImports (modName : String) : IO (List String × Bool × Bool) := do
  let path := modLeanPath modName; if !(← path.pathExists) then return ([], false, false)
  let src ← IO.FS.readFile path; let imps := parseLeanImports src
  return (imps.toList.filter fun d => d != "Qed.Driver" && d != "Qed.Dom" && !isFrameworkOrStdRoot d,
    imps.any fun d => d == "Qed.Driver" || d == "Qed.Dom", isCompileTimeOnlyLocalMod src)

private partial def collectLocalModulesLoop (skipDriver : Bool) (rootMod : String) : List String → Array String → Array String → IO (Array String × Array String)
  | [], vis, metaOnly => return (vis, metaOnly)
  | m :: rest, vis, metaOnly => do
      if ← orB (vis.contains m || metaOnly.contains m || isFrameworkOrStdRoot m) ((!·) <$> (modLeanPath m).pathExists) then
        collectLocalModulesLoop skipDriver rootMod rest vis metaOnly
      else
        let (deps, importsDriver, isMetaOnly) ← readLocalImports m
        if skipDriver && m != rootMod && isMetaOnly then collectLocalModulesLoop skipDriver rootMod rest vis (metaOnly.push m)
        else collectLocalModulesLoop skipDriver rootMod (rest ++ deps) (if skipDriver && importsDriver then vis else vis.push m) metaOnly

private def serverImportModules (rootMod : String) : IO (Array String) := do
  let (deps, importsDriver, _) ← readLocalImports rootMod; return if importsDriver && !deps.isEmpty then deps.toArray else #[rootMod]

private def ensureSafeSubdir (outReal : FilePath) (outPrefix : String) : List String → IO (Option FilePath)
  | [] => pure (some outReal)
  | seg :: rest => do
      let next := outReal / seg
      match ← symlinkType? next with
      | some ty => if ty != .dir then return none
      | none => try IO.FS.createDir next catch _ => return none
      let some nextReal ← realPath? next | return none
      if !nextReal.toString.startsWith outPrefix then return none else ensureSafeSubdir nextReal outPrefix rest

@[noinline] private def copyLocalStylesheets (outDir : FilePath) (sheets : List String) : IO Unit := do
  if sheets.isEmpty then return
  let rootPfx := dirPrefix (← IO.FS.realPath "."); IO.FS.createDirAll outDir
  let outReal ← IO.FS.realPath outDir; let outPfx := dirPrefix outReal
  for href in sheets do
    let rel := (href.drop 1).toString; let segs := rel.splitOn "/"; let fn := segs.getLastD ""
    if href.startsWith "/" && !href.startsWith "//" && !href.endsWith "/" && href.toLower.endsWith ".css" &&
        !Qed.Cloud.Env.hasCtrlOrWs href "\\?#" (forbidWs := false) && !fn.isEmpty && segs.all fun s => !s.isEmpty && !s.startsWith "." then
      for src in [FilePath.mk rel, FilePath.mk "public" / rel, FilePath.mk "assets" / rel] do
        if ← src.pathExists then
          if let some sr ← realPath? src then
            if ← andB (sr.toString.startsWith rootPfx) (try pure ((← sr.metadata).type == .file) catch _ => pure false) then
              if let some dstP ← ensureSafeSubdir outReal outPfx segs.dropLast then discard <| writeBytesInsideDir dstP fn (← IO.FS.readBinFile sr)
              break

private def loadCssMeta (metaPath : FilePath) : IO (Option (Bool × List String)) := do
  let some raw ← readTrimmed? metaPath | return none
  return match nonEmptyLines raw with | "1" :: rest => some (true, rest) | "0" :: rest => some (false, rest) | _ => none

@[noinline] private def writeClientShell (outDir : FilePath) (prod : Bool) (hasStylesCss : Bool := false) (stylesheets : List String := []) (sseUrl : String := "") : IO Unit := do
  for f in ["qed_rt.mjs", "qed_dom.mjs", "qed_host.mjs"] ++ (if prod then [] else ["qed_dev.mjs"]) do
    discard <| writeIfChanged (outDir / f) (← IO.FS.readFile (← runtimeFile f))
  if prod then removeIfExists (outDir / "qed_dev.mjs")
  discard <| writeIfChanged (outDir / "index.html") (indexHtml (dev := !prod) hasStylesCss stylesheets (sseUrl := sseUrl))

private def isHashedManagedAsset (name : String) : Bool :=
  let isMap := name.endsWith ".mjs.map"; let base := if isMap then (name.dropEnd 4).toString else name
  let parts := base.splitOn "."; let stem := parts.headD ""
  parts.length == 3 && ["app", "qed_rt", "qed_dom", "qed_host", "styles"].contains stem && (!isMap || stem != "styles") && Qed.Server.Http.isContentHashedAsset base

private def hashAsset (outDir : FilePath) (stem : String) (rewrites : List (String × String) := []) : IO String := do
  let (orig, origMap) := (outDir / s!"{stem}.mjs", outDir / s!"{stem}.mjs.map")
  let rewritten := rewrites.foldl (fun acc (o, n) => (acc.replace s!"'{o}'" s!"'{n}'").replace s!"\"{o}\"" s!"\"{n}\"") (← IO.FS.readFile orig)
  let hashed := s!"{stem}.{shortContentHash rewritten.toUTF8}.mjs"; let hasMap ← origMap.pathExists
  IO.FS.writeFile (outDir / hashed) (if hasMap then rewritten.replace s!"//# sourceMappingURL={stem}.mjs.map" s!"//# sourceMappingURL={hashed}.map" else rewritten)
  removeIfExists orig
  if hasMap then IO.FS.writeFile (outDir / s!"{hashed}.map") ((← IO.FS.readFile origMap).replace s!"\"file\":\"{stem}.mjs\"" s!"\"file\":\"{hashed}\""); removeIfExists origMap
  return hashed

@[noinline] private def finalizeProdAssets (outDir : FilePath) (hasStylesCss : Bool) (stylesheets : List String) : IO Unit := do
  if ← outDir.pathExists then (← outDir.readDir).forM fun e => if isHashedManagedAsset e.fileName then removeIfExists e.path else pure ()
  let rtFile ← hashAsset outDir "qed_rt"
  let domFile ← hashAsset outDir "qed_dom" [("./qed_rt.mjs", s!"./{rtFile}")]
  let appFile ← hashAsset outDir "app" [("./qed_rt.mjs", s!"./{rtFile}")]
  let hostFile ← hashAsset outDir "qed_host" [("./app.mjs", s!"./{appFile}"), ("./qed_rt.mjs", s!"./{rtFile}"), ("./qed_dom.mjs", s!"./{domFile}")]
  let (stylesHref, stylesField) ← if ← andB hasStylesCss (outDir / "styles.css").pathExists then do
      let cssRaw ← IO.FS.readBinFile (outDir / "styles.css"); let cssFile := s!"styles.{shortContentHash cssRaw}.css"
      IO.FS.writeBinFile (outDir / cssFile) cssRaw; removeIfExists (outDir / "styles.css"); pure (s!"/{cssFile}", [("styles", Qed.Json.str s!"/{cssFile}")])
    else pure ("/styles.css", [])
  IO.FS.writeFile (outDir / "index.html") (indexHtml (dev := false) hasStylesCss stylesheets (hostScript := s!"/{hostFile}") (stylesHref := stylesHref))
  IO.FS.writeFile (outDir / "qed_manifest.json") <|
    Qed.Json.render (.obj ([("host", .str s!"/{hostFile}"), ("app", .str s!"/{appFile}"), ("rt", .str s!"/{rtFile}"), ("dom", .str s!"/{domFile}")] ++ stylesField)) ++ "\n"

private def resolveServeCmd (dir : FilePath) (port : String) (dev : Bool) : IO (String × Array String × Bool) := do
  let devArg := if dev then #["--dev"] else #[]
  if ← (dir / "server").pathExists then return ((dir / "server").toString, #[dir.toString, port] ++ devArg, true)
  return ((← IO.appPath).toString, #["serve", dir.toString, port] ++ devArg, false)

initialize fullstackLinkCache : IO.Ref (Option (Array String × Array String)) ← IO.mkRef none

private def serverLocalAndTargets (mod : String) : IO (Array String × Array String × Array String) := do
  let (rtMods, metaMods) ← collectLocalModulesLoop true mod [mod] #[] #[]
  return (rtMods, metaMods, (rtMods.map (s!"+{·}:c.o")) ++ #["qed/QedServer:static", "qed/QedRuntime:static", "qed/libqed_server"])

private def findMetaInitSyms (rtMods metaMods : Array String) : IO (Array String) := do
  if metaMods.isEmpty then return #[]
  let suffixes := metaMods.map fun m => "_" ++ (m.replace "_" "__" |>.replace "." "_") ++ "(uint8_t builtin);"
  rtMods.foldlM (init := #[]) fun acc rm => do
    let cPath : FilePath := ".lake" / "build" / "ir" / ((rm.replace "." "/") ++ ".c")
    if !(← cPath.pathExists) then return acc
    return ((← IO.FS.readFile cPath).splitOn "\n").foldl (init := acc) fun a line =>
      if line.startsWith "lean_object* initialize_" && suffixes.any (line.endsWith ·) then
        let sym := ((line.drop 13).toString.splitOn "(").headD ""; if !sym.isEmpty && !a.contains sym then a.push sym else a
      else a

private def staticLibPaths : List (String × FilePath) :=
  [("qed/QedServer:static", ".lake" / "build" / "lib" / "libqed_QedServer.a"), ("qed/QedRuntime:static", ".lake" / "build" / "lib" / "libqed_QedRuntime.a"), ("qed/libqed_server", ".lake" / "build" / "lib" / "libqed_server.a")]
private def qedRuntimeInitMods : List String := splitWords "Qed.Diff Qed.Notation Qed.Schema.Codec Qed.Resource Qed.Speculative.Core Qed.Socket Qed.Ssr Qed.Style.Contrast Qed.Auth.Core Qed.Server.Db.Runtime Qed.Server.ExternalCore Qed.Server.Eval Qed.Cloud.Gcp"
private def linuxInitWrapsBase : List (String × String) := [("initialize_Std_Data_HashMap", "runtime_initialize_Std_Data_HashMap_Basic"), ("initialize_Std_Data_HashSet", "runtime_initialize_Std_Data_HashMap_Basic"), ("initialize_Std_Data_HashMap_Basic", "runtime_initialize_Std_Data_HashMap_Basic"), ("initialize_Std_Sync_Mutex", "runtime_initialize_Std_Sync_Mutex"), ("initialize_Std_Sync_SharedMutex", "runtime_initialize_Std_Sync_SharedMutex")]
private def lean436DeadInitSubs : List String := splitWords "Tactics TacticsExtra ByCases RCases WFTactics MetaTypes Meta NotationExtra SimpLemmas PropLemmas Conv Simproc CbvSimproc SizeOfLemmas BinderPredicates Ext Omega MacroTrace Grind GrindInstances Sym Try BinderNameHint MethodSpecsSimp LawfulBEqTactics Data_Array_Lemmas Data_ByteArray_Lemmas Data_List_Lemmas Data_BitVec_Lemmas Data_String_Lemmas Data_Option_Lemmas Data_Fin_Lemmas Data_Char_Lemmas Data_Int_Lemmas Data_Order_Lemmas Data_Nat_Bitwise_Lemmas Data_Nat_Internal_Linear Data_Nat_Simproc Data_Int_Linear Data_Float_Model_Float Data_Float_Model_Float32"
private def linuxWrapSyms (trimInit436 : Bool) : List String := ("initialize_Init" :: linuxInitWrapsBase.map Prod.fst) ++ if trimInit436 then lean436DeadInitSubs.map ("runtime_initialize_Init_" ++ ·) else []

@[noinline] private def qedRuntimeInitCSrc (metaInitSyms : Array String := #[]) (prod trimInit436 : Bool := false) : String :=
  let callLine (s : String) := s!"  res = {s}(builtin); if (lean_io_result_is_error(res)) return res; lean_dec_ref(res);"
  let syms := qedRuntimeInitMods.map fun m => "initialize_qed_" ++ m.replace "." "_"
  let decls := "\n".intercalate (syms.map fun s => s!"lean_object* {s}(uint8_t builtin);")
  let metaStubs := "\n".intercalate (metaInitSyms.toList.map fun s => s!"LEAN_EXPORT lean_object* {s}(uint8_t b) \{ (void)b; return lean_io_result_mk_ok(lean_box(0)); }")
  let linuxTrim := if System.Platform.isOSX then "" else
    let baseWraps := "\n".intercalate (linuxInitWrapsBase.map fun (o, t) => s!"lean_object* {t}(uint8_t b);\nLEAN_EXPORT lean_object* __wrap_{o}(uint8_t b) \{ return {t}(b); }")
    let deadWraps := if !trimInit436 then "" else
      "\nstatic lean_object* _qed_noop_init(uint8_t b) { (void)b; return lean_io_result_mk_ok(lean_box(0)); }\n" ++
      "\n".intercalate (lean436DeadInitSubs.map fun m => s!"LEAN_EXPORT lean_object* __wrap_runtime_initialize_Init_{m}(uint8_t b) \{ return _qed_noop_init(b); }")
    let demangle := if prod then "\nLEAN_EXPORT char* __cxa_demangle(const char* m, char* b, size_t* l, int* s) { (void)m;(void)b;(void)l; if (s) *s = -2; return (char*)0; }" else ""
    s!"lean_object* runtime_initialize_Init(uint8_t b);\nLEAN_EXPORT lean_object* __wrap_initialize_Init(uint8_t b) \{ return runtime_initialize_Init(b); }\n{baseWraps}{deadWraps}{demangle}\n"
  "#include <lean/lean.h>\n#ifdef __cplusplus\nextern \"C\" {\n#endif\nvoid lean_initialize_runtime_module(void);\nlean_object* initialize_Init(uint8_t builtin);\n" ++
  decls ++ "\nLEAN_EXPORT void lean_initialize(void) { lean_initialize_runtime_module(); }\nLEAN_EXPORT void initialize_cadical(void) {}\n" ++
  "LEAN_EXPORT void initialize_libuv(void) {}\nLEAN_EXPORT char** lean_setup_args(int argc, char** argv) { (void)argc; return argv; }\nLEAN_EXPORT lean_object* lean_libuv_version(void) { return lean_box(0); }\n" ++
  linuxTrim ++ (if metaStubs.isEmpty then "" else metaStubs ++ "\n") ++
  "static bool _G_qed_rt_initialized = false;\nLEAN_EXPORT lean_object* initialize_qed_Qed(uint8_t builtin) {\n  lean_object* res; if (_G_qed_rt_initialized) return lean_io_result_mk_ok(lean_box(0)); _G_qed_rt_initialized = true;\n  lean_initialize(); res = initialize_Init(builtin); if (lean_io_result_is_error(res)) return res; lean_dec_ref(res);\n" ++
  "\n".intercalate (syms.map callLine) ++ "\n  return lean_io_result_mk_ok(lean_box(0));\n}\n#ifdef __cplusplus\n}\n#endif\n"

private def resolveDirectLinkInputs (cObjTargets : Array String) : IO (Option (Array String)) :=
  cObjTargets.foldlM (init := some #[]) fun acc? t => do
    let some out := acc? | return none
    let p? : Option FilePath ← match staticLibPaths.lookup t with
      | some p => pure (some p)
      | none =>
          if t.startsWith "+" && t.endsWith ":c.o" then do
            let b := (FilePath.mk ".lake" / "build" / "ir" / (((t.drop 1).dropEnd 4).toString.replace "." "/")).toString
            let exp := FilePath.mk (b ++ ".c.o.export")
            pure (some (if ← exp.pathExists then exp else FilePath.mk (b ++ ".c.o")))
          else pure none
    match p? with
    | some p => if ← p.pathExists then return some (out.push p.toString) else return none
    | none => return none

@[noinline] private def resolveLinkMeta (genDir : FilePath) (cObjTargets : Array String) (inRepo : Bool) : IO (Option (Array String)) := do
  let allExist (ps : Array String) : IO Bool := ps.allM fun p => (FilePath.mk p).pathExists
  if let some (ct, ci) ← fullstackLinkCache.get then if ← andB (ct == cObjTargets) (allExist ci) then return some ci
  if inRepo then if let some direct ← resolveDirectLinkInputs cObjTargets then fullstackLinkCache.set (some (cObjTargets, direct)); return some direct
  let (cacheKey, metaFile) := (" ".intercalate cObjTargets.toList, genDir / "link_meta.txt")
  let lakeDep ← if ← (FilePath.mk "lakefile.lean").pathExists then pure #[FilePath.mk "lakefile.lean"]
    else if ← (FilePath.mk "lakefile.toml").pathExists then pure #[FilePath.mk "lakefile.toml"] else pure #[]
  if ← isUpToDate metaFile lakeDep then
    if let k :: rest := nonEmptyLines (← IO.FS.readFile metaFile) then
      if ← andB (k == cacheKey && !rest.isEmpty) (allExist rest.toArray) then fullstackLinkCache.set (some (cObjTargets, rest.toArray)); return some rest.toArray
  let some linkInputs ← lakeQueryPaths cObjTargets | return none
  fullstackLinkCache.set (some (cObjTargets, linkInputs)); IO.FS.createDirAll genDir
  IO.FS.writeFile metaFile ("\n".intercalate (cacheKey :: linkInputs.toList) ++ "\n"); return some linkInputs

private def guessAssetMime (name : String) : Option String :=
  #[(".mjs", "text/javascript; charset=utf-8"), (".js", "text/javascript; charset=utf-8"), (".css", "text/css; charset=utf-8"),
    (".html", "text/html; charset=utf-8"), (".map", "application/json; charset=utf-8")].findSome? fun (e, m) => if name.endsWith e then some m else none

private partial def scanAssetsRec (outPrefix : String) (curDir : FilePath) (relPrefix : String) (acc : Array Qed.Deploy.DeployAssetManifest) : ExceptT String IO (Array Qed.Deploy.DeployAssetManifest) := do
  let checkReal (p : FilePath) (err : String) : ExceptT String IO FilePath := do let r ← IO.FS.realPath p; if !r.toString.startsWith outPrefix then throw err else pure r
  (← curDir.readDir).foldlM (init := acc) fun out entry => do
    let name := entry.fileName; let relPath := if relPrefix.isEmpty then name else s!"{relPrefix}/{name}"; let smd ← entry.path.symlinkMetadata
    match smd.type with
    | .symlink => if ← orB (guessAssetMime name).isSome (try entry.path.isDir catch _ => pure false : IO Bool) then throw s!"asset `{relPath}` is a symlink (rejected)" else return out
    | .dir => scanAssetsRec outPrefix (← checkReal entry.path s!"asset directory `{relPath}` resolves outside build dir") relPath out
    | .file => match guessAssetMime name with
        | none => return out
        | some mime =>
            discard <| checkReal entry.path s!"asset `{relPath}` resolves outside build dir (symlink escape rejected)"
            let path := "/" ++ relPath; if !Qed.Deploy.isValidAssetPath path then throw s!"deploy manifest: invalid asset path `{path}`"
            return out.push { path, mime, bytes := smd.byteSize.toNat }
    | _ => return out

@[noinline] private def patchDeployManifestAssets (outDir deployBasePath : FilePath) : IO Bool := do
  let act : ExceptT String IO Unit := do
    let .ok (.obj fields) := Qed.Json.parse (← IO.FS.readFile deployBasePath).cliTrim | throw s!"invalid base deploy manifest `{deployBasePath}`"
    let rd ← IO.FS.realPath outDir; let assets := ((← scanAssetsRec (dirPrefix rd) rd "" #[]).qsort (·.path < ·.path)).toList
    let aJson : Qed.Json := .arr (assets.map fun a => .obj [("path", .str a.path), ("mime", .str a.mime), ("bytes", Qed.toJson a.bytes)])
    IO.FS.writeFile (outDir / "qed_deploy.json") (Qed.Json.render (.obj (fields.map fun (k, v) => if k == "assets" then ("assets", aJson) else (k, v))) ++ "\n")
  match ← act.run with | .ok () => return true | .error e => IO.eprintln (red e); return false

private inductive BuildStatus where | ok | verifyFailed | buildFailed | manifestFailed

private def classifyQedjsError (out : String) : BuildStatus :=
  if ["kernel gate:", "rls gate:", "module provenance gate:"].any (out.contains ·) then .verifyFailed
  else if ["deploy manifest:", "unknown `deploy` target", "multiple `deploy` blocks"].any (out.contains ·) then .manifestFailed else .buildFailed

@[noinline] private def buildClientPhase (q : QedjsEnv) (mod : String) (clientAppExpr? cssAppExpr? : Option String)
    (fwRoot outDir genDir rtPath modOlean : FilePath) (prod wantMap sameClient emitDeploy : Bool)
    (verifyTarget? : Option (Array String × Bool)) : IO (Except BuildStatus (Bool × List String)) := do
  let drvOlean := fwRoot / ".lake" / "build" / "lib" / "lean" / "Qed" / "Driver.olean"
  let jsDeps := #[q.bin, rtPath, modOlean] ++ (if ← andB clientAppExpr?.isSome drvOlean.pathExists then #[drvOlean] else #[])
  let (appMjs, appMap, cssPath, cssMetaPath, deployBasePath) := (outDir / "app.mjs", outDir / "app.mjs.map", outDir / "styles.css", genDir / "css_meta.txt", genDir / "deploy_base.json")
  let deployCached ← if !emitDeploy then pure true else isUpToDate deployBasePath jsDeps
  let cached? ← if ← andB (sameClient && !prod && deployCached) (do andB (← orB (!wantMap) appMap.pathExists) (isUpToDate appMjs jsDeps)) then do
      if cssAppExpr?.isNone then pure (some (false, []))
      else if !(← isUpToDate cssMetaPath jsDeps) then pure none
      else match ← loadCssMeta cssMetaPath with
        | some (hc, shs) => if ← andB hc ((!·) <$> isUpToDate cssPath jsDeps) then pure none else copyLocalStylesheets outDir shs; pure (some (hc, shs))
        | none => pure none
    else pure none
  if let some res := cached? then
    if let some (vMods, skipFw) := verifyTarget? then
      if !(← q.run (#["--verify-env"] ++ (if skipFw then #["--skip-qed"] else #[]) ++ vMods) (quiet := true)) then return .error .verifyFailed
    return .ok res
  let vArgs := verifyTarget?.elim #[] fun (vMods, skipFw) => (if skipFw then #["--skip-qed"] else #[]) ++ #["--verify-mods", ",".intercalate vMods.toList]
  let (runArgs, modsArg, entriesArg) := clientAppExpr?.elim (#[], #[mod], driverEntries) fun e => (#["--run-app", e], #[mod, "Qed.Driver"], driverEntriesNoMain)
  let args := (if prod then #["--min"] else #[]) ++ (if wantMap then #["--sourcemap"] else #[]) ++ #["--rt", rtPath.toString] ++ runArgs ++
    (cssAppExpr?.elim #[] fun e => #["--css", cssPath.toString, e]) ++ (if emitDeploy then #["--deploy-manifest", deployBasePath.toString, mod] else #[]) ++ vArgs ++
    #[appMjs.toString] ++ modsArg ++ #["--"] ++ entriesArg
  let (ok, out) ← q.runOut args; if !ok then return .error (classifyQedjsError out)
  if cssAppExpr?.isNone then return .ok (false, [])
  let lines := nonEmptyLines out
  let shs := lines.filterMap fun t => if t.startsWith "STYLESHEET:" then let s := (t.drop 11).toString.cliTrim; if s.isEmpty then none else some s else none
  let hc := lines.contains "HAS_CSS:1"
  copyLocalStylesheets outDir shs; discard <| writeIfChanged cssMetaPath ("\n".intercalate ((if hc then "1" else "0") :: shs) ++ "\n"); return .ok (hc, shs)

@[noinline] private def buildServerPhase (q : QedjsEnv) (serverMainSrc : String) (rtLocalMods metaLocalMods cObjTargets : Array String)
    (fwRoot genDir modOlean srvBin srvTmp : FilePath) (inRepo prod sameServer : Bool) : IO (Bool × Bool) := do
  let (srvLean, srvC, rtInitC) := (genDir / "ServerMain.lean", genDir / "ServerMain.c", genDir / "QedRuntimeInit.c")
  let trimInit436 ← andB (!System.Platform.isOSX && prod) (return (← readTrimmed? "lean-toolchain").any (·.contains "v4.36."))
  let (srvChanged, rtInitChanged) := (← writeIfChanged srvLean serverMainSrc, ← writeIfChanged rtInitC (qedRuntimeInitCSrc (← findMetaInitSyms rtLocalMods metaLocalMods) prod trimInit436))
  let some linkInputs ← resolveLinkMeta genDir cObjTargets inRepo | return (false, false)
  let nativeOlean := fwRoot / ".lake" / "build" / "lib" / "lean" / "Qed" / "Server" / "Native.olean"
  let srvCDeps := #[srvLean, modOlean] ++ (if ← nativeOlean.pathExists then #[nativeOlean] else #[])
  if ← orB srvChanged ((!·) <$> isUpToDate srvC srvCDeps) then
    if (← shLean q.leanPath #["-R", genDir.toString, srvLean.toString, "-c", srvC.toString]) != 0 then return (false, false)
  if !(← orB (!sameServer || rtInitChanged) ((!·) <$> isUpToDate srvBin (#[srvC, rtInitC] ++ linkInputs.map FilePath.mk))) then return (true, false)
  let platFlags := if System.Platform.isOSX then #["-Wl,-undefined,dynamic_lookup"] else
    #["-Wl,--allow-shlib-undefined"] ++ ((linuxWrapSyms trimInit436).toArray.map (s!"-Wl,--wrap={·}")) ++ (if prod then #["-Wl,-s", "-Wl,--icf=safe"] else #[])
  let cArgs := (if prod then #["-O3", "-DNDEBUG"] else #["-O0"]) ++ #["-fno-asynchronous-unwind-tables", "-fno-unwind-tables", srvC.toString, rtInitC.toString] ++ linkInputs ++ #["-pthread"] ++ platFlags ++ #["-o", srvTmp.toString]
  let rc ← match ← resolveServerLinker with
    | some (cc, pre, post) => sh cc (pre ++ cArgs ++ post)
    | none => match ← resolveLeancBin with | some lc => sh lc cArgs | none => sh "lake" (#["env", "leanc"] ++ cArgs)
  let ok ← if rc != 0 then pure false else if prod && System.Platform.isOSX then pure ((← sh "strip" #["-x", srvTmp.toString]) == 0) else pure true
  if !ok then removeIfExists srvTmp; return (false, false) else return (true, true)

structure BuildHooks where
  startVerify? : Option (String → Array String → Bool → IO (Option (Option QedjsEnv × Array String × Bool × List (Task (Except IO.Error Bool))))) := none
  onDevReload  : IO Unit := pure ()

@[noinline] private def buildWithNativeServer (mod : String) (clientAppExpr? cssAppExpr? serverMainSrc? : Option String)
    (outDir : FilePath) (prod alreadyBuilt cObjsBuilt wantMap : Bool) (sseUrl : String)
    (emitDeploy : Bool := false) (verifyTarget? : Option (Array String × Bool) := none)
    (postTasks : List (Task (Except IO.Error Bool)) := []) (qedjs? : Option QedjsEnv := none) : IO BuildStatus := do
  let (rtLocalMods, metaLocalMods, cObjTargets) ← if serverMainSrc?.isSome then serverLocalAndTargets mod else pure (#[], #[], #[])
  let (inRepo, prebuilt, needDrv) := (← isInRepo, (← env "QED_PREBUILT") == some "1", clientAppExpr?.isSome || cssAppExpr?.isSome)
  let fwRoot ← if inRepo then pure (FilePath.mk ".") else frameworkHome
  let prebuiltOk ← andB prebuilt do
    if !(← (modOleanPath mod).pathExists) then return false
    if ← andB needDrv ((!·) <$> (fwRoot / ".lake" / "build" / "lib" / "lean" / "Qed" / "Driver.olean").pathExists) then return false
    if serverMainSrc?.isNone then return true else if inRepo then return (← resolveDirectLinkInputs cObjTargets).isSome else return false
  let (effBuilt, effCObjs) := (alreadyBuilt || prebuiltOk, cObjsBuilt || prebuiltOk)
  if !effCObjs then
    let lakeTargets := (if effBuilt || prebuilt then #[] else #[mod]) ++ (if effBuilt || !needDrv then #[] else #["Qed.Driver"]) ++
      (if inRepo && !prebuilt && !effBuilt then #["qedjs"] else #[]) ++ cObjTargets
    if !lakeTargets.isEmpty then if (← shLakeBuildFast lakeTargets) != 0 then return .buildFailed
  let some q ← qedjs?.elim (resolveQedjsEnv (needBuild := !inRepo && !prebuilt && !effBuilt)) (pure ∘ some) | return .buildFailed
  let (rtPath, genDir) := (← runtimeFile "qed_rt.mjs", FilePath.mk ".qed" / "gen" / mod); IO.FS.createDirAll genDir; IO.FS.createDirAll outDir
  let (modOlean, srvBin, srvTmp, stampPath, stampVal) := (modOleanPath mod, outDir / "server", outDir / "server.tmp", outDir / ".qed_target", s!"{mod}|{prod}|{wantMap}")
  if serverMainSrc?.isNone then removeIfExists srvBin
  if !wantMap then removeIfExists (outDir / "app.mjs.map")
  let prevStamp? ← readTrimmed? stampPath
  let sameServer := match prevStamp?.map (·.splitOn "|") with | some (pm :: pp :: _) => pm == mod && pp == toString prod | _ => false
  let tClient ← IO.asTask (buildClientPhase q mod clientAppExpr? cssAppExpr? fwRoot outDir genDir rtPath modOlean prod wantMap (prevStamp? == some stampVal) emitDeploy verifyTarget?)
  let (srvOk, linkedTmp) ← match serverMainSrc? with
    | none => pure (true, false) | some src => buildServerPhase q src rtLocalMods metaLocalMods cObjTargets fwRoot genDir modOlean srvBin srvTmp inRepo prod sameServer
  let cliRes := match ← IO.wait tClient with | .ok r => r | .error _ => .error .buildFailed
  let postOk ← waitAllOk postTasks
  let cleanup (_ : Unit) : IO Unit := do if linkedTmp then removeIfExists srvTmp; [outDir / "app.mjs", outDir / "app.mjs.map", outDir / "styles.css", genDir / "deploy_base.json"].forM removeIfExists
  if !postOk then cleanup (); return .verifyFailed
  let (hasCss, sheets) ← match cliRes with | .ok res => pure res | .error st => cleanup (); return st
  if !srvOk then cleanup (); return .buildFailed
  writeClientShell outDir prod hasCss sheets (sseUrl := sseUrl)
  if prod then finalizeProdAssets outDir hasCss sheets else removeIfExists (outDir / "qed_manifest.json")
  if emitDeploy then if !(← patchDeployManifestAssets outDir (genDir / "deploy_base.json")) then if linkedTmp then removeIfExists srvTmp; return .manifestFailed
  if linkedTmp then IO.FS.rename srvTmp srvBin
  discard <| writeIfChanged stampPath (stampVal ++ "\n"); return .ok

private def buildJsStatus (outDir : FilePath) (prod : Bool) (alreadyBuilt cObjsBuilt fastClientDev sourceMap : Bool := false)
    (sseUrl : String := "") (mod? : Option String := none) (emitDeploy : Bool := false) (verifyTarget? : Option (Array String × Bool) := none)
    (postTasks : List (Task (Except IO.Error Bool)) := []) (qedjs? : Option QedjsEnv := none) : IO BuildStatus := do
  let mod ← mod?.elim jsRoot pure
  let mkStandalone (a : String) : IO (Option String) := do
    if !prod && fastClientDev then return none
    return some s!"{"\n".intercalate ((← serverImportModules mod).toList.map (s!"import {·}"))}\nimport Qed.Server.Native\n\ndef main (args : List String) : IO UInt32 :=\n  Qed.Server.Native.runStandaloneApp {a} \"{(a.splitOn ".").headD "qed"}\" args\n"
  let (cli?, css?, srv?) ← match ← resolveAppMode mod with
    | .fullstack fs => pure (some s!"{fs}.clientApp", some s!"{fs}.clientApp", some s!"import {mod}\nimport Qed.Server.Native\n\nqedServerMain {fs}\n")
    | .component a => pure (some a, some a, ← mkStandalone a) | .ssr a => pure (none, some a, ← mkStandalone a) | .raw => pure (none, none, none)
  buildWithNativeServer mod cli? css? srv? outDir prod alreadyBuilt cObjsBuilt (!prod || sourceMap) sseUrl emitDeploy verifyTarget? postTasks qedjs?

def cmdManifest (args : List String) : IO UInt32 := do
  let mod ← jsRoot; let outPath := FilePath.mk (args.getD 0 (distDir / "qed_deploy.json").toString); let mods ← serverImportModules mod
  if (← shLakeBuildFast mods) != 0 then IO.eprintln (red "✗ build failed"); return 1
  let some q ← resolveQedjsEnv (needBuild := true) | IO.eprintln (red "✗ could not locate qedjs"); return 1
  let assetsArgs := if ← distDir.pathExists then #["--assets-dir", distDir.toString] else #[]
  let (ok, out) ← q.runOut (#["--emit-deploy-manifest", outPath.toString, mod] ++ assetsArgs ++ mods) (quiet := true)
  if !ok then IO.eprintln (red out.cliTrim); return 1 else IO.println (green s!"✓ {out.cliTrim}"); return 0

@[noinline] def cmdBuild (hooks : BuildHooks) (prod : Bool) (skipVerify : Bool := false) (sourceMap : Bool := false) (mod? : Option String := none)
    (outDir? : Option FilePath := none) : IO UInt32 := do
  let skip ← andB (!prod) (orB skipVerify ((· == some "1") <$> env "QED_SKIP_VERIFY"))
  let wantMap ← orB (!prod || sourceMap) ((· == some "1") <$> env "QED_SOURCEMAP"); let mod ← mod?.elim jsRoot pure
  let (alreadyBuilt, cObjsBuilt, verifyTarget?, postTasks, q?) ← if skip then pure (false, false, none, [], none) else do
    let some startVer := hooks.startVerify? | pure (false, false, none, [], none)
    let cObjs := fun () => do return (← serverLocalAndTargets mod).2.2
    let extraLakeTargets ← match ← resolveAppMode mod with
      | .raw => pure (if mod?.isSome then #[mod] else #[]) | .ssr _ => pure ((if mod?.isSome then #[mod] else #[]) ++ (← cObjs ()))
      | _ => pure ((if mod?.isSome then #[mod] else #[]) ++ #["Qed.Driver"] ++ (← cObjs ()))
    let some (q?, vMods, skipFw, post) ← startVer mod extraLakeTargets prod | do IO.eprintln (red "✗ verification failed"); return 1
    pure (true, !extraLakeTargets.isEmpty, some (vMods, skipFw), post, q?)
  let outOverride ← if prod then pure none else env "QED_OUT_DIR"
  let outDir := outDir?.getD (outOverride.elim (if prod then distDir else devDir) FilePath.mk)
  if outOverride.isNone then step s!"compiling Lean → {outDir}/"
  match ← buildJsStatus outDir prod alreadyBuilt cObjsBuilt false wantMap "" (some mod) true verifyTarget? postTasks q? with
  | .verifyFailed => IO.eprintln (red "✗ verification failed"); return 1
  | .buildFailed => IO.eprintln (red "✗ build failed"); return 1
  | .manifestFailed => IO.eprintln (red "✗ deploy manifest validation failed"); return 1
  | .ok =>
      if outOverride.isNone then
        let bundlePaths ← if ← (outDir / "app.mjs").pathExists then pure (["app.mjs", "qed_rt.mjs", "qed_dom.mjs", "qed_host.mjs"].map (outDir / FilePath.mk ·))
          else if !(← outDir.pathExists) then pure []
          else pure ((← outDir.readDir).toList.filterMap fun e => if isHashedManagedAsset e.fileName && e.fileName.endsWith ".mjs" then some e.path else none)
        let rawBytes ← bundlePaths.foldlM (init := ByteArray.empty) fun acc p => return acc ++ (← IO.FS.readBinFile p)
        let sz ← if bundlePaths.isEmpty then pure 0 else (·.size) <$> Qed.Server.Prim.gzipCompress rawBytes
        IO.println (green s!"✓ build complete → {outDir}{if ← (outDir / "server").pathExists then s!" + native binary {outDir}/server" else ""}, {sz} bytes gzipped to the client")
      return 0

def cmdServe (args : List String) : IO UInt32 := do
  let posArgs := args.filter (· != "--dev")
  Qed.Server.Native.runStaticDir (posArgs.getD 0 distDir.toString) (parsePort (posArgs.getD 1 ((← env "PORT").getD devPort))) (args.contains "--dev")
def cmdStart : IO UInt32 := do
  unless ← [distDir / "index.html", distDir / "server", distDir / "app.mjs"].anyM (·.pathExists) do IO.eprintln (red "no production build found, run `qed build` first"); return 1
  let (cmd, args, _) ← resolveServeCmd distDir ((← env "PORT").getD devPort) false; sh cmd args

private def spawnDevChild (port : String) (extraEnv : Array (String × Option String) := #[]) : IO (IO.Process.Child ⟨.null, .null, .inherit⟩ × Bool) := do
  let (cmd, args, isNative) ← resolveServeCmd devDir port true
  let child ← IO.Process.spawn { cmd, args, env := extraEnv, stdin := .null, stdout := .null, stderr := .inherit }
  return (child, isNative)
private def waitHealthyLoop (port : UInt16) (deadline : Nat) : Nat → IO Unit
  | 0 => pure ()
  | fuel + 1 => do match ← Qed.Server.Native.execHttpCall "GET" s!"http://127.0.0.1:{port}/_qed/health" #[] ByteArray.empty false with
      | .ok (200, _, _) => return | _ => if (← IO.monoMsNow) >= deadline then return else IO.sleep 25; waitHealthyLoop port deadline fuel
private def waitHealthy (port : UInt16) : IO Unit := do waitHealthyLoop port ((← IO.monoMsNow) + 3000) 120
private def devSkipDirs : List String := [".lake", ".qed", "dist", ".git", "toolchains", "target", "scratch", "node_modules"]
private def scanDevMtimes (qh : FilePath) : IO (Int × Int × Int) := do
  let newest (dir : FilePath) (ext : String) (sk : List String) : IO Int := do (← collect dir ext sk).foldlM (init := 0) fun best p => return max best ((← mtimeNs p).getD 0)
  return (← newest "." "lean" devSkipDirs, ← newest "." "css" devSkipDirs, ← newest (qh / "runtime") "mjs" [])
private def publishDevStatus (outDir : FilePath) (sse? : Option Watch.DevSseServer) (status : String) (kind : String := "hmr") (errText : String := "") (durationMs : Nat := 0) (bumpId : Bool := true) : IO Unit := do
  let json ← writeDevStatusJson outDir status kind errText durationMs bumpId ((sse?.map (·.url)).getD "")
  if let some srv := sse? then srv.publish json

private structure DevWatchState where
  watcher? : Option Watch.FileWatcher
  (leanMt cssMt rtMt : Int)
  curServer : IO.Process.Child ⟨.null, .null, .inherit⟩
  isNative : Bool

@[noinline] private partial def devWatchLoop (hooks : BuildHooks) (qh : FilePath) (port sseUrl : String) (portNum : UInt16)
    (sse? : Option Watch.DevSseServer) (devEnv : Array (String × Option String)) (st : DevWatchState) : IO UInt32 := do
  let (st, leanChg, cssChg, rtChg) ← match st.watcher? with
    | some w => let ev ← w.wait 1000; if ev.error then w.close; pure ({ st with watcher? := none }, false, false, false) else pure (st, ev.lean, ev.css, ev.runtime)
    | none => do
        IO.sleep 120; let (cL, cC, cR) ← scanDevMtimes qh
        if cL > st.leanMt then pure ({ st with leanMt := cL }, true, false, false) else if cC > st.cssMt then pure ({ st with cssMt := cC }, false, true, false)
        else if cR > st.rtMt then pure ({ st with rtMt := cR }, false, false, true) else pure (st, false, false, false)
  let tStart ← IO.monoMsNow
  let finishOk (kind msg : String) (post : IO Unit := pure ()) : IO Unit := do
    let ms := (← IO.monoMsNow) - tStart; publishDevStatus devDir sse? "ok" kind "" ms true; post; IO.println (green s!"✓ {msg}{ms}ms)")
  let cssMeta (_ : Unit) := do loadCssMeta (".qed" / "gen" / (← jsRoot) / "css_meta.txt")
  let st ← if leanChg then
      step "change detected, rebuilding"; clearLastBuildError; publishDevStatus devDir sse? "building" "hmr" "" 0 false
      let (prevApp, prevCss, prevSrv) := (← fileHash? (devDir / "app.mjs"), ← fileHash? (devDir / "styles.css"), ← mtimeNs (devDir / "server"))
      if (← buildJsStatus devDir false false false true true sseUrl) matches .ok then
        let nowNative ← (devDir / "server").pathExists
        let srvChanged ← orB (st.isNative != nowNative) (andB nowNative ((prevSrv != ·) <$> mtimeNs (devDir / "server")))
        let st ← if srvChanged then
            st.curServer.kill; discard <| st.curServer.wait; let (restarted, nat) ← spawnDevChild port devEnv; waitHealthy portNum
            pure { st with curServer := restarted, isNative := nat }
          else pure st
        let isCss ← andB (!srvChanged) (do if prevApp == (← fileHash? (devDir / "app.mjs")) then pure (prevCss != (← fileHash? (devDir / "styles.css"))) else pure false)
        finishOk (if isCss then "css" else "hmr") s!"reloaded ({if isCss then "css" else "hmr"}, " hooks.onDevReload; pure st
      else publishDevStatus devDir sse? "error" "hmr" (← getLastBuildError) ((← IO.monoMsNow) - tStart) false; IO.eprintln (red "✗ build failed, fix and save again"); pure st
    else if cssChg then do
      if let some (_, sheets) ← cssMeta () then copyLocalStylesheets devDir sheets
      finishOk "css" "styles updated ("; pure st
    else if rtChg then do
      step "runtime change detected, reloading"; let (hasCss, sheets) := (← cssMeta ()).getD (false, [])
      writeClientShell devDir false hasCss sheets sseUrl; finishOk "full" "reloaded runtime ("; pure st
    else pure st
  devWatchLoop hooks qh port sseUrl portNum sse? devEnv st

@[noinline] def cmdDev (hooks : BuildHooks) : IO UInt32 := do
  IO.FS.createDirAll devDir; let qh ← frameworkHome
  let sse? := (← Watch.DevSseServer.start (parsePort ((← env "QED_DEV_SSE_PORT").getD "0") 0)).toOption
  let sseUrl := (sse?.map (·.url)).getD ""; let initWatcher? := (← Watch.FileWatcher.open "." (qh / "runtime").toString devSkipDirs.toArray).toOption
  let (initLeanMt, initCssMt, initRtMt) ← if initWatcher?.isSome then pure (0, 0, 0) else scanDevMtimes qh
  let t0 ← IO.monoMsNow; step "initial build"; clearLastBuildError
  let initOk := (← buildJsStatus devDir false false false true true sseUrl none true) matches .ok
  let elapsed := (← IO.monoMsNow) - t0
  let (devEnv, devAuthNote) ← if initOk then
      let hasAuth ← match ← readTrimmed? (devDir / "qed_deploy.json") with
        | some raw => pure (match Qed.Json.parse raw with | .ok j => (j.get? "auth").any (fun | .obj _ => true | _ => false) | _ => false) | none => pure false
      let auth ← if ← andB hasAuth ((·.isNone) <$> env "QED_AUTH_ISSUER") then
          let ap ← Qed.Server.Prim.freePort
          discard <| IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["dev-auth", toString ap.toNat], stdin := .null, stdout := .null, stderr := .inherit }
          waitHealthy ap; let u := s!"http://127.0.0.1:{ap.toNat}"; pure (#[("QED_AUTH_ISSUER", some u)], s!" + dev-auth ({u})")
        else pure (#[], "")
      publishDevStatus devDir sse? "ok" "hmr" "" elapsed true; pure auth
    else publishDevStatus devDir sse? "error" "hmr" (← getLastBuildError) elapsed true; IO.eprintln (red "initial build failed, fix the error and save; dev will rebuild"); pure (#[], "")
  let port := (← env "PORT").getD devPort; let (initServer, initNative) ← spawnDevChild port devEnv
  let st : DevWatchState := { watcher? := initWatcher?, leanMt := initLeanMt, cssMt := initCssMt, rtMt := initRtMt, curServer := initServer, isNative := initNative }
  waitHealthy (parsePort port)
  let watchTag := match st.watcher?, sse? with | some _, some _ => "OS watch + SSE push" | some _, none => "OS watch" | none, some _ => "SSE push" | none, none => "watching"
  IO.println (green s!"\nqed dev → http://localhost:{port}{if st.isNative then "   (Native + SSR + HMR)" else "   (HMR)"}{devAuthNote}   ({watchTag}; Ctrl-C to stop)\n")
  devWatchLoop hooks qh port sseUrl (parsePort port) sse? devEnv st

end Qed.Cli
