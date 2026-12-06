module
prelude
public import Cli.Common
public import Cli.Setup
public import Cli.Watch
import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic
import Qed.Deploy
import Qed.Cloud.Protocol
import Qed.Server.Native
import Init.Data.Nat.Fold

public section
open System (FilePath)

namespace Qed.Cli

def indexHtml (dev : Bool) (hasStylesCss : Bool := false) (stylesheets : List String := [])
    (hostScript : String := "/qed_host.mjs") (stylesHref : String := "/styles.css") (sseUrl : String := "") : String :=
  "<!doctype html>\n<html lang=\"en\">\n<head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width, initial-scale=1\"><meta name=\"color-scheme\" content=\"light dark\"><title>qed</title>" ++
  (if dev && !sseUrl.isEmpty then s!"<meta name=\"qed-dev-sse\" content=\"{Qed.escapeHtml sseUrl}\">" else "") ++
  Qed.renderStylesheetLinks stylesheets ++
  (if hasStylesCss then s!"<link rel=\"stylesheet\" data-qed-styles href=\"{Qed.escapeHtml stylesHref}\">" else "") ++
  s!"</head>\n<body><div id=\"app\">loading…</div>\n{if dev then "<script type=\"module\" src=\"/qed_dev.mjs\"></script>\n" else ""}<script type=\"module\" src=\"{Qed.escapeHtml hostScript}\"></script>\n</body>\n</html>\n"

private def isFrameworkOrStdRoot (m : String) : Bool := ["Init", "Std", "Lean", "Lake", "Qed", "QedElab", "Js", "Cli"].contains ((m.splitOn ".").headD m)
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
      else
        let rec stripMods : List String → Bool → List String × Bool
          | "noncomputable" :: r, m | "protected" :: r, m | "public" :: r, m | "scoped" :: r, m => stripMods r m
          | "meta" :: r, _ => stripMods r true
          | xs, m => (xs, m)
        match stripMods rest false with
        | ("private" :: _, _) | ("import" :: _, _) | ([], _) => (hm, hr)
        | (_, true) => (true, hr)
        | (k :: _, false) => (hm || metaKws.contains k, hr || runtimeKws.contains k)
  hm && !hr

private def readLocalImports (modName : String) : IO (List String × Bool × Bool) := do
  let path ← resolveModLeanPath modName; if !(← path.pathExists) then return ([], false, false)
  let src ← IO.FS.readFile path; let imps := parseLeanImports src
  return (imps.toList.filter fun d => d != "Qed.Driver" && d != "Qed.Dom" && !isFrameworkOrStdRoot d,
    imps.any fun d => d == "Qed.Driver" || d == "Qed.Dom", isCompileTimeOnlyLocalMod src)

private partial def collectLocalModulesLoop (skipDriver : Bool) (rootMod : String) : List String → Array String → Array String → IO (Array String × Array String)
  | [], vis, metaOnly => return (vis, metaOnly)
  | m :: rest, vis, metaOnly => do
      let mp ← resolveModLeanPath m
      if ← orB (vis.contains m || metaOnly.contains m || isFrameworkOrStdRoot m) ((!·) <$> mp.pathExists) then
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

private def resolveServeCmd (binDir staticDir : FilePath) (port : String) (dev : Bool) : IO (String × Array String × Bool) := do
  let devArg := if dev then #["--dev"] else #[]
  if ← (binDir / "server").pathExists then return ((binDir / "server").toString, #[staticDir.toString, port] ++ devArg, true)
  return ((← IO.appPath).toString, #["serve", staticDir.toString, port] ++ devArg, false)

initialize fullstackLinkCache : IO.Ref (Option (Array String × Array String)) ← IO.mkRef none

private def serverLocalAndTargets (mod : String) : IO (Array String × Array String × Array String) := do
  let (rtMods, metaMods) ← collectLocalModulesLoop true mod [mod] #[] #[]
  return (rtMods, metaMods, (rtMods.map (s!"+{·}:c.o")) ++ #["qed/QedServer:static", "qed/QedRuntime:static", "qed/libqed_server"])

private def readUInt (be : Bool) (w : Nat) (b : ByteArray) (o : Nat) : Nat :=
  w.fold (init := 0) fun k _ acc =>
    if be then (acc <<< 8) ||| (b.get! (o + k)).toNat
    else acc ||| ((b.get! (o + k)).toNat <<< (8 * k))
private def asciiSlice (b : ByteArray) (s e : Nat) : String := (String.fromUTF8? (b.extract s e)).getD ""

private partial def readExactBytesLoop (h : IO.FS.Handle) (want : Nat) (acc : ByteArray) : IO ByteArray := do
  if acc.size >= want then return acc
  let chunk ← h.read (want - acc.size).toUSize
  if chunk.size == 0 then return acc else readExactBytesLoop h want (acc ++ chunk)

private partial def scanZeroByte (b : ByteArray) (stop i : Nat) : Nat :=
  if i < stop && b.get! i != 0 then scanZeroByte b stop (i + 1) else i

private partial def parseNullStringsLoop (b : ByteArray) (stop : Nat) (stripUnder : Bool) (i : Nat) (acc : Std.HashSet String) : Std.HashSet String :=
  if i >= stop then acc
  else
    let j := scanZeroByte b stop i
    let acc' := if j > i then
        let s := asciiSlice b i j
        acc.insert (if stripUnder && s.startsWith "_" then (s.drop 1).toString else s)
      else acc
    parseNullStringsLoop b stop stripUnder (j + 1) acc'

private def parseArSymtab? (hdr body : ByteArray) (acc : Std.HashSet String) : Option (Std.HashSet String) := do
  let rawName := (asciiSlice hdr 8 24).cliTrim
  let (name, off) := if rawName.startsWith "#1/" then
      let extLen := (rawName.drop 3).toString.cliTrim.toNat?.getD 0
      if extLen > body.size then ("", 0) else ((asciiSlice body 0 extLen).replace "\x00" "" |>.cliTrim, extLen)
    else (rawName, 0)
  let parseGnu (w : Nat) :=
    if off + w > body.size then none else
      let strOff := off + w + w * readUInt true w body off
      if strOff > body.size then none else some (parseNullStringsLoop body body.size false strOff acc)
  let parseBsd (w : Nat) :=
    if off + w > body.size then none else
      let strLenOff := off + w + readUInt false w body off
      if strLenOff + w > body.size then none else
        some (parseNullStringsLoop body (min body.size (strLenOff + w + readUInt false w body strLenOff)) true (strLenOff + w) acc)
  if name == "/" then parseGnu 4
  else if name == "/SYM64/" then parseGnu 8
  else if name == "__.SYMDEF" || name == "__.SYMDEF SORTED" then parseBsd 4
  else if name == "__.SYMDEF_64" || name == "__.SYMDEF_64 SORTED" then parseBsd 8
  else none

private def readOneArchiveSyms (path : FilePath) (acc : Std.HashSet String) : IO (Std.HashSet String) := do
  if !(← path.pathExists) then return acc
  let parsed? : Option (Std.HashSet String) ← try
      let h ← IO.FS.Handle.mk path .read
      let hdr ← readExactBytesLoop h 68 ByteArray.empty
      if hdr.size < 68 || asciiSlice hdr 0 8 != "!<arch>\n" || asciiSlice hdr 66 68 != "`\n" then pure none
      else match (asciiSlice hdr 56 66).cliTrim.toNat? with
        | none => pure none
        | some sz =>
            let body ← readExactBytesLoop h sz ByteArray.empty
            pure (if body.size < sz then none else parseArSymtab? hdr body acc)
    catch _ => pure none
  if let some s := parsed? then return s
  let (code, out) ← shOut "nm" #["-g", "--defined-only", path.toString]
  if code != 0 then return acc
  return (out.splitOn "\n").foldl (init := acc) fun s line =>
    match (line.splitOn " ").filter (!·.isEmpty) with
    | [_, _, sym] => s.insert (if System.Platform.isOSX && sym.startsWith "_" then (sym.drop 1).toString else sym)
    | _ => s

initialize archiveSymsCache : IO.Ref (Option (Array (String × Int × UInt64) × Std.HashSet String)) ← IO.mkRef none

@[noinline] def readArchiveDefinedSyms (paths : Array FilePath) : IO (Std.HashSet String) := do
  let stamps ← paths.mapM fun p => do let (mt, sz) := (← fileStamp p).getD (0, 0); return (p.toString, mt, sz)
  if let some (prev, syms) ← archiveSymsCache.get then if prev == stamps then return syms
  let syms ← paths.foldlM (init := {}) fun acc p => readOneArchiveSyms p acc
  archiveSymsCache.set (some (stamps, syms)); return syms

private def isCIdStart (b : UInt8) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95
private def isCIdCont (b : UInt8) : Bool := isCIdStart b || (48 ≤ b && b ≤ 57)

private partial def skipCStrLit (b : ByteArray) (n i : Nat) (esc : Bool := false) : Nat :=
  if i >= n then n
  else
    let c := b.get! i
    if esc then skipCStrLit b n (i + 1) false
    else if c == 92 then skipCStrLit b n (i + 1) true
    else if c == 34 then i + 1
    else skipCStrLit b n (i + 1) false

private partial def braceDeltaLoop (b : ByteArray) (n i : Nat) (d : Int) : Int :=
  if i >= n then d
  else
    let c := b.get! i
    if c == 34 then braceDeltaLoop b n (skipCStrLit b n (i + 1)) d
    else braceDeltaLoop b n (i + 1) (if c == 123 then d + 1 else if c == 125 then d - 1 else d)

private def braceDelta (line : String) : Int := let b := line.toUTF8; braceDeltaLoop b b.size 0 0

private partial def findFirstDelim (b : ByteArray) (n i : Nat) : Option Nat :=
  if i >= n then none
  else
    let c := b.get! i
    if c == 34 then findFirstDelim b n (skipCStrLit b n (i + 1))
    else if c == 40 || c == 61 || c == 59 then some i
    else findFirstDelim b n (i + 1)

private partial def skipBackWs (b : ByteArray) (i : Nat) : Nat :=
  if i > 0 && (b.get! (i - 1) == 32 || b.get! (i - 1) == 9) then skipBackWs b (i - 1) else i
private partial def scanBackCId (b : ByteArray) (i : Nat) : Nat :=
  if i > 0 && isCIdCont (b.get! (i - 1)) then scanBackCId b (i - 1) else i
private partial def scanCIdEnd (b : ByteArray) (n i : Nat) : Nat :=
  if i < n && isCIdCont (b.get! i) then scanCIdEnd b n (i + 1) else i

private def declSymName? (line : String) : Option String :=
  let b := line.toUTF8
  match findFirstDelim b b.size 0 with
  | none => none
  | some k => let e := skipBackWs b k; let s := scanBackCId b e; if s < e && isCIdStart (b.get! s) then some (asciiSlice b s e) else none

private partial def collectCIdentsLoop (b : ByteArray) (n i : Nat) (acc : Array String) : Array String :=
  if i >= n then acc
  else
    let c := b.get! i
    if c == 34 then collectCIdentsLoop b n (skipCStrLit b n (i + 1)) acc
    else if isCIdStart c then let j := scanCIdEnd b n (i + 1); collectCIdentsLoop b n j (acc.push (asciiSlice b i j))
    else collectCIdentsLoop b n (i + 1) acc

private def collectCIdents (code : String) : Array String := let b := code.toUTF8; collectCIdentsLoop b b.size 0 #[]
private partial def skipBraceBlock (lines : Array String) (i : Nat) (depth : Int) : Nat :=
  if i >= lines.size || depth <= 0 then i else skipBraceBlock lines (i + 1) (depth + braceDelta lines[i]!)
private def isSkippableCTop (t : String) : Bool :=
  t.isEmpty || t.startsWith "//" || t.startsWith "#" || t.startsWith "}" || t.startsWith "extern \"C\""
private def isInitFnSym (sym : String) : Bool :=
  sym.startsWith "initialize_" || sym.startsWith "runtime_initialize_" || sym.startsWith "meta_initialize_"
private def isQedInitSym (sym : String) : Bool :=
  sym.startsWith "initialize_qed_" || sym.startsWith "runtime_initialize_qed_" || sym.startsWith "meta_initialize_qed_"
private def isInitDeclLine (l : String) : Bool :=
  l.startsWith "lean_object* initialize_" || l.startsWith "lean_object* runtime_initialize_" ||
  l.startsWith "lean_object* meta_initialize_" || l.startsWith "void lean_initialize"
private def modCPath (m : String) : FilePath := ".lake" / "build" / "ir" / ((m.replace "." "/") ++ ".c")
private def isUnlinkedCandidateSym (hasMeta : Bool) (s : String) : Bool := s.startsWith "lp_qed_" || (hasMeta && s.startsWith "lp_")

private partial def scanCSymsLoop (lines : Array String) (i : Nat)
    (extNonInit extInit localExp : Std.HashSet String) : Std.HashSet String × Std.HashSet String × Std.HashSet String :=
  if i >= lines.size then (extNonInit, extInit, localExp)
  else
    let l := lines[i]!; let t := l.cliTrim
    if isSkippableCTop t then scanCSymsLoop lines (i + 1) extNonInit extInit localExp
    else if (l.startsWith "LEAN_EXPORT " || l.startsWith "static ") && t.endsWith "{" then
      let localExp' := if l.startsWith "LEAN_EXPORT " then (declSymName? l).elim localExp localExp.insert else localExp
      scanCSymsLoop lines (skipBraceBlock lines (i + 1) (braceDelta l)) extNonInit extInit localExp'
    else if l.startsWith "LEAN_EXPORT " then
      scanCSymsLoop lines (i + 1) extNonInit extInit ((declSymName? l).elim localExp localExp.insert)
    else if l.startsWith "static " then scanCSymsLoop lines (i + 1) extNonInit extInit localExp
    else if (l.startsWith "lean_object* initialize_" || l.startsWith "lean_object* runtime_initialize_" || l.startsWith "lean_object* meta_initialize_") && t.endsWith "(uint8_t builtin);" then
      let sym := ((l.drop 13).toString.splitOn "(").headD ""
      scanCSymsLoop lines (i + 1) extNonInit (if sym.isEmpty then extInit else extInit.insert sym) localExp
    else if t.endsWith ";" && !isInitDeclLine l then
      scanCSymsLoop lines (i + 1) ((declSymName? l).elim extNonInit extNonInit.insert) extInit localExp
    else scanCSymsLoop lines (i + 1) extNonInit extInit localExp

private def scanExternalCSyms (cPaths : Array FilePath) : IO (Std.HashSet String × Std.HashSet String × Std.HashSet String) :=
  cPaths.foldlM (init := ({}, {}, {})) fun (en, ei, le) p => do
    if !(← p.pathExists) then return (en, ei, le)
    return scanCSymsLoop ((← IO.FS.readFile p).splitOn "\n").toArray 0 en ei le

private structure CFileIndex where
  extDecls   : Std.HashMap String String := {}
  localDecls : Std.HashMap String (Array (Nat × String)) := {}
  localDefs  : Std.HashMap String (Nat × String) := {}
  initStmts  : Std.HashMap String (Array String) := {}

private def CFileIndex.defines (idx : CFileIndex) (sym : String) : Bool := idx.localDecls.contains sym || idx.localDefs.contains sym

private partial def parseInitBodyLoop (bl : Array String) (j : Nat) (acc : Std.HashMap String (Array String)) : Std.HashMap String (Array String) :=
  if j >= bl.size then acc
  else
    let t := bl[j]!.cliTrim
    match t.splitOn " = _init_" with
    | [lhs, rhs] =>
        let sym := lhs.cliTrim
        if !sym.isEmpty && rhs == sym ++ "();" then
          let hasPersist := j + 1 < bl.size && bl[j + 1]!.cliTrim == s!"lean_mark_persistent({sym});"
          let stmts := if hasPersist then #[s!"  {t}", s!"  {bl[j + 1]!.cliTrim}"] else #[s!"  {t}"]
          parseInitBodyLoop bl (if hasPersist then j + 2 else j + 1) (acc.insert sym stmts)
        else parseInitBodyLoop bl (j + 1) acc
    | _ => parseInitBodyLoop bl (j + 1) acc

private partial def indexCFileLoop (lines : Array String) (i : Nat) (idx : CFileIndex) : CFileIndex :=
  if i >= lines.size then idx
  else
    let l := lines[i]!; let t := l.cliTrim
    if isSkippableCTop t then indexCFileLoop lines (i + 1) idx
    else if (l.startsWith "LEAN_EXPORT " || l.startsWith "static ") && t.endsWith "{" then
      let endIdx := skipBraceBlock lines (i + 1) (braceDelta l)
      let bodyLines := lines.extract i endIdx
      let idx' := match declSymName? l with
        | none => idx
        | some sym =>
            if isInitFnSym sym then { idx with initStmts := parseInitBodyLoop bodyLines 0 idx.initStmts }
            else { idx with localDefs := idx.localDefs.insert sym (i, "\n".intercalate bodyLines.toList ++ "\n") }
      indexCFileLoop lines endIdx idx'
    else if (l.startsWith "LEAN_EXPORT " || l.startsWith "static ") && t.endsWith ";" then
      let idx' := match declSymName? l with
        | some sym => { idx with localDecls := idx.localDecls.insert sym ((idx.localDecls.getD sym #[]).push (i, l ++ "\n")) }
        | none => idx
      indexCFileLoop lines (i + 1) idx'
    else if t.endsWith ";" && !isInitDeclLine l then
      let idx' := match declSymName? l with | some sym => { idx with extDecls := idx.extDecls.insert sym (l ++ "\n") } | none => idx
      indexCFileLoop lines (i + 1) idx'
    else indexCFileLoop lines (i + 1) idx

private def indexCFile (src : String) : CFileIndex := indexCFileLoop (src.splitOn "\n").toArray 0 {}
private def pushUniqPath (arr : Array FilePath) (p : FilePath) : Array FilePath := if arr.contains p then arr else arr.push p
private def isUpperStart (s : String) : Bool := let b := s.toUTF8; b.size > 0 && 65 ≤ b.get! 0 && b.get! 0 ≤ 90

private def hintPathsForSym (sym : String) (qedIrDir : FilePath) : IO (Array FilePath) := do
  let mut out : Array FilePath := #[]
  if sym.contains "__private_" then
    for part in (sym.splitOn "__private_").drop 1 do
      let modRaw := (part.splitOn "_0__").headD ""
      if modRaw.startsWith "Qed_" || modRaw.startsWith "QedElab_" then
        let p := qedIrDir / ((modRaw.replace "_" "/") ++ ".c")
        if ← p.pathExists then out := pushUniqPath out p
  let tail := (sym.splitOn "___at___00").getLastD sym
  let cleaned := match tail.splitOn "_0__" with | _ :: rest :: _ => rest | _ => tail
  let segs := (cleaned.splitOn "_").takeWhile isUpperStart
  if segs.head? == some "Qed" || segs.head? == some "QedElab" then
    for k in (List.range segs.length).reverse do
      let rel := "/".intercalate (segs.take (k + 1))
      let fPath := qedIrDir / (rel ++ ".c"); if ← fPath.pathExists then out := pushUniqPath out fPath
      let dPath := qedIrDir / rel
      if ← andB (← dPath.pathExists) (try dPath.isDir catch _ => pure false) then
        for e in (← dPath.readDir) do if e.path.extension == some "c" then out := pushUniqPath out e.path
  return out

private def qedInitBuiltinDecls : Array String := #[
  "lean_initialize_runtime_module", "initialize_Init", "lean_initialize", "initialize_cadical",
  "initialize_libuv", "lean_setup_args", "lean_libuv_version", "initialize_qed_Qed",
  "runtime_initialize_qed_Qed", "meta_initialize_qed_Qed", "runtime_initialize_Init"]

private structure ShimCtx where
  (rtSyms localDefs : Std.HashSet String) (qedIrDir : FilePath) (metaModCFiles allQedCFiles : Array FilePath)

private def findDefFile (ctx : ShimCtx) (sym : String) (hintFile? : Option FilePath) (parsed : Std.HashMap String CFileIndex) :
    IO (Option (FilePath × CFileIndex) × Std.HashMap String CFileIndex) := do
  let mut cur := parsed
  if let some hf := hintFile? then
    let key := hf.toString
    let idx ← match cur.get? key with
      | some i => pure i
      | none => let i := indexCFile (← IO.FS.readFile hf); cur := cur.insert key i; pure i
    if idx.defines sym then return (some (hf, idx), cur)
  let candidates ← if sym.startsWith "lp_qed_" || sym.startsWith "_init_lp_qed_" then
      (· ++ ctx.allQedCFiles) <$> hintPathsForSym sym ctx.qedIrDir
    else pure ctx.metaModCFiles
  let mut checked : Std.HashSet String := {}
  for p in candidates do
    let key := p.toString
    if !checked.contains key then
      checked := checked.insert key
      match cur.get? key with
      | some idx => if idx.defines sym then return (some (p, idx), cur)
      | none =>
          if ← p.pathExists then
            let src ← IO.FS.readFile p
            if src.contains sym then
              let idx := indexCFile src; cur := cur.insert key idx
              if idx.defines sym then return (some (p, idx), cur)
  return (none, cur)

private partial def extractClosureLoop (ctx : ShimCtx) (queue : Array (String × Option FilePath))
    (seen : Std.HashSet String) (parsed : Std.HashMap String CFileIndex)
    (wantByFile : Std.HashMap String (Std.HashSet String)) (wantExt : Std.HashMap String String)
    (initLinesRev : Array (Array String)) :
    IO (Std.HashMap String CFileIndex × Std.HashMap String (Std.HashSet String) × Std.HashMap String String × Array (Array String)) := do
  if queue.isEmpty then return (parsed, wantByFile, wantExt, initLinesRev)
  let (sym, hintFile?) := queue.back!; let queue := queue.pop
  if seen.contains sym then extractClosureLoop ctx queue seen parsed wantByFile wantExt initLinesRev
  else
    let seen := seen.insert sym
    let (found?, parsed) ← findDefFile ctx sym hintFile? parsed
    match found? with
    | none => extractClosureLoop ctx queue seen parsed wantByFile wantExt initLinesRev
    | some (defPath, idx) =>
        let fKey := defPath.toString
        let wantByFile := wantByFile.insert fKey ((wantByFile.getD fKey {}).insert sym)
        let initLinesRev := match idx.initStmts.get? sym with | some s => initLinesRev.push s | none => initLinesRev
        let mut q := queue; let mut wantExt := wantExt
        for comp in #[s!"_init_{sym}", s!"{sym}_once", s!"{sym}_value"] do
          if !seen.contains comp && idx.defines comp then q := q.push (comp, some defPath)
        let defTexts := match idx.localDefs.get? sym with | some (_, b) => #[b] | none => #[]
        for txt in (idx.localDecls.getD sym #[]).map Prod.snd ++ defTexts do
          for tok in collectCIdents txt do
            if !seen.contains tok then
              if idx.defines tok then q := q.push (tok, some defPath)
              else if let some extLine := idx.extDecls.get? tok then
                if isUnlinkedCandidateSym (!ctx.metaModCFiles.isEmpty) tok && !ctx.rtSyms.contains tok && !ctx.localDefs.contains tok then
                  q := q.push (tok, none)
                else if !wantExt.contains tok then wantExt := wantExt.insert tok extLine
        extractClosureLoop ctx q seen parsed wantByFile wantExt initLinesRev

@[noinline] def extractSpecShimsC (missingSyms : Array String) (rtSyms localDefs : Std.HashSet String)
    (qedIrDir : FilePath) (metaModCFiles : Array FilePath := #[]) : IO (String × Array String) := do
  if missingSyms.isEmpty then return ("", #[])
  let mut allQedCFiles : Array FilePath := #[]
  for root in #["Qed", "QedElab"] do
    let subDir := qedIrDir / root
    if ← subDir.pathExists then
      allQedCFiles := allQedCFiles ++ ((← collect subDir "c").qsort (·.toString < ·.toString))
    let rootC := qedIrDir / s!"{root}.c"
    if ← rootC.pathExists then allQedCFiles := allQedCFiles.push rootC
  let ctx : ShimCtx := { rtSyms, localDefs, qedIrDir, metaModCFiles, allQedCFiles }
  let (parsed, wantByFile, wantExt, initLinesRev) ← extractClosureLoop ctx (missingSyms.map (·, none)) {} {} {} {} #[]
  if wantByFile.isEmpty then return ("", #[])
  let definedAll : Std.HashSet String := wantByFile.fold (init := {}) fun acc _ syms => syms.fold (init := acc) fun a s => a.insert s
  let extPart := String.join <| (wantExt.toArray.qsort (·.1 < ·.1)).toList.filterMap fun (sym, line) =>
    if definedAll.contains sym || qedInitBuiltinDecls.contains sym || isQedInitSym sym then none else some line
  let mut protoParts : Array String := #[]; let mut declParts : Array String := #[]; let mut defParts : Array String := #[]
  for fKey in (wantByFile.toArray.map Prod.fst).qsort (· < ·) do
    let idx := parsed.getD fKey {}
    let mut fDecls : Array (Nat × String) := #[]; let mut fDefs : Array (Nat × String) := #[]
    for sym in wantByFile.getD fKey {} do
      if let some (li, body) := idx.localDefs.get? sym then
        fDefs := fDefs.push (li, body)
        let hdr := ((body.splitOn "\n").headD "").cliTrim
        if hdr.endsWith "{" then protoParts := protoParts.push ((hdr.dropEnd 1).toString ++ ";\n")
      for (li, line) in idx.localDecls.getD sym #[] do
        if !(idx.localDefs.contains sym && !line.contains "=" && line.cliTrim.endsWith ");") then fDecls := fDecls.push (li, line)
    for (_, line) in fDecls.qsort (·.1 < ·.1) do declParts := declParts.push line
    for (_, body) in fDefs.qsort (·.1 < ·.1) do defParts := defParts.push body
  return (extPart ++ String.join (protoParts.qsort (· < ·)).toList ++ String.join declParts.toList ++ String.join defParts.toList,
    initLinesRev.reverse.foldl (init := #[]) (· ++ ·))

private def staticLibPaths : List (String × FilePath) :=
  [("qed/QedServer:static", ".lake" / "build" / "lib" / "libqed_QedServer.a"), ("qed/QedRuntime:static", ".lake" / "build" / "lib" / "libqed_QedRuntime.a"), ("qed/libqed_server", ".lake" / "build" / "lib" / "libqed_server.a")]
private def qedRuntimeInitMods : List String := splitWords "Qed.Diff Qed.Notation Qed.Schema.Codec Qed.Resource Qed.Speculative.Core Qed.Socket Qed.Ssr Qed.Style.Contrast Qed.Auth.Core Qed.Server.Db.Runtime Qed.Server.ExternalCore Qed.Server.Eval Qed.Cloud.Gcp"
private def linuxInitWrapsBase : List (String × String) := [("initialize_Std_Data_HashMap", "runtime_initialize_Std_Data_HashMap_Basic"), ("initialize_Std_Data_HashSet", "runtime_initialize_Std_Data_HashMap_Basic"), ("initialize_Std_Data_HashMap_Basic", "runtime_initialize_Std_Data_HashMap_Basic"), ("initialize_Std_Sync_Mutex", "runtime_initialize_Std_Sync_Mutex"), ("initialize_Std_Sync_SharedMutex", "runtime_initialize_Std_Sync_SharedMutex")]
private def lean436DeadInitSubs : List String := splitWords "Tactics TacticsExtra ByCases RCases WFTactics MetaTypes Meta NotationExtra SimpLemmas PropLemmas Conv Simproc CbvSimproc SizeOfLemmas BinderPredicates Ext Omega MacroTrace Grind GrindInstances Sym Try BinderNameHint MethodSpecsSimp LawfulBEqTactics Data_Array_Lemmas Data_ByteArray_Lemmas Data_List_Lemmas Data_BitVec_Lemmas Data_String_Lemmas Data_Option_Lemmas Data_Fin_Lemmas Data_Char_Lemmas Data_Int_Lemmas Data_Order_Lemmas Data_Nat_Bitwise_Lemmas Data_Nat_Internal_Linear Data_Nat_Simproc Data_Int_Linear Data_Float_Model_Float Data_Float_Model_Float32"
private def linuxWrapSyms (trimInit436 : Bool) : List String := ("initialize_Init" :: linuxInitWrapsBase.map Prod.fst) ++ if trimInit436 then lean436DeadInitSubs.map ("runtime_initialize_Init_" ++ ·) else []

@[noinline] def qedRuntimeInitCSrc (qedSubmodInitSyms metaInitSyms : Array String := #[]) (specShimC : String := "")
    (specInitLines : Array String := #[]) (prod trimInit436 : Bool := false) : String :=
  let callLine (s : String) := s!"  res = {s}(builtin); if (lean_io_result_is_error(res)) return res; lean_dec_ref(res);"
  let syms := qedRuntimeInitMods.map fun m => "runtime_initialize_qed_" ++ m.replace "." "_"
  let decls := "\n".intercalate (syms.map fun s => s!"lean_object* {s}(uint8_t builtin);")
  let qedSubStubs := "\n".intercalate (qedSubmodInitSyms.toList.map fun s => s!"LEAN_EXPORT lean_object* {s}(uint8_t b) \{ return initialize_qed_Qed(b); }")
  let metaStubs := "\n".intercalate (metaInitSyms.toList.map fun s => s!"LEAN_EXPORT lean_object* {s}(uint8_t b) \{ (void)b; return lean_io_result_mk_ok(lean_box(0)); }")
  let linuxTrim := if System.Platform.isOSX then "" else
    let baseWraps := "\n".intercalate (linuxInitWrapsBase.map fun (o, t) => s!"lean_object* {t}(uint8_t b);\nLEAN_EXPORT lean_object* __wrap_{o}(uint8_t b) \{ return {t}(b); }")
    let deadWraps := if !trimInit436 then "" else
      "\nstatic lean_object* _qed_noop_init(uint8_t b) { (void)b; return lean_io_result_mk_ok(lean_box(0)); }\n" ++
      "\n".intercalate (lean436DeadInitSubs.map fun m => s!"LEAN_EXPORT lean_object* __wrap_runtime_initialize_Init_{m}(uint8_t b) \{ return _qed_noop_init(b); }")
    let demangle := if prod then "\nLEAN_EXPORT char* __cxa_demangle(const char* m, char* b, size_t* l, int* s) { (void)m;(void)b;(void)l; if (s) *s = -2; return (char*)0; }" else ""
    s!"lean_object* runtime_initialize_Init(uint8_t b);\nLEAN_EXPORT lean_object* __wrap_initialize_Init(uint8_t b) \{ return runtime_initialize_Init(b); }\n{baseWraps}{deadWraps}{demangle}\n"
  let pragmas := if specShimC.isEmpty then "" else
    "#if defined(__clang__)\n#pragma clang diagnostic ignored \"-Wunused-parameter\"\n#pragma clang diagnostic ignored \"-Wunused-label\"\n#pragma clang diagnostic ignored \"-Wincompatible-pointer-types-discards-qualifiers\"\n#elif defined(__GNUC__) && !defined(__CLANG__)\n#pragma GCC diagnostic ignored \"-Wunused-parameter\"\n#pragma GCC diagnostic ignored \"-Wunused-label\"\n#pragma GCC diagnostic ignored \"-Wdiscarded-qualifiers\"\n#endif\n"
  let extraInits := if specInitLines.isEmpty then "" else "\n" ++ "\n".intercalate specInitLines.toList
  "#include <lean/lean.h>\n" ++ pragmas ++ "#ifdef __cplusplus\nextern \"C\" {\n#endif\nvoid lean_initialize_runtime_module(void);\nlean_object* initialize_Init(uint8_t builtin);\nlean_object* initialize_qed_Qed(uint8_t builtin);\n" ++
  decls ++ "\nLEAN_EXPORT void lean_initialize(void) { lean_initialize_runtime_module(); }\nLEAN_EXPORT void initialize_cadical(void) {}\n" ++
  "LEAN_EXPORT void initialize_libuv(void) {}\nLEAN_EXPORT char** lean_setup_args(int argc, char** argv) { (void)argc; return argv; }\nLEAN_EXPORT lean_object* lean_libuv_version(void) { return lean_box(0); }\n" ++
  linuxTrim ++ (if qedSubStubs.isEmpty then "" else qedSubStubs ++ "\n") ++ (if metaStubs.isEmpty then "" else metaStubs ++ "\n") ++
  specShimC ++
  "static bool _G_qed_rt_initialized = false;\nLEAN_EXPORT lean_object* initialize_qed_Qed(uint8_t builtin) {\n  lean_object* res; if (_G_qed_rt_initialized) return lean_io_result_mk_ok(lean_box(0)); _G_qed_rt_initialized = true;\n  lean_initialize(); res = initialize_Init(builtin); if (lean_io_result_is_error(res)) return res; lean_dec_ref(res);\n" ++
  "\n".intercalate (syms.map callLine) ++ extraInits ++ "\n  return lean_io_result_mk_ok(lean_box(0));\n}\nLEAN_EXPORT lean_object* runtime_initialize_qed_Qed(uint8_t b) { return initialize_qed_Qed(b); }\nLEAN_EXPORT lean_object* meta_initialize_qed_Qed(uint8_t b) { (void)b; return lean_io_result_mk_ok(lean_box(0)); }\n#ifdef __cplusplus\n}\n#endif\n"

private def resolveQedLibDir (linkInputs : Array String) (fwRoot : FilePath) : FilePath :=
  (linkInputs.find? (·.endsWith "libqed_QedRuntime.a")).bind (fun p => (FilePath.mk p).parent)
    |>.getD (fwRoot / ".lake" / "build" / "lib")

@[noinline] private def buildQedRuntimeInitC (srvC : FilePath) (rtLocalMods metaLocalMods linkInputs : Array String)
    (fwRoot : FilePath) (prod trimInit436 : Bool) : IO String := do
  let archivePaths := linkInputs.filterMap fun p =>
    if p.endsWith "libqed_QedRuntime.a" || p.endsWith "libqed_QedServer.a" then some (FilePath.mk p) else none
  let rtSyms ← readArchiveDefinedSyms archivePaths
  let (extNonInit, extInit, localDefs) ← scanExternalCSyms (#[srvC] ++ rtLocalMods.map modCPath)
  let metaSufs := metaLocalMods.map fun m => "_" ++ (m.replace "_" "__" |>.replace "." "_")
  let mut qedSubInits : Array String := #[]; let mut metaInits : Array String := #[]; let mut missingSyms : Array String := #[]
  for sym in extInit do
    if sym != "initialize_qed_Qed" && sym != "runtime_initialize_qed_Qed" && sym != "meta_initialize_qed_Qed" && !rtSyms.contains sym && !localDefs.contains sym then
      if sym.startsWith "initialize_qed_Qed_" || sym.startsWith "runtime_initialize_qed_Qed_" ||
         sym.startsWith "initialize_qed_QedElab" || sym.startsWith "runtime_initialize_qed_QedElab" then
        qedSubInits := qedSubInits.push sym
      else if sym.startsWith "meta_initialize_qed_Qed" || metaSufs.any (sym.endsWith ·) then
        metaInits := metaInits.push sym
  for sym in extNonInit do
    if isUnlinkedCandidateSym (!metaLocalMods.isEmpty) sym && !rtSyms.contains sym && !localDefs.contains sym then
      missingSyms := missingSyms.push sym
  let qedIrDir := (resolveQedLibDir linkInputs fwRoot).parent.map (· / "ir") |>.getD (fwRoot / ".lake" / "build" / "ir")
  let metaCFiles ← metaLocalMods.foldlM (init := #[]) fun acc m => do
    let p := modCPath m; return if ← p.pathExists then acc.push p else acc
  let (specShimC, specInitLines) ← extractSpecShimsC (missingSyms.qsort (· < ·)) rtSyms localDefs qedIrDir metaCFiles
  return qedRuntimeInitCSrc (qedSubInits.qsort (· < ·)) (metaInits.qsort (· < ·)) specShimC specInitLines prod trimInit436

private def resolveDirectLinkInputs (qedDir : FilePath) (cObjTargets : Array String) : IO (Option (Array String)) :=
  cObjTargets.foldlM (init := some #[]) fun acc? t => do
    let some out := acc? | return none
    let p? : Option FilePath ← match staticLibPaths.lookup t with
      | some p => pure (some (if qedDir == "." then p else qedDir / p))
      | none =>
          if t.startsWith "+" && t.endsWith ":c.o" then do
            let b := (FilePath.mk ".lake" / "build" / "ir" / (((t.drop 1).dropEnd 4).toString.replace "." "/")).toString
            let exp := FilePath.mk (b ++ ".c.o.export")
            pure (some (if ← exp.pathExists then exp else FilePath.mk (b ++ ".c.o")))
          else pure none
    match p? with
    | some p => if ← p.pathExists then return some (out.push p.toString) else return none
    | none => return none

private def isSafeLinkInputPath (p : String) : Bool :=
  !p.isEmpty && !p.startsWith "-" && !p.contains ".." && !p.contains '\n' && !p.contains '\r' && !p.contains '\x00' &&
  (p.endsWith ".a" || p.endsWith ".o" || p.endsWith ".o.export" || p.endsWith ".o.noexport")

@[noinline] private def resolveLinkMeta (cObjTargets : Array String) (inRepo : Bool) : IO (Option (Array String)) := do
  let allExist (ps : Array String) : IO Bool := ps.allM fun p => if isSafeLinkInputPath p then (FilePath.mk p).pathExists else pure false
  if let some (ct, ci) ← fullstackLinkCache.get then if ← andB (ct == cObjTargets) (allExist ci) then return some ci
  let directQedDir? ← if inRepo then pure (some (FilePath.mk ".")) else singlePathQedDir?
  if let some qedDir := directQedDir? then
    if let some direct ← resolveDirectLinkInputs qedDir cObjTargets then fullstackLinkCache.set (some (cObjTargets, direct)); return some direct
  let cwdReal ← realCwdStr
  let (cacheKey, metaFile?) := (s!"{cwdReal}|{" ".intercalate cObjTargets.toList}", ← qedCacheFile s!"link_meta_{shortContentHash cwdReal.toUTF8}.txt")
  let lakeDep ← match ← findLakefile? "." with | some p => pure #[p] | none => pure #[]
  if let some metaFile := metaFile? then
    if ← isUpToDate metaFile lakeDep then
      if let k :: rest := nonEmptyLines (← IO.FS.readFile metaFile) then
        if ← andB (k == cacheKey && !rest.isEmpty) (allExist rest.toArray) then fullstackLinkCache.set (some (cObjTargets, rest.toArray)); return some rest.toArray
  let some linkInputs ← lakeQueryPaths cObjTargets | return none
  if !linkInputs.all isSafeLinkInputPath then return none
  fullstackLinkCache.set (some (cObjTargets, linkInputs))
  if let some metaFile := metaFile? then
    try IO.FS.writeFile metaFile ("\n".intercalate (cacheKey :: linkInputs.toList) ++ "\n") catch _ => pure ()
  return some linkInputs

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
    (verifyTarget? : Option (Array String × Bool)) (noVerifyCache : Bool := false) : IO (Except BuildStatus (Bool × List String)) := do
  let drvOlean := fwRoot / ".lake" / "build" / "lib" / "lean" / "Qed" / "Driver.olean"
  let jsDeps := #[q.bin, rtPath, modOlean] ++ (if ← andB clientAppExpr?.isSome drvOlean.pathExists then #[drvOlean] else #[])
  let (appMjs, appMap, cssPath, cssMetaPath, deployBasePath) := (outDir / "app.mjs", outDir / "app.mjs.map", outDir / "styles.css", genDir / "css_meta.txt", genDir / "deploy_base.json")
  let deployCached ← if !emitDeploy then pure true else isUpToDate deployBasePath jsDeps
  let cached? ← if ← andB (sameClient && !prod && !noVerifyCache && deployCached) (do andB (← orB (!wantMap) appMap.pathExists) (isUpToDate appMjs jsDeps)) then do
      if cssAppExpr?.isNone then pure (some (false, []))
      else if !(← isUpToDate cssMetaPath jsDeps) then pure none
      else match ← loadCssMeta cssMetaPath with
        | some (hc, shs) => if ← andB hc ((!·) <$> isUpToDate cssPath jsDeps) then pure none else copyLocalStylesheets outDir shs; pure (some (hc, shs))
        | none => pure none
    else pure none
  let cacheArgs := if noVerifyCache then #["--no-verify-cache"] else #[]
  if let some res := cached? then
    if let some (vMods, skipFw) := verifyTarget? then
      if !(← q.run (cacheArgs ++ #["--verify-env"] ++ (if skipFw then #["--skip-qed"] else #[]) ++ vMods) (quiet := true)) then return .error .verifyFailed
    return .ok res
  let vArgs := verifyTarget?.elim #[] fun (vMods, skipFw) => (if skipFw then #["--skip-qed"] else #[]) ++ #["--verify-mods", ",".intercalate vMods.toList]
  let (runArgs, modsArg, entriesArg) := clientAppExpr?.elim (#[], #[mod], driverEntries) fun e => (#["--run-app", e], #[mod, "Qed.Driver"], driverEntriesNoMain)
  let args := cacheArgs ++ (if prod then #["--min"] else #[]) ++ (if wantMap then #["--sourcemap"] else #[]) ++ #["--rt", rtPath.toString] ++ runArgs ++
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
  let srvChanged ← writeIfChanged srvLean serverMainSrc
  let some linkInputs ← resolveLinkMeta cObjTargets inRepo | return (false, false)
  let qedLibDir := resolveQedLibDir linkInputs fwRoot
  let fwLibDir := fwRoot / ".lake" / "build" / "lib"
  let nativeOlean := qedLibDir / "lean" / "Qed" / "Server" / "Native.olean"
  let srvCDeps := #[srvLean, modOlean] ++ (if ← nativeOlean.pathExists then #[nativeOlean] else #[])
  if ← orB srvChanged ((!·) <$> isUpToDate srvC srvCDeps) then
    let shExt := if System.Platform.isOSX then "dylib" else "so"
    let findSh (base : String) : IO (Option FilePath) := do
      let p1 := qedLibDir / s!"{base}.{shExt}"
      if ← p1.pathExists then return some p1
      let p2 := fwLibDir / s!"{base}.{shExt}"
      if ← p2.pathExists then return some p2 else return none
    let mut pluginArgs : Array String := #[]
    if let some rtSh ← findSh "libqed_QedRuntime" then pluginArgs := pluginArgs.push s!"--load-dynlib={rtSh}"
    if let some elabSh ← findSh "libqed_QedElab" then pluginArgs := pluginArgs.push s!"--plugin={elabSh}"
    if (← shLean q.leanPath (pluginArgs ++ #["-R", genDir.toString, srvLean.toString, "-c", srvC.toString])) != 0 then return (false, false)
  let rtInitChanged ← writeIfChanged rtInitC (← buildQedRuntimeInitC srvC rtLocalMods metaLocalMods linkInputs fwRoot prod trimInit436)
  if !(← orB (!sameServer || rtInitChanged) ((!·) <$> isUpToDate srvBin (#[srvC, rtInitC] ++ linkInputs.map FilePath.mk))) then return (true, false)
  let platFlags := if System.Platform.isOSX then #["-Wl,-undefined,dynamic_lookup"] else
    #["-Wl,--allow-shlib-undefined"] ++ ((linuxWrapSyms trimInit436).toArray.map (s!"-Wl,--wrap={·}")) ++ (if prod then #["-Wl,-s", "-Wl,--icf=safe"] else #[])
  let cArgs := (if prod then #["-O3", "-DNDEBUG"] else #["-O0"]) ++ #["-fno-asynchronous-unwind-tables", "-fno-unwind-tables", srvC.toString, rtInitC.toString] ++ linkInputs ++ #["-pthread"] ++ platFlags ++ #["-o", srvTmp.toString]
  let rc ← match ← resolveServerLinker with
    | some (cc, pre, post) =>
        let fastPost := post.filter (· != "-lLean")
        let fastOk ← if fastPost.size < post.size then pure ((← shOut cc (pre ++ cArgs ++ fastPost)).1 == 0) else pure false
        if fastOk then pure 0 else sh cc (pre ++ cArgs ++ post)
    | none => match ← resolveLeancBin with | some lc => sh lc cArgs | none => sh "lake" (#["env", "leanc"] ++ cArgs)
  let ok ← if rc != 0 then pure false else if prod && System.Platform.isOSX then pure ((← sh "strip" #["-x", srvTmp.toString]) == 0) else pure true
  if !ok then removeIfExists srvTmp; return (false, false) else return (true, true)

structure BuildHooks where
  startVerify? : Option (String → Array String → Bool → Bool → IO (Option (Option QedjsEnv × Array String × Bool × List (Task (Except IO.Error Bool))))) := none
  migrateDev?  : Option (String → IO Bool) := none
  onDevReload  : IO Unit := pure ()

@[noinline] private def verifyServerOnlyPhase (q : QedjsEnv) (mod : String) (genDir modOlean : FilePath) (emitDeploy : Bool)
    (verifyTarget? : Option (Array String × Bool)) (noVerifyCache : Bool := false) : IO (Except BuildStatus (Bool × List String)) := do
  let cacheArgs := if noVerifyCache then #["--no-verify-cache"] else #[]
  let deployBasePath := genDir / "deploy_base.json"
  let skipFw := (verifyTarget?.map Prod.snd).getD true
  let vMods := (verifyTarget?.map Prod.fst).getD #[mod]
  if emitDeploy then
    if verifyTarget?.isNone && !noVerifyCache then
      if ← isUpToDate deployBasePath #[q.bin, modOlean] then return .ok (false, [])
    let modsArg := if vMods.contains mod then vMods else vMods.push mod
    let args := cacheArgs ++ (if skipFw then #["--skip-qed"] else #[]) ++ #["--emit-deploy-manifest", deployBasePath.toString, mod] ++ modsArg
    let (ok, out) ← q.runOut args (quiet := true)
    if !ok then return .error (classifyQedjsError out)
    return .ok (false, [])
  if let some (mods, sf) := verifyTarget? then
    let args := cacheArgs ++ #["--verify-env"] ++ (if sf then #["--skip-qed"] else #[]) ++ mods
    let (ok, out) ← q.runOut args (quiet := true)
    if !ok then return .error (classifyQedjsError out)
  return .ok (false, [])

@[noinline] private def buildWithNativeServer (mod : String) (clientAppExpr? cssAppExpr? serverMainSrc? : Option String)
    (outDir : FilePath) (prod alreadyBuilt cObjsBuilt wantMap : Bool) (sseUrl : String)
    (emitDeploy : Bool := false) (verifyTarget? : Option (Array String × Bool) := none)
    (postTasks : List (Task (Except IO.Error Bool)) := []) (qedjs? : Option QedjsEnv := none)
    (prebuilt : Bool := false) (noVerifyCache : Bool := false) : IO BuildStatus := do
  let isServerOnly := clientAppExpr?.isNone && cssAppExpr?.isNone && serverMainSrc?.isSome
  let (rtLocalMods, metaLocalMods, cObjTargets) ← if serverMainSrc?.isSome then serverLocalAndTargets mod else pure (#[], #[], #[])
  let (inRepo, needDrv) := (← isInRepo, clientAppExpr?.isSome || cssAppExpr?.isSome)
  let fwRoot ← if inRepo then pure (FilePath.mk ".") else frameworkHome
  let prebuiltOk ← andB (prebuilt && !prod) do
    if !(← (modOleanPath mod).pathExists) then return false
    if ← andB needDrv ((!·) <$> (fwRoot / ".lake" / "build" / "lib" / "lean" / "Qed" / "Driver.olean").pathExists) then return false
    if serverMainSrc?.isNone then return true else if inRepo then return (← resolveDirectLinkInputs "." cObjTargets).isSome else return false
  let (effBuilt, effCObjs) := (alreadyBuilt || prebuiltOk, cObjsBuilt || prebuiltOk)
  if !effCObjs then
    let lakeTargets := (if effBuilt || prebuilt then #[] else #[mod]) ++ (if effBuilt || !needDrv then #[] else #["Qed.Driver"]) ++
      (if inRepo && !prebuilt && !effBuilt then #["qedjs"] else #[]) ++ cObjTargets
    if !lakeTargets.isEmpty then if (← shLakeBuildFast lakeTargets (noCache := noVerifyCache)) != 0 then return .buildFailed
  let some q ← qedjs?.elim (resolveQedjsEnv (needBuild := !inRepo && !prebuilt && !effBuilt) (prebuilt := prebuilt)) (pure ∘ some) | return .buildFailed
  let (rtPath, genDir) := (← runtimeFile "qed_rt.mjs", FilePath.mk ".qed" / "gen" / mod); IO.FS.createDirAll genDir; IO.FS.createDirAll outDir
  let (modOlean, srvBin, srvTmp, stampPath, stampVal) := (modOleanPath mod, outDir / "server", outDir / "server.tmp", outDir / ".qed_target", s!"{mod}|{prod}|{wantMap}|{isServerOnly}")
  if serverMainSrc?.isNone then removeIfExists srvBin
  if !isServerOnly && !wantMap then removeIfExists (outDir / "app.mjs.map")
  let prevStamp? ← readTrimmed? stampPath
  let sameServer := match prevStamp?.map (·.splitOn "|") with | some (pm :: pp :: _) => pm == mod && pp == toString prod | _ => false
  let cleanup (linkedTmp : Bool) : IO Unit := do
    if linkedTmp then removeIfExists srvTmp
    let stale := if isServerOnly then [genDir / "deploy_base.json"] else [outDir / "app.mjs", outDir / "app.mjs.map", outDir / "styles.css", genDir / "deploy_base.json"]
    stale.forM removeIfExists
  let runServer (_ : Unit) : IO (Bool × Bool) := match serverMainSrc? with
    | none => pure (true, false) | some src => buildServerPhase q src rtLocalMods metaLocalMods cObjTargets fwRoot genDir modOlean srvBin srvTmp inRepo prod sameServer
  let runClientOrVerify (_ : Unit) : IO (Except BuildStatus (Bool × List String)) :=
    if isServerOnly then verifyServerOnlyPhase q mod genDir modOlean emitDeploy verifyTarget? noVerifyCache
    else buildClientPhase q mod clientAppExpr? cssAppExpr? fwRoot outDir genDir rtPath modOlean prod wantMap (prevStamp? == some stampVal) emitDeploy verifyTarget? noVerifyCache
  -- Trusted verify-then-link pipeline: whenever verification is enabled (always in prod),
  -- finish kernel verification and all post-build checks BEFORE importing `mod.olean` into
  -- `ServerMain.lean` or invoking the C linker.
  let (cliRes, postOk, srvOk, linkedTmp) ← if verifyTarget?.isSome then do
      let cRes ← runClientOrVerify ()
      let pOk ← waitAllOk postTasks
      if !pOk then cleanup false; return .verifyFailed
      match cRes with
      | .error st => cleanup false; return st
      | .ok _ =>
          let (sOk, lTmp) ← runServer ()
          pure (cRes, pOk, sOk, lTmp)
    else do
      let tClient ← IO.asTask (runClientOrVerify ())
      let (sOk, lTmp) ← runServer ()
      let cRes := match ← IO.wait tClient with | .ok r => r | .error _ => .error .buildFailed
      let pOk ← waitAllOk postTasks
      pure (cRes, pOk, sOk, lTmp)
  if !postOk then cleanup linkedTmp; return .verifyFailed
  let (hasCss, sheets) ← match cliRes with | .ok res => pure res | .error st => cleanup linkedTmp; return st
  if !srvOk then cleanup linkedTmp; return .buildFailed
  if !isServerOnly then
    writeClientShell outDir prod hasCss sheets (sseUrl := sseUrl)
    if prod then finalizeProdAssets outDir hasCss sheets else removeIfExists (outDir / "qed_manifest.json")
  if emitDeploy then
    if !(← patchDeployManifestAssets outDir (genDir / "deploy_base.json")) then
      if linkedTmp then removeIfExists srvTmp
      return .manifestFailed
  if linkedTmp then IO.FS.rename srvTmp srvBin
  discard <| writeIfChanged stampPath (stampVal ++ "\n"); return .ok

private def isModuleFile (mod : String) : IO Bool := do
  let path ← resolveModLeanPath mod; if !(← path.pathExists) then return false
  let h ← IO.FS.Handle.mk path .read
  let rec go (depth : Nat) : Nat → IO Bool
    | 0 => pure false
    | fuel + 1 => do
        let raw ← h.getLine
        if raw.isEmpty then return false
        let opens := (raw.splitOn "/-").length - 1; let closes := (raw.splitOn "-/").length - 1
        if depth > 0 then go (depth + opens - closes) fuel
        else
          let t := raw.cliTrim
          if t.isEmpty || t.startsWith "--" then go 0 fuel
          else if t.startsWith "/-" then go (opens - closes) fuel
          else return tokenizeCodeLine raw == ["module"]
  go 0 128

private def buildJsStatus (outDir : FilePath) (prod : Bool) (alreadyBuilt cObjsBuilt fastClientDev sourceMap : Bool := false)
    (sseUrl : String := "") (mod? : Option String := none) (emitDeploy : Bool := false) (verifyTarget? : Option (Array String × Bool) := none)
    (postTasks : List (Task (Except IO.Error Bool)) := []) (qedjs? : Option QedjsEnv := none)
    (prebuilt : Bool := false) (noVerifyCache : Bool := false) : IO BuildStatus := do
  let mod ← mod?.elim jsRoot pure
  let mkStandalone (a : String) : IO (Option String) := do
    if !prod && fastClientDev then return none
    let mods ← serverImportModules mod
    let isMod ← mods.allM isModuleFile
    let hdr := if isMod then "module\nprelude\npublic import Qed.Prelude\n" else "import Qed.Prelude\n"
    let impPfx := if isMod then "public import " else "import "
    let defPfx := if isMod then "public def " else "def "
    return some s!"{hdr}{"\n".intercalate (mods.toList.map (impPfx ++ ·))}\n{impPfx}Qed.Server.Native\n\n{defPfx}main (args : List String) : IO UInt32 :=\n  Qed.Server.Native.runStandaloneApp {a} \"{(a.splitOn ".").headD "qed"}\" args {if prod then "false" else "true"}\n"
  let mkServerMain (target : String) : IO String := do
    let isMod ← isModuleFile mod
    let mainCmd := if prod then s!"qedServerMain {target}" else s!"qedServerMainDev {target}"
    return if isMod then s!"module\nprelude\npublic import Qed.Prelude\npublic import {mod}\npublic import Qed.Server.Native\n\n{mainCmd}\n"
      else s!"import Qed.Prelude\nimport {mod}\nimport Qed.Server.Native\n\n{mainCmd}\n"
  let (cli?, css?, srv?) ← match ← resolveAppMode mod with
    | .fullstack fs => pure (some s!"{fs}.clientApp", some s!"{fs}.clientApp", some (← mkServerMain fs))
    | .server srv => pure (none, none, some (← mkServerMain srv))
    | .component a => pure (some a, some a, ← mkStandalone a) | .ssr a => pure (none, some a, ← mkStandalone a) | .raw => pure (none, none, none)
  buildWithNativeServer mod cli? css? srv? outDir prod alreadyBuilt cObjsBuilt (!prod || sourceMap) sseUrl emitDeploy verifyTarget? postTasks qedjs? prebuilt noVerifyCache

private def emitTsClientWith (q : QedjsEnv) (mod outPath : String) (serverName? : Option String := none)
    (skipVerify noVerifyCache : Bool := false) : IO (Bool × String) := do
  let mods ← serverImportModules mod
  let args := (if noVerifyCache then #["--no-verify-cache"] else #[]) ++
    #["--emit-ts-client", outPath, mod] ++
    (serverName?.elim #[] fun s => #["--server", s]) ++
    (if skipVerify then #["--skip-verify"] else #[]) ++ mods
  q.runOut args (quiet := true)

private structure ClientCliOpts where
  (noVerifyCache : Bool := false)
  (lang : String := "ts")
  (mod? server? outPath? : Option String := none)

def cmdClient (args : List String) : IO UInt32 := do
  let (opts, pos) ← match parseCliFlags (σ := ClientCliOpts) {
    flags := [
      .bool ["--no-verify-cache"] ({ · with noVerifyCache := true }),
      .valOk ["--lang"] (fun o v => { o with lang := v }),
      .valOk ["--out", "-o"] (fun o v => { o with outPath? := some v }),
      .valOk ["--server"] (fun o v => { o with server? := some v }),
      .val ["--mod"] (fun o v =>
        if Qed.Cloud.Protocol.isValidModuleName v then .ok { o with mod? := some v }
        else .error s!"invalid `--mod` module name `{redactArg v}`")],
    allowPos := true,
    unknownErr := fun f => s!"unknown `qed client` flag: `{redactArg f}`",
    missingErr := fun f => s!"missing argument for `qed client` flag: `{redactArg f}`" } {} args with
    | .ok r => pure r
    | .error e => IO.eprintln (red s!"✗ {e}"); return 1
  if pos.length > 1 then IO.eprintln (red "✗ usage: qed client [outPath] [--lang ts] [--mod <Module>] [--server <Name>] [--no-verify-cache]"); return 1
  if opts.lang != "ts" && opts.lang != "typescript" then
    IO.eprintln (red s!"✗ unsupported `--lang {opts.lang}` (supported: ts)"); return 1
  if !(← ensureProjectSdkLink) then return 1
  syncQedSources
  let mod ← opts.mod?.elim jsRoot pure
  let outPath := opts.outPath?.getD (pos.getD 0 (distDir / "client.ts").toString)
  let mods ← serverImportModules mod
  if (← shLakeBuildFast mods (noCache := opts.noVerifyCache)) != 0 then IO.eprintln (red "✗ build failed"); return 1
  let some q ← resolveQedjsEnv (needBuild := true) | IO.eprintln (red "✗ could not locate qedjs"); return 1
  let (ok, out) ← emitTsClientWith q mod outPath opts.server? (skipVerify := false) (noVerifyCache := opts.noVerifyCache)
  if !ok then return 1
  if outPath == "-" then IO.print out else IO.println (green s!"✓ {out.cliTrim}")
  return 0

def cmdManifest (args : List String) : IO UInt32 := do
  let ((noVerifyCache, mod?), pos) ← match parseCliFlags (σ := Bool × Option String) {
    flags := [
      .bool ["--no-verify-cache"] fun (_, m) => (true, m),
      .val ["--mod"] fun (nvc, _) v =>
        if Qed.Cloud.Protocol.isValidModuleName v then .ok (nvc, some v)
        else .error s!"invalid `--mod` module name `{redactArg v}`"],
    allowPos := true,
    unknownErr := fun f => s!"unknown `qed manifest` flag: `{redactArg f}`",
    missingErr := fun f => s!"missing argument for `qed manifest` flag: `{redactArg f}`" } (false, none) args with
    | .ok r => pure r
    | .error e => IO.eprintln (red s!"✗ {e}"); return 1
  if pos.length > 1 then IO.eprintln (red "✗ usage: qed manifest [outPath] [--mod <Module>] [--no-verify-cache]"); return 1
  if !(← ensureProjectSdkLink) then return 1
  syncQedSources
  let mod ← mod?.elim jsRoot pure; let outPath := FilePath.mk (pos.getD 0 (distDir / "qed_deploy.json").toString); let mods ← serverImportModules mod
  if (← shLakeBuildFast mods (noCache := noVerifyCache)) != 0 then IO.eprintln (red "✗ build failed"); return 1
  let some q ← resolveQedjsEnv (needBuild := true) | IO.eprintln (red "✗ could not locate qedjs"); return 1
  let assetsArgs := if ← distDir.pathExists then #["--assets-dir", distDir.toString] else #[]
  let cacheArgs := if noVerifyCache then #["--no-verify-cache"] else #[]
  let (ok, out) ← q.runOut (cacheArgs ++ #["--emit-deploy-manifest", outPath.toString, mod] ++ assetsArgs ++ mods) (quiet := true)
  if !ok then IO.eprintln (red out.cliTrim); return 1 else IO.println (green s!"✓ {out.cliTrim}"); return 0

private structure ManifestServerOpts where
  (shortName? clientOut? staticDir? : Option String := none)
  (hasAuth hasDatabases : Bool := false)

private def readManifestServerOpts (dir : FilePath) : IO ManifestServerOpts := do
  let some raw ← readTrimmed? (dir / "qed_deploy.json") | return {}
  let .ok j := Qed.Json.parse raw | return {}
  let hasAuth := (j.get? "auth").any (fun | .obj _ => true | _ => false)
  let hasDatabases := (j.get? "databases").any (fun | .arr xs => !xs.isEmpty | _ => false)
  match j.get? "server" with
  | some sj@(.obj _) =>
      return { shortName? := sj.strAt? "shortName", clientOut? := sj.strAt? "client", staticDir? := sj.strAt? "static", hasAuth, hasDatabases }
  | _ => return { hasAuth, hasDatabases }

private def resolveDeclaredStaticDir (mOpts : ManifestServerOpts) (fallback : FilePath) : FilePath :=
  match mOpts.staticDir? with
  | some d => if Qed.Cloud.isValidRelProjectPath d then FilePath.mk d else fallback
  | none => fallback

@[noinline] def cmdBuild (hooks : BuildHooks) (prod : Bool) (skipVerify : Bool := false) (sourceMap : Bool := false) (mod? : Option String := none)
    (outDir? : Option FilePath := none) (prebuilt : Bool := false) (noVerifyCache : Bool := false) : IO UInt32 := do
  if !(← ensureProjectSdkLink) then return 1
  syncQedSources
  let skip := !prod && skipVerify
  let effPrebuilt := !prod && prebuilt
  let wantMap := !prod || sourceMap
  let mod ← mod?.elim jsRoot pure
  let appMode ← resolveAppMode mod
  let (alreadyBuilt, cObjsBuilt, verifyTarget?, postTasks, q?) ← if skip then pure (false, false, none, [], none) else do
    let some startVer := hooks.startVerify? | pure (false, false, none, [], none)
    let cObjs := fun () => do return (← serverLocalAndTargets mod).2.2
    let extraLakeTargets ← match appMode with
      | .raw => pure (if mod?.isSome then #[mod] else #[])
      | .ssr _ | .server _ => pure ((if mod?.isSome then #[mod] else #[]) ++ (← cObjs ()))
      | _ => pure ((if mod?.isSome then #[mod] else #[]) ++ #["Qed.Driver"] ++ (← cObjs ()))
    let some (q?, vMods, skipFw, post) ← startVer mod extraLakeTargets prod noVerifyCache | do IO.eprintln (red "✗ verification failed"); return 1
    pure (true, !extraLakeTargets.isEmpty, some (vMods, skipFw), post, q?)
  let outDir := outDir?.getD (if prod then distDir else devDir)
  if outDir?.isNone then step s!"compiling Lean → {outDir}/"
  match ← buildJsStatus outDir prod alreadyBuilt cObjsBuilt false wantMap "" (some mod) true verifyTarget? postTasks q? effPrebuilt noVerifyCache with
  | .verifyFailed => IO.eprintln (red "✗ verification failed"); return 1
  | .buildFailed => IO.eprintln (red "✗ build failed"); return 1
  | .manifestFailed => IO.eprintln (red "✗ deploy manifest validation failed"); return 1
  | .ok =>
      let mOpts ← readManifestServerOpts outDir
      if let some cOut := mOpts.clientOut?.filter Qed.Cloud.isValidTsClientPath then
        let some q ← q?.elim (resolveQedjsEnv (needBuild := false)) (pure ∘ some) | do IO.eprintln (red "✗ could not locate qedjs"); return 1
        let (ok, out) ← emitTsClientWith q mod cOut mOpts.shortName? (skipVerify := true) (noVerifyCache := noVerifyCache)
        if !ok then return 1
        if outDir?.isNone then IO.println (green s!"✓ {out.cliTrim}")
      if outDir?.isNone then
        let bundlePaths ← if ← (outDir / "app.mjs").pathExists then pure (["app.mjs", "qed_rt.mjs", "qed_dom.mjs", "qed_host.mjs"].map (outDir / FilePath.mk ·))
          else if !(← outDir.pathExists) then pure []
          else pure ((← outDir.readDir).toList.filterMap fun e => if isHashedManagedAsset e.fileName && e.fileName.endsWith ".mjs" then some e.path else none)
        if bundlePaths.isEmpty && (appMode matches .server _) then
          IO.println (green s!"✓ build complete → {outDir}/server (native server)")
        else
          let rawBytes ← bundlePaths.foldlM (init := ByteArray.empty) fun acc p => return acc ++ (← IO.FS.readBinFile p)
          let sz ← if bundlePaths.isEmpty then pure 0 else (·.size) <$> Qed.Server.Prim.gzipCompress rawBytes
          IO.println (green s!"✓ build complete → {outDir}{if ← (outDir / "server").pathExists then s!" + native binary {outDir}/server" else ""}, {sz} bytes gzipped to the client")
      return 0

def cmdServe (args : List String) : IO UInt32 := do
  let posArgs := args.filter (· != "--dev")
  Qed.Server.Native.runStaticDir (posArgs.getD 0 distDir.toString) (parsePort (posArgs.getD 1 ((← env "PORT").getD devPort))) (args.contains "--dev")
def cmdStart : IO UInt32 := do
  unless ← [distDir / "index.html", distDir / "server", distDir / "app.mjs"].anyM (·.pathExists) do IO.eprintln (red "no production build found, run `qed build` first"); return 1
  let sDir := resolveDeclaredStaticDir (← readManifestServerOpts distDir) distDir
  let (cmd, args, _) ← resolveServeCmd distDir sDir ((← env "PORT").getD devPort) false; sh cmd args

private def spawnDevChild (staticDir : FilePath) (port : String) (extraEnv : Array (String × Option String) := #[]) : IO (IO.Process.Child ⟨.null, .null, .inherit⟩ × Bool) := do
  let (cmd, args, isNative) ← resolveServeCmd devDir staticDir port true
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
  let srcMt := max (← newest "." "lean" devSkipDirs) (← newest "." "qed" devSkipDirs)
  return (srcMt, ← newest "." "css" devSkipDirs, ← newest (qh / "runtime") "mjs" [])
private def publishDevStatus (outDir : FilePath) (sse? : Option Watch.DevSseServer) (status : String) (kind : String := "hmr") (errText : String := "") (durationMs : Nat := 0) (bumpId : Bool := true) : IO Unit := do
  let json ← writeDevStatusJson outDir status kind errText durationMs bumpId ((sse?.map (·.url)).getD "")
  if let some srv := sse? then srv.publish json

private structure DevWatchState where
  watcher? : Option Watch.FileWatcher
  (leanMt cssMt rtMt : Int)
  curServer : IO.Process.Child ⟨.null, .null, .inherit⟩
  isNative : Bool
  curStaticDir : FilePath

private def refreshDevTsClient (mod? : Option String) (mOpts : ManifestServerOpts) : IO Unit := do
  if let some cOut := mOpts.clientOut?.filter Qed.Cloud.isValidTsClientPath then
    let mod ← mod?.elim jsRoot pure
    if let some q ← resolveQedjsEnv (needBuild := false) then
      let (ok, out) ← emitTsClientWith q mod cOut mOpts.shortName? (skipVerify := true)
      if ok then IO.println (green s!"✓ {out.cliTrim}") else IO.eprintln (yellow s!"! client codegen: {out.cliTrim}")

private def runDevMigrateIfNeeded (hooks : BuildHooks) (mod? : Option String) (mOpts : ManifestServerOpts) : IO Unit := do
  if mOpts.hasDatabases then
    if let some runMig := hooks.migrateDev? then
      let mod ← mod?.elim jsRoot pure
      if !(← runMig mod) then IO.eprintln (yellow "! `qed migrate --env dev` failed; fix the schema/DB error and save or run `qed migrate`")

@[noinline] private partial def devWatchLoop (hooks : BuildHooks) (qh : FilePath) (port sseUrl : String) (portNum : UInt16)
    (sse? : Option Watch.DevSseServer) (devEnv : Array (String × Option String)) (mod? : Option String) (st : DevWatchState) : IO UInt32 := do
  let (st, leanChg, cssChg, rtChg) ← match st.watcher? with
    | some w => let ev ← w.wait 1000; if ev.error then w.close; pure ({ st with watcher? := none }, false, false, false) else pure (st, ev.lean, ev.css, ev.runtime)
    | none => do
        IO.sleep 120; let (cL, cC, cR) ← scanDevMtimes qh
        if cL > st.leanMt then pure ({ st with leanMt := cL }, true, false, false) else if cC > st.cssMt then pure ({ st with cssMt := cC }, false, true, false)
        else if cR > st.rtMt then pure ({ st with rtMt := cR }, false, false, true) else pure (st, false, false, false)
  let tStart ← IO.monoMsNow
  let finishOk (kind msg : String) (post : IO Unit := pure ()) : IO Unit := do
    let ms := (← IO.monoMsNow) - tStart; publishDevStatus devDir sse? "ok" kind "" ms true; post; IO.println (green s!"✓ {msg}{ms}ms)")
  let cssMeta (_ : Unit) := do loadCssMeta (".qed" / "gen" / (← mod?.elim jsRoot pure) / "css_meta.txt")
  let st ← if leanChg then
      step "change detected, rebuilding"; clearLastBuildError; syncQedSources; publishDevStatus devDir sse? "building" "hmr" "" 0 false
      let (prevApp, prevCss, prevSrv) := (← fileHash? (devDir / "app.mjs"), ← fileHash? (devDir / "styles.css"), ← mtimeNs (devDir / "server"))
      if (← buildJsStatus devDir false false false true true sseUrl mod? true) matches .ok then
        let mOpts ← readManifestServerOpts devDir
        refreshDevTsClient mod? mOpts
        let nextStaticDir := resolveDeclaredStaticDir mOpts devDir
        let nowNative ← (devDir / "server").pathExists
        let srvChanged ← orB (st.isNative != nowNative || nextStaticDir != st.curStaticDir) (andB nowNative ((prevSrv != ·) <$> mtimeNs (devDir / "server")))
        let st ← if srvChanged then
            runDevMigrateIfNeeded hooks mod? mOpts
            st.curServer.kill; discard <| st.curServer.wait; let (restarted, nat) ← spawnDevChild nextStaticDir port devEnv; waitHealthy portNum
            pure { st with curServer := restarted, isNative := nat, curStaticDir := nextStaticDir }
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
  devWatchLoop hooks qh port sseUrl portNum sse? devEnv mod? st

@[noinline] def cmdDev (hooks : BuildHooks) (mod? : Option String := none) : IO UInt32 := do
  if !(← ensureProjectSdkLink) then return 1
  syncQedSources
  IO.FS.createDirAll devDir; let qh ← frameworkHome
  let sse? := (← Watch.DevSseServer.start 0).toOption
  let sseUrl := (sse?.map (·.url)).getD ""; let initWatcher? := (← Watch.FileWatcher.open "." (qh / "runtime").toString devSkipDirs.toArray).toOption
  let (initLeanMt, initCssMt, initRtMt) ← if initWatcher?.isSome then pure (0, 0, 0) else scanDevMtimes qh
  let t0 ← IO.monoMsNow; step "initial build"; clearLastBuildError
  let initOk := (← buildJsStatus devDir false false false true true sseUrl mod? true) matches .ok
  let elapsed := (← IO.monoMsNow) - t0
  let mOpts ← if initOk then readManifestServerOpts devDir else pure {}
  let staticDir := resolveDeclaredStaticDir mOpts devDir
  let (devEnv, devAuthNote) ← if initOk then
      refreshDevTsClient mod? mOpts
      runDevMigrateIfNeeded hooks mod? mOpts
      let auth ← if ← andB mOpts.hasAuth ((·.isNone) <$> env "QED_AUTH_ISSUER") then
          let ap ← Qed.Server.Prim.freePort
          discard <| IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["dev-auth", toString ap.toNat], stdin := .null, stdout := .null, stderr := .inherit }
          waitHealthy ap; let u := s!"http://127.0.0.1:{ap.toNat}"; pure (#[("QED_AUTH_ISSUER", some u)], s!" + dev-auth ({u})")
        else pure (#[], "")
      publishDevStatus devDir sse? "ok" "hmr" "" elapsed true; pure auth
    else publishDevStatus devDir sse? "error" "hmr" (← getLastBuildError) elapsed true; IO.eprintln (red "initial build failed, fix the error and save; dev will rebuild"); pure (#[], "")
  let port := (← env "PORT").getD devPort; let (initServer, initNative) ← spawnDevChild staticDir port devEnv
  let st : DevWatchState := { watcher? := initWatcher?, leanMt := initLeanMt, cssMt := initCssMt, rtMt := initRtMt, curServer := initServer, isNative := initNative, curStaticDir := staticDir }
  waitHealthy (parsePort port)
  let watchTag := match st.watcher?, sse? with | some _, some _ => "OS watch + SSE push" | some _, none => "OS watch" | none, some _ => "SSE push" | none, none => "watching"
  let isSrvOnly := (← resolveAppMode (← mod?.elim jsRoot pure)) matches .server _
  let modeTag := if isSrvOnly then (if mOpts.staticDir?.isSome then "   (Native + Static)" else "   (Native API)") else if st.isNative then "   (Native + SSR + HMR)" else "   (HMR)"
  IO.println (green s!"\nqed dev → http://localhost:{port}{modeTag}{devAuthNote}   ({watchTag}; Ctrl-C to stop)\n")
  devWatchLoop hooks qh port sseUrl (parsePort port) sse? devEnv mod? st

end Qed.Cli
end
