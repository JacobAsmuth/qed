import Js.Backend
import Qed.Deploy
import QedElab.Cloud.Elab
import Qed.Cloud.GcpApi
import Qed.Server.Db.Migrate
open Lean

def parseEntry (s : String) : Name × String :=
  match s.splitOn ":" with | [d] => (d.toName, d) | [d, e] => (d.toName, e) | _ => (s.toName, s)

def splitDashes : List String → List String × List String
  | [] => ([], []) | "--" :: rest => ([], rest) | a :: rest => let (h, t) := splitDashes rest; (a :: h, t)

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def orThrow {α : Type} : Except String α → IO α | .ok v => pure v | .error e => fail e

private def readNameMapExt {α : Type} [Inhabited α] (ext : SimplePersistentEnvExtension α (NameMap α))
    (keyOf : α → Name) (env : Environment) : NameMap α :=
  env.header.moduleNames.size.fold (init := {}) fun i _ acc =>
    (ext.getModuleEntries env i).foldl (fun m x => m.insert (keyOf x) x) acc

private def isStrictlyInsideDir (realDir realPath : System.FilePath) : Bool :=
  let base := realDir.toString
  realPath.toString.startsWith (if base.endsWith "/" then base else base ++ "/")

private def findOLeanMetaIn (sp : SearchPath) (modName : Name) : IO (System.FilePath × IO.FS.Metadata) := do
  let rel := modToFilePath "." modName "olean"
  for dir in sp do
    let p := dir / rel
    if let some smd ← try some <$> p.symlinkMetadata catch _ => pure none then return (p, smd)
  let p ← Lean.findOLean modName
  return (p, ← p.symlinkMetadata)

private def filterSpForRoot (sp : SearchPath) (root : String) : IO SearchPath := do
  let mut out : SearchPath := []
  for dir in sp do
    if ← (dir / root).pathExists then out := out ++ [dir]
    else if ← (dir / (root ++ ".olean")).pathExists then out := out ++ [dir]
  return if out.isEmpty then sp else out

private structure ModuleStamp where
  realPath : String
  byteSize : UInt64
  modSec   : Int
  modNsec  : UInt32

private abbrev Hash128 := UInt64 × UInt64

private def hMixU64 (h : Hash128) (v : UInt64) : Hash128 :=
  ((h.1 ^^^ v) * 1099511628211, (h.2 ^^^ (v + 0x9e3779b97f4a7c15)) * 0xbf58476d1ce4e5b9)

private def hMixStr (h : Hash128) (s : String) : Hash128 :=
  hMixU64 (s.toUTF8.data.foldl (init := h) fun (a, b) c =>
    let u := c.toUInt64
    ((a ^^^ u) * 1099511628211, (b ^^^ (u + 31)) * 0x9e3779b97f4a7c15)) s.utf8ByteSize.toUInt64

private def hash128Hex (h : Hash128) : String :=
  let digits : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  let hex (x : UInt64) : String :=
    String.ofList <| (List.range 16).map fun i => digits[((x >>> UInt64.ofNat ((15 - i) * 4)) &&& 0xF).toNat]!
  hex h.1 ++ hex h.2

private def parseHexU64 (s : String) : Option UInt64 :=
  if s.length != 16 then none else
    s.toList.foldlM (init := (0 : UInt64)) fun acc c =>
      let d? : Option UInt64 :=
        if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat).toUInt64
        else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt64
        else none
      d?.map fun d => (acc <<< 4) ||| d

private def parseHash128Hex (s : String) : Option Hash128 :=
  if s.length != 32 then none else do
    let a ← parseHexU64 (s.take 16).toString
    let b ← parseHexU64 (s.drop 16).toString
    return (a, b)

private def hashStamp (h : Hash128) (st : ModuleStamp) : Hash128 :=
  hMixU64 (hMixU64 (hMixU64 (hMixStr h st.realPath) st.byteSize) (UInt64.ofInt st.modSec)) st.modNsec.toUInt64

private def verifyProvenanceSlice (spByRoot : Std.HashMap Name SearchPath) (spDefault : SearchPath)
    (sysLibReal : System.FilePath) (fwRoot? : Option System.FilePath) (mods : Array Name) : IO (Array (Option ModuleStamp)) := do
  let checkOlean (dirCache : Std.HashMap String System.FilePath) (modName : Name) (kind : String) (root : System.FilePath) (label : String) :
      IO (ModuleStamp × Std.HashMap String System.FilePath) := do
    let (p, smd) ← findOLeanMetaIn (spByRoot.getD modName.getRoot spDefault) modName
    let (oleanReal, md, dirCache) ← if smd.type == .file then
        match p.parent, p.fileName with
        | some parent, some fn =>
            let pk := parent.toString
            match dirCache.get? pk with
            | some r => pure (r / fn, smd, dirCache)
            | none => let r ← IO.FS.realPath parent; pure (r / fn, smd, dirCache.insert pk r)
        | _, _ => pure (← IO.FS.realPath p, smd, dirCache)
      else
        let r ← IO.FS.realPath p
        pure (r, ← r.metadata, dirCache)
    if !isStrictlyInsideDir root oleanReal then
      fail s!"module provenance gate: {kind} module `{modName}` resolved to `{oleanReal}` outside {label} `{root}`"
    return ({ realPath := oleanReal.toString, byteSize := md.byteSize, modSec := md.modified.sec, modNsec := md.modified.nsec }, dirCache)
  let mut dirCache : Std.HashMap String System.FilePath := {}
  let mut stamps : Array (Option ModuleStamp) := Array.mkEmpty mods.size
  for modName in mods do
    if Js.isToolchainModule modName then
      let (st, dc) ← checkOlean dirCache modName "toolchain" sysLibReal "Lean sysroot"
      dirCache := dc; stamps := stamps.push (some st)
    else if Js.isFrameworkModule modName then
      let some fwRoot := fwRoot? | fail s!"module provenance gate: missing canonical `Qed.olean`"
      let (st, dc) ← checkOlean dirCache modName "framework" fwRoot "Qed library"
      dirCache := dc; stamps := stamps.push (some st)
    else
      stamps := stamps.push none
  return stamps

private def verifyModuleProvenance (env : Environment) : IO (Array (Option ModuleStamp)) := do
  let sp ← Lean.searchPathRef.get
  let sysLibReal ← IO.FS.realPath ((← Lean.findSysroot) / "lib" / "lean")
  let mods := env.header.moduleNames
  let needFw := mods.any Js.isFrameworkModule
  let fwRoot? ← if !needFw then pure none else do
    let appReal ← IO.FS.realPath (← IO.appPath)
    let some buildDir := appReal.parent.bind (·.parent) | fail s!"module provenance gate: cannot resolve Qed build root from `{appReal}`"
    let cand := buildDir / "lib" / "lean"
    if !(← (cand / "Qed.olean").pathExists) then fail s!"module provenance gate: missing canonical `Qed.olean` under `{cand}`"
    pure (some (← IO.FS.realPath cand))
  let mut spByRoot : Std.HashMap Name SearchPath := {}
  for r in #[`Init, `Std, `Lean, `Lake, `Qed, `QedElab, `Js, `Cli] do
    spByRoot := spByRoot.insert r (← filterSpForRoot sp r.toString)
  if mods.size < 256 then verifyProvenanceSlice spByRoot sp sysLibReal fwRoot? mods
  else
    let nW := 4; let chunk := (mods.size + nW - 1) / nW
    let mut tasks : Array (Task (Except IO.Error (Array (Option ModuleStamp)))) := #[]
    for w in [:nW] do
      let s := w * chunk; let e := min mods.size (s + chunk)
      if s < e then tasks := tasks.push (← IO.asTask (verifyProvenanceSlice spByRoot sp sysLibReal fwRoot? (mods.extract s e)))
    let mut out : Array (Option ModuleStamp) := Array.mkEmpty mods.size
    for t in tasks do out := out ++ (← IO.ofExcept (← IO.wait t))
    return out

private structure VerifyCacheCtx where
  cachePath?      : Option System.FilePath := none
  exeKey          : String := ""
  merkleKeys      : Array (Option Hash128) := #[]
  diskMap         : Std.HashMap String (Hash128 × Nat) := {}
  testedAxiomMods : Array Bool := #[]
  hints           : Js.VerifyHints := {}

private def resolveVerifyCachePath : IO (Option System.FilePath) := do
  if (← IO.getEnv "QED_NO_VERIFY_CACHE") == some "1" then return none
  let lakeBuild : System.FilePath := ".lake" / "build"
  if ← lakeBuild.pathExists then return some (lakeBuild / "qed_verify_cache.v1")
  let qedDir : System.FilePath := ".qed"
  if ← qedDir.pathExists then return some (qedDir / "verify_cache.v1")
  return none

private def loadVerifyCacheCtx (env : Environment) (stamps : Array (Option ModuleStamp)) : IO VerifyCacheCtx := do
  let some cachePath ← resolveVerifyCachePath | return {}
  let exeKey ← try
      let appReal ← IO.FS.realPath (← IO.appPath)
      let md ← appReal.metadata
      let st : ModuleStamp := { realPath := appReal.toString, byteSize := md.byteSize, modSec := md.modified.sec, modNsec := md.modified.nsec }
      pure (hash128Hex (hashStamp (hMixStr (14695981039346656037, 0x243f6a8885a308d3) "qed_verify_cache_v1") st))
    catch _ => return {}
  let (modNames, modData) := (env.header.moduleNames, env.header.moduleData)
  let n := min (min modNames.size modData.size) stamps.size
  let mut idxMap : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity n
  for i in [:n] do idxMap := idxMap.insert modNames[i]! i
  let mut merkleKeys : Array (Option Hash128) := Array.mkEmpty n
  for i in [:n] do
    match stamps[i]! with
    | none => merkleKeys := merkleKeys.push none
    | some st =>
        let mut h := hashStamp (hMixStr (14695981039346656037, 0x243f6a8885a308d3) modNames[i]!.toString) st
        let mut ok := true
        for imp in modData[i]!.imports do
          match idxMap.get? imp.module with
          | some j =>
              if j < merkleKeys.size then
                match merkleKeys[j]! with
                | some ih => h := hMixU64 (hMixU64 h ih.1) ih.2
                | none => ok := false
              else ok := false
          | none => ok := false
        merkleKeys := merkleKeys.push (if ok then some h else none)
  let diskMap : Std.HashMap String (Hash128 × Nat) ← try
      if !(← cachePath.pathExists) then pure {}
      else
        let lines := (← IO.FS.readFile cachePath).splitOn "\n"
        match lines with
        | hdr :: rest =>
            if hdr.trimAscii.toString != exeKey then pure {}
            else
              let mut mp : Std.HashMap String (Hash128 × Nat) := Std.HashMap.emptyWithCapacity rest.length
              for ln in rest do
                match ln.splitOn "\t" with
                | [mn, hxs, fls] =>
                    if let (some h128, some fl) := (parseHash128Hex hxs, fls.trimAscii.toString.toNat?) then
                      mp := mp.insert mn (h128, fl)
                | _ => pure ()
              pure mp
        | [] => pure {}
    catch _ => pure {}
  let mut cleanAx : Array Bool := Array.mkEmpty n
  let mut testedAx : Array Bool := Array.mkEmpty n
  let mut verFw : Array Bool := Array.mkEmpty n
  for i in [:n] do
    let m := modNames[i]!
    let (ax, tst, fw) := if m.getRoot == `Lean || m.getRoot == `Lake then (false, false, false)
      else match merkleKeys[i]! with
      | some h128 => match diskMap.get? m.toString with
          | some (dh, fl) => if dh == h128 then ((fl &&& 2) != 0, (fl &&& 4) != 0, Js.isFrameworkModule m && (fl &&& 1) != 0) else (false, false, false)
          | none => (false, false, false)
      | none => (false, false, false)
    cleanAx := cleanAx.push ax; testedAx := testedAx.push tst; verFw := verFw.push fw
  return { cachePath? := some cachePath, exeKey, merkleKeys, diskMap, testedAxiomMods := testedAx, hints := { cleanAxiomMods := cleanAx, verifiedFwMods := verFw } }

private def saveVerifyCacheCtx (env : Environment) (ctx : VerifyCacheCtx) (verifiedFwAll : Bool) (populateCleanAxioms : Bool := true) : IO Unit := do
  let some cachePath := ctx.cachePath? | return
  let modNames := env.header.moduleNames
  let n := min modNames.size ctx.merkleKeys.size
  let mut fwNow : Array Bool := Array.mkEmpty n
  let mut needFwSave := false
  let mut needAxCompute := false
  for i in [:n] do
    let m := modNames[i]!
    let isFw := Js.isFrameworkModule m
    let curFw := ctx.hints.verifiedFwMods.getD i false
    let nowFw := isFw && (verifiedFwAll || curFw)
    fwNow := fwNow.push nowFw
    if ctx.merkleKeys[i]!.isSome then
      if nowFw && !curFw then needFwSave := true
      if populateCleanAxioms && !ctx.testedAxiomMods.getD i false && Js.isAxiomCacheTarget m nowFw then needAxCompute := true
  if !needFwSave && !needAxCompute then return
  let cleanAxNow := if needAxCompute then Js.computeCleanAxiomMods env ctx.hints.cleanAxiomMods fwNow else ctx.hints.cleanAxiomMods
  let mut mp := ctx.diskMap
  let mut changed := false
  for i in [:n] do
    if let some h128 := ctx.merkleKeys[i]! then
      let m := modNames[i]!
      let tested := ctx.testedAxiomMods.getD i false || (needAxCompute && Js.isAxiomCacheTarget m fwNow[i]!)
      let fl := (if fwNow[i]! then 1 else 0) ||| (if cleanAxNow.getD i false then 2 else 0) ||| (if tested then 4 else 0)
      if fl != 0 then
        let mn := m.toString
        if mp.get? mn != some (h128, fl) then mp := mp.insert mn (h128, fl); changed := true
  if !changed then return
  try
    let mut lines : Array String := Array.mkEmpty (mp.size + 1)
    lines := lines.push ctx.exeKey
    for (mn, h128, fl) in mp.toList do lines := lines.push s!"{mn}\t{hash128Hex h128}\t{fl}"
    let tmp : System.FilePath := cachePath.toString ++ s!".{← IO.monoNanosNow}.tmp"
    IO.FS.writeFile tmp ("\n".intercalate lines.toList ++ "\n")
    IO.FS.rename tmp cachePath
  catch _ => pure ()

private def stubDirPath : IO System.FilePath := do
  let lb : System.FilePath := ".lake" / "build"
  if ← lb.pathExists then return lb
  let qd : System.FilePath := ".qed"
  if ← qd.pathExists then return qd
  return System.FilePath.mk ((← IO.getEnv "TMPDIR").getD "/tmp")

private def ensureEmptyStubOlean : IO System.FilePath := do
  let dir ← stubDirPath
  let p := dir / s!"qed_empty_stub_{Lean.githash}.olean"
  if ← p.pathExists then return p
  let tmp : System.FilePath := p.toString ++ s!".{← IO.monoNanosNow}.tmp"
  let emptyMd : ModuleData := {
    imports := #[], extraConstNames := #[], constNames := #[], constants := #[], entries := #[], isModule := false
  }
  Lean.saveModuleData tmp `__qed_empty_stub emptyMd
  try IO.FS.rename tmp p catch _ => try IO.FS.removeFile tmp catch _ => pure ()
  return p

private partial def collectToolchainArtsDir (dir : System.FilePath) (pfx : Name)
    (stubArt? : Option ImportArtifacts)
    (acc : NameMap ImportArtifacts × NameMap ImportArtifacts) :
    IO (NameMap ImportArtifacts × NameMap ImportArtifacts) := do
  if !(← dir.isDir) then return acc
  let entries ← dir.readDir
  let mut fileNames : Std.HashSet String := Std.HashSet.emptyWithCapacity entries.size
  for e in entries do fileNames := fileNames.insert e.fileName
  let mut (accExp, accPriv) := acc
  for e in entries do
    let fn := e.fileName
    let p := e.path
    if fn.endsWith ".olean" then
      let stem := (fn.dropEnd 6).toString
      let modName := Name.str pfx stem
      match stubArt? with
      | some s =>
          accExp := accExp.insert modName s
          accPriv := accPriv.insert modName s
      | none =>
          let irParts := if fileNames.contains (stem ++ ".ir.sig") && fileNames.contains (stem ++ ".ir") then
              #[p.withExtension "ir.sig", p.withExtension "ir"]
            else #[]
          let expArt := ImportArtifacts.ofArrays #[#[p], irParts]
          let privArt := if fileNames.contains (stem ++ ".olean.server") && fileNames.contains (stem ++ ".olean.private") then
              ImportArtifacts.ofArrays #[#[p, p.withExtension "olean.server", p.withExtension "olean.private"], irParts]
            else expArt
          accExp := accExp.insert modName expArt
          accPriv := accPriv.insert modName privArt
    else if !fn.contains '.' then
      if ← p.isDir then
        (accExp, accPriv) ← collectToolchainArtsDir p (Name.str pfx fn) stubArt? (accExp, accPriv)
  return (accExp, accPriv)

private def exportedOleanArt (olean : System.FilePath) (withPriv : Bool := false) : IO ImportArtifacts := do
  let oleanParts ← if withPriv then
      let srv := olean.withExtension "olean.server"; let priv := olean.withExtension "olean.private"
      let hasPriv ← if ← srv.pathExists then priv.pathExists else pure false
      pure (if hasPriv then #[olean, srv, priv] else #[olean])
    else pure #[olean]
  let irSig := olean.withExtension "ir.sig"; let ir := olean.withExtension "ir"
  let hasIr ← if ← irSig.pathExists then ir.pathExists else pure false
  return ImportArtifacts.ofArrays #[oleanParts, if hasIr then #[irSig, ir] else #[]]

private def importExportedCore (rootImps : Array Import) (arts : NameMap ImportArtifacts) : IO Environment := do
  let (_, st) ← (importModulesCore rootImps (globalLevel := .exported) (arts := arts) (isExported := false)).run
  finalizeImport st rootImps {} (trustLevel := 1024) (leakEnv := true) (loadExts := false) (level := .exported) (isModule := false)

private def insertRootToolchainArt (sysLib : System.FilePath) (root : Name)
    (stubArt? : Option ImportArtifacts)
    (acc : NameMap ImportArtifacts × NameMap ImportArtifacts) :
    IO (NameMap ImportArtifacts × NameMap ImportArtifacts) := do
  let stem := root.toString; let olean := sysLib / (stem ++ ".olean")
  let mut (accExp, accPriv) := acc
  if ← olean.pathExists then
    match stubArt? with
    | some s =>
        accExp := accExp.insert root s
        accPriv := accPriv.insert root s
    | none =>
        accExp := accExp.insert root (← exportedOleanArt olean false)
        accPriv := accPriv.insert root (← exportedOleanArt olean true)
  collectToolchainArtsDir (sysLib / stem) root stubArt? (accExp, accPriv)

initialize toolchainArtsCacheRef : IO.Ref (Option (NameMap ImportArtifacts × NameMap ImportArtifacts × NameMap ImportArtifacts)) ← IO.mkRef none

private def getToolchainArts : IO (NameMap ImportArtifacts × NameMap ImportArtifacts × NameMap ImportArtifacts) := do
  if let some cached ← toolchainArtsCacheRef.get then return cached
  let sysLib := (← Lean.findSysroot) / "lib" / "lean"
  let emptyStub ← ensureEmptyStubOlean
  let stubArt := ImportArtifacts.ofArrays #[#[emptyStub], #[emptyStub]]
  let mut pair : NameMap ImportArtifacts × NameMap ImportArtifacts := ({}, {})
  pair ← insertRootToolchainArt sysLib `Lean (some stubArt) pair
  pair ← insertRootToolchainArt sysLib `Lake (some stubArt) pair
  pair ← insertRootToolchainArt sysLib `Init none pair
  pair ← insertRootToolchainArt sysLib `Std none pair
  let stubAll := pair.1.foldl (init := ({} : NameMap ImportArtifacts)) fun acc m _ => acc.insert m stubArt
  let res := (pair.1, pair.2, stubAll)
  toolchainArtsCacheRef.set (some res)
  return res

private def initExportedAxiomsExt (env : Environment) : IO Environment := do
  let pExts ← Lean.persistentEnvExtensionsRef.get
  let mut env := env
  for extDescr in pExts do
    match extDescr.name with
    | .str _ "exportedAxiomsExt" =>
        let s := extDescr.toEnvExtension.getState (asyncMode := .sync) env
        let newState ← extDescr.addImportedFn s.importedEntries { env := env, opts := {} }
        env := extDescr.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged) env { s with state := newState }
    | _ => pure ()
  return env

private def anyRootIsModule (modNames : Array Name) : IO Bool := do
  for m in modNames do
    let olean ← Lean.findOLean m
    if ← (OLeanLevel.private.adjustFileName olean).pathExists then return true
  return false

private def importWithRootWrapper (arts : NameMap ImportArtifacts)
    (modAllRoots modPubRoots nonModRoots : Array Name) : IO Environment := do
  let modImps :=
    (modAllRoots.map fun m => ({ module := m, isExported := true, isMeta := true, importAll := true } : Import)) ++
    (modPubRoots.map fun m => ({ module := m, isExported := true, isMeta := true, importAll := false } : Import))
  if nonModRoots.isEmpty then
    return ← importExportedCore modImps arts
  let rootPath := (← stubDirPath) / s!"qed_root_{← IO.monoNanosNow}.olean"
  let rootMd : ModuleData := {
    imports := nonModRoots.map fun m => ({ module := m, isExported := true, isMeta := true, importAll := false } : Import)
    extraConstNames := #[], constNames := #[], constants := #[], entries := #[], isModule := true
  }
  Lean.saveModuleData rootPath `__qed_root rootMd
  let rootImps := modImps.push ({ module := `__qed_root, isExported := true, isMeta := true, importAll := false } : Import)
  try
    let env ← importExportedCore rootImps (arts.insert `__qed_root (ImportArtifacts.ofArrays #[#[rootPath], #[]]))
    try IO.FS.removeFile rootPath catch _ => pure ()
    return env
  catch e =>
    try IO.FS.removeFile rootPath catch _ => pure ()
    throw e

private def discoverAndImportModules (modNames : Array Name)
    (artsExp artsPriv stubAll : NameMap ImportArtifacts) (skipQed : Bool) : IO Environment := do
  let wantElab := modNames.any (·.getRoot == `QedElab)
  let discImps := modNames.map fun m => ({ module := m, isMeta := wantElab } : Import)
  let (_, stDisc) ← (importModulesCore discImps (globalLevel := .private) (arts := stubAll)).run
  let envDisc ← finalizeImport stDisc discImps {} (trustLevel := 1024) (leakEnv := false) (loadExts := false)
  let (mNames, mData) := (envDisc.header.moduleNames, envDisc.header.moduleData)
  let n := min mNames.size mData.size
  let mut modAllRoots : Array Name := #[]
  let mut modPubRoots : Array Name := #[]
  let mut nonModRoots : Array Name := #[]
  let mut needTcPriv := false
  let mut needFwPriv := false
  for i in [:n] do
    let m := mNames[i]!
    if !Js.isToolchainModule m && (wantElab || m.getRoot != `QedElab) then
      let md := mData[i]!
      if md.isModule then
        if !skipQed || !Js.isFrameworkModule m then
          modAllRoots := modAllRoots.push m
          if !needTcPriv && md.imports.any (fun imp => imp.importAll && Js.isToolchainModule imp.module) then
            needTcPriv := true
          if !needFwPriv && md.imports.any (fun imp => imp.importAll && Js.isFrameworkModule imp.module) then
            needFwPriv := true; needTcPriv := true
        else if modNames.contains m then
          modPubRoots := modPubRoots.push m
      else nonModRoots := nonModRoots.push m
  let mut arts := if needTcPriv then artsPriv else artsExp
  if !wantElab then
    if let some stubArt := stubAll.find? `Lean then
      arts := arts.insert `QedElab stubArt
  if skipQed && !needFwPriv then
    for i in [:n] do
      let m := mNames[i]!
      if Js.isFrameworkModule m && m.getRoot != `QedElab && mData[i]!.isModule then
        let ol ← Lean.findOLean m
        arts := arts.insert m (← exportedOleanArt ol false)
  importWithRootWrapper arts modAllRoots modPubRoots nonModRoots

private def hasUnupgradedNonTcModule (env : Environment) : Bool :=
  let (mNames, mData) := (env.header.moduleNames, env.header.moduleData)
  (min mNames.size mData.size).any fun i _ =>
    let m := mNames[i]!
    m != `__qed_root && !Js.isToolchainModule m && mData[i]!.isModule

private def importRaw (mods : List String) (skipQed : Bool := false) : IO Environment := do
  let modNames := (mods.map String.toName).toArray
  if modNames.any fun m => let r := m.getRoot; r == `Lean || r == `Lake then
    return ← importModules (modNames.map fun m => ({ module := m } : Import)) {} (trustLevel := 1024) (leakEnv := true) (loadExts := false)
  let (artsExp, artsPriv, stubAll) ← getToolchainArts
  let wantElab := modNames.any (·.getRoot == `QedElab)
  let env ← if ← anyRootIsModule modNames then
      discoverAndImportModules modNames artsExp artsPriv stubAll skipQed
    else
      let fastArts := if !wantElab then (stubAll.find? `Lean).elim artsExp (artsExp.insert `QedElab ·) else artsExp
      let fastEnv ← importWithRootWrapper fastArts #[] #[] modNames
      if hasUnupgradedNonTcModule fastEnv then discoverAndImportModules modNames artsExp artsPriv stubAll skipQed else pure fastEnv
  initExportedAxiomsExt env

private def loadEnvWithCache (mods : List String) (skipQed : Bool := false) : IO (Environment × VerifyCacheCtx) := do
  let env ← importRaw mods skipQed
  let stamps ← verifyModuleProvenance env
  let ctx ← loadVerifyCacheCtx env stamps
  return (env, ctx)

private def loadEnv (mods : List String) (skipQed : Bool := false) : IO Environment := do
  let env ← importRaw mods skipQed; discard <| verifyModuleProvenance env; return env

private structure JsCliFlags where
  min : Bool := false
  sourceMap : Bool := false
  skipVerify : Bool := false
  skipQed : Bool := false
  rt? : Option String := none
  css? : Option (String × String) := none
  deployOut? : Option (String × String) := none
  runApp? : Option String := none
  verifyMods : List String := []
  assetsDir? : Option String := none
  deployName? : Option String := none
  dbName? : Option String := none

private def parseJsFlags : List String → JsCliFlags → Except String (JsCliFlags × List String)
  | [], f => .ok (f, [])
  | "--min" :: r, f => parseJsFlags r { f with min := true }
  | "--sourcemap" :: r, f => parseJsFlags r { f with sourceMap := true }
  | "--skip-verify" :: r, f => parseJsFlags r { f with skipVerify := true }
  | "--skip-qed" :: r, f => parseJsFlags r { f with skipQed := true }
  | "--rt" :: p :: r, f => parseJsFlags r { f with rt? := some p }
  | "--run-app" :: a :: r, f => parseJsFlags r { f with runApp? := some a }
  | "--assets-dir" :: d :: r, f => parseJsFlags r { f with assetsDir? := some d }
  | "--deploy" :: n :: r, f => parseJsFlags r { f with deployName? := some n }
  | "--db" :: n :: r, f => parseJsFlags r { f with dbName? := some n }
  | "--verify-mods" :: ms :: r, f => parseJsFlags r { f with verifyMods := f.verifyMods ++ (ms.splitOn ",").filter (!·.isEmpty) }
  | "--css" :: cp :: ad :: r, f => parseJsFlags r { f with css? := some (cp, ad) }
  | "--deploy-manifest" :: outJson :: rootMod :: r, f => parseJsFlags r { f with deployOut? := some (outJson, rootMod) }
  | ["--css"], _ | ["--css", _], _ => .error "missing arguments for `--css <out.css> <appDecl>`"
  | ["--deploy-manifest"], _ | ["--deploy-manifest", _], _ => .error "missing arguments for `--deploy-manifest <out.json> <rootMod>`"
  | [a], f => if ["--rt", "--run-app", "--assets-dir", "--deploy", "--db", "--verify-mods"].contains a then .error s!"missing argument for `{a}`" else .ok (f, [a])
  | a :: r, f => do let (f', rem) ← parseJsFlags r f; return (f', a :: rem)

private def writeFileMkdir (path : System.FilePath) (content : String) : IO Unit := do
  if let some dir := path.parent then IO.FS.createDirAll dir
  IO.FS.writeFile path content

private def extractMissingIrDecl? (err : String) : Option String :=
  match err.splitOn "no IR for `" with
  | _ :: rest :: _ => match rest.splitOn "`" with | d :: _ => if d.isEmpty then none else some d | _ => none
  | _ => none

private def candidateLeanModsForDecl (sysLib : System.FilePath) (declStr : String) : IO (Array (Name × System.FilePath)) := do
  let tail := match declStr.splitOn "._at_." with
    | [] => declStr
    | parts => parts.getLast!
  if tail.startsWith "_private." then
    match ((tail.drop 9).toString).splitOn ".0." with
    | modStr :: _ =>
        let segs := (modStr.splitOn ".").toArray
        if segs.size >= 2 && (segs[0]! == "Lean" || segs[0]! == "Lake") then
          let modName := segs.foldl Name.mkStr .anonymous
          let olean := System.FilePath.mk ((segs.foldl (init := sysLib) fun p s => p / s).toString ++ ".olean")
          if ← olean.pathExists then return #[(modName, olean)]
    | _ => pure ()
  let segs := (tail.splitOn ".").toArray
  if segs.size < 2 || (segs[0]! != "Lean" && segs[0]! != "Lake") then return #[]
  let rec go : Nat → IO (Array (Name × System.FilePath))
    | 0 | 1 => return #[]
    | k + 2 => do
        let pref := segs.extract 0 (k + 2)
        let modName := pref.foldl Name.mkStr .anonymous
        let relDir := pref.foldl (init := sysLib) fun p s => p / s
        let olean := System.FilePath.mk (relDir.toString ++ ".olean")
        let mut out : Array (Name × System.FilePath) := #[]
        let mut seen : Std.HashSet Name := {}
        if ← olean.pathExists then out := out.push (modName, olean); seen := seen.insert modName
        if ← relDir.isDir then
          for e in ← relDir.readDir do
            if e.fileName.endsWith ".olean" then
              let m := Name.str modName (e.fileName.dropEnd 6).toString
              if !seen.contains m then out := out.push (m, e.path); seen := seen.insert m
        if !out.isEmpty then return out
        go (k + 1)
  go segs.size

private structure PrivTcCache where
  loaded  : Bool := false
  checked : Std.HashSet Name := {}
  partials : Std.HashSet Name := {}
  byMod   : Std.HashMap Name (Array Name) := {}
  deriving Inhabited

initialize privTcCacheRef : IO.Ref PrivTcCache ← IO.mkRef {}

private def resolvePrivTcCachePath : IO (Option System.FilePath) := do
  if (← IO.getEnv "QED_NO_VERIFY_CACHE") == some "1" then return none
  let lb : System.FilePath := ".lake" / "build"
  if ← lb.pathExists then return some (lb / s!"qed_tc_partials_{Lean.githash}.v1")
  let qd : System.FilePath := ".qed"
  if ← qd.pathExists then return some (qd / s!"qed_tc_partials_{Lean.githash}.v1")
  return none

private def getPrivTcCache : IO PrivTcCache := do
  let cur ← privTcCacheRef.get
  if cur.loaded then return cur
  let mut st : PrivTcCache := { loaded := true }
  if let some cp ← resolvePrivTcCachePath then
    try
      if ← cp.pathExists then
        for ln in (← IO.FS.readFile cp).splitOn "\n" do
          match ln.splitOn "\t" with
          | [modStr, rest] =>
              if !modStr.isEmpty then
                let m := modStr.toName
                let ps := if rest.isEmpty then #[] else (((rest.splitOn ",").filter (!·.isEmpty)).map String.toName).toArray
                let pSet := ps.foldl (init := st.partials) fun s n => s.insert n
                st := { st with checked := st.checked.insert m, byMod := st.byMod.insert m ps, partials := pSet }
          | _ => pure ()
    catch _ => pure ()
  privTcCacheRef.set st
  return st

private def savePrivTcCache (st : PrivTcCache) : IO Unit := do
  let some cp ← resolvePrivTcCachePath | return
  try
    let mut lines : Array String := Array.mkEmpty st.byMod.size
    for (m, ps) in st.byMod.toList do
      lines := lines.push s!"{m}\t{",".intercalate (ps.toList.map Name.toString)}"
    let tmp : System.FilePath := cp.toString ++ s!".{← IO.monoNanosNow}.tmp"
    IO.FS.writeFile tmp ("\n".intercalate lines.toList ++ "\n")
    IO.FS.rename tmp cp
  catch _ => pure ()

private def inspectToolchainPrivatePartials (pm : Name) : IO (Array Name) := do
  let (_, _, stubAll) ← getToolchainArts
  let olean ← Lean.findOLean pm
  let sFile := OLeanLevel.server.adjustFileName olean
  let pFile := OLeanLevel.private.adjustFileName olean
  let hasPriv ← if ← sFile.pathExists then pFile.pathExists else pure false
  if !hasPriv then return #[]
  let privArt := ImportArtifacts.ofArrays #[#[olean, sFile, pFile], #[]]
  let imps := #[({ module := pm, importAll := true } : Import)]
  let (_, st) ← (importModulesCore imps (globalLevel := .private) (arts := stubAll.insert pm privArt)).run
  let envPriv ← finalizeImport st imps {} (trustLevel := 1024) (leakEnv := false) (loadExts := false)
  let some idx := envPriv.header.moduleNames.idxOf? pm | return #[]
  let mut out : Array Name := #[]
  for ci in envPriv.header.moduleData[idx]!.constants do
    if Js.isPrivateTcPartialInMod envPriv ci.name then out := out.push ci.name
  return out

private def ensurePrivTcModInspected (pm : Name) : IO PrivTcCache := do
  let st ← getPrivTcCache
  if st.checked.contains pm then return st
  let ps ← inspectToolchainPrivatePartials pm
  let st' : PrivTcCache := {
    loaded := true, checked := st.checked.insert pm, byMod := st.byMod.insert pm ps,
    partials := ps.foldl (init := st.partials) fun s n => s.insert n }
  privTcCacheRef.set st'
  savePrivTcCache st'
  return st'

private def withPrivTcHints (base : Js.VerifyHints) : IO Js.VerifyHints := do
  let st ← getPrivTcCache
  return { base with checkedPrivTcMods := st.checked, privTcPartials := st.partials }

private def extractNeedTcPriv? (err : String) : Option Name :=
  if err.startsWith Js.needTcPrivPrefix then
    let m := (err.drop Js.needTcPrivPrefix.length).toString.trimAscii.toString
    if m.isEmpty then none else some m.toName
  else none

private def loadLeanModIrIntoEnv (env : Environment) (leanMod : Name) (olean : System.FilePath)
    (stubAll : NameMap ImportArtifacts) : IO Environment := do
  let art ← exportedOleanArt olean
  if art.irParts.isEmpty then return env
  let envOne ← importExportedCore #[{ module := leanMod, isExported := true, isMeta := true, importAll := false }] (stubAll.insert leanMod art)
  let some idx := envOne.header.moduleNames.idxOf? leanMod | return env
  return (Js.moduleIrEntries envOne idx).foldl (init := env) Lean.IR.declMapExt.addEntry

private def runWithVerifyFallback {α : Type} (env : Environment) (baseHints : Js.VerifyHints)
    (f : Environment → Js.VerifyHints → Except String α) : IO (Environment × Except String α) := do
  let hints0 ← withPrivTcHints baseHints
  match f env hints0 with
  | .ok v => return (env, .ok v)
  | .error firstErr =>
      if (extractNeedTcPriv? firstErr).isNone && (extractMissingIrDecl? firstErr).isNone then
        return (env, .error firstErr)
      let sysLib := (← Lean.findSysroot) / "lib" / "lean"
      let (_, _, stubAll) ← getToolchainArts
      let rec go : Nat → Environment → Std.HashSet Name → String → IO (Environment × Except String α)
        | 0, curEnv, _, err => return (curEnv, .error err)
        | fuel + 1, curEnv, loadedIr, err => do
            if let some pm := extractNeedTcPriv? err then
              let st ← ensurePrivTcModInspected pm
              let h := { baseHints with checkedPrivTcMods := st.checked, privTcPartials := st.partials }
              match f curEnv h with
              | .ok v => return (curEnv, .ok v)
              | .error err' => go fuel curEnv loadedIr err'
            else
              let some declStr := extractMissingIrDecl? err | return (curEnv, .error err)
              let targetName := declStr.toName
              let cands ← candidateLeanModsForDecl sysLib declStr
              let mut nextEnv := curEnv
              let mut nextLoaded := loadedIr
              let mut addedAny := false
              for (m, ol) in cands do
                if !nextLoaded.contains m then
                  nextLoaded := nextLoaded.insert m
                  nextEnv ← loadLeanModIrIntoEnv nextEnv m ol stubAll
                  addedAny := true
                  if (Lean.IR.findEnvDecl nextEnv targetName).isSome then break
              if !addedAny then return (nextEnv, .error err)
              let h ← withPrivTcHints baseHints
              match f nextEnv h with
              | .ok v => return (nextEnv, .ok v)
              | .error err' => go fuel nextEnv nextLoaded err'
      go 64 env {} firstErr

private def buildJsBundle (env : Environment) (avail? : Option (Std.HashSet String))
    (outPath : String) (entryArgs : List String) (min sourceMap : Bool)
    (runApp? : Option Name := none) (envVerifiedAll : Bool := false) (hints : Js.VerifyHints := {}) : IO (String × String × String) := do
  let entries := entryArgs.map parseEntry
  if entries.isEmpty && runApp?.isNone then fail "no entry decls given (after `--`)"
  let p : System.FilePath := outPath; let fileName := p.fileName.getD "app.mjs"; let mapName := fileName ++ ".map"
  let (_, res) ← runWithVerifyFallback env hints fun e h =>
    Js.emitProgramWithSourceMap e entries min
      (if sourceMap then fileName else "") (if sourceMap then some mapName else none) runApp? envVerifiedAll h
  let (js, smJson, externs) ← orThrow res
  if let some avail := avail? then orThrow (Js.checkRtExterns avail externs)
  return (js, smJson, mapName)

private def tryImportWithCache (mods : List String) (skipQed : Bool := false) : IO (Option (Environment × VerifyCacheCtx)) := (some <$> loadEnvWithCache mods skipQed) <|> pure none
private def tryImportRaw (mods : List String) (skipQed : Bool := false) : IO (Option Environment) := (some <$> importRaw mods skipQed) <|> pure none

private def verifyLoadedEnv (env : Environment) (ctx : VerifyCacheCtx) (skipFw : Bool) : IO Nat := do
  let (_, res) ← runWithVerifyFallback env ctx.hints fun e h => Js.verifyProjectEnv e skipFw h
  let cnt ← orThrow res
  saveVerifyCacheCtx env ctx (!skipFw)
  return cnt

private partial def verifyModBatch (mods : List String) (skipFw : Bool) : IO Nat := do
  match mods with
  | [] => pure 0
  | [m] => let (env, ctx) ← loadEnvWithCache [m] skipFw; verifyLoadedEnv env ctx skipFw
  | _ => if let some (env, ctx) ← tryImportWithCache mods skipFw then verifyLoadedEnv env ctx skipFw
         else let mid := mods.length / 2; pure ((← verifyModBatch (mods.take mid) skipFw) + (← verifyModBatch (mods.drop mid) skipFw))

private unsafe def evalCssForAppUnsafe (env : Environment) (appName : Name) : IO (String × List String) := do
  let m : MetaM (String × List String) := do
    let appExpr := Lean.mkConst appName
    let cssStr ← Meta.evalExpr String (Lean.mkConst ``String) (← Meta.mkAppM `Qed.renderStyleSheet #[← Meta.mkProjection appExpr `styles])
    let sheets ← try
        Meta.evalExpr (List String) (Lean.mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``String))
          (← Meta.mkProjection appExpr `stylesheets)
      catch _ => pure []
    return (cssStr, sheets)
  return (← m.toIO { fileName := "<qedjs>", fileMap := default } { env }).1

@[implemented_by evalCssForAppUnsafe]
private opaque evalCssForApp (env : Environment) (appName : Name) : IO (String × List String)

private unsafe def evalDbConfigUnsafe (env : Environment) (cfgConst : Name) : IO Qed.Server.Db.DbConfig := do
  let m : MetaM Qed.Server.Db.DbConfig :=
    Meta.evalExpr Qed.Server.Db.DbConfig (Lean.mkConst ``Qed.Server.Db.DbConfig) (Lean.mkConst cfgConst)
  return (← m.toIO { fileName := "<qedjs>", fileMap := default } { env }).1

@[implemented_by evalDbConfigUnsafe]
private opaque evalDbConfig (env : Environment) (cfgConst : Name) : IO Qed.Server.Db.DbConfig

private def writeCssOutput (outPath cssStr : String) (sheets : List String) : IO Unit := do
  let p : System.FilePath := outPath
  if !cssStr.isEmpty then writeFileMkdir p cssStr; IO.println "HAS_CSS:1"
  else
    if ← p.pathExists then try IO.FS.removeFile p catch _ => pure ()
    IO.println "HAS_CSS:0"
  for s in sheets do let t := s.trimAscii.toString; if !t.isEmpty then IO.println s!"STYLESHEET:{t}"

private def guessDeployAssetMime (name : String) : Option String :=
  #[(".mjs", "text/javascript; charset=utf-8"), (".js", "text/javascript; charset=utf-8"),
    (".css", "text/css; charset=utf-8"), (".html", "text/html; charset=utf-8"),
    (".map", "application/json; charset=utf-8")].findSome? fun (ext, m) => if name.endsWith ext then some m else none

private partial def scanDeployAssetsRec (realDir curDir : System.FilePath) (relPrefix : String)
    (acc : Array Qed.Deploy.DeployAssetManifest) : IO (Array Qed.Deploy.DeployAssetManifest) := do
  let mut out := acc
  let checkReal (p : System.FilePath) (err : String) : IO System.FilePath := do
    let r ← IO.FS.realPath p; if !isStrictlyInsideDir realDir r then fail err else pure r
  for entry in (← curDir.readDir) do
    let name := entry.fileName; let relPath := if relPrefix.isEmpty then name else s!"{relPrefix}/{name}"
    let smd ← entry.path.symlinkMetadata
    if smd.type == .symlink then
      let reject ← if (guessDeployAssetMime name).isSome then pure true else try entry.path.isDir catch _ => pure false
      if reject then fail s!"asset `{relPath}` is a symlink (rejected)"
    else if smd.type == .dir then
      out ← scanDeployAssetsRec realDir (← checkReal entry.path s!"asset directory `{relPath}` resolves outside `{realDir}`") relPath out
    else if smd.type == .file then
      if let some mime := guessDeployAssetMime name then
        discard <| checkReal entry.path s!"asset `{relPath}` resolves outside `{realDir}` (symlink escape rejected)"
        out := out.push { path := "/" ++ relPath, mime, bytes := smd.byteSize.toNat }
  return out

private def findDeploySpec (env : Environment) (rootMod : String) (deployName? : Option String := none) :
    Except String (Option Qed.Cloud.DeploySpec) :=
  let reg : List (Name × Qed.Cloud.DeployInfo) := (readNameMapExt Qed.Cloud.deployRegistry (·.deployName) env).toList
  let inRoot := (env.getModuleIdx? rootMod.toName).elim [] fun idx => reg.filter fun (_, di) => env.getModuleIdxFor? di.specConst == some idx
  match deployName? with
  | some want =>
      let matchesWant (p : Name × Qed.Cloud.DeployInfo) := p.1.toString == want || p.2.spec.name == want
      ((inRoot.find? matchesWant).orElse fun _ => reg.find? matchesWant).elim
        (.error s!"unknown `deploy` target `{want}` in `{rootMod}`") (fun (_, di) => .ok (some di.spec))
  | none => match inRoot with
      | [] => .ok none | [(_, di)] => .ok (some di.spec)
      | many => .error s!"multiple `deploy` blocks in `{rootMod}` ({String.intercalate ", " (many.map fun (_, di) => di.spec.name)}); pass `--deploy <Name>` to select one"

private def resolveDeployServer (env : Environment) (deploy? : Option Qed.Cloud.DeploySpec) : Option Name :=
  deploy?.bind fun d =>
    ((readNameMapExt Qed.Server.fullstackRegistry (·.fullstackName) env).toList.findSome? fun (n, fi) =>
      if n.toString == d.appName || fi.fullstackName.toString == d.appName then some fi.serverName else none).orElse
    fun _ => (readNameMapExt Qed.serverRegistry (·.serverName) env).toList.findSome? fun (n, si) =>
      if n.toString == d.appName || si.serverName.toString == d.appName then some si.serverName else none

private def toDeployDbManifest (di : Qed.Server.DatabaseInfo) : Qed.Deploy.DeployDbManifest :=
  { shortName := di.shortName, secrets := di.secrets.toList, hasDevFallback := di.hasDevFallback, isManaged := di.isManaged, envSpecs := di.envSpecs
    tables := di.tables.toList.map fun t =>
      { tableName := t.tableName, hasReadPolicy := t.hasReadPolicy, hasInsertPolicy := t.hasInsertPolicy,
        hasUpdatePolicy := t.hasUpdatePolicy, hasDeletePolicy := t.hasDeletePolicy, hasTransInv := t.hasTransInv
        columns := t.columns.toList.map fun c =>
          { name := c.name, isPrimaryKey := c.isPrimaryKey, isImmutable := c.isImmutable, isUnique := c.isUnique, isNullable := c.isNullable, refs? := c.refs? } } }

private def toDeployServerManifest (si : Qed.ServerInfo) : Qed.Deploy.DeployServerManifest :=
  { name := si.serverName.toString, shortName := si.shortName, hasState := si.hasState, ownSecrets := si.ownSecrets.toList, hasHttpRoutes := si.hasHttpRoutes
    methods := si.methods.toList.map fun mt => { name := mt.name, isReadOnly := mt.isReadOnly, requiresAuth := mt.requiresAuth }
    channels := si.channels.toList, jobs := si.jobs.toList }

private def extractFromEnv (env : Environment) (rootMod : String)
    (targetServer? : Option Name := none) (explicitTarget : Bool := false) : Qed.Deploy.DeployManifest :=
  let srvReg := readNameMapExt Qed.serverRegistry (·.serverName) env
  let dbReg := readNameMapExt Qed.Server.databaseRegistry (·.dbName) env
  let authReg := readNameMapExt Qed.Server.authRegistry (·.authName) env
  let extReg := readNameMapExt Qed.Server.externalRegistry (·.serviceName) env
  let modIdx? := env.getModuleIdx? rootMod.toName
  let inRootMod (c : Name) : Bool := match modIdx?, env.getModuleIdxFor? c with
    | some ri, some di => ri == di | _, _ => rootMod.isEmpty || c.toString == rootMod || c.toString.startsWith (rootMod ++ ".")
  let server? : Option Qed.ServerInfo := match targetServer? with
    | some n => srvReg.find? n | none => if explicitTarget then none else (srvReg.toList.find? fun (_, si) => inRootMod (si.serverName ++ `dispatchM)).map Prod.snd
  let databases : List Qed.Server.DatabaseInfo := dbReg.toList.filterMap fun (_, di) =>
    if match server? with | some si => si.databases.contains di.configConst | none => !explicitTarget && inRootMod di.configConst then some di else none
  let authInfo? : Option Qed.Server.AuthInfo := match server? with
    | some si => si.authName?.bind authReg.find?
    | none => if explicitTarget then none else (authReg.toList.find? fun (_, ai) => inRootMod ai.configConst).map Prod.snd
  let rawEgress : List String := match server? with
    | some si => si.externalServices.toList.map Prod.snd
    | none => if explicitTarget then [] else extReg.toList.filterMap fun (_, ei) => if inRootMod (ei.serviceName ++ `_qed_external_marker) then some ei.baseOrigin else none
  { version := 1, rootModule := rootMod, mode := if server?.isSome then "fullstack" else "standalone",
    secrets := ((server?.map (·.secrets.toList)).getD [] ++ databases.flatMap (·.secrets.toList) ++ (authInfo?.map (·.secrets.toList)).getD []).eraseDups,
    envVars := (server?.map (·.envVars.toList)).getD [],
    egress := (rawEgress.filter fun o => !o.isEmpty && Qed.Deploy.isValidEgressOrigin o).eraseDups,
    databases := databases.map toDeployDbManifest, auth? := authInfo?.map (·.spec), server? := server?.map toDeployServerManifest }

private def buildDeployManifest (env : Environment) (rootMod : String) (deployName? assetsDir? : Option String) :
    IO (Qed.Deploy.DeployManifest × Option Qed.Cloud.DeploySpec) := do
  let assets ← assetsDir?.elim (pure []) fun d => do
    let dir := System.FilePath.mk d
    if !(← dir.pathExists) then pure [] else
      let rd ← IO.FS.realPath dir; return ((← scanDeployAssetsRec rd rd "" #[]).qsort (·.path < ·.path)).toList
  let deploy? ← orThrow (findDeploySpec env rootMod deployName?)
  let manifest : Qed.Deploy.DeployManifest := { extractFromEnv env rootMod (resolveDeployServer env deploy?) (explicitTarget := deploy?.isSome) with deploy?, assets }
  orThrow manifest.validate; return (manifest, deploy?)

private def prepareDeployManifest (rootMod : String) (rest : List String) (initSkipQed : Bool := false) :
    IO (Nat × Qed.Deploy.DeployManifest × Option Qed.Cloud.DeploySpec × Option String) := do
  let (flags, mods) ← orThrow (parseJsFlags rest { skipQed := initSkipQed })
  let (env, ctx) ← loadEnvWithCache (if mods.isEmpty then [rootMod] else mods) flags.skipQed
  let verifiedDecls ← verifyLoadedEnv env ctx (skipFw := flags.skipQed)
  let (manifest, deploy?) ← buildDeployManifest env rootMod flags.deployName? flags.assetsDir?
  return (verifiedDecls, manifest, deploy?, flags.deployOut?.map (·.1))

private def extractDbSchemaBaseline (rootMod : String) (rest : List String) (initSkipQed : Bool := false) : IO Qed.Server.Db.Migrate.SchemaBaseline := do
  let (flags, mods) ← orThrow (parseJsFlags rest { skipQed := initSkipQed })
  let (env, ctx) ← loadEnvWithCache (if mods.isEmpty then [rootMod] else mods) (flags.skipQed || flags.skipVerify)
  if !flags.skipVerify then discard <| verifyLoadedEnv env ctx (skipFw := flags.skipQed)
  let srvReg := readNameMapExt Qed.serverRegistry (·.serverName) env
  let dbReg := readNameMapExt Qed.Server.databaseRegistry (·.dbName) env
  let isUserConst (c : Name) : Bool := (env.getModuleIdxFor? c).elim true fun idx =>
    (env.header.moduleNames[idx.toNat]?).any fun mn => !Js.isFrameworkModule mn && !Js.isToolchainModule mn
  let (activeServers, rawDbs) ← match flags.deployName? with
    | some want =>
        let some srvName := resolveDeployServer env (← orThrow (findDeploySpec env rootMod (some want)))
          | fail s!"`deploy {want}` does not reference a server in `{rootMod}`"
        let some si := srvReg.find? srvName | fail s!"unknown server `{srvName}` for `deploy {want}`"
        pure ([si], dbReg.toList.filterMap fun (_, di) => if si.databases.contains di.configConst then some di else none)
    | none =>
        let userSrvs := srvReg.toList.filterMap fun (_, si) => if isUserConst (si.serverName ++ `dispatchM) then some si else none
        let srvDbs := userSrvs.flatMap (·.databases.toList)
        pure (userSrvs, dbReg.toList.filterMap fun (_, di) => if srvDbs.contains di.configConst || isUserConst di.configConst then some di else none)
  let sortedRaw := (rawDbs.toArray.qsort fun a b => a.shortName < b.shortName || (a.shortName == b.shortName && a.dbName.toString < b.dbName.toString)).toList
  let dbs ← flags.dbName?.elim (pure sortedRaw) fun want => do
    let matchesDb (di : Qed.Server.DatabaseInfo) := di.shortName == want || di.dbName.toString == want
    let m1 := sortedRaw.filter matchesDb
    if !m1.isEmpty then pure m1 else
      let m2 := dbReg.toList.filterMap fun (_, di) => if matchesDb di then some di else none
      if !m2.isEmpty then pure m2 else fail s!"unknown database `{want}` in `{rootMod}`"
  let authPrimary := activeServers.filterMap fun si => if si.hasOnCreateAccount then si.databases[0]? else none
  let snaps ← dbs.mapM fun di => do
    let encCols := di.tables.toList.filterMap fun t =>
      let ems := t.columns.toList.filterMap fun c => c.encKey?.map fun ek => { colName := c.name, keyEnv := ek.keyEnv, fallback? := ek.fallback?, prevKeys := ek.prevKeys : Qed.Server.Db.Migrate.EncColMeta }
      if ems.isEmpty then none else some (t.tableName, ems)
    return Qed.Server.Db.Migrate.DbSchemaSnap.ofDbConfig (← evalDbConfig env di.configConst) encCols (authPrimary.contains di.configConst)
  return Qed.Server.Db.Migrate.SchemaBaseline.mkChecked rootMod snaps

private def verifyModsAuto (mods : List String) (skipFw : Bool) : IO Nat := do
  if let some (env, ctx) ← tryImportWithCache mods skipFw then verifyLoadedEnv env ctx skipFw
  else let (fw, usr) := mods.partition (Js.isFrameworkModule ·.toName); pure ((← verifyModBatch fw skipFw) + (← verifyModBatch usr skipFw))

private def writeOrPrint (outPath rendered summary : String) : IO Unit := do
  if outPath == "-" then IO.println rendered else writeFileMkdir outPath (rendered ++ "\n"); IO.println s!"wrote {outPath} ({summary})"

private def parseModDecls (usage : String) : List String → IO (String × List String)
  | m :: "--" :: ds | m :: ds => if ds.isEmpty then fail usage else pure (m, ds)
  | [] => fail usage

def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let (preSkip, args) := match args with | "--skip-qed" :: r => (true, r) | _ => (false, args)
  match args with
  | "--emit-deploy-manifest" :: outJson :: rootMod :: rest =>
    let (_, m, _, _) ← prepareDeployManifest rootMod rest preSkip; writeFileMkdir outJson (m.render ++ "\n")
    IO.println s!"wrote {outJson} (mode={m.mode}, secrets={m.secrets.length}, dbs={m.databases.length}, egress={m.egress.length}, auth={m.auth?.isSome})"
  | "--emit-db-schema" :: outJson :: rootMod :: rest =>
    let b ← extractDbSchemaBaseline rootMod rest preSkip
    writeOrPrint outJson (Qed.Json.render (Qed.toJson b)) s!"dbs={b.databases.length}, hash={b.schemaHash}"
  | "--emit-cloud-plan" :: outJson :: rootMod :: envStr :: prStr :: prodProject :: nonProdProject :: tenantStr :: appStr :: buildHash :: rest =>
    let key ← orThrow (Qed.Cloud.DeployKey.mkCheckedStr prodProject nonProdProject tenantStr appStr envStr prStr)
    let (verifiedDecls, manifest, deploy?, manifestOut?) ← prepareDeployManifest rootMod rest preSkip
    if let some mPath := manifestOut? then
      writeFileMkdir mPath (manifest.render ++ "\n")
    let spec := deploy?.getD { name := rootMod, appName := rootMod }; orThrow spec.validate
    let p := Qed.Cloud.compileInfra key buildHash spec manifest
    IO.println s!"kernel-verified {verifiedDecls} declarations across 1 root module(s)"
    writeOrPrint outJson (Qed.Json.render p.toJson) s!"service={p.cloudRunName}, regions={p.regions.length}, secrets={p.secretNames.length}"
  | "--verify-env" :: rest =>
    let skipFw := preSkip || rest.contains "--skip-qed"; let mods := rest.filter (· ≠ "--skip-qed")
    if mods.isEmpty then fail "usage: qedjs --verify-env [--skip-qed] <module>…"
    IO.println s!"kernel-verified {← verifyModsAuto mods skipFw} declarations across {mods.length} root module(s)"
  | "--check-externs" :: rtPath :: rest =>
    let (mods, entryArgs) := splitDashes rest
    if mods.isEmpty || entryArgs.isEmpty then fail "usage: qedjs --check-externs <rt.mjs> <module>… -- <decl>[:<export>]…"
    let (env, ctx) ← loadEnvWithCache mods
    let (_, res) ← runWithVerifyFallback env ctx.hints fun e h => Js.collectProgramExterns e (entryArgs.map (parseEntry · |>.1)) false h
    let (_, externs) ← orThrow res
    orThrow (Js.checkRtExterns (Js.rtExports (← IO.FS.readFile rtPath)) externs)
  | "--check-leak-each" :: rest =>
    let (mod, decls) ← parseModDecls "usage: qedjs --check-leak-each <module> <decl1> [<decl2> ...]" rest
    let mut env ← loadEnv [mod] preSkip; let mut failed := 0
    for decl in decls do
      let (env', res) ← runWithVerifyFallback env {} fun e h => Js.collectProgramExterns e [(parseEntry decl).1] false h
      env := env'
      match res with
      | .error err =>
          let ok := err.contains "client bundle leak gate"
          IO.println s!"{if ok then "PASS" else "FAIL"}\t{decl}\t{err.replace "\n" " "}"
          if !ok then failed := failed + 1
      | .ok _ => IO.println s!"FAIL\t{decl}\tallowed in client bundle (not blocked by client bundle leak gate)"; failed := failed + 1
    if failed > 0 then fail s!"leak gate check failed for {failed}/{decls.length} declaration(s) in `{mod}`"
  | "--verify-decl-each" :: rest =>
    let (mod, decls) ← parseModDecls "usage: qedjs --verify-decl-each <module> [--] <decl1> [<decl2> ...]" rest
    let env ← loadEnv [mod] preSkip
    let (_, res) ← runWithVerifyFallback env {} fun e h => do
      let items ← Js.verifyDeclsInModule e mod.toName (decls.map String.toName) h
      if let some needErr := items.findSome? fun | (_, .error err) => if err.startsWith Js.needTcPrivPrefix then some err else none | _ => none then
        throw needErr
      return items
    for (decl, res) in ← orThrow res do
      match res with | .error err => IO.println s!"REJECT\t{decl}\t{err.replace "\n" " "}" | .ok () => IO.println s!"ALLOW\t{decl}\tok"
  | _ =>
    let (flags, cleanArgs) ← orThrow (parseJsFlags args { skipQed := preSkip })
    match splitDashes cleanArgs with
    | (out :: mods, rest) =>
      let extraMods := flags.verifyMods.filter (!mods.contains ·)
      let doVerify := flags.css?.isSome || flags.deployOut?.isSome || !flags.verifyMods.isEmpty
      let skipQedImp := flags.skipQed || (!doVerify && flags.skipVerify)
      let (env, extraInEnv) ← if extraMods.isEmpty then pure (← importRaw mods skipQedImp, true)
        else if let some combined ← tryImportRaw (mods ++ extraMods) skipQedImp then pure (combined, true) else pure (← importRaw mods skipQedImp, false)
      let stamps ← verifyModuleProvenance env
      let avail? ← flags.rt?.mapM fun rtPath => Js.rtExports <$> IO.FS.readFile rtPath
      let runApp? := flags.runApp?.map (parseEntry · |>.1)
      let cacheCtx ← loadVerifyCacheCtx env stamps
      if doVerify then
        let (_, vRes) ← runWithVerifyFallback env cacheCtx.hints fun e h => Js.verifyProjectEnv e (skipFramework := flags.skipQed) h
        discard <| orThrow vRes
        if !extraInEnv then discard <| verifyModsAuto extraMods flags.skipQed
      let preDeploy? ← if flags.assetsDir?.isNone then
          match flags.deployOut? with
          | some (_, rootMod) => some <$> (·.1) <$> buildDeployManifest env rootMod flags.deployName? none
          | none => pure none
        else pure none
      let (js, smJson, mapName) ← buildJsBundle env avail? out rest flags.min flags.sourceMap runApp? (envVerifiedAll := doVerify && !flags.skipQed) { cacheCtx.hints with skipFramework := skipQedImp }
      let cssRes? ← match flags.css? with
        | some (_, appDecl) => try pure (some (← evalCssForApp env (parseEntry appDecl).1)) catch _ => pure none
        | none => pure none
      if let (some (deployOut, _), some m) := (flags.deployOut?, preDeploy?) then writeFileMkdir deployOut (m.render ++ "\n")
      writeFileMkdir out js
      let mapNote ← if flags.sourceMap then IO.FS.writeFile (System.FilePath.mk (out ++ ".map")) smJson; pure s!" + {mapName} ({smJson.length} bytes)" else pure ""
      IO.println s!"wrote {out} ({js.length} bytes){mapNote}"
      if let some (cssOut, _) := flags.css? then
        match cssRes? with | some (cssStr, sheets) => writeCssOutput cssOut cssStr sheets | none => IO.println "HAS_CSS:0"
      if flags.assetsDir?.isSome then
        if let some (deployOut, rootMod) := flags.deployOut? then
          let (m, _) ← buildDeployManifest env rootMod flags.deployName? flags.assetsDir?
          writeFileMkdir deployOut (m.render ++ "\n")
      saveVerifyCacheCtx env cacheCtx (doVerify && !flags.skipQed) (populateCleanAxioms := doVerify)
    | ([], _) => fail "usage: qedjs [--min] [--sourcemap] [--rt <rt.mjs>] [--run-app <appDecl>] [--css <out.css> <appDecl>] [--deploy-manifest <out.json> <rootMod>] <out.mjs> <module>… -- <decl>[:<export>]…"
