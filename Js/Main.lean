module
import Js.Backend
import Js.TsClient
import Js.VerifyEnv.EnvDecode
import Qed.Deploy
import QedElab.Cloud.Registry
import Qed.Cloud.GcpApi
import Qed.Server.Db.Migrate
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Util.Path
open Lean
open Js.TsClient (readNameMapExt isConstInRootMod)

private def parseEntry (s : String) : Name × String :=
  match s.splitOn ":" with | [d] => (d.toName, d) | [d, e] => (d.toName, e) | _ => (s.toName, s)

private def splitDashes : List String → List String × List String
  | [] => ([], []) | "--" :: rest => ([], rest) | a :: rest => let (h, t) := splitDashes rest; (a :: h, t)

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def orThrow {α : Type} : Except String α → IO α | .ok v => pure v | .error e => fail e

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
  let mut out : Array System.FilePath := #[]
  for dir in sp do
    if ← (dir / root).pathExists then out := out.push dir
    else if ← (dir / (root ++ ".olean")).pathExists then out := out.push dir
  return if out.isEmpty then sp else out.toList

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

private def checkAuxOleanParts (root p : System.FilePath) (modName : Name) (kind label : String) : IO Unit := do
  let base := p.toString
  let stem := if base.endsWith ".olean" then (base.dropEnd 6).toString else base
  for ext in #[".olean.server", ".olean.private", ".ir", ".ir.sig"] do
    let aux := System.FilePath.mk (stem ++ ext)
    if let some _ ← try some <$> aux.symlinkMetadata catch _ => pure none then
      let auxReal ← IO.FS.realPath aux
      if !isStrictlyInsideDir root auxReal then
        fail s!"module provenance gate: {kind} module `{modName}` auxiliary part `{auxReal}` resolved outside {label} `{root}`"

private def resolveTrustedFwRoot : IO System.FilePath := do
  let appReal ← IO.FS.realPath (← IO.appPath)
  let some buildDir := appReal.parent.bind (·.parent) | fail s!"module provenance gate: cannot resolve Qed build root from `{appReal}`"
  let cand := buildDir / "lib" / "lean"
  if !(← (cand / "Qed.olean").pathExists) then fail s!"module provenance gate: missing canonical `Qed.olean` under `{cand}`"
  IO.FS.realPath cand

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
    checkAuxOleanParts root p modName kind label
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
  let fwRoot? ← if !needFw then pure none else some <$> resolveTrustedFwRoot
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

initialize noVerifyCacheRef : IO.Ref Bool ← IO.mkRef false

private def isSymlinkPath (p : System.FilePath) : IO Bool :=
  try return (← p.symlinkMetadata).type == .symlink catch _ => return false

private def nonEmptyEnvStr (k : String) : IO (Option String) := do
  return (← IO.getEnv k).bind fun s => let t := s.trimAscii.toString; if t.isEmpty then none else some t

private def cacheDir? : IO (Option System.FilePath) := do
  let base? : Option System.FilePath ← match ← nonEmptyEnvStr "QED_CACHE_DIR" with
    | some d => pure (some (System.FilePath.mk d))
    | none => pure ((← nonEmptyEnvStr "HOME").map fun h => System.FilePath.mk h / ".qed")
  let some base := base? | return none
  if ← isSymlinkPath base then return none
  let dir := base / "cache"
  if let some smd ← try some <$> dir.symlinkMetadata catch _ => pure none then
    if smd.type != .dir then return none
  else
    try IO.FS.createDirAll dir catch _ => return none
  try IO.setAccessRights dir { user := { read := true, write := true, execution := true } } catch _ => pure ()
  return some dir

private def computeExeKey? (tag : String) : IO (Option String) := do
  try
    let appReal ← IO.FS.realPath (← IO.appPath)
    let md ← appReal.metadata
    let st : ModuleStamp := { realPath := appReal.toString, byteSize := md.byteSize, modSec := md.modified.sec, modNsec := md.modified.nsec }
    return some (hash128Hex (hashStamp (hMixStr (14695981039346656037, 0x243f6a8885a308d3) tag) st))
  catch _ => return none

private def resolveVerifyCachePath : IO (Option System.FilePath) := do
  if ← noVerifyCacheRef.get then return none
  let some d ← cacheDir? | return none
  let p := d / "qed_verify_cache.v1"
  if ← isSymlinkPath p then return none
  return some p

private def loadVerifyCacheCtx (env : Environment) (stamps : Array (Option ModuleStamp)) : IO VerifyCacheCtx := do
  let some cachePath ← resolveVerifyCachePath | return {}
  let some exeKey ← computeExeKey? "qed_verify_cache_v1" | return {}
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

private def writePrivateAtomic (path : System.FilePath) (content : String) : IO Unit := do
  if ← isSymlinkPath path then return ()
  let tmp : System.FilePath := path.toString ++ s!".{← IO.monoNanosNow}.tmp"
  if ← isSymlinkPath tmp then return ()
  try
    IO.FS.writeFile tmp ""
    IO.setAccessRights tmp { user := { read := true, write := true } }
    IO.FS.writeFile tmp content
    IO.FS.rename tmp path
  catch _ => try IO.FS.removeFile tmp catch _ => pure ()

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
    let isStubTc := Js.isToolchainModule m && env.header.moduleData[i]!.constants.isEmpty
    if ctx.merkleKeys[i]!.isSome && !isStubTc then
      if nowFw && !curFw then needFwSave := true
      if populateCleanAxioms && !ctx.testedAxiomMods.getD i false && Js.isAxiomCacheTarget m nowFw then needAxCompute := true
  if !needFwSave && !needAxCompute then return
  let cleanAxNow := if needAxCompute then Js.computeCleanAxiomMods env ctx.hints.cleanAxiomMods fwNow else ctx.hints.cleanAxiomMods
  let mut mp := ctx.diskMap
  let mut changed := false
  for i in [:n] do
    let m := modNames[i]!
    let isStubTc := Js.isToolchainModule m && env.header.moduleData[i]!.constants.isEmpty
    if !isStubTc then
      if let some h128 := ctx.merkleKeys[i]! then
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
    writePrivateAtomic cachePath ("\n".intercalate lines.toList ++ "\n")
  catch _ => pure ()

private def stubDirPath : IO System.FilePath := do
  if let some d ← cacheDir? then return d
  let base := System.FilePath.mk ((← nonEmptyEnvStr "TMPDIR").getD "/tmp")
  let dir := base / s!"qed_stub_{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try IO.setAccessRights dir { user := { read := true, write := true, execution := true } } catch _ => pure ()
  return dir

private def ensureEmptyStubOlean : IO System.FilePath := do
  let cached? ← cacheDir?
  let dir ← match cached? with | some d => pure d | none => stubDirPath
  let p ← if cached?.isSome then pure (dir / s!"qed_empty_stub_{Lean.githash}.olean")
    else do return dir / s!"qed_empty_stub_{← IO.monoNanosNow}.olean"
  if cached?.isSome then
    if let some smd ← try some <$> p.symlinkMetadata catch _ => pure none then
      if smd.type == .file then return p
      fail s!"refusing to load non-regular stub file `{p}`"
  let tmp : System.FilePath := p.toString ++ s!".{← IO.monoNanosNow}.tmp"
  let emptyMd : ModuleData := {
    imports := #[], extraConstNames := #[], constNames := #[], constants := #[], entries := #[], isModule := false
  }
  Lean.saveModuleData tmp `__qed_empty_stub emptyMd
  try IO.setAccessRights tmp { user := { read := true, write := true } } catch _ => pure ()
  try IO.FS.rename tmp p catch _ => try IO.FS.removeFile tmp catch _ => pure ()
  return p

private def cloneStr (s : String) : String :=
  if s.isEmpty then "" else s.foldl (init := "") String.push

private def cloneName : Name → Name
  | .anonymous => .anonymous
  | .str p s   => .str (cloneName p) (cloneStr s)
  | .num p k   => .num (cloneName p) (if k < 1000000000 then k else (toString k).toNat!)

private def flushOLeanRootCache : IO Unit := do
  -- `Lean.findOLean` caches `(mod.getRoot, rootDir)` in a global `IO.Ref`. When `importModulesCore`
  -- probes an imported module name, `mod.getRoot` points into that `.olean`'s compacted region.
  -- Resetting the cache with static literal `` `Init.Prelude `` before `freeRegions` prevents dangling refs.
  let sp ← Lean.searchPathRef.get
  Lean.searchPathRef.set (sp ++ [⟨".qed_flush"⟩])
  try discard <| Lean.findOLean `Init.Prelude catch _ => pure ()
  Lean.searchPathRef.set sp
  try discard <| Lean.findOLean `Init.Prelude catch _ => pure ()

@[noinline] private unsafe def withTempEnvUnsafe {α : Type} (mk : IO Environment) (f : Environment → IO α) : IO α := do
  let env ← mk
  let res ← f env
  flushOLeanRootCache
  env.freeRegions
  return res

@[implemented_by withTempEnvUnsafe]
private opaque withTempEnv {α : Type} (mk : IO Environment) (f : Environment → IO α) : IO α

@[noinline] private unsafe def readPartsAndExtract (ol : System.FilePath) (withPriv : Bool) :
    IO ((Bool × Array (Name × Bool)) × Array CompactedRegion) := do
  let main ← CompactedRegion.read (α := ModuleData) ol #[]
  let parts ← if withPriv && main.1.isModule then
      let srv := ol.withExtension "olean.server"; let priv := ol.withExtension "olean.private"
      let hasPriv ← if ← srv.pathExists then priv.pathExists else pure false
      if hasPriv then
        let s ← CompactedRegion.read (α := ModuleData) srv #[main.2]
        let p ← CompactedRegion.read (α := ModuleData) priv #[main.2, s.2]
        pure #[main, s, p]
      else pure #[main]
    else pure #[main]
  let isMod := main.1.isModule
  let mut idxMap : Std.HashMap Name Nat := {}
  let mut imps : Array (Name × Bool) := #[]
  for (md, _) in parts do
    for imp in md.imports do
      let dm := cloneName imp.module
      match idxMap.get? dm with
      | some idx => if imp.importAll && !imps[idx]!.2 then imps := imps.set! idx (dm, true)
      | none => idxMap := idxMap.insert dm imps.size; imps := imps.push (dm, imp.importAll)
  return ((isMod, imps), parts.map Prod.snd)

@[noinline] private unsafe def readModMetaOnlyUnsafe (ol : System.FilePath) (withPriv : Bool) :
    IO (Bool × Array (Name × Bool)) := do
  let (res, regions) ← readPartsAndExtract ol withPriv
  regions.reverse.forM CompactedRegion.free
  return res

@[implemented_by readModMetaOnlyUnsafe]
private opaque readModMetaOnly (ol : System.FilePath) (withPriv : Bool) : IO (Bool × Array (Name × Bool))

private def initJsRuntimeMods : Array Name := #[
  `Init.Prelude, `Init.Control.Except, `Init.Data.Repr, `Init.System.IO, `Init.System.ST,
  `Init.Data.Array.Basic, `Init.Data.Array.Set, `Init.Data.ByteArray.Basic,
  `Init.Data.Char.Basic, `Init.Data.Int.Basic, `Init.Data.Int.DivMod.Basic, `Init.Data.Int.Repr,
  `Init.Data.List.Basic, `Init.Data.List.Control, `Init.Data.List.Impl,
  `Init.Data.Nat.Bitwise.Basic, `Init.Data.Nat.ToString,
  `Init.Data.String.Basic, `Init.Data.String.Bootstrap, `Init.Data.String.Csimp,
  `Init.Data.String.Defs, `Init.Data.String.FindPos, `Init.Data.String.Iterate,
  `Init.Data.String.Legacy, `Init.Data.String.Length, `Init.Data.String.Modify, `Init.Data.String.PosRaw,
  `Init.Data.String.Slice, `Init.Data.String.Pattern.Basic,
  `Init.Data.Sum.Basic, `Init.Data.ToString.Basic, `Init.Data.ToString.Extra,
  `Init.Data.UInt.Basic, `Init.Data.UInt.BasicAux]

private structure ToolchainIndex where
  emptyStub : System.FilePath
  stubArt   : ImportArtifacts
  stubAll   : NameMap ImportArtifacts
  tcPaths   : NameMap System.FilePath

private partial def collectTcPathsDir (dir : System.FilePath) (pfx : Name)
    (stubArt : ImportArtifacts) (acc : NameMap System.FilePath × NameMap ImportArtifacts) :
    IO (NameMap System.FilePath × NameMap ImportArtifacts) := do
  if !(← dir.isDir) then return acc
  let mut (paths, stubs) := acc
  for e in ← dir.readDir do
    let fn := e.fileName; let p := e.path
    if fn.endsWith ".olean" then
      let m := Name.str pfx (fn.dropEnd 6).toString
      paths := paths.insert m p; stubs := stubs.insert m stubArt
    else if !fn.contains '.' then
      if ← p.isDir then (paths, stubs) ← collectTcPathsDir p (Name.str pfx fn) stubArt (paths, stubs)
  return (paths, stubs)

private def oleanArtFor (emptyStub olean : System.FilePath) (withPriv : Bool := false) (withIr : Bool := true) : IO ImportArtifacts := do
  let oleanParts ← if withPriv then
      let srv := olean.withExtension "olean.server"; let priv := olean.withExtension "olean.private"
      let hasPriv ← if ← srv.pathExists then priv.pathExists else pure false
      pure (if hasPriv then #[olean, srv, priv] else #[olean])
    else pure #[olean]
  let irSig := olean.withExtension "ir.sig"; let ir := olean.withExtension "ir"
  let hasIr ← if ← irSig.pathExists then ir.pathExists else pure false
  let irParts := if !hasIr then #[] else if withIr then #[irSig, ir] else #[emptyStub]
  return ImportArtifacts.ofArrays #[oleanParts, irParts]

private def importExportedCore (rootImps : Array Import) (arts : NameMap ImportArtifacts) (leakEnv : Bool := true) : IO Environment := do
  let (_, st) ← (importModulesCore rootImps (globalLevel := .exported) (arts := arts) (isExported := false)).run
  finalizeImport st rootImps {} (trustLevel := 1024) (leakEnv := leakEnv) (loadExts := false) (level := .exported) (isModule := false)

initialize toolchainIndexRef : IO.Ref (Option ToolchainIndex) ← IO.mkRef none

private def getToolchainIndex : IO ToolchainIndex := do
  if let some cached ← toolchainIndexRef.get then return cached
  let sysLib := (← Lean.findSysroot) / "lib" / "lean"
  let emptyStub ← ensureEmptyStubOlean
  let stubArt := ImportArtifacts.ofArrays #[#[emptyStub], #[emptyStub]]
  let mut paths : NameMap System.FilePath := {}
  let mut stubs : NameMap ImportArtifacts := {}
  for root in #[`Lean, `Lake, `Init, `Std] do
    let stem := root.toString; let ol := sysLib / (stem ++ ".olean")
    if ← ol.pathExists then paths := paths.insert root ol; stubs := stubs.insert root stubArt
    (paths, stubs) ← collectTcPathsDir (sysLib / stem) root stubArt (paths, stubs)
  let res : ToolchainIndex := { emptyStub, stubArt, stubAll := stubs, tcPaths := paths }
  toolchainIndexRef.set (some res)
  return res

private def escField (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '%' => acc ++ "%25" | '\t' => acc ++ "%09" | '\n' => acc ++ "%0A"
    | ',' => acc ++ "%2C" | '=' => acc ++ "%3D" | _ => acc.push c

private def unescField (s : String) : String :=
  let rec go : List Char → List Char → String
    | [], acc => String.ofList acc.reverse
    | '%' :: a :: b :: rest, acc =>
        let ch? : Option Char := match a, b with
          | '2', '5' => some '%' | '0', '9' => some '\t' | '0', 'A' => some '\n'
          | '2', 'C' => some ',' | '3', 'D' => some '=' | _, _ => none
        match ch? with
        | some ch => go rest (ch :: acc)
        | none => go (a :: b :: rest) ('%' :: acc)
    | c :: rest, acc => go rest (c :: acc)
  go s.toList []

private structure TcModSummary where
  tcImports      : Array Name := #[]
  badAxioms      : Array (Name × Name) := #[]
  badPartials    : Array Name := #[]
  badMutRefs     : Array Name := #[]
  tcUnsafe       : Array Name := #[]
  csimps         : Array (Name × Name) := #[]
  initLeanConsts : Array Name := #[]

private structure TcSummaryCache where
  loaded         : Bool := false
  byMod          : Std.HashMap Name TcModSummary := {}
  badAxioms      : Std.HashMap Name Name := {}
  badPartials    : Std.HashSet Name := {}
  badMutRefs     : Std.HashSet Name := {}
  tcUnsafe       : Std.HashSet Name := {}
  csimps         : Std.HashMap Name (Array Name) := {}
  initLeanConsts : Std.HashSet Name := {}
  deriving Inhabited

initialize tcSummaryCacheRef : IO.Ref TcSummaryCache ← IO.mkRef {}

private def resolveTcSummaryCachePath : IO (Option System.FilePath) := do
  if ← noVerifyCacheRef.get then return none
  let some d ← cacheDir? | return none
  let p := d / s!"qed_tc_summary_{Lean.githash}.v3"
  if ← isSymlinkPath p then return none
  return some p

private def tcSummaryHeader? : IO (Option String) := do
  let some ek ← computeExeKey? "qed_tc_summary_v3" | return none
  try
    let sysLibReal ← IO.FS.realPath ((← Lean.findSysroot) / "lib" / "lean")
    return some s!"{ek}\t{sysLibReal}"
  catch _ => return none

private def insertTcModSummary (st : TcSummaryCache) (m : Name) (ent : TcModSummary) : TcSummaryCache :=
  let { loaded, byMod, badAxioms, badPartials, badMutRefs, tcUnsafe, csimps, initLeanConsts } := st
  let badAx := ent.badAxioms.foldl (init := badAxioms) fun a (k, v) => a.insert k v
  let badPart := ent.badPartials.foldl (init := badPartials) fun a k => a.insert k
  let badMut := ent.badMutRefs.foldl (init := badMutRefs) fun a k => a.insert k
  let tcU := ent.tcUnsafe.foldl (init := tcUnsafe) fun a k => a.insert k
  let cs := ent.csimps.foldl (init := csimps) fun a (f, t) =>
    a.alter f fun | some cur => some (if cur.contains t then cur else cur.push t) | none => some #[t]
  let initL := ent.initLeanConsts.foldl (init := initLeanConsts) fun a k => a.insert k
  { loaded, byMod := byMod.insert m ent, badAxioms := badAx, badPartials := badPart,
    badMutRefs := badMut, tcUnsafe := tcU, csimps := cs, initLeanConsts := initL }

private def parseNameList (s : String) : Array Name :=
  if s.isEmpty then #[] else ((s.splitOn ",").filter (!·.isEmpty)).foldl (init := #[]) fun a t => a.push (unescField t).toName

private def parseNamePairList (s : String) : Array (Name × Name) :=
  if s.isEmpty then #[] else ((s.splitOn ",").filter (!·.isEmpty)).foldl (init := #[]) fun a t =>
    match t.splitOn "=" with | [k, v] => a.push ((unescField k).toName, (unescField v).toName) | _ => a

private def getTcSummaryCache : IO TcSummaryCache := do
  let cur ← tcSummaryCacheRef.get
  if cur.loaded then return cur
  let mut st : TcSummaryCache := { loaded := true }
  if let (some cp, some wantHdr) := (← resolveTcSummaryCachePath, ← tcSummaryHeader?) then
    try
      if ← cp.pathExists then
        match (← IO.FS.readFile cp).splitOn "\n" with
        | hdr :: rest =>
            if hdr.trimAscii.toString == wantHdr then
              for ln in rest do
                match ln.splitOn "\t" with
                | [ms, impsS, axS, partS, mutS, unsS, csS, leanS] =>
                    if !ms.isEmpty then
                      let m := (unescField ms).toName
                      let ent : TcModSummary := {
                        tcImports := parseNameList impsS, badAxioms := parseNamePairList axS,
                        badPartials := parseNameList partS, badMutRefs := parseNameList mutS,
                        tcUnsafe := parseNameList unsS, csimps := parseNamePairList csS,
                        initLeanConsts := parseNameList leanS }
                      st := insertTcModSummary st m ent
                | _ => pure ()
        | [] => pure ()
    catch _ => pure ()
  tcSummaryCacheRef.set st
  return st

private def saveTcSummaryCache (st : TcSummaryCache) : IO Unit := do
  let (some cp, some hdr) := (← resolveTcSummaryCachePath, ← tcSummaryHeader?) | return
  try
    let fmtNs (xs : Array Name) := ",".intercalate (xs.toList.map fun n => escField n.toString)
    let fmtPs (xs : Array (Name × Name)) := ",".intercalate (xs.toList.map fun (a, b) => s!"{escField a.toString}={escField b.toString}")
    let mut lines : Array String := Array.mkEmpty (st.byMod.size + 1)
    lines := lines.push hdr
    for (m, e) in st.byMod.toList do
      lines := lines.push s!"{escField m.toString}\t{fmtNs e.tcImports}\t{fmtPs e.badAxioms}\t{fmtNs e.badPartials}\t{fmtNs e.badMutRefs}\t{fmtNs e.tcUnsafe}\t{fmtPs e.csimps}\t{fmtNs e.initLeanConsts}"
    writePrivateAtomic cp ("\n".intercalate lines.toList ++ "\n")
  catch _ => pure ()

private partial def collectUncachedTcTopo (tcIdx : ToolchainIndex) (byMod : Std.HashMap Name TcModSummary)
    (visRef : IO.Ref (Std.HashSet Name)) (topoRef : IO.Ref (Array (Name × Array Name))) (m : Name) : IO Unit := do
  if (← visRef.get).contains m then return
  visRef.modify (·.insert m)
  match byMod.get? m with
  | some ent =>
      for d in ent.tcImports do collectUncachedTcTopo tcIdx byMod visRef topoRef d
  | none =>
      if let some ol := tcIdx.tcPaths.find? m then
        let (_, allImps) ← readModMetaOnly ol true
        let deps := allImps.foldl (init := #[]) fun acc (im, _) =>
          let r := im.getRoot; if r == `Init || r == `Std then acc.push im else acc
        for d in deps do collectUncachedTcTopo tcIdx byMod visRef topoRef d
        topoRef.modify (·.push (m, deps))

private def scanSingleTcMod (tcIdx : ToolchainIndex) (st : TcSummaryCache) (m : Name) (deps : Array Name) : IO TcModSummary := do
  let some ol := tcIdx.tcPaths.find? m | return { tcImports := deps }
  let art ← oleanArtFor tcIdx.emptyStub ol (withPriv := true) (withIr := true)
  let imps := #[({ module := m, isExported := true, isMeta := true, importAll := true } : Import)]
  let mkEnv : IO Environment := do
    let (_, impSt) ← (importModulesCore imps (globalLevel := .private) (arts := tcIdx.stubAll.insert m art)).run
    finalizeImport impSt imps {} (trustLevel := 1024) (leakEnv := false) (loadExts := false) (level := .private) (isModule := false)
  withTempEnv mkEnv fun env => do
    let isInitLean (n : Name) : Bool :=
      n.getRoot == `Lean && n != `Lean.ofReduceBool && n != `Lean.trustCompiler
    let mut locAx : Std.HashMap Name Name := {}
    let mut locPart : Std.HashSet Name := {}
    let mut locMut : Std.HashSet Name := {}
    let mut locUnsafe : Array Name := #[]
    let mut locCsimps : Array (Name × Name) := #[]
    let mut locLean : Std.HashSet Name := {}
    let mut csMap := st.csimps
    if let some idx := env.header.moduleNames.idxOf? m then
      let consts := env.header.moduleData[idx]!.constants
      for sc in Lean.Compiler.CSimp.ext.ext.getModuleEntries env idx do
        let e := match sc with | .global e | .scoped _ e => e
        let f := cloneName e.fromDeclName; let t := cloneName e.toDeclName
        locCsimps := locCsimps.push (f, t)
        csMap := csMap.alter f fun | some cur => some (if cur.contains t then cur else cur.push t) | none => some #[t]
      let irEntries := Js.moduleIrEntries env idx
      let mut irCallees : Std.HashMap Name (Array Name) := Std.HashMap.emptyWithCapacity irEntries.size
      let mut irDeclCallees : Array (Name × Array Name) := Array.mkEmpty irEntries.size
      for d in irEntries do
        if let .fdecl (f := irN) (body := b) .. := d then
          let cs := Js.callees b #[]
          irCallees := irCallees.insert irN cs
          irDeclCallees := irDeclCallees.push (irN, cs)
          if Js.isMutableRefConst irN then locMut := locMut.insert (cloneName irN)
          if isInitLean irN then locLean := locLean.insert (cloneName irN)
      for ci in consts do
        if ci.isUnsafe then locUnsafe := locUnsafe.push (cloneName ci.name)
        if isInitLean ci.name then locLean := locLean.insert (cloneName ci.name)
        match ci with
        | .axiomInfo ax =>
            if !(Js.allowedKernelAxioms.contains ax.name && !ax.isUnsafe) then
              locAx := locAx.insert (cloneName ci.name) (cloneName ax.name)
        | _ => pure ()
        if Js.isDirectBadTcPartialInMod env ci.name then locPart := locPart.insert (cloneName ci.name)
        if Js.isMutableRefConst ci.name then locMut := locMut.insert (cloneName ci.name)
      -- Fixpoint 1: bad axioms
      let mut axCh := true
      while axCh do
        axCh := false
        for ci in consts do
          if !locAx.contains ci.name && !st.badAxioms.contains ci.name then
            let findBad (e : Expr) : Option Name :=
              e.foldConsts none fun c acc => acc.orElse fun _ =>
                if c == `Lean.ofReduceBool || c == `Lean.trustCompiler then some (cloneName c)
                else (locAx.get? c).orElse fun _ => st.badAxioms.get? c
            let hit? := (findBad ci.type).orElse fun _ => match ci with
              | .defnInfo v | .thmInfo v | .opaqueInfo v => findBad v.value
              | .inductInfo v => v.ctors.findSome? fun c => (locAx.get? c).orElse fun _ => st.badAxioms.get? c
              | .ctorInfo v => (locAx.get? v.name).orElse fun _ => st.badAxioms.get? v.name
              | .recInfo v => v.all.findSome? fun c => (locAx.get? c).orElse fun _ => st.badAxioms.get? c
              | _ => none
            if let some ax := hit? then locAx := locAx.insert (cloneName ci.name) ax; axCh := true
      -- Fixpoint 2 & 3: bad partials and bad mutRefs (kernel value + implementedBy + csimp + IR callees)
      let mut pmCh := true
      while pmCh do
        pmCh := false
        let isPart (c : Name) := locPart.contains c || st.badPartials.contains c
        let isMut (c : Name) := locMut.contains c || st.badMutRefs.contains c || Js.isMutableRefConst c
        let irHits (irN : Name) (pred : Name → Bool) : Bool := (irCallees.get? irN).any (·.any pred)
        for (f, t) in locCsimps do
          if !isPart f && isPart t then locPart := locPart.insert f; pmCh := true
          if !isMut f && isMut t then locMut := locMut.insert f; pmCh := true
        let constHits (ci : ConstantInfo) (pred : Name → Bool) : Bool :=
          let c := ci.name
          (Compiler.getImplementedBy? env c).any pred || (csMap.getD c #[]).any pred ||
          (match ci with
            | .defnInfo v | .opaqueInfo v => v.value.foldConsts false fun d a => a || pred d
            | _ => false) ||
          (match ci with
            | .opaqueInfo _ | .axiomInfo _ => irHits c pred || irHits (Name.str c "_redArg") pred
            | _ => false)
        for ci in consts do
          let c := ci.name
          if !isPart c && constHits ci isPart then locPart := locPart.insert (cloneName c); pmCh := true
          if !isMut c && constHits ci isMut then locMut := locMut.insert (cloneName c); pmCh := true
        for (irN, cs) in irDeclCallees do
          if !isPart irN && cs.any isPart then locPart := locPart.insert (cloneName irN); pmCh := true
          if !isMut irN && cs.any isMut then locMut := locMut.insert (cloneName irN); pmCh := true
    return {
      tcImports := deps,
      badAxioms := locAx.toList.toArray,
      badPartials := locPart.toList.toArray,
      badMutRefs := locMut.toList.toArray,
      tcUnsafe := locUnsafe,
      csimps := locCsimps,
      initLeanConsts := locLean.toList.toArray }

private def ensureTcSummaryForRoots (tcIdx : ToolchainIndex) (tcRoots : Array Name) : IO Js.TcSummaryHints := do
  let mut st ← getTcSummaryCache
  let visRef ← IO.mkRef ({} : Std.HashSet Name)
  let topoRef ← IO.mkRef (#[] : Array (Name × Array Name))
  for r in tcRoots do collectUncachedTcTopo tcIdx st.byMod visRef topoRef r
  let toScan ← topoRef.get
  if !toScan.isEmpty then
    for (m, deps) in toScan do
      let ent ← scanSingleTcMod tcIdx st m deps
      st := insertTcModSummary st m ent
    tcSummaryCacheRef.set st
    saveTcSummaryCache st
  return {
    scanned := true,
    badAxioms := st.badAxioms,
    badPartials := st.badPartials,
    badMutRefs := st.badMutRefs,
    tcUnsafe := st.tcUnsafe,
    initLeanConsts := st.initLeanConsts }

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

private structure LoadedEnv where
  env     : Environment
  tcHints : Js.TcSummaryHints := {}
  tcRoots : Array Name := #[]

private def discoverAndImportModules (modNames : Array Name) (tcIdx : ToolchainIndex)
    (skipQed needJsIr : Bool) : IO LoadedEnv := do
  let wantElab := modNames.any (·.getRoot == `QedElab)
  let mut visited : Std.HashSet Name := {}
  let mut visitedPriv : Std.HashSet Name := {}
  let mut stack : Array Name := modNames.map cloneName
  let mut modAllRoots : Array Name := #[]
  let mut modAllSet : Std.HashSet Name := {}
  let mut modPubRoots : Array Name := #[]
  let mut modPubSet : Std.HashSet Name := {}
  let mut nonModRoots : Array Name := #[]
  let mut nonModSet : Std.HashSet Name := {}
  let mut fwOleans : Array (Name × System.FilePath) := #[]
  let mut stubElabMods : Std.HashSet Name := {}
  let mut tcPrivMods : Std.HashSet Name := {}
  let mut tcRootsSet : Std.HashSet Name := {}
  let mut tcRoots : Array Name := #[]
  let mut fwRootCache? : Option System.FilePath := none
  let mut needFwPriv := false
  let mut pass := 0
  while pass < 2 do
    let forceFwPriv := pass == 1
    while !stack.isEmpty do
      let m := stack.back!; stack := stack.pop
      let isFw := Js.isFrameworkModule m
      let wantPriv := !skipQed || !isFw || forceFwPriv || (needJsIr && m == `Qed.Driver.Runtime)
      let already := if wantPriv then visitedPriv.contains m else visited.contains m
      if !already && !Js.isToolchainModule m && (wantElab || m.getRoot != `QedElab) then
        visited := visited.insert m
        if wantPriv then visitedPriv := visitedPriv.insert m
        let ol ← Lean.findOLean m
        if isFw then
          let fwRoot ← match fwRootCache? with
            | some r => pure r
            | none => let r ← resolveTrustedFwRoot; fwRootCache? := some r; pure r
          let olReal ← IO.FS.realPath ol
          if !isStrictlyInsideDir fwRoot olReal then
            fail s!"module provenance gate: framework module `{m}` resolved to `{olReal}` outside Qed library `{fwRoot}`"
          checkAuxOleanParts fwRoot ol m "framework" "Qed library"
        let (isMod, imps) ← readModMetaOnly ol wantPriv
        for (im, impAll) in imps do
          let r := im.getRoot
          if r == `Init || r == `Std then
            if !tcRootsSet.contains im then tcRootsSet := tcRootsSet.insert im; tcRoots := tcRoots.push im
            if impAll && wantPriv then tcPrivMods := tcPrivMods.insert im
          else if Js.isToolchainModule im then pure ()
          else if !wantElab && r == `QedElab then stubElabMods := stubElabMods.insert im
          else
            if impAll && !isFw && Js.isFrameworkModule im then needFwPriv := true
            let nextAlready := if forceFwPriv then visitedPriv.contains im else visited.contains im
            if !nextAlready then stack := stack.push im
        if isMod then
          if wantPriv then
            if !modAllSet.contains m then modAllSet := modAllSet.insert m; modAllRoots := modAllRoots.push m
          else
            fwOleans := fwOleans.push (m, ol)
            if modNames.contains m && !modPubSet.contains m then modPubSet := modPubSet.insert m; modPubRoots := modPubRoots.push m
        else
          if !nonModSet.contains m then nonModSet := nonModSet.insert m; nonModRoots := nonModRoots.push m
    if pass == 0 && skipQed && needFwPriv then
      modPubRoots := #[]; modPubSet := {}
      for (fm, _) in fwOleans do stack := stack.push fm
      pass := 1
    else
      pass := 2
  let mut arts := tcIdx.stubAll
  let mut loadedTcSet : Std.HashSet Name := ({} : Std.HashSet Name).insert `Init.Prelude
  if needJsIr then
    for tm in initJsRuntimeMods do loadedTcSet := loadedTcSet.insert tm
  let mut privWork : Array Name := #[]
  let mut loadedTcPriv : Std.HashSet Name := {}
  for tm in tcPrivMods.toList do
    if loadedTcSet.contains tm && !loadedTcPriv.contains tm then
      loadedTcPriv := loadedTcPriv.insert tm; privWork := privWork.push tm
  while !privWork.isEmpty do
    let tm := privWork.back!; privWork := privWork.pop
    if let some ol := tcIdx.tcPaths.find? tm then
      let (_, imps) ← readModMetaOnly ol true
      for (im, impAll) in imps do
        if impAll && loadedTcSet.contains im && !loadedTcPriv.contains im then
          loadedTcPriv := loadedTcPriv.insert im; privWork := privWork.push im
  let loadTcMod (arts : NameMap ImportArtifacts) (tm : Name) (withPriv withIr : Bool) : IO (NameMap ImportArtifacts) := do
    match tcIdx.tcPaths.find? tm with
    | some ol => return arts.insert tm (← oleanArtFor tcIdx.emptyStub ol withPriv withIr)
    | none => return arts
  arts ← loadTcMod arts `Init.Prelude (loadedTcPriv.contains `Init.Prelude) needJsIr
  if needJsIr then
    for tm in initJsRuntimeMods do
      if tcIdx.tcPaths.contains tm then
        arts ← loadTcMod arts tm (loadedTcPriv.contains tm) true
        if loadedTcPriv.contains tm then
          if !modAllSet.contains tm then modAllSet := modAllSet.insert tm; modAllRoots := modAllRoots.push tm
        else if !modPubSet.contains tm then
          modPubSet := modPubSet.insert tm; modPubRoots := modPubRoots.push tm
  if !wantElab then
    arts := arts.insert `QedElab tcIdx.stubArt
    for em in stubElabMods.toList do arts := arts.insert em tcIdx.stubArt
  if skipQed && !needFwPriv then
    for (fm, ol) in fwOleans do
      arts := arts.insert fm (← oleanArtFor tcIdx.emptyStub ol (withPriv := false) (withIr := needJsIr))
  let env ← importWithRootWrapper arts modAllRoots modPubRoots nonModRoots
  let env ← initExportedAxiomsExt env
  let tcHints ← ensureTcSummaryForRoots tcIdx tcRoots
  return { env, tcHints, tcRoots }

private def importRaw (mods : List String) (skipQed : Bool := false) (needJsIr : Bool := false) : IO LoadedEnv := do
  let modNames := (mods.map String.toName).toArray
  if !modNames.isEmpty && modNames.all fun m => let r := m.getRoot; r == `Lean || r == `Lake then
    let env ← importModules (modNames.map fun m => ({ module := m } : Import)) {} (trustLevel := 1024) (leakEnv := true) (loadExts := false)
    return { env }
  let tcIdx ← getToolchainIndex
  discoverAndImportModules modNames tcIdx skipQed needJsIr

private def loadEnvWithCache (mods : List String) (skipQed : Bool := false) (needJsIr : Bool := false) : IO (LoadedEnv × VerifyCacheCtx) := do
  let loaded ← importRaw mods skipQed needJsIr
  let stamps ← verifyModuleProvenance loaded.env
  let ctx ← loadVerifyCacheCtx loaded.env stamps
  let ctx := { ctx with hints := { ctx.hints with tcSummary := loaded.tcHints } }
  return (loaded, ctx)

private def loadEnv (mods : List String) (skipQed : Bool := false) (needJsIr : Bool := false) : IO LoadedEnv := do
  let loaded ← importRaw mods skipQed needJsIr; discard <| verifyModuleProvenance loaded.env; return loaded

private structure JsCliFlags where
  min : Bool := false
  sourceMap : Bool := false
  skipVerify : Bool := false
  rt? : Option String := none
  css? : Option (String × String) := none
  deployOut? : Option (String × String) := none
  runApp? : Option String := none
  verifyMods : List String := []
  assetsDir? : Option String := none
  deployName? : Option String := none
  dbName? : Option String := none
  serverName? : Option String := none

private def parseJsFlags : List String → JsCliFlags → Except String (JsCliFlags × List String)
  | [], f => .ok (f, [])
  | "--min" :: r, f => parseJsFlags r { f with min := true }
  | "--sourcemap" :: r, f => parseJsFlags r { f with sourceMap := true }
  | "--skip-verify" :: r, f => parseJsFlags r { f with skipVerify := true }
  | "--rt" :: p :: r, f => parseJsFlags r { f with rt? := some p }
  | "--run-app" :: a :: r, f => parseJsFlags r { f with runApp? := some a }
  | "--assets-dir" :: d :: r, f => parseJsFlags r { f with assetsDir? := some d }
  | "--deploy" :: n :: r, f => parseJsFlags r { f with deployName? := some n }
  | "--db" :: n :: r, f => parseJsFlags r { f with dbName? := some n }
  | "--server" :: n :: r, f => parseJsFlags r { f with serverName? := some n }
  | "--verify-mods" :: ms :: r, f => parseJsFlags r { f with verifyMods := f.verifyMods ++ (ms.splitOn ",").filter (!·.isEmpty) }
  | "--css" :: cp :: ad :: r, f => parseJsFlags r { f with css? := some (cp, ad) }
  | "--deploy-manifest" :: outJson :: rootMod :: r, f => parseJsFlags r { f with deployOut? := some (outJson, rootMod) }
  | ["--css"], _ | ["--css", _], _ => .error "missing arguments for `--css <out.css> <appDecl>`"
  | ["--deploy-manifest"], _ | ["--deploy-manifest", _], _ => .error "missing arguments for `--deploy-manifest <out.json> <rootMod>`"
  | [a], f => if ["--rt", "--run-app", "--assets-dir", "--deploy", "--db", "--server", "--verify-mods"].contains a then .error s!"missing argument for `{a}`" else .ok (f, [a])
  | a :: r, f => do let (f', rem) ← parseJsFlags r f; return (f', a :: rem)

private def writeFileMkdir (path : System.FilePath) (content : String) : IO Unit := do
  if let some dir := path.parent then IO.FS.createDirAll dir
  IO.FS.writeFile path content

private def extractMissingIrDecl? (err : String) : Option String :=
  #[("no IR for `", "`"),
    ("(interpreter) unknown declaration '", "'"),
    ("(interpreter) IR of declaration '", "'"),
    ("Unknown constant `", "`")].findSome? fun (pfx, delim) =>
    match err.splitOn pfx with
    | _ :: rest :: _ => match rest.splitOn delim with | d :: _ => if d.isEmpty then none else some d | _ => none
    | _ => none

private def candidateModsForDecl (sysLib : System.FilePath) (fwRoot? : Option System.FilePath) (declStr : String) : IO (Array (Name × System.FilePath)) := do
  let rootDir? (s : String) : Option System.FilePath :=
    if s == "Lean" || s == "Lake" || s == "Init" || s == "Std" then some sysLib
    else if s == "QedElab" || s == "Qed" then fwRoot? else none
  let collectPrefix (base : System.FilePath) (segs : Array String) : IO (Array (Name × System.FilePath)) :=
    let rec go : Nat → IO (Array (Name × System.FilePath))
      | 0 | 1 => return #[]
      | k + 2 => do
          let pref := segs.extract 0 (k + 2); let modName := pref.foldl Name.mkStr .anonymous
          let relDir := pref.foldl (init := base) fun p s => p / s
          let olean := System.FilePath.mk (relDir.toString ++ ".olean")
          let mut out : Array (Name × System.FilePath) := #[]; let mut seen : Std.HashSet Name := {}
          if ← olean.pathExists then out := out.push (modName, olean); seen := seen.insert modName
          if ← relDir.isDir then
            for e in ← relDir.readDir do
              if e.fileName.endsWith ".olean" then
                let m := Name.str modName (e.fileName.dropEnd 6).toString
                if !seen.contains m then out := out.push (m, e.path); seen := seen.insert m
          if !out.isEmpty then return out else go (k + 1)
    go segs.size
  let tail := match declStr.splitOn "._at_." with | [] => declStr | parts => parts.getLast!
  if tail.startsWith "_private." then
    if let modStr :: _ := ((tail.drop 9).toString).splitOn ".0." then
      let segs := (modStr.splitOn ".").toArray
      if let some base := segs[0]?.bind rootDir? then
        let olean := System.FilePath.mk ((segs.foldl (init := base) fun p s => p / s).toString ++ ".olean")
        if ← olean.pathExists then return #[(segs.foldl Name.mkStr .anonymous, olean)]
  let segs := (tail.splitOn ".").toArray
  if segs.size < 2 then return #[]
  let some base := rootDir? segs[0]! | return #[]
  let mut out ← collectPrefix base segs
  if segs[0]! == "Qed" then
    for c in ← collectPrefix base (segs.set! 0 "QedElab") do if !out.any (·.1 == c.1) then out := out.push c
  return out

private def isolatedIrImport (tcIdx : ToolchainIndex) (fwRoot? : Option System.FilePath) (m : Name) (ol : System.FilePath) :
    IO (Option (Array Import × NameMap ImportArtifacts)) := do
  if Js.isFrameworkModule m then
    let some fwRoot := fwRoot? | return none
    let olReal ← IO.FS.realPath ol
    if !isStrictlyInsideDir fwRoot olReal then
      fail s!"module provenance gate: framework module `{m}` resolved to `{olReal}` outside Qed library `{fwRoot}`"
    checkAuxOleanParts fwRoot ol m "framework" "Qed library"
  let irSig := ol.withExtension "ir.sig"; let ir := ol.withExtension "ir"
  if !(← if ← irSig.pathExists then ir.pathExists else pure false) then return none
  let mut arts := tcIdx.stubAll.insert m (ImportArtifacts.ofArrays #[#[ol], #[irSig, ir]])
  if !Js.isToolchainModule m then
    for (im, _) in (← readModMetaOnly ol false).2 do if im != m then arts := arts.insert im tcIdx.stubArt
  return some (#[{ module := m, isExported := true, isMeta := true, importAll := false }], arts)

private def probeModHasIrDecl (tcIdx : ToolchainIndex) (fwRoot? : Option System.FilePath) (m : Name) (ol : System.FilePath) (targetName : Name) : IO Bool := do
  let some (imps, arts) ← isolatedIrImport tcIdx fwRoot? m ol | return false
  withTempEnv (importExportedCore imps arts (leakEnv := false)) fun envOne => pure (Lean.IR.findEnvDecl envOne targetName).isSome

private def loadModIrIntoEnv (tcIdx : ToolchainIndex) (fwRoot? : Option System.FilePath) (env : Environment) (m : Name) (ol : System.FilePath) : IO Environment := do
  let some (imps, arts) ← isolatedIrImport tcIdx fwRoot? m ol | return env
  let envOne ← importExportedCore imps arts
  let some idx := envOne.header.moduleNames.idxOf? m | return env
  return (Js.moduleIrEntries envOne idx).foldl (init := env) Lean.IR.declMapExt.addEntry

private def findModWithIrDecl (tcIdx : ToolchainIndex) (tcRoots : Array Name) (fwRoot? : Option System.FilePath)
    (loadedIr : Std.HashSet Name) (targetName : Name) : IO (Option (Name × System.FilePath)) := do
  if !tcRoots.isEmpty then
    let st ← getTcSummaryCache; let mut vis : Std.HashSet Name := {}; let mut stack := tcRoots
    while !stack.isEmpty do
      let m := stack.back!; stack := stack.pop
      if !vis.contains m then
        vis := vis.insert m
        if let some ent := st.byMod.get? m then for d in ent.tcImports do if !vis.contains d then stack := stack.push d
        if !loadedIr.contains m then
          if let some ol := tcIdx.tcPaths.find? m then
            if ← probeModHasIrDecl tcIdx none m ol targetName then return some (m, ol)
  if let some fwRoot := fwRoot? then
    for (m, ol) in (← collectTcPathsDir (fwRoot / "QedElab") `QedElab tcIdx.stubArt ({}, {})).1.toList do
      if !loadedIr.contains m then
        if ← probeModHasIrDecl tcIdx (some fwRoot) m ol targetName then return some (m, ol)
  return none

private def runWithVerifyFallback {α : Type} (env : Environment) (baseHints : Js.VerifyHints)
    (f : Environment → Js.VerifyHints → Except String α) (tcRoots : Array Name := #[]) : IO (Environment × Except String α) := do
  match f env baseHints with
  | .ok v => return (env, .ok v)
  | .error firstErr =>
      if (extractMissingIrDecl? firstErr).isNone then return (env, .error firstErr)
      let sysLib := (← Lean.findSysroot) / "lib" / "lean"
      let fwRoot? ← try some <$> resolveTrustedFwRoot catch _ => pure none
      let tcIdx ← getToolchainIndex
      let rec go : Nat → Environment → Std.HashSet Name → String → IO (Environment × Except String α)
        | 0, curEnv, _, err => return (curEnv, .error err)
        | fuel + 1, curEnv, loadedIr, err => do
            let some declStr := extractMissingIrDecl? err | return (curEnv, .error err)
            let targetName := declStr.toName; let cands ← candidateModsForDecl sysLib fwRoot? declStr
            let mut nextEnv := curEnv; let mut nextLoaded := loadedIr; let mut addedAny := false
            for (m, ol) in cands do
              if !nextLoaded.contains m then
                if ← (if cands.size == 1 then pure true else probeModHasIrDecl tcIdx fwRoot? m ol targetName) then
                  nextLoaded := nextLoaded.insert m; nextEnv ← loadModIrIntoEnv tcIdx fwRoot? nextEnv m ol; addedAny := true
                  if (Lean.IR.findEnvDecl nextEnv targetName).isSome then break
            if (Lean.IR.findEnvDecl nextEnv targetName).isNone then
              if let some (m, ol) ← findModWithIrDecl tcIdx tcRoots fwRoot? nextLoaded targetName then
                nextLoaded := nextLoaded.insert m; nextEnv ← loadModIrIntoEnv tcIdx fwRoot? nextEnv m ol; addedAny := true
            if !addedAny then return (nextEnv, .error err)
            match f nextEnv baseHints with | .ok v => return (nextEnv, .ok v) | .error err' => go fuel nextEnv nextLoaded err'
      go 64 env {} firstErr

private def buildJsBundle (env : Environment) (avail? : Option (Std.HashSet String))
    (outPath : String) (entryArgs : List String) (min sourceMap : Bool)
    (runApp? : Option Name := none) (envVerifiedAll : Bool := false) (hints : Js.VerifyHints := {})
    (tcRoots : Array Name := #[]) : IO (Environment × String × String × String) := do
  let entries := entryArgs.map parseEntry
  if entries.isEmpty && runApp?.isNone then fail "no entry decls given (after `--`)"
  let p : System.FilePath := outPath; let fileName := p.fileName.getD "app.mjs"; let mapName := fileName ++ ".map"
  let (env', res) ← runWithVerifyFallback env hints (fun e h =>
    Js.emitProgramWithSourceMap e entries min
      (if sourceMap then fileName else "") (if sourceMap then some mapName else none) runApp? envVerifiedAll h) tcRoots
  let (js, smJson, externs) ← orThrow res
  if let some avail := avail? then orThrow (Js.checkRtExterns avail externs)
  return (env', js, smJson, mapName)

private def tryImportWithCache (mods : List String) (skipQed : Bool := false) (needJsIr : Bool := false) :
    IO (Option (LoadedEnv × VerifyCacheCtx)) := (some <$> loadEnvWithCache mods skipQed needJsIr) <|> pure none
private def tryImportRaw (mods : List String) (skipQed : Bool := false) (needJsIr : Bool := false) :
    IO (Option LoadedEnv) := (some <$> importRaw mods skipQed needJsIr) <|> pure none

private def verifyLoadedEnv (loaded : LoadedEnv) (ctx : VerifyCacheCtx) (skipFw : Bool) : IO Nat := do
  let (_, res) ← runWithVerifyFallback loaded.env ctx.hints (fun e h => Js.verifyProjectEnv e skipFw h) loaded.tcRoots
  let cnt ← orThrow res
  saveVerifyCacheCtx loaded.env ctx (!skipFw)
  return cnt

private partial def verifyModBatch (mods : List String) (skipFw : Bool) : IO Nat := do
  match mods with
  | [] => pure 0
  | [m] => let (loaded, ctx) ← loadEnvWithCache [m] skipFw; verifyLoadedEnv loaded ctx skipFw
  | _ => if let some (loaded, ctx) ← tryImportWithCache mods skipFw then verifyLoadedEnv loaded ctx skipFw
         else let mid := mods.length / 2; pure ((← verifyModBatch (mods.take mid) skipFw) + (← verifyModBatch (mods.drop mid) skipFw))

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
    channels := si.channels.toList, jobs := si.jobs.toList
    origins := { dev := si.origins.dev.toList, preview := si.origins.preview.toList, staging := si.origins.staging.toList, prod := si.origins.prod.toList }
    devLoopbackOrigins := si.devLoopbackOrigins, rateLimits := si.rateLimits.toList, proxyHops? := si.proxyHops?, clientOut? := si.clientOut?, staticDir? := si.staticDir? }

private def extractFromEnv (env : Environment) (rootMod : String)
    (targetServer? : Option Name := none) (explicitTarget : Bool := false) : Qed.Deploy.DeployManifest :=
  let srvReg := readNameMapExt Qed.serverRegistry (·.serverName) env
  let dbReg := readNameMapExt Qed.Server.databaseRegistry (·.dbName) env
  let authReg := readNameMapExt Qed.Server.authRegistry (·.authName) env
  let extReg := readNameMapExt Qed.Server.externalRegistry (·.serviceName) env
  let inRootMod := isConstInRootMod env rootMod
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
    databases := databases.map toDeployDbManifest, auth? := authInfo?.map (·.spec), server? := server?.map toDeployServerManifest,
    csp := server?.bind (·.csp?) |>.getD Qed.Server.defaultCsp }

private def buildDeployManifest (env : Environment) (rootMod : String) (deployName? assetsDir? : Option String) :
    IO (Qed.Deploy.DeployManifest × Option Qed.Cloud.DeploySpec) := do
  let assets ← assetsDir?.elim (pure []) fun d => do
    let dir := System.FilePath.mk d
    if !(← dir.pathExists) then pure [] else
      let rd ← IO.FS.realPath dir; return ((← scanDeployAssetsRec rd rd "" #[]).qsort (·.path < ·.path)).toList
  let deploy? ← orThrow (findDeploySpec env rootMod deployName?)
  let manifest : Qed.Deploy.DeployManifest := { extractFromEnv env rootMod (resolveDeployServer env deploy?) (explicitTarget := deploy?.isSome) with deploy?, assets }
  orThrow manifest.validate; return (manifest, deploy?)

private def hasFrameworkMod (mods : List String) : Bool := mods.any (Js.isFrameworkModule ·.toName)

private def prepareDeployManifest (rootMod : String) (rest : List String) :
    IO (Nat × Qed.Deploy.DeployManifest × Option Qed.Cloud.DeploySpec × Option String) := do
  let (flags, mods) ← orThrow (parseJsFlags rest {})
  let targetMods := if mods.isEmpty then [rootMod] else mods
  let skipFw := !hasFrameworkMod targetMods
  let (loaded, ctx) ← loadEnvWithCache targetMods skipFw
  let verifiedDecls ← verifyLoadedEnv loaded ctx (skipFw := skipFw)
  let (manifest, deploy?) ← buildDeployManifest loaded.env rootMod flags.deployName? flags.assetsDir?
  return (verifiedDecls, manifest, deploy?, flags.deployOut?.map (·.1))

private def extractDbSchemaBaseline (rootMod : String) (rest : List String) : IO Qed.Server.Db.Migrate.SchemaBaseline := do
  let (flags, mods) ← orThrow (parseJsFlags rest {})
  let targetMods := if mods.isEmpty then [rootMod] else mods
  let skipFw := flags.skipVerify || !hasFrameworkMod targetMods
  let (loaded, ctx) ← loadEnvWithCache targetMods skipFw
  if !flags.skipVerify then discard <| verifyLoadedEnv loaded ctx (skipFw := skipFw)
  let env := loaded.env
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
      if !m2.isEmpty then pure m2 else
        let avail := ((if !sortedRaw.isEmpty then sortedRaw else dbReg.toList.map Prod.snd).map (·.shortName)).eraseDups.toArray.qsort (· < ·) |>.toList
        let hint := if avail.isEmpty then "no databases found in module" else s!"available: {", ".intercalate avail}"
        fail s!"unknown database `{want}` in `{rootMod}` ({hint})"
  let authPrimary := activeServers.filterMap fun si => if si.hasOnCreateAccount then si.databases[0]? else none
  let snaps ← dbs.mapM fun di => do
    let encCols := di.tables.toList.filterMap fun t =>
      let ems := t.columns.toList.filterMap fun c => c.encKey?.map fun ek => { colName := c.name, keyEnv := ek.keyEnv, fallback? := ek.fallback?, prevKeys := ek.prevKeys : Qed.Server.Db.Migrate.EncColMeta }
      if ems.isEmpty then none else some (t.tableName, ems)
    return Qed.Server.Db.Migrate.DbSchemaSnap.ofDbConfig (← orThrow (Js.decodeDbConfig env di.configConst)) encCols (authPrimary.contains di.configConst)
  return Qed.Server.Db.Migrate.SchemaBaseline.mkChecked rootMod snaps

private def verifyModsAuto (mods : List String) (skipFw : Bool) : IO Nat := do
  if let some (loaded, ctx) ← tryImportWithCache mods skipFw then verifyLoadedEnv loaded ctx skipFw
  else let (fw, usr) := mods.partition (Js.isFrameworkModule ·.toName); pure ((← verifyModBatch fw skipFw) + (← verifyModBatch usr skipFw))

private def writeOrPrint (outPath rendered summary : String) : IO Unit := do
  if outPath == "-" then IO.println rendered else writeFileMkdir outPath (rendered ++ "\n"); IO.println s!"wrote {outPath} ({summary})"

private def parseModDecls (usage : String) : List String → IO (String × List String)
  | m :: "--" :: ds | m :: ds => if ds.isEmpty then fail usage else pure (m, ds)
  | [] => fail usage

public def main (args : List String) : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let (preDash, postDash) := splitDashes args
  if preDash.contains "--no-verify-cache" then noVerifyCacheRef.set true
  let cleanPre := preDash.filter (· != "--no-verify-cache")
  let args := if postDash.isEmpty && !args.contains "--" then cleanPre else cleanPre ++ ("--" :: postDash)
  match args with
  | "--emit-deploy-manifest" :: outJson :: rootMod :: rest =>
    let (_, m, _, _) ← prepareDeployManifest rootMod rest; writeFileMkdir outJson (m.render ++ "\n")
    IO.println s!"wrote {outJson} (mode={m.mode}, secrets={m.secrets.length}, dbs={m.databases.length}, egress={m.egress.length}, auth={m.auth?.isSome})"
  | "--emit-db-schema" :: outJson :: rootMod :: rest =>
    let b ← extractDbSchemaBaseline rootMod rest
    writeOrPrint outJson (Qed.Json.render (Qed.toJson b)) s!"dbs={b.databases.length}, hash={b.schemaHash}"
  | "--emit-ts-client" :: outTs :: rootMod :: rest =>
    let (flags, mods) ← orThrow (parseJsFlags rest {})
    let targetMods := if mods.isEmpty then [rootMod] else mods
    let skipFw := flags.skipVerify || !hasFrameworkMod targetMods
    let (loaded, ctx) ← loadEnvWithCache targetMods skipFw
    if !flags.skipVerify then discard <| verifyLoadedEnv loaded ctx (skipFw := skipFw)
    let (tsCode, summary) ← orThrow (Js.TsClient.emitTsClient loaded.env rootMod flags.serverName?)
    if outTs == "-" then IO.print tsCode else writeFileMkdir outTs tsCode; IO.println s!"wrote {outTs} ({summary})"
  | "--emit-cloud-plan" :: outJson :: rootMod :: envStr :: prStr :: prodProject :: nonProdProject :: tenantStr :: appStr :: buildHash :: rest =>
    let key ← orThrow (Qed.Cloud.DeployKey.mkCheckedStr prodProject nonProdProject tenantStr appStr envStr prStr)
    let (verifiedDecls, manifest, deploy?, manifestOut?) ← prepareDeployManifest rootMod rest
    if let some mPath := manifestOut? then
      writeFileMkdir mPath (manifest.render ++ "\n")
    let spec := deploy?.getD { name := rootMod, appName := rootMod }; orThrow spec.validate
    let p := Qed.Cloud.compileInfra key buildHash spec manifest
    IO.println s!"kernel-verified {verifiedDecls} declarations across 1 root module(s)"
    writeOrPrint outJson (Qed.Json.render p.toJson) s!"service={p.cloudRunName}, regions={p.regions.length}, secrets={p.secretNames.length}"
  | "--verify-env" :: mods =>
    if mods.isEmpty then fail "usage: qedjs --verify-env <module>…"
    IO.println s!"kernel-verified {← verifyModsAuto mods (!hasFrameworkMod mods)} declarations across {mods.length} root module(s)"
  | "--check-externs" :: rtPath :: rest =>
    let (mods, entryArgs) := splitDashes rest
    if mods.isEmpty || entryArgs.isEmpty then fail "usage: qedjs --check-externs <rt.mjs> <module>… -- <decl>[:<export>]…"
    let (loaded, ctx) ← loadEnvWithCache mods true (needJsIr := true)
    let (_, res) ← runWithVerifyFallback loaded.env { ctx.hints with skipFramework := true } (fun e h => Js.collectProgramExterns e (entryArgs.map (parseEntry · |>.1)) false h) loaded.tcRoots
    let (_, externs) ← orThrow res
    orThrow (Js.checkRtExterns (Js.rtExports (← IO.FS.readFile rtPath)) externs)
  | "--check-leak-each" :: rest =>
    let (mod, decls) ← parseModDecls "usage: qedjs --check-leak-each <module> <decl1> [<decl2> ...]" rest
    let skipFw := !Js.isFrameworkModule mod.toName
    let loaded ← loadEnv [mod] skipFw (needJsIr := true)
    let mut env := loaded.env; let mut failed := 0
    let baseHints : Js.VerifyHints := { tcSummary := loaded.tcHints, skipFramework := skipFw }
    for decl in decls do
      let (env', res) ← runWithVerifyFallback env baseHints (fun e h => Js.collectProgramExterns e [(parseEntry decl).1] false h) loaded.tcRoots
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
    let loaded ← loadEnv [mod] (!Js.isFrameworkModule mod.toName)
    let baseHints : Js.VerifyHints := { tcSummary := loaded.tcHints }
    let (_, res) ← runWithVerifyFallback loaded.env baseHints (fun e h =>
      Js.verifyDeclsInModule e mod.toName (decls.map String.toName) h) loaded.tcRoots
    for (decl, res) in ← orThrow res do
      match res with | .error err => IO.println s!"REJECT\t{decl}\t{err.replace "\n" " "}" | .ok () => IO.println s!"ALLOW\t{decl}\tok"
  | _ =>
    let (flags, cleanArgs) ← orThrow (parseJsFlags args {})
    match splitDashes cleanArgs with
    | (out :: mods, rest) =>
      let extraMods := flags.verifyMods.filter (!mods.contains ·)
      let doVerify := flags.css?.isSome || flags.deployOut?.isSome || !flags.verifyMods.isEmpty
      let skipFw := !hasFrameworkMod flags.verifyMods
      let (loaded, extraInEnv) ← if extraMods.isEmpty then pure (← importRaw mods skipFw (needJsIr := true), true)
        else if let some combined ← tryImportRaw (mods ++ extraMods) skipFw (needJsIr := true) then pure (combined, true)
        else pure (← importRaw mods skipFw (needJsIr := true), false)
      let mut env := loaded.env
      let stamps ← verifyModuleProvenance env
      let avail? ← flags.rt?.mapM fun rtPath => Js.rtExports <$> IO.FS.readFile rtPath
      let runApp? := flags.runApp?.map (parseEntry · |>.1)
      let cacheCtx ← loadVerifyCacheCtx env stamps
      let cacheCtx := { cacheCtx with hints := { cacheCtx.hints with tcSummary := loaded.tcHints } }
      if doVerify then
        let (env', vRes) ← runWithVerifyFallback env cacheCtx.hints (fun e h => Js.verifyProjectEnv e (skipFramework := skipFw) h) loaded.tcRoots
        env := env'
        discard <| orThrow vRes
        if !extraInEnv then discard <| verifyModsAuto extraMods skipFw
      let preDeploy? ← if flags.assetsDir?.isNone then
          match flags.deployOut? with
          | some (_, rootMod) => some <$> (·.1) <$> buildDeployManifest env rootMod flags.deployName? none
          | none => pure none
        else pure none
      let (env', js, smJson, mapName) ← buildJsBundle env avail? out rest flags.min flags.sourceMap runApp? (envVerifiedAll := doVerify && !skipFw) { cacheCtx.hints with skipFramework := skipFw } loaded.tcRoots
      env := env'
      let cssRes? ← match flags.css? with
        | some (_, appDecl) => orThrow (Js.decodeCssForApp env (parseEntry appDecl).1)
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
      saveVerifyCacheCtx env cacheCtx (doVerify && !skipFw) (populateCleanAxioms := doVerify)
    | ([], _) => fail "usage: qedjs [--min] [--sourcemap] [--rt <rt.mjs>] [--run-app <appDecl>] [--css <out.css> <appDecl>] [--deploy-manifest <out.json> <rootMod>] <out.mjs> <module>… -- <decl>[:<export>]…"
