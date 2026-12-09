module
prelude
public import Cli.Common
public import Qed.Cloud.Env

public section
open System (FilePath)

namespace Qed.Cli

def elanVersion : String := "v4.5.0"

def elanSha256ForTriple? : String → Option String
  | "x86_64-unknown-linux-gnu"  => some "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4"
  | "aarch64-unknown-linux-gnu" => some "bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695"
  | "aarch64-apple-darwin"      => some "168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6"
  | "x86_64-apple-darwin"       => some "bc2d0b6e303237480fe03080469f758748775a3f84d84c979e6ecce0517f425e"
  | _ => none

def elanArchiveUrl (triple : String) : String :=
  s!"https://github.com/leanprover/elan/releases/download/{elanVersion}/elan-{triple}.tar.gz"

def hostPlatformTarget? : IO (Option (String × String)) := do
  let (rc, out) ← shOut "uname" #["-sm"]
  if rc != 0 then return none
  return match out.cliTrim with
    | "Linux x86_64"  => some ("linux-x64", "x86_64-unknown-linux-gnu")
    | "Linux aarch64" => some ("linux-arm64", "aarch64-unknown-linux-gnu")
    | "Darwin arm64"  => some ("darwin-arm64", "aarch64-apple-darwin")
    | "Darwin x86_64" => some ("darwin-x64", "x86_64-apple-darwin")
    | _ => none

private def parseChecksumFor (raw fileName : String) : Option String :=
  (raw.splitOn "\n").findSome? fun line =>
    let parts := (line.cliTrim.replace "\t" " ").splitOn " " |>.filter (!·.isEmpty)
    match parts with
    | [hex, nm] =>
        let clean := if nm.startsWith "*" then (nm.drop 1).toString else nm
        if clean == fileName && hex.length == 64 then some hex.toLower else none
    | _ => none

def computeSha256? (path : FilePath) : IO (Option String) := do
  let (cmd, args) ← if ← onPath "sha256sum" then pure ("sha256sum", #[path.toString])
    else if ← onPath "shasum" then pure ("shasum", #["-a", "256", path.toString])
    else return none
  let (rc, out) ← shOut cmd args
  if rc != 0 then return none
  let hex := ((out.cliTrim.splitOn " ").headD "").cliTrim.toLower
  return if hex.length == 64 then some hex else none

def validateTarEntryPath (raw : String) (allowedExact? : Option (List String) := none) : Bool :=
  if raw.isEmpty || raw.startsWith "/" then false
  else
    let noLead := if raw.startsWith "./" then (raw.drop 2).toString else raw
    let clean := if noLead.endsWith "/" then (noLead.dropEnd 1).toString else noLead
    if clean == "." || clean.isEmpty then true
    else if clean.startsWith "/" || clean.contains '\\' || clean.contains '\x00' then false
    else
      let segs := clean.splitOn "/"
      let segsOk := segs.all fun seg => !seg.isEmpty && seg != "." && seg != ".."
      segsOk && match allowedExact? with | none => true | some allowed => allowed.contains clean

def validateTarListingSafe (pathsOut verboseOut : String) (allowedExact? : Option (List String) := none) : Except String Unit := do
  let entries := nonEmptyLines pathsOut
  if entries.isEmpty then throw "archive is empty"
  for e in entries do
    if !validateTarEntryPath e allowedExact? then
      throw s!"archive contains unsafe or unexpected entry `{e}`"
  for line in nonEmptyLines verboseOut do
    if !(line.startsWith "-" || line.startsWith "d") then
      throw s!"archive contains forbidden non-regular entry (symlink/hardlink/device): `{line}`"

def verifyTarArchiveSafe (archive : FilePath) (allowedExact? : Option (List String) := none)
    (compressed : Bool := true) : IO (Except String Unit) := do
  let listFlag := if compressed then "-tzf" else "-tf"
  let verbFlag := if compressed then "-tvzf" else "-tvf"
  let (rc1, pathsOut) ← shOut "tar" #[listFlag, archive.toString]
  if rc1 != 0 then return .error s!"failed to list archive `{archive}`"
  let (rc2, verboseOut) ← shOut "tar" #[verbFlag, archive.toString]
  if rc2 != 0 then return .error s!"failed to inspect archive `{archive}`"
  return validateTarListingSafe pathsOut verboseOut allowedExact?

def verifyElanArchive (tgz : FilePath) (triple : String) : IO (Except String Unit) := do
  let some wantHex := elanSha256ForTriple? triple
    | return .error s!"no pinned elan {elanVersion} SHA-256 digest for target `{triple}`"
  let some gotHex ← computeSha256? tgz
    | return .error "could not compute SHA-256 (missing `sha256sum`/`shasum`)"
  if gotHex != wantHex then
    return .error s!"SHA-256 mismatch for elan {elanVersion} ({triple}): expected {wantHex}, got {gotHex}"
  verifyTarArchiveSafe tgz (allowedExact? := some ["elan-init"])

def validateSdkBaseUrl (raw : String) : Except String (String × Bool) := do
  let u := Qed.Cloud.trimTrailingSlash raw.cliTrim
  if u.isEmpty || Qed.Cloud.Env.hasCtrlOrWs u "@\\?#" || u.contains ".." then
    throw s!"invalid `--sdk-url`: `{redactArg raw}`"
  let splitOriginPath (scheme : String) : String × String :=
    let rest := (u.drop scheme.length).toString
    match rest.splitOn "/" with
    | [] => (u, "")
    | hp :: pathSegs => (scheme ++ hp, "/".intercalate pathSegs)
  if u.startsWith "https://" then
    let (origin, _) := splitOriginPath "https://"
    if (Qed.Cloud.parseHttpsHostPort? origin).isNone then
      throw s!"invalid HTTPS `--sdk-url`: `{redactArg raw}`"
    return (u, false)
  else if u.startsWith "http://" then
    let (origin, _) := splitOriginPath "http://"
    if !Qed.Cloud.isStrictLoopbackUrl origin then
      throw s!"non-loopback HTTP `--sdk-url` is not allowed (use https://): `{redactArg raw}`"
    return (u, true)
  else
    throw s!"invalid `--sdk-url` scheme (expected https:// or loopback http://): `{redactArg raw}`"

private def curlDownload (url : String) (dst : FilePath) (allowLoopbackHttp : Bool := false) : IO UInt32 :=
  let protoArgs := if allowLoopbackHttp then #["--proto", "=http", "--proto-redir", "=http"]
    else #["--proto", "=https", "--proto-redir", "=https", "--tlsv1.2"]
  sh "curl" (#["-sSfL"] ++ protoArgs ++ #[url, "-o", dst.toString])

private def verifyExtractedRegularFile (extractDir rel : FilePath) : IO Bool := do
  let target := extractDir / rel
  if (← symlinkType? target) != some .file then return false
  let some rootReal ← realPath? extractDir | return false
  let some tgtReal ← realPath? target | return false
  return tgtReal.toString.startsWith (dirPrefix rootReal)

def ensureElanInstalled : IO Bool := do
  if ← onPath "lake" then return true
  let some (_, triple) ← hostPlatformTarget?
    | do IO.eprintln (red "✗ unsupported platform; install elan manually from https://github.com/leanprover/elan"); return false
  step s!"installing elan {elanVersion} (Lean toolchain manager)"
  let cacheBase := (← qedCacheHome?).getD (FilePath.mk ".qed")
  let tmp := cacheBase / s!"elan-tmp-{← IO.monoNanosNow}"
  let extractDir := tmp / "extract"
  IO.FS.createDirAll extractDir
  let url := elanArchiveUrl triple
  let tgz := tmp / "elan.tar.gz"
  let ok ← try
      if (← curlDownload url tgz) != 0 then pure false
      else
        match ← verifyElanArchive tgz triple with
        | .error e => IO.eprintln (red s!"✗ {e}"); pure false
        | .ok () =>
            if (← sh "tar" #["-xzf", tgz.toString, "-C", extractDir.toString]) != 0 then pure false
            else if !(← verifyExtractedRegularFile extractDir "elan-init") then
              IO.eprintln (red "✗ extracted `elan-init` failed regular-file / path-containment check"); pure false
            else pure ((← sh (extractDir / "elan-init").toString #["-y", "--default-toolchain", "none"]) == 0)
    finally
      try IO.FS.removeDirAll tmp catch _ => pure ()
  if !ok then IO.eprintln (red "✗ failed to install elan"); return false
  if ← onPath "lake" then return true
  IO.eprintln (red "✗ lake not found after installing elan"); return false

def sdkHasArtifacts (dir : FilePath) : IO Bool := do
  if ← (dir / "lakefile.toml").pathExists then (dir / ".lake" / "build" / "lib" / "lean" / "Qed.olean").pathExists else pure false

private def downloadAndExtractSdk (dst : FilePath) (sdkUrl? : Option String := none) : IO Bool := do
  let some (target, _) ← hostPlatformTarget?
    | do IO.eprintln (red "✗ unsupported platform for prebuilt Qed SDK (supported: macOS arm64/x64, Linux x64/arm64)"); return false
  let rawBase := sdkUrl?.getD s!"https://github.com/JacobAsmuth/qed/releases/download/v{qedVersion}"
  let (baseTrim, isLoopback) ← match validateSdkBaseUrl rawBase with
    | .ok p => pure p
    | .error e => IO.eprintln (red s!"✗ {e}"); return false
  let tarStem := s!"qed-sdk-{qedVersion}-{target}.tar"
  let archive := tarStem ++ ".gz"
  let parent := dst.parent.getD (FilePath.mk ".")
  let tmp := parent / s!"tmp-sdk-{← IO.monoNanosNow}"
  let extractDir := tmp / "extract"
  IO.FS.createDirAll extractDir
  step s!"downloading prebuilt Qed SDK ({archive})"
  let ok ← try
      let tgz := tmp / archive
      let sums := tmp / "SHA256SUMS.txt"
      if (← curlDownload s!"{baseTrim}/{archive}" tgz isLoopback) != 0 then
        IO.eprintln (red s!"✗ failed to download {baseTrim}/{archive}"); pure false
      else if (← curlDownload s!"{baseTrim}/SHA256SUMS.txt" sums isLoopback) != 0 then
        IO.eprintln (red s!"✗ failed to download {baseTrim}/SHA256SUMS.txt"); pure false
      else
        let some wantHex := parseChecksumFor (← IO.FS.readFile sums) archive
          | do IO.eprintln (red s!"✗ SHA256SUMS.txt does not list `{archive}`"); pure false
        let some gotHex ← computeSha256? tgz
          | do IO.eprintln (red "✗ could not compute SHA-256 (missing `sha256sum`/`shasum`)"); pure false
        if gotHex != wantHex then
          IO.eprintln (red s!"✗ SHA-256 mismatch for `{archive}` (expected {wantHex}, got {gotHex})"); pure false
        else
          let prep? : Option (FilePath × Bool) ←
            if ← onPath "gzip" then
              if (← sh "gzip" #["-d", tgz.toString]) != 0 then
                IO.eprintln (red s!"✗ failed to decompress `{archive}`"); pure none
              else
                pure (some (tmp / tarStem, false))
            else
              pure (some (tgz, true))
          match prep? with
          | none => pure false
          | some (tarPath, compressed) =>
              match ← verifyTarArchiveSafe tarPath (compressed := compressed) with
              | .error e => IO.eprintln (red s!"✗ unsafe SDK archive `{archive}`: {e}"); pure false
              | .ok () =>
                  let extractFlag := if compressed then "-xzf" else "-xf"
                  if (← sh "tar" #[extractFlag, tarPath.toString, "-C", extractDir.toString]) != 0 then
                    IO.eprintln (red s!"✗ failed to extract `{archive}`"); pure false
                  else if !(← verifyExtractedRegularFile extractDir "lakefile.toml") then
                    IO.eprintln (red s!"✗ invalid SDK archive `{archive}`: missing regular lakefile.toml"); pure false
                  else
                    if ← dst.pathExists then try IO.FS.removeDirAll dst catch _ => pure ()
                    IO.FS.rename extractDir dst
                    pure true
    finally
      try IO.FS.removeDirAll tmp catch _ => pure ()
  return ok

def ensureSdkReady (force : Bool := false) (sdkUrl? : Option String := none) : IO (Option FilePath) := do
  if !force then
    if let some h ← nonEmptyEnv "QED_HOME" then
      let p := FilePath.mk h
      if ← (p / "lakefile.toml").pathExists then return some p
    if ← isInRepo then return some (FilePath.mk ".")
    if let some cached ← cachedSdkDir? then
      if ← sdkHasArtifacts cached then return some cached
    if let some qh ← qedCacheHome? then
      let legacy := qh / "qed"
      if ← sdkHasArtifacts legacy then return some legacy
  let some dst ← cachedSdkDir?
    | do IO.eprintln (red "✗ cannot resolve SDK cache directory (HOME/QED_CACHE_DIR unset)"); return none
  if ← downloadAndExtractSdk dst sdkUrl? then return some dst else return none

private def lakefileUsesQedSdkLink (projectRoot : FilePath) : IO Bool := do
  let lf := projectRoot / "lakefile.toml"
  if !(← lf.pathExists) then return false
  let raw ← IO.FS.readFile lf
  return raw.contains "path = \".qed/sdk\"" || raw.contains "path = '.qed/sdk'"

def ensureProjectSdkLink (projectRoot : FilePath := ".") : IO Bool := do
  if !(← lakefileUsesQedSdkLink projectRoot) then return true
  if !(← isInRepo) then
    if !(← ensureElanInstalled) then return false
  let some sdk ← ensureSdkReady | return false
  let some sdkReal ← realPath? sdk | do IO.eprintln (red s!"✗ cannot resolve Qed SDK path `{sdk}`"); return false
  let linkDir := projectRoot / ".qed"
  let linkPath := linkDir / "sdk"
  if let some curReal ← realPath? linkPath then
    if curReal == sdkReal then return true
  IO.FS.createDirAll linkDir
  if (← symlinkMetadata? linkPath).isSome then
    match ← symlinkType? linkPath with
    | some .dir => try IO.FS.removeDirAll linkPath catch _ => pure ()
    | _ => removeIfExists linkPath
  if (← shQuiet "ln" #["-s", sdkReal.toString, linkPath.toString]) != 0 then
    IO.eprintln (red s!"✗ failed to symlink `{linkPath}` -> `{sdkReal}`"); return false
  return true

def cmdSetup (args : List String) : IO UInt32 := do
  match parseCliFlags (σ := Bool × Option String) {
    flags := [
      .bool ["--force"] (fun (_, u) => (true, u)),
      .val ["--sdk-url"] fun (f, _) v => (validateSdkBaseUrl v).map fun (u, _) => (f, some u)],
    allowPos := false,
    unknownErr := fun _ => "usage: qed setup [--force] [--sdk-url <url>]",
    missingErr := fun _ => "usage: qed setup [--force] [--sdk-url <url>]" } (false, none) args with
  | .error e => IO.eprintln (red s!"✗ {e}"); return 1
  | .ok ((force, sdkUrl?), _) =>
      if !(← ensureElanInstalled) then return 1
      let some sdk ← ensureSdkReady (force := force) (sdkUrl? := sdkUrl?) | return 1
      IO.println (green s!"✓ Qed SDK ready at {sdk}")
      return 0

end Qed.Cli
end
