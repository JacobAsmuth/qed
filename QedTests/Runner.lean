module
prelude
public import Qed.Prelude
import Init.System.Platform
import Std.Sync.Mutex
import Qed.Server.Db.PgWire
import QedTests.Native.Harness
import QedTests.Native.CliScaffold
import QedTests.Native.Database
import QedTests.Native.FullstackRpc
import QedTests.Native.WebSocket
import QedTests.Native.VerificationAndJobs
import QedTests.Native.AuthAndDeploy
import QedTests.Native.CloudDeploy

private def parseRunnerArgs : List String → Bool → Bool → Bool → Option Nat → List String → (Bool × Bool × Bool × Option Nat × List String)
  | [], timing, listOnly, showHelp, jobs?, suites => (timing, listOnly, showHelp, jobs?, suites.reverse)
  | "--timing" :: rest, _, listOnly, showHelp, jobs?, suites => parseRunnerArgs rest true listOnly showHelp jobs? suites
  | "--list" :: rest, timing, _, showHelp, jobs?, suites => parseRunnerArgs rest timing true showHelp jobs? suites
  | "--help" :: rest, timing, listOnly, _, jobs?, suites | "-h" :: rest, timing, listOnly, _, jobs?, suites =>
      parseRunnerArgs rest timing listOnly true jobs? suites
  | "--jobs" :: n :: rest, timing, listOnly, showHelp, jobs?, suites =>
      parseRunnerArgs rest timing listOnly showHelp (n.toNat?.orElse fun _ => jobs?) suites
  | a :: rest, timing, listOnly, showHelp, jobs?, suites =>
      if a.startsWith "--jobs=" then
        parseRunnerArgs rest timing listOnly showHelp (((a.drop 7).toString.toNat?).orElse fun _ => jobs?) suites
      else parseRunnerArgs rest timing listOnly showHelp jobs? (a :: suites)

private def runSuites (suites : Array (String × IO Bool)) (jobs? : Option Nat := none) : IO UInt32 := do
  let defaultJobs := if System.Platform.isOSX then 2 else 3
  let nWorkers := max 1 (min (max 1 (jobs?.getD defaultJobs)) suites.size)
  let failedCnt ← Std.Mutex.new (0 : Nat)
  let acts : List (IO Unit) := suites.toList.map fun (name, fn) => do
    try
      if !(← fn) then failedCnt.atomically (modify (· + 1))
    catch e =>
      IO.eprintln s!"  ✗ {name}: exception: {e}"
      (← IO.getStderr).flush
      failedCnt.atomically (modify (· + 1))
  QedTests.Native.runTasks acts (maxConcurrency := nWorkers)
  let failed ← failedCnt.atomically get
  if failed == 0 then
    IO.println s!"\x1b[32m✓ {suites.size}/{suites.size} test suites passed\x1b[0m"
    (← IO.getStdout).flush
    return 0
  IO.eprintln s!"\x1b[31m✗ {failed}/{suites.size} test suite(s) failed\x1b[0m"
  (← IO.getStderr).flush
  return 1

public def main (args : List String) : IO UInt32 := do
  let (timing, listOnly, showHelp, jobs?, suiteArgs) := parseRunnerArgs args false false false none []
  if timing then QedTests.Native.setTimingEnabled true
  -- Longest-first order so bounded worker pools start heavy suites immediately.
  let allSuites : Array (String × IO Bool) := #[
    ("cli-scaffold", QedTests.Native.CliScaffold.run),
    ("database", QedTests.Native.Database.run),
    ("cloud-deploy", QedTests.Native.CloudDeploy.run),
    ("fullstack-rpc", QedTests.Native.FullstackRpc.run),
    ("websockets", QedTests.Native.WebSocket.run),
    ("auth-and-deploy", QedTests.Native.AuthAndDeploy.run),
    ("verification-and-jobs", QedTests.Native.VerificationAndJobs.run)]
  let validNames := allSuites.map Prod.fst
  if showHelp then
    IO.println s!"Usage: qedtest [--timing] [--jobs <n>] [--list] [suite...]\n\nSuites: {", ".intercalate validNames.toList}"
    return 0
  if listOnly then
    for nm in validNames do IO.println nm
    return 0
  let unknown := suiteArgs.filter (!validNames.contains ·)
  if !unknown.isEmpty then
    IO.eprintln s!"\x1b[31m✗ unknown test suite(s): {", ".intercalate unknown}\x1b[0m"
    IO.eprintln s!"  available suites: {", ".intercalate validNames.toList}"
    return 1
  let suites := if suiteArgs.isEmpty then allSuites else allSuites.filter fun (nm, _) => suiteArgs.contains nm
  let needsPg := suites.any fun (nm, _) => nm == "database" || nm == "auth-and-deploy"
  if !needsPg then
    return ← runSuites suites jobs?
  let pgDataDir := s!"/tmp/qed-test-pg-{← Qed.Server.Prim.randomHex 8}"
  match ← Qed.Server.Db.PgWire.LocalPg.startCluster pgDataDir with
  | .error e =>
      IO.eprintln s!"\x1b[31m✗ failed starting local PostgreSQL 19 cluster: {e}\x1b[0m"
      (← IO.getStderr).flush
      return 1
  | .ok handle =>
      Qed.Server.Db.PgWire.LocalPg.setSharedBaseUrl? (some handle.appBaseUrl)
      try
        runSuites suites jobs?
      finally
        Qed.Server.Db.PgWire.LocalPg.setSharedBaseUrl? none
        Qed.Server.Db.PgWire.LocalPg.stopCluster handle
        try IO.FS.removeDirAll (System.FilePath.mk pgDataDir) catch _ => pure ()
