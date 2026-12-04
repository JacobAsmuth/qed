module
prelude
public import Cli.Common
public import Qed.Server.Native

public section
open System (FilePath)
open Qed Qed.Server.Net Qed.Server.Db Qed.Server.Db.Migrate Qed.Server.Db.MigrateExec

namespace Qed.Cli

def defaultBaselinePath : FilePath := "qed_schema.json"

structure MigrateCliOpts where
  (dryRun checkOnly snapshot offline allowDestructive force reset skipBuild showHelp envExplicit : Bool := false)
  mode          : MigrationMode := .online
  envStr        : String := "prod"
  lockTimeoutMs : Nat := 5000
  stmtTimeoutMs : Nat := 0
  batchSize     : Nat := 1000
  retries       : Nat := 3
  baselinePath  : String := "qed_schema.json"
  renames       : List RenameSpec := []
  (url? fromUrl? toUrl? emitSql? applyFile? dbName? mod? deployName? runtimeRole? : Option String := none)
deriving Inhabited

private def parseNatFlag (name v : String) : Except String Nat :=
  v.toNat?.elim (.error s!"invalid `{name}` integer `{redactArg v}`") .ok

def parseMigrateOpts (args : List String) : Except String MigrateCliOpts :=
  let bad (flag : String) := s!"unknown or incomplete `qed migrate` flag: `{redactArg flag}`"
  Prod.fst <$> parseCliFlags {
    flags := [
      .bool ["--dry-run", "--plan"] ({ · with dryRun := true }),
      .bool ["--check"] ({ · with checkOnly := true }),
      .bool ["--snapshot"] ({ · with snapshot := true }),
      .bool ["--offline"] ({ · with offline := true }),
      .bool ["--online"] ({ · with mode := .online }),
      .bool ["--atomic", "--transactional"] ({ · with mode := .atomic }),
      .bool ["--dev"] ({ · with envStr := "dev", envExplicit := true }),
      .bool ["--allow-destructive"] ({ · with allowDestructive := true }),
      .bool ["--force"] ({ · with force := true }),
      .bool ["--reset"] ({ · with reset := true }),
      .bool ["--skip-build"] ({ · with skipBuild := true }),
      .bool ["--help", "-h"] ({ · with showHelp := true }),
      .valOk ["--env"] (fun o v => { o with envStr := v.toLower, envExplicit := true }),
      .valOk ["--url"] (fun o v => { o with url? := some v }),
      .valOk ["--from"] (fun o v => { o with fromUrl? := some v }),
      .valOk ["--to"] (fun o v => { o with toUrl? := some v }),
      .valOk ["--emit-sql"] (fun o v => { o with emitSql? := some v }),
      .valOk ["--file"] (fun o v => { o with applyFile? := some v }),
      .valOk ["--db"] (fun o v => { o with dbName? := some v }),
      .valOk ["--mod"] (fun o v => { o with mod? := some v }),
      .valOk ["--deploy"] (fun o v => { o with deployName? := some v }),
      .valOk ["--runtime-role"] (fun o v => { o with runtimeRole? := some v }),
      .valOk ["--baseline"] (fun o v => { o with baselinePath := v }),
      .val ["--rename"] (fun o v => (parseRenameSpec v).map fun r => { o with renames := o.renames ++ [r] }),
      .val ["--lock-timeout"] (fun o v => (parseNatFlag "--lock-timeout" v).map fun n => { o with lockTimeoutMs := n }),
      .val ["--statement-timeout"] (fun o v => (parseNatFlag "--statement-timeout" v).map fun n => { o with stmtTimeoutMs := n }),
      .val ["--batch-size"] (fun o v => (parseNatFlag "--batch-size" v).map fun n => { o with batchSize := max 1 n }),
      .val ["--retries"] (fun o v => (parseNatFlag "--retries" v).map fun n => { o with retries := n })],
    allowEq := true, allowPos := false, unknownErr := bad, missingErr := bad } {} args

/-- Validate mutually exclusive CLI mode flags BEFORE touching any database or file. -/
def validateMigrateOpts (opts : MigrateCliOpts) : Except String Unit := do
  if opts.showHelp then return ()
  if Qed.Cloud.DeployEnv.parse? opts.envStr |>.isNone then
    throw s!"invalid `--env` value `{opts.envStr}` (expected dev, preview, staging, or prod)"
  if (opts.fromUrl?.isSome && opts.toUrl?.isNone) || (opts.fromUrl?.isNone && opts.toUrl?.isSome) then
    throw "`--from` and `--to` must be provided together"
  if opts.dryRun && opts.checkOnly then
    throw "`--dry-run` and `--check` cannot be combined"
  let hasCopy := opts.fromUrl?.isSome
  let hasFile := opts.applyFile?.isSome
  let hasEmit := opts.emitSql?.isSome
  if opts.snapshot && (opts.dryRun || opts.checkOnly || opts.offline || hasEmit || hasFile || opts.reset || hasCopy) then
    throw "`--snapshot` cannot be combined with `--dry-run`, `--check`, `--offline`, `--emit-sql`, `--file`, `--reset`, or `--from`/`--to`"
  if hasFile && (opts.dryRun || opts.checkOnly || opts.offline || hasEmit || opts.reset || hasCopy) then
    throw "`--file` cannot be combined with `--dry-run`, `--check`, `--offline`, `--emit-sql`, `--reset`, or `--from`/`--to`"
  if hasEmit && (opts.dryRun || opts.checkOnly || opts.reset || hasCopy) then
    throw "`--emit-sql` cannot be combined with `--dry-run`, `--check`, `--reset`, or `--from`/`--to`"
  if hasCopy && (opts.offline || opts.url?.isSome || opts.reset) then
    throw "`--from`/`--to` cannot be combined with `--offline`, `--url`, or `--reset`"
  if opts.reset then
    if !opts.envExplicit || opts.envStr != "dev" then
      throw "`--reset` is strictly restricted to `--env dev` (or `--dev`)"
    if opts.dryRun || opts.checkOnly || opts.offline || hasEmit || hasFile || hasCopy then
      throw "`--reset` cannot be combined with `--dry-run`, `--check`, `--offline`, `--emit-sql`, `--file`, or `--from`/`--to`"
  if opts.offline then
    if !(opts.dryRun || opts.checkOnly || hasEmit) then
      throw "`--offline` requires `--dry-run`, `--check`, or `--emit-sql`"
    if opts.url?.isSome then
      throw "`--offline` cannot be combined with `--url`"

/-- Redact userinfo credentials (including passwords containing `@`) and `password=` query parameters. -/
def redactPgUrl (raw : String) : String :=
  let redactQuery (q : String) : String :=
    "&".intercalate <| (q.splitOn "&").map fun kv =>
      match kv.splitOn "=" with
      | k :: _ :: _ => if k.toLower == "password" then s!"{k}=<redacted>" else kv
      | _ => kv
  match raw.splitOn "://" with
  | scheme :: restParts@(_ :: _) =>
      let rest := "://".intercalate restParts
      let (beforeQ, qPart) := match rest.splitOn "?" with
        | a :: b :: bs => (a, "?" ++ redactQuery ("?".intercalate (b :: bs)))
        | _ => (rest, "")
      let (authority, pathPart) := match beforeQ.splitOn "/" with
        | a :: b :: bs => (a, "/" ++ "/".intercalate (b :: bs))
        | _ => (beforeQ, "")
      let redactedAuth := match (authority.splitOn "@").reverse with
        | hostPort :: _ :: _ => s!"<redacted>@{hostPort}"
        | _ => authority
      s!"{scheme}://{redactedAuth}{pathPart}{qPart}"
  | _ => raw

private def migrateUsage : String :=
  "Usage: qed migrate [options]\n\n" ++
  "  (default)                 Diff live DB vs compiled schema and apply if needed (no-op if current)\n" ++
  "  --dry-run | --plan        Read-only: introspect DB, run pre-flight data checks, print SQL & hazards\n" ++
  "  --check                   Read-only CI/deploy gate (exit 0 if up to date, 1 if migration needed)\n" ++
  "  --snapshot                Write/update qed_schema.json baseline for compile/build-time checks\n" ++
  "  --emit-sql <file>         Write generated PostgreSQL SQL plan to a file for editing/splitting\n" ++
  "  --file <file>             Apply a custom/edited SQL file under advisory lock + migration ledger\n" ++
  "  --from <url> --to <url>   Resumable FK-ordered copy & transform into a new Postgres DB\n\n" ++
  "Options:\n" ++
  "  --env <env>               dev | preview | staging | prod (shorthand: --dev; auto-uses dev locally if no prod URL set)\n" ++
  "  --url <pg-url>            Explicit PostgreSQL connection URL\n" ++
  "  --runtime-role <role>     Runtime PostgreSQL role for two-role `migration_url` grants\n" ++
  "  --db <name>               Target a specific `database` block\n" ++
  "  --mod <module>            Root Lean module (default: auto-detected)\n" ++
  "  --deploy <name>           Select a `deploy` block when multiple exist\n" ++
  "  --baseline <path>         Baseline file path (default: qed_schema.json)\n" ++
  "  --online | --atomic       Execution mode (default: --online; --atomic runs in one transaction)\n" ++
  "  --offline                 Diff against qed_schema.json instead of connecting to live Postgres\n" ++
  "  --rename tbl.old=new      Explicit column rename (repeatable; re-encrypts encrypted columns)\n" ++
  "  --allow-destructive       Allow DROP TABLE / DROP COLUMN / DROP INDEX\n" ++
  "  --lock-timeout <ms>       DDL lock timeout in ms (default: 5000; 0 to disable)\n" ++
  "  --statement-timeout <ms>  Statement timeout in ms (default: 0)\n" ++
  "  --batch-size <n>          Batch size for backfills and --from/--to copy (default: 1000)\n" ++
  "  --retries <n>             Lock-timeout/deadlock retry attempts (default: 3)\n" ++
  "  --force                   Force --from/--to copy even if target matches schema hash\n" ++
  "  --reset                   Wipe & recreate local dev tables (--dev / --env dev + localhost only)\n" ++
  "  --skip-build              Reuse existing .olean without rebuilding the module\n"

def emitDbSchemaBaseline (q : QedjsEnv) (mod : String) (deployName? dbName? : Option String := none)
    (skipVerify : Bool := false) : ExceptT String IO SchemaBaseline := do
  let planDir : FilePath := ".qed" / "plans"
  IO.FS.createDirAll planDir
  let planDirReal ← IO.FS.realPath planDir
  let outPath : FilePath := planDir / s!"db_schema_{← Qed.Server.Prim.randomHex 16}.json"
  let skipQed ← liftIO ((!·) <$> isInRepo)
  let args := #["--emit-db-schema", outPath.toString, mod] ++
    (if skipVerify then #["--skip-verify"] else if skipQed then #["--skip-qed"] else #[]) ++
    (deployName?.elim #[] fun d => #["--deploy", d]) ++
    (dbName?.elim #[] fun d => #["--db", d])
  let res ← liftIO <| try
    let out ← IO.Process.output { cmd := q.bin.toString, args, env := #[("LEAN_PATH", some q.leanPath)] }
    if out.exitCode != 0 then pure (.error s!"failed to extract compiled database schema: {(out.stderr ++ out.stdout).cliTrim}")
    else do
      let realOut ← IO.FS.realPath outPath
      if !realOut.toString.startsWith (dirPrefix planDirReal) then
        pure (.error s!"schema temp file resolved outside `{planDirReal}`")
      else
        let raw := (← IO.FS.readFile realOut).cliTrim
        pure ((Json.parse raw).mapError (s!"invalid schema JSON: {·}") >>= fromJson)
  finally removeIfExists outPath
  liftP res

def loadSchemaBaselineFile (path : FilePath) : ExceptT String IO SchemaBaseline := do
  if !(← path.pathExists) then throw s!"schema baseline file not found: `{path}`"
  let raw ← IO.FS.readFile path
  liftP ((Json.parse raw.cliTrim).mapError (s!"invalid baseline JSON `{path}`: {·}") >>= fromJson)

def writeSchemaBaselineFile (path : FilePath) (b : SchemaBaseline) : ExceptT String IO Unit := do
  let safe := SchemaBaseline.mkChecked b.rootModule (b.databases.map DbSchemaSnap.redactedForBaseline)
  if let some parent := path.parent then
    if !parent.toString.isEmpty then IO.FS.createDirAll parent
  IO.FS.writeFile path ((toJson safe).render ++ "\n")

private def mergeWriteBaselineFile (path : FilePath) (rootMod : String) (updatedDbs : List DbSchemaSnap)
    (createIfMissing : Bool) : ExceptT String IO (Option SchemaBaseline) := do
  let existsNow ← liftIO path.pathExists
  if !existsNow && !createIfMissing then return none
  let existing? ← if existsNow then some <$> loadSchemaBaselineFile path else pure none
  let merged := SchemaBaseline.mergeUpdate existing? rootMod updatedDbs
  writeSchemaBaselineFile path merged
  return some merged

/-- Compare compiled schemas against `qed_schema.json` (if present).
    Returns `true` if no baseline exists or all changes are safe/compatible;
    returns `false` on breaking/destructive drift when `strict = true` (unless `QED_ALLOW_SCHEMA_DRIFT=1`). -/
@[noinline] def checkBaselineCompat (q : QedjsEnv) (mod : String) (baselinePath : FilePath := defaultBaselinePath)
    (strict : Bool := true) (renames : List RenameSpec := []) (skipVerify : Bool := true) : IO Bool := do
  if !(← baselinePath.pathExists) then return true
  let allowDrift := match (← IO.getEnv "QED_ALLOW_SCHEMA_DRIFT").map (fun s => s.cliTrim.toLower) with
    | some "1" | some "true" => true
    | _ => false
  match ← (do
    let base ← loadSchemaBaselineFile baselinePath
    let effMod := if !base.rootModule.isEmpty then base.rootModule else mod
    let cur ← emitDbSchemaBaseline q effMod (skipVerify := skipVerify)
    return (base, effMod, cur)).run with
  | .error e =>
      IO.eprintln (red s!"✗ schema baseline check failed: {e}")
      return !strict || allowDrift
  | .ok (base, effMod, cur) =>
      let checkOne (curDb : DbSchemaSnap) : IO Bool := do
        match base.databases.find? (·.name == curDb.name) with
        | none => return true
        | some baseDb =>
            let liveBase := LiveDbCatalog.ofSchemaSnap baseDb
            let dbRenames := renames.filter fun r => curDb.tables.any (·.name.raw == r.table)
            let plan := planMigration liveBase curDb dbRenames
            if plan.isEmpty then return true
            if !plan.hasBreaking && !plan.hasDestructive then
              IO.println s!"  schema `{curDb.name}`: {plan.ops.length} additive change(s) vs `{baselinePath}` (run `qed migrate` before prod deploy)"
              return true
            let prefixLbl := if strict && !allowDrift then red "✗ breaking/destructive" else yellow "! warning: breaking/destructive"
            IO.eprintln s!"{prefixLbl} schema change vs `{baselinePath}` in `{curDb.name}`:"
            IO.eprintln (plan.formatReport .online)
            IO.eprintln "  Hint: Run `qed migrate --dry-run` to inspect hazards, `qed migrate --emit-sql plan.sql` to customize rollout order, or `qed migrate --from <old> --to <new>` to migrate into a new DB."
            if strict && allowDrift then
              IO.eprintln (yellow "  ! continuing prod build because QED_ALLOW_SCHEMA_DRIFT=1 is set")
              return true
            return !strict
      let okCur ← cur.databases.foldlM (init := true) fun ok db => do
        let dOk ← checkOne db
        return ok && dOk
      let okDropped ← base.databases.foldlM (init := okCur) fun ok bdb => do
        if cur.databases.any (·.name == bdb.name) then return ok
        let prefixLbl := if strict && !allowDrift then red "✗" else yellow "!"
        IO.eprintln s!"{prefixLbl} database `{bdb.name}` present in `{baselinePath}` was removed from `{effMod}`"
        return ok && (!strict || allowDrift)
      return okDropped

private def resolveTargetUrl (opts : MigrateCliOpts) (snap : DbSchemaSnap) : ExceptT String IO (String × String × Bool) := do
  let cfg := snap.toDbConfig
  match opts.url? with
  | some u =>
      let t := u.cliTrim
      if !(t.startsWith "postgres://" || t.startsWith "postgresql://") then
        throw s!"invalid `--url` scheme (expected postgres:// or postgresql://)"
      return ("url", t, false)
  | none =>
      if opts.envExplicit then
        match ← liftIO (Qed.Server.Native.resolveDbMigrationConfigCore (some opts.envStr) false cfg) with
        | .ok tr => return (opts.envStr, tr.url, tr.ssrfGuard)
        | .error e => throw e.message
      else
        let envVar? := (← liftIO (IO.getEnv "QED_DEPLOY_ENV")).bind fun s =>
          let t := s.cliTrim.toLower; if t.isEmpty then none else some t
        match envVar? with
        | some ev =>
            match ← liftIO (Qed.Server.Native.resolveDbMigrationConfigCore (some ev) false cfg) with
            | .ok tr => return (ev, tr.url, tr.ssrfGuard)
            | .error e => throw e.message
        | none =>
            match ← liftIO (Qed.Server.Native.resolveDbMigrationConfigCore (some "prod") false cfg) with
            | .ok tr => return ("prod", tr.url, tr.ssrfGuard)
            | .error prodErr =>
                if snap.devFallback?.isSome || snap.envEndpoints?.isSome then
                  match ← liftIO (Qed.Server.Native.resolveDbMigrationConfigCore (some "dev") false cfg) with
                  | .ok tr =>
                      liftIO (IO.println s!"  info: `{snap.name}` defaulting to --env dev (local Postgres); pass --env prod or --url <url> for production")
                      return ("dev", tr.url, tr.ssrfGuard)
                  | .error _ => throw prodErr.message
                else throw prodErr.message

private def resolveRuntimeRole? (opts : MigrateCliOpts) (effEnv : String) (snap : DbSchemaSnap) : IO (Option String) := do
  if !snap.usesTwoRoleRls then return none
  if let some r := opts.runtimeRole? then return some r
  let ev? := if effEnv == "url" || effEnv == "baseline" then none else some effEnv
  match ← Qed.Server.Native.resolveDbConfigCore ev? false snap.toDbConfig with
  | .ok tr => match Qed.Server.Db.PgWire.parsePgUrl tr.url with
      | .ok p => return if p.user.isEmpty then none else some p.user
      | .error _ => return none
  | .error _ => return none

private def checkRenamesMatchAnyDb (dbs : List DbSchemaSnap) (renames : List RenameSpec) : Except String Unit :=
  renames.forM fun r => do
    if !dbs.any (fun db => db.tables.any (·.name.raw == r.table)) then
      throw s!"`--rename {r.table}.{r.oldCol}={r.newCol}`: table `{r.table}` does not exist in any targeted database"

@[noinline] private def runMigrate (args : List String) : ExceptT String IO UInt32 := do
  let opts ← liftP (parseMigrateOpts args)
  if opts.showHelp then liftIO (IO.print migrateUsage); return 0
  liftP (validateMigrateOpts opts)
  let mod ← opts.mod?.elim (liftIO jsRoot) pure
  if !opts.skipBuild then
    liftIO (step s!"building `{mod}`")
    if (← liftIO (shLakeBuild #["build", mod])) != 0 then throw s!"failed to build `{mod}`"
  let some q ← liftIO (resolveQedjsEnv (needBuild := !opts.skipBuild)) | throw "could not locate `qedjs` binary"
  let baseline ← emitDbSchemaBaseline q mod opts.deployName? opts.dbName?
  if baseline.databases.isEmpty then
    liftIO (IO.println s!"no `database` blocks found in `{mod}`; nothing to migrate")
    return 0
  let basePath : FilePath := opts.baselinePath
  -- 1. Snapshot-only mode (merges & redacts secrets; never wipes untouched DBs)
  if opts.snapshot then
    let some merged ← mergeWriteBaselineFile basePath baseline.rootModule baseline.databases (createIfMissing := true)
      | throw "internal error writing baseline"
    liftIO (IO.println (green s!"✓ wrote schema baseline `{basePath}` ({merged.databases.length} database(s), hash {merged.schemaHash})"))
    return 0
  liftP (checkRenamesMatchAnyDb baseline.databases opts.renames)
  -- 2. Fresh-DB copy mode (`--from` -> `--to`)
  if let (some fromRaw, some toRaw) := (opts.fromUrl?, opts.toUrl?) then
    let targetDb ← match baseline.databases with
      | [db] => pure db
      | _ => throw s!"multiple databases in `{mod}` ({", ".intercalate (baseline.databases.map (·.name))}); pass `--db <Name>` with `--from`/`--to`"
    let fromLive ← liftE (introspectPgCatalog fromRaw false (some targetDb.name))
    let toLive ← liftE (introspectPgCatalog toRaw false (some targetDb.name))
    liftP (validateCopyCompatibility fromLive targetDb opts.renames)
    let toPlan := planMigration toLive targetDb []
    if opts.checkOnly then
      if toLive.appliedCopyHash? == some targetDb.schemaHash && toPlan.isEmpty then
        liftIO (IO.println (green s!"✓ `{targetDb.name}`: target DB matches source copy & schema hash {targetDb.schemaHash}"))
        return 0
      else
        liftIO (IO.eprintln (red s!"✗ `{targetDb.name}`: target DB has not completed copy for schema hash {targetDb.schemaHash}"))
        if !toPlan.isEmpty then liftIO (IO.eprintln (toPlan.formatReport opts.mode))
        return 1
    if opts.dryRun then
      liftIO <| IO.println s!"Copy plan for `{targetDb.name}`: {redactPgUrl fromRaw} -> {redactPgUrl toRaw}"
      liftIO <| IO.println s!"  source tables: {fromLive.tables.length}, target tables: {targetDb.tables.length}, target hash: {targetDb.schemaHash}"
      liftIO <| IO.println "  ✓ source-to-target schema copy compatibility verified"
      liftIO <| IO.println (toPlan.formatReport opts.mode)
      return 0
    liftIO (step s!"migrating `{targetDb.name}` from {redactPgUrl fromRaw} to {redactPgUrl toRaw}")
    let execOpts : ExecOpts := {
      mode := opts.mode, lockTimeoutMs := opts.lockTimeoutMs, stmtTimeoutMs := opts.stmtTimeoutMs,
      batchSize := opts.batchSize, retries := opts.retries, allowDestructive := opts.allowDestructive,
      runtimeRole? := opts.runtimeRole?, log := IO.println }
    let rep ← liftE (copyDatabase fromRaw toRaw targetDb opts.renames execOpts opts.force)
    if rep.skipped then
      liftIO (IO.println (green s!"✓ `{targetDb.name}` already migrated on target DB (no-op)"))
    else
      liftIO (IO.println (green s!"✓ migrated `{targetDb.name}` to new DB ({rep.tablesCopied} table(s), {rep.rowsCopied} row(s))"))
      discard <| mergeWriteBaselineFile basePath baseline.rootModule [targetDb] (createIfMissing := false)
    return 0
  -- 3. Custom SQL file mode (`--file <path>`)
  if let some sqlPathStr := opts.applyFile? then
    let sqlPath : FilePath := sqlPathStr
    if !(← sqlPath.pathExists) then throw s!"SQL file not found: `{sqlPath}`"
    let sqlText ← IO.FS.readFile sqlPath
    let targetDb ← match baseline.databases with
      | [db] => pure db
      | _ => throw s!"multiple databases in `{mod}`; pass `--db <Name>` with `--file`"
    let (_, url, ssrf) ← resolveTargetUrl opts targetDb
    liftIO (step s!"applying custom SQL file `{sqlPath}` to `{targetDb.name}` ({redactPgUrl url})")
    let execOpts : ExecOpts := { lockTimeoutMs := opts.lockTimeoutMs, stmtTimeoutMs := opts.stmtTimeoutMs, ssrfGuard := ssrf, log := IO.println }
    let remPlan ← liftE (executeSqlFile url targetDb sqlText opts.renames execOpts)
    if remPlan.isEmpty then
      liftIO (IO.println (green s!"✓ `{targetDb.name}` now matches compiled schema (hash {targetDb.schemaHash})"))
      discard <| mergeWriteBaselineFile basePath baseline.rootModule [targetDb] (createIfMissing := false)
      return 0
    else
      liftIO (IO.println s!"✓ applied `{sqlPath}` (recorded as partial); remaining diff vs compiled schema:")
      liftIO (IO.println (remPlan.formatReport opts.mode))
      return 0
  let baseFileOpt? ← if opts.offline then some <$> loadSchemaBaselineFile basePath else pure none
  -- 4. Standard live (or --offline baseline) diff / dry-run / check / emit-sql / reset / apply per database
  let rec processDbs (sqlAcc : List String) (pending : Bool) (appliedProdDbs : List DbSchemaSnap) :
      List DbSchemaSnap → ExceptT String IO (List String × Bool × List DbSchemaSnap)
    | [] => return (sqlAcc, pending, appliedProdDbs)
    | db :: rest => do
        let dbRenames := opts.renames.filter fun r => db.tables.any (·.name.raw == r.table)
        let (effEnv, live, urlAndSsrf?) ← match baseFileOpt? with
          | some bf =>
              let l := match bf.databases.find? (·.name == db.name) with
                | some bdb => LiveDbCatalog.ofSchemaSnap bdb
                | none => {}
              pure ("baseline", l, none)
          | none =>
              let (ev, url, ssrf) ← resolveTargetUrl opts db
              if opts.reset then
                if !isLoopbackPgUrl url then
                  throw s!"refusing `--reset` on non-localhost database URL `{redactPgUrl url}`"
                liftIO (step s!"resetting local dev database `{db.name}` ({redactPgUrl url})")
                liftE (resetDevDatabase url ssrf db)
              pure (ev, ← liftE (introspectPgCatalog url ssrf (some db.name)), some (url, ssrf))
        let plan ← liftP (planMigrationChecked live db dbRenames)
        if opts.emitSql?.isSome then
          processDbs (sqlAcc ++ [plan.renderSql opts.mode opts.lockTimeoutMs opts.stmtTimeoutMs]) (pending || !plan.isEmpty) appliedProdDbs rest
        else if opts.checkOnly then
          if plan.isEmpty then
            liftIO (IO.println (green s!"✓ `{db.name}` ({effEnv}): up to date (hash {db.schemaHash})"))
            processDbs sqlAcc pending appliedProdDbs rest
          else
            liftIO (IO.eprintln (red s!"✗ `{db.name}` ({effEnv}): migration required"))
            liftIO (IO.eprintln (plan.formatReport opts.mode))
            processDbs sqlAcc true appliedProdDbs rest
        else if opts.dryRun then
          liftIO (IO.println (plan.formatReport opts.mode))
          let preFail ← if !plan.preFlightChecks.isEmpty then
              match urlAndSsrf? with
              | some (url, ssrf) =>
                  let pre ← liftE (runPreFlightChecks url ssrf live plan.preFlightChecks (allowRlsFallback := false) (isDryRun := true) opts.lockTimeoutMs)
                  pre.skipped.forM fun s => liftIO (IO.println s!"  ! {s}")
                  pre.failures.forM fun (ck, cnt) => liftIO (IO.eprintln (red s!"  ✗ pre-flight violation: {ck.label} ({cnt} row(s))"))
                  pure (!pre.failures.isEmpty)
              | none => pure false
            else pure false
          liftIO (IO.println ("\n" ++ plan.renderSql opts.mode opts.lockTimeoutMs opts.stmtTimeoutMs))
          processDbs sqlAcc (pending || preFail) appliedProdDbs rest
        else
          let some (url, ssrf) := urlAndSsrf? | throw "internal error: missing live DB URL"
          if plan.isEmpty then
            liftIO (IO.println (green s!"✓ `{db.name}` ({effEnv}): already up to date (hash {db.schemaHash}); no migration needed"))
            processDbs sqlAcc pending appliedProdDbs rest
          else
            liftIO (IO.println (plan.formatReport opts.mode))
            liftIO (step s!"applying {plan.ops.length} step(s) to `{db.name}` ({redactPgUrl url}, {opts.mode.toString} mode)")
            let runtimeRole? ← liftIO (resolveRuntimeRole? opts effEnv db)
            let execOpts : ExecOpts := {
              mode := opts.mode, lockTimeoutMs := opts.lockTimeoutMs, stmtTimeoutMs := opts.stmtTimeoutMs,
              batchSize := opts.batchSize, retries := opts.retries, allowDestructive := opts.allowDestructive,
              ssrfGuard := ssrf, runtimeRole?, log := IO.println }
            let n ← liftE (executeMigrationPlan url db dbRenames execOpts)
            liftIO (IO.println (green s!"✓ migrated `{db.name}` ({n} step(s), hash {db.schemaHash})"))
            let nextApplied := if effEnv == "prod" && opts.url?.isNone then appliedProdDbs ++ [db] else appliedProdDbs
            processDbs sqlAcc pending nextApplied rest
  let (allSql, hasPending, appliedProdDbs) ← processDbs [] false [] baseline.databases
  if let some outFile := opts.emitSql? then
    let p : FilePath := outFile
    if let some parent := p.parent then
      if !parent.toString.isEmpty then IO.FS.createDirAll parent
    IO.FS.writeFile p ("\n".intercalate allSql)
    liftIO (IO.println (green s!"✓ wrote SQL migration plan to `{p}`"))
    return 0
  if opts.checkOnly || opts.dryRun then
    return if hasPending then 1 else 0
  if !appliedProdDbs.isEmpty then
    if let some merged ← mergeWriteBaselineFile basePath baseline.rootModule appliedProdDbs (createIfMissing := false) then
      liftIO (IO.println s!"  updated `{basePath}` (hash {merged.schemaHash})")
  return 0

def cmdMigrate (args : List String) : IO UInt32 := runExceptCmd (runMigrate args)

end Qed.Cli
end
