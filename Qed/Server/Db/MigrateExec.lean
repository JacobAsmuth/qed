import Qed.Base64
import Qed.Server.Db.Migrate
import Qed.Server.Db.PgWire

/-! ## PostgreSQL Migration Executor, Deep Catalog Introspection & Resumable DB Copy (`Qed.Server.Db.MigrateExec`) -/

namespace Qed.Server.Db.MigrateExec

open Qed Qed.Server Qed.Server.Db Qed.Server.Db.Migrate

/-! ### 1. Catalog Helpers & Connection Utilities -/

private abbrev liftE {α : Type} (x : IO (Except String α)) : ExceptT String IO α := ExceptT.mk x

private def cellStr? (r : DbRow) (i : Nat) : Option String :=
  match r[i]? with | some (.text s) => some s | _ => none

private def cellBool (r : DbRow) (i : Nat) : Bool :=
  match r[i]? with | some (.bool b) => b | some (.text "t") | some (.text "true") => true | _ => false

private def cellInt? (r : DbRow) (i : Nat) : Option Int :=
  match r[i]? with
  | some (.int n) => some n
  | some (.text s) => s.toInt?
  | _ => none

private def parseOnDeleteCode : String → OnDeleteAction
  | "c" => .cascade | "n" => .setNull | "r" => .restrict | _ => .noAction

private def parseJsonStrList (s : String) : List String :=
  match Json.parse s >>= (fromJson (α := List String)) with
  | .ok xs => xs
  | .error _ => []

private def isRetryableLockErr (msg : String) : Bool :=
  msg.contains "[55P03]" || msg.contains "[40P01]" ||
  msg.contains "lock timeout" || msg.contains "deadlock detected"

def isLoopbackPgUrl (url : String) : Bool :=
  match PgWire.parsePgUrl url with
  | .ok p =>
      let h := p.host.toLower
      h == "127.0.0.1" || h == "localhost" || h == "::1" || h == "[::1]"
  | .error _ => false

private def ensureLocalPgvectorIfNeeded (url : String) (exts : List String) : IO (Except String Unit) := do
  if exts.contains "vector" && isLoopbackPgUrl url then
    PgWire.LocalPg.ensurePgvectorInstalled
  else
    return .ok ()

private def withPgTxConn {α : Type} (url : String) (ssrfGuard : Bool) (commit : Bool := true)
    (act : PgWire.PgConn → IO (Except (String × PgWire.PgConn) (α × PgWire.PgConn))) : IO (Except String α) := do
  let pgCfg ← match PgWire.parsePgUrl url with | .ok c => pure c | .error e => return .error e
  let (conn, _) ← match ← PgWire.acquireConn { pgCfg with ssrfGuard } with | .ok c => pure c | .error e => return .error e
  let (bRes, c1) ← PgWire.execSimpleOnConn conn "BEGIN"
  let cBegun ← match bRes with | .ok c => pure c | .error e => PgWire.releaseConn { c1 with healthy := false }; return .error e
  let rollback (c : PgWire.PgConn) : IO Unit := do
    if c.healthy then
      let (_, cRb) ← PgWire.execSimpleOnConn c "ROLLBACK"
      PgWire.releaseConn cRb
    else PgWire.releaseConn c
  match ← act cBegun with
  | .error (e, cErr) => rollback cErr; return .error e
  | .ok (val, cDone) =>
      if !commit then rollback cDone; return .ok val
      match ← PgWire.execSimpleOnConnTag cDone "COMMIT" with
      | (.ok (tag, cFin), _) =>
          PgWire.releaseConn cFin
          if !tag.isEmpty && tag != "COMMIT" then return .error s!"COMMIT rolled back ({tag})" else return .ok val
      | (.error e, cErr) => PgWire.releaseConn { cErr with healthy := false }; return .error e

private def setLocalTimeouts (c : PgWire.PgConn) (lockTimeoutMs stmtTimeoutMs : Nat) :
    IO (Except (String × PgWire.PgConn) PgWire.PgConn) := do
  let stmts :=
    (if lockTimeoutMs > 0 then [s!"SET LOCAL lock_timeout = '{lockTimeoutMs}ms'"] else []) ++
    (if stmtTimeoutMs > 0 then [s!"SET LOCAL statement_timeout = '{stmtTimeoutMs}ms'"] else [])
  if stmts.isEmpty then return .ok c
  match ← PgWire.execSimpleOnConn c ("; ".intercalate stmts) with
  | (.ok c', _) => return .ok c'
  | (.error e, cErr) => return .error (e, cErr)

/-- Check whether the connected PostgreSQL role has `SUPERUSER` or `BYPASSRLS`. -/
def probeRoleBypassRls (url : String) (ssrfGuard : Bool := false) : IO (Except String Bool) := do
  match ← PgWire.execParameterized url
      "SELECT COALESCE(rolsuper OR rolbypassrls, false) FROM pg_roles WHERE rolname = current_user"
      #[] ssrfGuard (isReadOnly := true) with
  | .error e => return .error e
  | .ok res => return .ok (res.rows[0]?.map (cellBool · 0) |>.getD false)

/-! ### 2. Deep PostgreSQL Catalog Introspection & Startup Verification -/

/-- Deeply introspect `current_schema()` in 7-9 catalog queries regardless of table count. -/
def introspectPgCatalog (url : String) (ssrfGuard : Bool := false) (dbName? : Option String := none) :
    IO (Except String LiveDbCatalog) := ExceptT.run do
  let qRead (sql : String) (ps : Array SqlVal := #[]) :=
    ExceptT.mk (PgWire.execParameterized url sql ps ssrfGuard (isReadOnly := true))
  let extRes ← qRead "SELECT extname FROM pg_extension ORDER BY extname"
  let extensions := extRes.rows.toList.filterMap (cellStr? · 0)
  let tblRes ← qRead
    "SELECT c.relname, c.relrowsecurity, c.relforcerowsecurity FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relkind IN ('r', 'p') ORDER BY c.relname"
  let colRes ← qRead
    "SELECT c.relname, a.attname, pg_catalog.format_type(a.atttypid, a.atttypmod), NOT a.attnotnull, a.atthasdef FROM pg_attribute a JOIN pg_class c ON c.oid = a.attrelid JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relkind IN ('r', 'p') AND a.attnum > 0 AND NOT a.attisdropped ORDER BY c.relname, a.attnum"
  let conRes ← qRead
    "SELECT c.relname, con.conname, con.contype::text, con.convalidated, COALESCE((SELECT json_agg(a.attname ORDER BY u.ord)::text FROM unnest(con.conkey) WITH ORDINALITY AS u(attnum, ord) JOIN pg_attribute a ON a.attrelid = con.conrelid AND a.attnum = u.attnum), '[]'), COALESCE(fc.relname, ''), COALESCE((SELECT json_agg(a.attname ORDER BY u.ord)::text FROM unnest(con.confkey) WITH ORDINALITY AS u(attnum, ord) JOIN pg_attribute a ON a.attrelid = con.confrelid AND a.attnum = u.attnum), '[]'), con.confdeltype::text, pg_catalog.pg_get_constraintdef(con.oid, true) FROM pg_constraint con JOIN pg_class c ON c.oid = con.conrelid JOIN pg_namespace n ON n.oid = c.relnamespace LEFT JOIN pg_class fc ON fc.oid = con.confrelid WHERE n.nspname = current_schema() AND c.relkind IN ('r', 'p') ORDER BY c.relname, con.conname"
  let idxRes ← qRead
    "SELECT t.relname, i.relname, ix.indisunique, ix.indisvalid, pg_catalog.pg_get_indexdef(ix.indexrelid) FROM pg_index ix JOIN pg_class t ON t.oid = ix.indrelid JOIN pg_class i ON i.oid = ix.indexrelid JOIN pg_namespace n ON n.oid = t.relnamespace WHERE n.nspname = current_schema() AND NOT ix.indisprimary ORDER BY t.relname, i.relname"
  let polRes ← qRead
    "SELECT tablename, policyname FROM pg_policies WHERE schemaname = current_schema() ORDER BY tablename, policyname"
  let trgRes ← qRead
    "SELECT c.relname, tr.tgname FROM pg_trigger tr JOIN pg_class c ON c.oid = tr.tgrelid JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND NOT tr.tgisinternal ORDER BY c.relname, tr.tgname"
  let hasMigrationsTbl := tblRes.rows.any fun r => cellStr? r 0 == some "_qed_migrations"
  let hasAuthUsers := tblRes.rows.any fun r => cellStr? r 0 == some "_qed_auth_users"
  let hasMetaCol := colRes.rows.any fun r => cellStr? r 0 == some "_qed_migrations" && cellStr? r 1 == some "meta_json"
  let (appliedHash?, appliedMeta?, appliedCopyHash?) ←
    if !hasMigrationsTbl then pure (none, none, none)
    else
      let hPs := match dbName? with | some nm => #[SqlVal.text nm] | none => #[]
      let whereDb := if dbName?.isSome then "db_name = $1 AND " else ""
      let selMeta := if hasMetaCol then ", meta_json" else ""
      let hSql := s!"SELECT schema_hash{selMeta} FROM \"_qed_migrations\" WHERE {whereDb}status = 'applied' ORDER BY id DESC LIMIT 1"
      let (aHash?, aMeta?) ← match ← liftM (PgWire.execParameterized url hSql hPs ssrfGuard (isReadOnly := true)) with
        | .ok hr =>
            let h? := hr.rows[0]?.bind (cellStr? · 0)
            let m? := if hasMetaCol then
              hr.rows[0]?.bind (cellStr? · 1) |>.bind fun raw =>
                (Json.parse raw >>= (fromJson (α := AppliedDbMeta))).toOption
              else none
            pure (h?, m?)
        | .error _ => pure (none, none)
      let cSql := s!"SELECT schema_hash FROM \"_qed_migrations\" WHERE {whereDb}mode = 'copy-to-new-db' AND status = 'applied' ORDER BY id DESC LIMIT 1"
      let cHash? ← match ← liftM (PgWire.execParameterized url cSql hPs ssrfGuard (isReadOnly := true)) with
        | .ok cr => pure (cr.rows[0]?.bind (cellStr? · 0))
        | .error _ => pure none
      pure (aHash?, aMeta?, cHash?)
  let colsByTbl : Std.HashMap String (List LiveColumn) := colRes.rows.foldl (init := {}) fun m r =>
    match cellStr? r 0, cellStr? r 1, cellStr? r 2 with
    | some tn, some cn, some ty =>
        let lc : LiveColumn := { name := cn, pgType := ty, colType? := parsePgType ty, nullable := cellBool r 3, hasDefault := cellBool r 4 }
        m.insert tn (lc :: m.getD tn [])
    | _, _, _ => m
  let pksByTbl : Std.HashMap String (List String) := conRes.rows.foldl (init := {}) fun m r =>
    if cellStr? r 2 == some "p" then
      match cellStr? r 0, cellStr? r 4 with
      | some tn, some cols => m.insert tn (parseJsonStrList cols)
      | _, _ => m
    else m
  let uqsByTbl : Std.HashMap String (List LiveUnique) := conRes.rows.foldl (init := {}) fun m r =>
    if cellStr? r 2 == some "u" then
      match cellStr? r 0, cellStr? r 1, cellStr? r 4 with
      | some tn, some cn, some cols =>
          let u : LiveUnique := { name := cn, cols := parseJsonStrList cols }
          m.insert tn (u :: m.getD tn [])
      | _, _, _ => m
    else m
  let fksByTbl : Std.HashMap String (List LiveFk) := conRes.rows.foldl (init := {}) fun m r =>
    if cellStr? r 2 == some "f" then
      match cellStr? r 0, cellStr? r 1, cellStr? r 4, cellStr? r 5, cellStr? r 6 with
      | some tn, some cn, some colsS, some refT, some refColsS =>
          match parseJsonStrList colsS, parseJsonStrList refColsS with
          | [col], [refCol] =>
              let fk : LiveFk := {
                name := cn, col, refTable := refT, refCol,
                onDelete := parseOnDeleteCode ((cellStr? r 7).getD "a"),
                validated := cellBool r 3 }
              m.insert tn (fk :: m.getD tn [])
          | _, _ => m
      | _, _, _, _, _ => m
    else m
  let chksByTbl : Std.HashMap String (List LiveCheck) := conRes.rows.foldl (init := {}) fun m r =>
    if cellStr? r 2 == some "c" then
      match cellStr? r 0, cellStr? r 1, cellStr? r 8 with
      | some tn, some cn, some defSql =>
          let cols := parseJsonStrList ((cellStr? r 4).getD "[]")
          let ck : LiveCheck := { name := cn, expr := defSql, validated := cellBool r 3, cols }
          m.insert tn (ck :: m.getD tn [])
      | _, _, _ => m
    else m
  let idxsByTbl : Std.HashMap String (List LiveIndex) := idxRes.rows.foldl (init := {}) fun m r =>
    match cellStr? r 0, cellStr? r 1, cellStr? r 4 with
    | some tn, some iname, some defSql =>
        let li : LiveIndex := { name := iname, defSql, isUnique := cellBool r 2, isValid := cellBool r 3 }
        m.insert tn (li :: m.getD tn [])
    | _, _, _ => m
  let polsByTbl : Std.HashMap String (List String) := polRes.rows.foldl (init := {}) fun m r =>
    match cellStr? r 0, cellStr? r 1 with
    | some tn, some pn => m.insert tn (pn :: m.getD tn [])
    | _, _ => m
  let trgsByTbl : Std.HashMap String (List String) := trgRes.rows.foldl (init := {}) fun m r =>
    match cellStr? r 0, cellStr? r 1 with
    | some tn, some trg => m.insert tn (trg :: m.getD tn [])
    | _, _ => m
  let metaTbls := (appliedMeta?.map (·.tables)).getD []
  let tables := tblRes.rows.toList.filterMap fun r =>
    match cellStr? r 0 with
    | none => none
    | some tn =>
        if internalTableNames.contains tn then none
        else
          let expectedTrg := fitPgIdent ("qed_rls_upd_" ++ tn ++ "_trg")
          some {
            name := tn
            columns := (colsByTbl.getD tn []).reverse
            primaryKey := pksByTbl.getD tn []
            uniques := (uqsByTbl.getD tn []).reverse
            foreignKeys := (fksByTbl.getD tn []).reverse
            checks := (chksByTbl.getD tn []).reverse
            indexes := (idxsByTbl.getD tn []).reverse
            rlsEnabled := cellBool r 1
            rlsForced := cellBool r 2
            policyNames := (polsByTbl.getD tn []).reverse
            hasUpdateTrigger := (trgsByTbl.getD tn []).contains expectedTrg
            appliedMeta? := metaTbls.find? (·.table == tn) : LiveTable }
  return {
    extensions, tables, appliedHash?, appliedCopyHash?,
    appliedBackfills := (appliedMeta?.map (·.backfills)).getD [],
    hasAuthUsers }

/-- Fast, lock-free read-only startup verification for production server binaries. -/
def verifyDatabaseSchema (url : String) (ssrfGuard : Bool) (cfg : DbConfig)
    (requireAuthUsers : Bool := false) : IO (Except ApiError Unit) := do
  if cfg.tables.isEmpty && !requireAuthUsers then return .ok ()
  match ← introspectPgCatalog url ssrfGuard (some cfg.name) with
  | .error e => return .error (ApiError.internal s!"database `{cfg.name}` read-only schema check failed: {e}")
  | .ok live =>
      let errs := verifyRuntimeCompat live cfg requireAuthUsers
      if errs.isEmpty then return .ok ()
      else
        let detail := "; ".intercalate (errs.take 6)
        let extra := if errs.length > 6 then s!" (+{errs.length - 6} more)" else ""
        return .error (ApiError.internal s!"database `{cfg.name}` schema mismatch in prod: {detail}{extra}. Run `qed migrate` before starting the server (or set QED_AUTO_MIGRATE=1).")

/-- Read-only startup verification that `_qed_auth_users` exists in production. -/
def verifyAuthUsersTable (url : String) (ssrfGuard : Bool) (dbName : String) : IO (Except ApiError Unit) := do
  match ← PgWire.execParameterized url
      "SELECT 1 FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relname = '_qed_auth_users'"
      #[] ssrfGuard (isReadOnly := true) with
  | .error e => return .error (ApiError.internal s!"database `{dbName}` read-only `_qed_auth_users` check failed: {e}")
  | .ok res =>
      if !res.rows.isEmpty then return .ok ()
      else return .error (ApiError.internal s!"database `{dbName}` missing required table `_qed_auth_users` in prod. Run `qed migrate` before starting the server (or set QED_AUTO_MIGRATE=1).")

/-! ### 3. Advisory Lock (64-bit + Heartbeat), Migration Ledger & Retry Runner -/

private def ensureLedgerSql : String :=
  "CREATE TABLE IF NOT EXISTS \"_qed_migrations\" (" ++
  "\"id\" BIGSERIAL PRIMARY KEY, \"db_name\" TEXT NOT NULL, \"schema_hash\" TEXT NOT NULL, " ++
  "\"mode\" TEXT NOT NULL, \"status\" TEXT NOT NULL, \"sql_text\" TEXT NOT NULL, " ++
  "\"applied_at\" TIMESTAMPTZ NOT NULL DEFAULT NOW(), \"error_msg\" TEXT, \"meta_json\" TEXT);\n" ++
  "ALTER TABLE \"_qed_migrations\" ADD COLUMN IF NOT EXISTS \"meta_json\" TEXT"

/-- Hold a 64-bit PostgreSQL session-level advisory lock (`hashtextextended`) for the duration of `act`,
    providing a throttled `pingLock` heartbeat so long-running backfills/copies survive `idle_session_timeout`. -/
def withMigrationLock {α : Type} (url : String) (ssrfGuard : Bool) (lockKey : String)
    (act : IO Unit → IO (Except String α)) : IO (Except String α) := do
  let pgCfg ← match PgWire.parsePgUrl url with | .ok c => pure c | .error e => return .error e
  let (lockConn, _) ← match ← PgWire.acquireConn { pgCfg with ssrfGuard } with
    | .ok c => pure c | .error e => return .error s!"failed to acquire advisory lock connection: {e}"
  let (lockRes, c1) ← PgWire.execOnConn lockConn "SELECT pg_try_advisory_lock(hashtextextended($1, 0))" #[.text lockKey]
  match lockRes with
  | .error e =>
      PgWire.releaseConn { c1 with healthy := false }
      return .error s!"failed acquiring PostgreSQL advisory lock: {e}"
  | .ok (res, cLocked) =>
      let acquired := res.rows[0]?.map (cellBool · 0) |>.getD false
      if !acquired then
        PgWire.releaseConn cLocked
        return .error s!"another migration is currently holding the advisory lock for `{lockKey}` (wait for it to finish and retry)"
      let connRef ← IO.mkRef cLocked
      let lastPingRef ← IO.mkRef (← Prim.nowMs).toNat
      let pingLock : IO Unit := do
        let now := (← Prim.nowMs).toNat
        let prev ← lastPingRef.get
        if now - prev >= 15000 then
          lastPingRef.set now
          let cur ← connRef.get
          if cur.healthy then
            let (pRes, cAfter) ← PgWire.execOnConn cur "SELECT 1" #[]
            match pRes with
            | .ok (_, cOk) => connRef.set cOk
            | .error _ => connRef.set { cAfter with healthy := false }
      try
        act pingLock
      finally
        let cur ← connRef.get
        if cur.healthy then
          let (uRes, cAfter) ← PgWire.execOnConn cur "SELECT pg_advisory_unlock(hashtextextended($1, 0))" #[.text lockKey]
          match uRes with
          | .ok (_, cDone) => PgWire.releaseConn cDone
          | .error _ => PgWire.releaseConn { cAfter with healthy := false }
        else
          PgWire.releaseConn cur

private def ledgerBegin (url : String) (ssrfGuard : Bool) (dbName schemaHash modeStr sqlText : String) : IO (Except String Int) := ExceptT.run do
  liftE (PgWire.execDdl url ensureLedgerSql ssrfGuard)
  let res ← ExceptT.mk (PgWire.execParameterized url
    "INSERT INTO \"_qed_migrations\" (\"db_name\", \"schema_hash\", \"mode\", \"status\", \"sql_text\") VALUES ($1, $2, $3, 'running', $4) RETURNING \"id\""
    #[.text dbName, .text schemaHash, .text modeStr, .text sqlText] ssrfGuard)
  match res.rows[0]?.bind (cellInt? · 0) with
  | some id => return id
  | none => throw "failed to record migration start in `_qed_migrations`"

private def ledgerFinish (url : String) (ssrfGuard : Bool) (id : Int) (status : String)
    (err? : Option String := none) (metaJson? : Option String := none) : IO Unit := do
  let errVal := match err? with | none => SqlVal.null | some e => SqlVal.text e
  let metaVal := match metaJson? with | none => SqlVal.null | some m => SqlVal.text m
  discard <| PgWire.execParameterized url
    "UPDATE \"_qed_migrations\" SET \"status\" = $1, \"error_msg\" = $2, \"meta_json\" = $3, \"applied_at\" = NOW() WHERE \"id\" = $4"
    #[.text status, errVal, metaVal, .int id] ssrfGuard

private def execSqlOnce (url : String) (ssrfGuard : Bool) (step : SqlExecStep)
    (lockTimeoutMs stmtTimeoutMs : Nat) : IO (Except String Unit) := do
  if step.outsideTx then
    let pgCfg ← match PgWire.parsePgUrl url with | .ok c => pure c | .error e => return .error e
    let (conn, _) ← match ← PgWire.acquireConn { pgCfg with ssrfGuard } with | .ok c => pure c | .error e => return .error e
    let setStmt := if stmtTimeoutMs > 0 then s!"SET statement_timeout = '{stmtTimeoutMs}ms'" else ""
    let c0 ← if setStmt.isEmpty then pure conn else
      match ← PgWire.execSimpleOnConn conn setStmt with
      | (.ok c, _) => pure c | (.error e, cErr) => PgWire.releaseConn { cErr with healthy := false }; return .error e
    let (res, cAfter) ← PgWire.execSimpleOnConn c0 step.sql
    if !setStmt.isEmpty && cAfter.healthy then
      let (_, cReset) ← PgWire.execSimpleOnConn cAfter "RESET statement_timeout"
      PgWire.releaseConn cReset
    else PgWire.releaseConn cAfter
    return res.map fun _ => ()
  else
    withPgTxConn url ssrfGuard (commit := true) fun cBegun => do
      let cPre ← match ← setLocalTimeouts cBegun (if step.useLockTo then lockTimeoutMs else 0) stmtTimeoutMs with
        | .ok c => pure c | .error err => return .error err
      match ← PgWire.execSimpleOnConn cPre step.sql with
      | (.error e, cErr) => return .error (e, cErr)
      | (.ok cDone, _) => return .ok ((), cDone)

private def retryLockLoop {α : Type} (act : IO (Except String α)) : Nat → Nat → IO (Except String α)
  | _, 0 => act
  | attempt, retriesLeft + 1 => do
      match ← act with
      | .ok v => return .ok v
      | .error e =>
          if isRetryableLockErr e then
            let waitMs : UInt32 := UInt32.ofNat (min 4000 (250 * (2 ^ attempt)))
            IO.sleep waitMs
            retryLockLoop act (attempt + 1) retriesLeft
          else return .error e

private def execStepWithRetry (url : String) (ssrfGuard : Bool) (step : SqlExecStep)
    (lockTimeoutMs stmtTimeoutMs retries : Nat) : IO (Except String Unit) :=
  retryLockLoop (execSqlOnce url ssrfGuard step lockTimeoutMs stmtTimeoutMs) 0 retries

/-! ### 4. Pre-Flight Data Verification -/

structure PreFlightOutcome where
  failures : List (PreFlightCheck × Int) := []
  skipped  : List String := []
deriving Inhabited

/-- Run read-only pre-flight data checks before mutating or tightening constraints.
    Never takes table locks during `--dry-run`; when `allowRlsFallback = true` (during apply on a
    table-owner `NOBYPASSRLS` role), disables RLS inside a rolled-back transaction bounded by `lockTimeoutMs`. -/
def runPreFlightChecks (url : String) (ssrfGuard : Bool) (live : LiveDbCatalog)
    (checks : List PreFlightCheck) (allowRlsFallback : Bool := false)
    (isDryRun : Bool := false) (lockTimeoutMs : Nat := 5000) : IO (Except String PreFlightOutcome) := ExceptT.run do
  if checks.isEmpty then return {}
  let hasBypass ← ExceptT.mk (probeRoleBypassRls url ssrfGuard)
  let runOne (chk : PreFlightCheck) : IO (Except String (Option (Int ⊕ String))) := do
    if isDryRun then
      if let some reason := chk.deferredReason? then
        return .ok (some (.inr s!"deferred `{chk.label}` on --dry-run ({reason})"))
    let effSql := if isDryRun then chk.dryRunSql?.getD chk.sql else chk.sql
    let tblHasRls := (live.tables.find? (·.name == chk.table)).map (fun t => t.rlsEnabled || t.rlsForced) |>.getD false
    if !tblHasRls || hasBypass then
      match ← PgWire.execParameterized url effSql #[] ssrfGuard (isReadOnly := true) with
      | .error e => return .error s!"pre-flight `{chk.label}` failed: {e}"
      | .ok res =>
          let cnt := (res.rows[0]?.bind (cellInt? · 0)).getD 0
          return .ok (if cnt > 0 then some (.inl cnt) else none)
    else if !allowRlsFallback then
      return .ok (some (.inr s!"skipped `{chk.label}` on RLS-protected table `{chk.table}` (connect as a BYPASSRLS role for lock-free full-table audit)"))
    else
      withPgTxConn url ssrfGuard (commit := false) fun cBegun => do
        let cTo ← match ← setLocalTimeouts cBegun lockTimeoutMs 0 with
          | .ok c => pure c | .error err => return .error err
        match ← PgWire.execSimpleOnConn cTo s!"ALTER TABLE {quotePgIdent chk.table} DISABLE ROW LEVEL SECURITY" with
        | (.error _, cErr) =>
            return .ok (some (.inr s!"skipped `{chk.label}` (role lacks BYPASSRLS and table owner privilege on `{chk.table}`)"), cErr)
        | (.ok cDis, _) =>
            let (qRes, cAfter) ← PgWire.execOnConn cDis effSql #[]
            match qRes with
            | .error e => return .error (s!"pre-flight `{chk.label}` failed: {e}", cAfter)
            | .ok (res, cOk) =>
                let cnt := (res.rows[0]?.bind (cellInt? · 0)).getD 0
                return .ok (if cnt > 0 then some (.inl cnt) else none, cOk)
  let rec loop : List PreFlightCheck → List (PreFlightCheck × Int) → List String → ExceptT String IO PreFlightOutcome
    | [], failsRev, skipsRev => return { failures := failsRev.reverse, skipped := skipsRev.reverse }
    | ck :: rest, failsRev, skipsRev => do
        match ← ExceptT.mk (runOne ck) with
        | none => loop rest failsRev skipsRev
        | some (.inl cnt) => loop rest ((ck, cnt) :: failsRev) skipsRev
        | some (.inr note) => loop rest failsRev (note :: skipsRev)
  loop checks [] []

private def runPreFlightChecksOnConn (c : PgWire.PgConn) (hasBypass : Bool) (live : LiveDbCatalog)
    (checks : List PreFlightCheck) : IO (Except (String × PgWire.PgConn) (PreFlightOutcome × PgWire.PgConn)) := do
  let rec loop (cCur : PgWire.PgConn) (failsRev : List (PreFlightCheck × Int)) (skipsRev : List String) :
      List PreFlightCheck → IO (Except (String × PgWire.PgConn) (PreFlightOutcome × PgWire.PgConn))
    | [] => return .ok ({ failures := failsRev.reverse, skipped := skipsRev.reverse }, cCur)
    | ck :: rest => do
        let tblHasRls := (live.tables.find? (·.name == ck.table)).map (fun t => t.rlsEnabled || t.rlsForced) |>.getD false
        let needDis := tblHasRls && !hasBypass
        let cQ ← if !needDis then pure cCur else
          match ← PgWire.execSimpleOnConn cCur s!"ALTER TABLE {quotePgIdent ck.table} DISABLE ROW LEVEL SECURITY" with
          | (.ok c1, _) => pure c1 | (.error e, cErr) => return .error (s!"pre-flight `{ck.label}` disable RLS failed: {e}", cErr)
        let (qRes, cAfter) ← PgWire.execOnConn cQ ck.sql #[]
        match qRes with
        | .error e => return .error (s!"pre-flight `{ck.label}` failed: {e}", cAfter)
        | .ok (res, cOk) =>
            let cRest ← if !needDis then pure cOk else
              match ← PgWire.execSimpleOnConn cOk s!"ALTER TABLE {quotePgIdent ck.table} ENABLE ROW LEVEL SECURITY" with
              | (.ok c2, _) => pure c2 | (.error e, cErr) => return .error (s!"pre-flight `{ck.label}` restore RLS failed: {e}", cErr)
            let cnt := (res.rows[0]?.bind (cellInt? · 0)).getD 0
            if cnt > 0 then loop cRest ((ck, cnt) :: failsRev) skipsRev rest
            else loop cRest failsRev skipsRev rest
  loop c [] [] checks

/-! ### 5. Keyset-Batched Backfills & Idempotent Bulk AEAD Re-Encryption -/

private def resolveEnvFallback (keyEnv : String) (fb? : Option String) : IO (Option String) := do
  match ← Prim.getEnv keyEnv with
  | some v => if !v.isEmpty then return some v
  | none => pure ()
  return fb?.bind fun s => if s.isEmpty then none else some s

private def decryptTryKeys (aad raw : ByteArray) : List (String × Option String) → IO (Except String ByteArray)
  | [] => return .error "no encryption key succeeded"
  | (kEnv, fb?) :: rest => do
      match ← resolveEnvFallback kEnv fb? with
      | none => decryptTryKeys aad raw rest
      | some k =>
          match ← Prim.aeadDecrypt k.toUTF8 aad raw with
          | .ok pt => return .ok pt
          | .error e =>
              if rest.isEmpty then return .error e else decryptTryKeys aad raw rest

/-- Re-encrypt a single base64 AES-256-GCM cell from `oldAad` (trying current + `prevKeys`) to `newAad`.
    Idempotent on crash-resume: if `oldAad` fails but the cell already decrypts under `newAad` with
    the current key, returns the existing ciphertext unchanged. -/
def reencryptCell (encMeta : EncColMeta) (oldAad newAad : ByteArray) (v : SqlVal) : IO (Except String SqlVal) := do
  match v with
  | .null => return .ok .null
  | .text b64 =>
      let raw ← match Qed.Base64.decode b64 with
        | .ok bs => pure bs | .error e => return .error s!"encrypted column `{encMeta.colName}` invalid base64: {e}"
      let curKey ← match ← resolveEnvFallback encMeta.keyEnv encMeta.fallback? with
        | some k => pure k | none => return .error s!"missing encryption key `{encMeta.keyEnv}` for `{encMeta.colName}`"
      match ← decryptTryKeys oldAad raw ((encMeta.keyEnv, encMeta.fallback?) :: encMeta.prevKeys) with
      | .ok pt =>
          match ← Prim.aeadEncrypt curKey.toUTF8 newAad pt with
          | .ok ct => return .ok (.text (Qed.Base64.encode ct))
          | .error e => return .error s!"failed re-encrypting `{encMeta.colName}`: {e}"
      | .error origErr =>
          if oldAad != newAad then
            match ← Prim.aeadDecrypt curKey.toUTF8 newAad raw with
            | .ok _ => return .ok (.text b64)
            | .error _ => return .error s!"failed decrypting `{encMeta.colName}`: {origErr}"
          else
            return .error s!"failed decrypting `{encMeta.colName}`: {origErr}"
  | _ => return .error s!"encrypted column `{encMeta.colName}` expected TEXT or NULL"

private def verifyEncryptionKeys (target : DbSchemaSnap) (encColsNeeded : List (String × String)) : IO (Except String Unit) := do
  let rec loop : List (String × String) → IO (Except String Unit)
    | [] => return .ok ()
    | (tn, nc) :: rest => do
        let some encMeta := ((target.encCols.lookup tn).getD []).find? (·.colName == nc)
          | return .error s!"missing encryption metadata for `{tn}.{nc}`"
        match ← resolveEnvFallback encMeta.keyEnv encMeta.fallback? with
        | none => return .error s!"missing required encryption key env var `{encMeta.keyEnv}` for `{tn}.{nc}` (set it before migrating)"
        | some _ => loop rest
  loop encColsNeeded

private def mkKeysetGtClause (pkCols : List String) (startParamIdx : Nat) (castTypes? : Option (List String) := none) : String :=
  let mkParam (i : Nat) := match castTypes? with
    | some tys => s!"CAST(${startParamIdx + i} AS {tys.getD i "TEXT"})"
    | none => s!"${startParamIdx + i}"
  match pkCols with
  | [pk] => s!"{quotePgIdent pk} > {mkParam 0}"
  | pks =>
      let lhs := "(" ++ ", ".intercalate (pks.map quotePgIdent) ++ ")"
      let rhs := "(" ++ ", ".intercalate ((List.range pks.length).map mkParam) ++ ")"
      s!"{lhs} > {rhs}"

private def toggleTableGuardsSql (tbl : String) (toggleRls toggleTrg enable : Bool) : List String :=
  let verb := if enable then "ENABLE" else "DISABLE"
  if enable then
    (if toggleTrg then [s!"ALTER TABLE {quotePgIdent tbl} {verb} TRIGGER USER"] else []) ++
    (if toggleRls then [s!"ALTER TABLE {quotePgIdent tbl} {verb} ROW LEVEL SECURITY"] else [])
  else
    (if toggleRls then [s!"ALTER TABLE {quotePgIdent tbl} {verb} ROW LEVEL SECURITY"] else []) ++
    (if toggleTrg then [s!"ALTER TABLE {quotePgIdent tbl} {verb} TRIGGER USER"] else [])

/-- Execute `act` inside a transaction bounded by `lockTimeoutMs`/`stmtTimeoutMs`.
    Only disables/re-enables RLS if `tableHasRls && !hasBypass` (never enables RLS on a non-RLS table),
    and always disables/re-enables user triggers when `disableUserTriggers = true` (even for superusers). -/
private def withRlsBypassTx {α : Type} (url : String) (ssrfGuard hasBypass tableHasRls disableUserTriggers : Bool)
    (lockTimeoutMs stmtTimeoutMs : Nat) (tbl : String)
    (act : PgWire.PgConn → IO (Except (String × PgWire.PgConn) (α × PgWire.PgConn))) :
    IO (Except String α) :=
  withPgTxConn url ssrfGuard (commit := true) fun cBegun => do
    let cTo ← match ← setLocalTimeouts cBegun lockTimeoutMs stmtTimeoutMs with
      | .ok c => pure c | .error err => return .error err
    let toggleRls := tableHasRls && !hasBypass
    let disStmts := toggleTableGuardsSql tbl toggleRls disableUserTriggers false
    let enStmts := toggleTableGuardsSql tbl toggleRls disableUserTriggers true
    let cReady ← if disStmts.isEmpty then pure cTo else
      match ← PgWire.execSimpleOnConn cTo ("; ".intercalate disStmts) with
      | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
    match ← act cReady with
    | .error err => return .error err
    | .ok (val, cMid) =>
        let cRestored ← if enStmts.isEmpty then pure cMid else
          match ← PgWire.execSimpleOnConn cMid ("; ".intercalate enStmts) with
          | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
        return .ok (val, cRestored)

private def pkColTypesFor (tbl : TableSchema) (pkCols : List String) : List String :=
  pkCols.map fun pk =>
    (tbl.columns.find? (·.name.raw == pk)).map (·.colType.render) |>.getD "TEXT"

private def mkBulkReencryptSql (tbl : TableSchema) (newCol : String) (pkCols pkTypes : List String) (rowCount : Nat) : String :=
  let stride := 1 + pkCols.length
  let mkRow (rIdx : Nat) : String :=
    let base := rIdx * stride
    let valArg := s!"CAST(${base + 1} AS TEXT)"
    let pkArgs := pkTypes.zipIdx.map fun (ty, i) => s!"CAST(${base + 2 + i} AS {ty})"
    "(" ++ ", ".intercalate (valArg :: pkArgs) ++ ")"
  let vals := ", ".intercalate ((List.range rowCount).map mkRow)
  let aliases := "\"_val\"" :: (List.range pkCols.length).map fun i => s!"\"_pk{i}\""
  let joinCond := " AND ".intercalate (pkCols.zipIdx.map fun (pk, i) => s!"{tbl.name.quoteIdent}.{quotePgIdent pk} = _v.\"_pk{i}\"")
  s!"UPDATE {tbl.name.quoteIdent} SET {quotePgIdent newCol} = _v.\"_val\" FROM (VALUES {vals}) AS _v({", ".intercalate aliases}) WHERE {joinCond}"

private def runBulkReencryptRows (c : PgWire.PgConn) (tbl : TableSchema) (newCol : String)
    (pkCols pkTypes : List String) (encMeta : EncColMeta) (oldAad newAad : ByteArray)
    (rows : Array DbRow) : IO (Except (String × PgWire.PgConn) PgWire.PgConn) := do
  let rec transformRows (idx : Nat) (acc : Array SqlVal) : IO (Except String (Array SqlVal)) := do
    if h : idx < rows.size then
      let row := rows[idx]
      let pkVals := row.extract 0 pkCols.length
      let cell := row.getD pkCols.length .null
      match ← reencryptCell encMeta oldAad newAad cell with
      | .error e => return .error e
      | .ok newCell => transformRows (idx + 1) ((acc.push newCell) ++ pkVals)
    else return .ok acc
  let flat ← match ← transformRows 0 #[] with
    | .ok a => pure a | .error e => return .error (e, c)
  let stride := 1 + pkCols.length
  let chunkCap := max 1 (30000 / stride)
  let nRows := rows.size
  let rec writeChunks (cCur : PgWire.PgConn) (rowOff : Nat) : Nat → IO (Except (String × PgWire.PgConn) PgWire.PgConn)
    | 0 => return .ok cCur
    | fuel + 1 => do
        if rowOff >= nRows then return .ok cCur
        let takeN := min chunkCap (nRows - rowOff)
        let updSql := mkBulkReencryptSql tbl newCol pkCols pkTypes takeN
        let slice := flat.extract (rowOff * stride) ((rowOff + takeN) * stride)
        let (uRes, cAfter) ← PgWire.execOnConn cCur updSql slice
        match uRes with
        | .error e => return .error (e, cAfter)
        | .ok (_, cNext) => writeChunks cNext (rowOff + takeN) fuel
  writeChunks c 0 (nRows + 1)

private def formatPreFlightFailures (hdr : String) (fails : List (PreFlightCheck × Int)) : String :=
  let lines := fails.map fun (ck, cnt) => s!"  - {ck.label}: {cnt} violating row(s)"
  hdr ++ ":\n" ++ "\n".intercalate lines

private def reencryptSelectSql (tbl : TableSchema) (newCol : String) (pkCols pkTypes : List String)
    (lim : Nat) (cursor? : Option (Array SqlVal)) : String :=
  let pkSelect := ", ".intercalate (pkCols.zipIdx.map fun (p, i) => s!"{tbl.name.quoteIdent}.{quotePgIdent p}::text AS \"_pk{i}\"")
  let orderSql := ", ".intercalate (pkCols.map fun p => s!"{tbl.name.quoteIdent}.{quotePgIdent p} ASC")
  match cursor? with
  | none => s!"SELECT {pkSelect}, {quotePgIdent newCol} FROM {tbl.name.quoteIdent} ORDER BY {orderSql} LIMIT {lim}"
  | some _ => s!"SELECT {pkSelect}, {quotePgIdent newCol} FROM {tbl.name.quoteIdent} WHERE {mkKeysetGtClause pkCols 1 (some pkTypes)} ORDER BY {orderSql} LIMIT {lim}"

/-- Re-encrypt all rows in `tbl.newCol` on an already-open transaction connection (used in `--atomic` mode). -/
private def reencryptRenamedColumnOnConn (c : PgWire.PgConn) (hasBypass tableHasRls : Bool) (tbl : TableSchema)
    (oldCol newCol : String) (encMeta : EncColMeta) (batchSize : Nat := 1000) (pingLock : IO Unit := pure ()) :
    IO (Except (String × PgWire.PgConn) (Nat × PgWire.PgConn)) := do
  let pkCols := tbl.effectivePk
  if pkCols.isEmpty then return .error (s!"cannot re-encrypt `{tbl.name.raw}.{newCol}` without a primary key", c)
  let pkTypes := pkColTypesFor tbl pkCols
  let oldAad := s!"{tbl.name.raw}.{oldCol}".toUTF8
  let newAad := s!"{tbl.name.raw}.{newCol}".toUTF8
  let lim := max 1 batchSize
  let toggleRls := tableHasRls && !hasBypass
  let toggleTrg := tbl.rlsUpdateTrigger?.isSome
  let disStmts := toggleTableGuardsSql tbl.name.raw toggleRls toggleTrg false
  let enStmts := toggleTableGuardsSql tbl.name.raw toggleRls toggleTrg true
  let c0 ← if disStmts.isEmpty then pure c else
    match ← PgWire.execSimpleOnConn c ("; ".intercalate disStmts) with
    | (.ok c1, _) => pure c1 | (.error e, cErr) => return .error (e, cErr)
  let rec batchLoop (cCur : PgWire.PgConn) (cursor? : Option (Array SqlVal)) (total : Nat) :
      Nat → IO (Except (String × PgWire.PgConn) (Nat × PgWire.PgConn))
    | 0 => return .error (s!"re-encryption on `{tbl.name.raw}.{newCol}` exceeded safety batch limit", cCur)
    | fuel + 1 => do
        pingLock
        let selSql := reencryptSelectSql tbl newCol pkCols pkTypes lim cursor?
        let (rRes, c1) ← PgWire.execOnConn cCur selSql (cursor?.getD #[])
        match rRes with
        | .error e => return .error (e, c1)
        | .ok (res, c2) =>
            if res.rows.isEmpty then return .ok (total, c2)
            match ← runBulkReencryptRows c2 tbl newCol pkCols pkTypes encMeta oldAad newAad res.rows with
            | .error err => return .error err
            | .ok c3 =>
                let nextTotal := total + res.rows.size
                if res.rows.size < lim then return .ok (nextTotal, c3)
                else
                  let lastRow := res.rows[res.rows.size - 1]!
                  batchLoop c3 (some (lastRow.extract 0 pkCols.length)) nextTotal fuel
  match ← batchLoop c0 none 0 10000000 with
  | .error err => return .error err
  | .ok (n, cDone) =>
      let cRest ← if enStmts.isEmpty then pure cDone else
        match ← PgWire.execSimpleOnConn cDone ("; ".intercalate enStmts) with
        | (.ok c2, _) => pure c2 | (.error e, cErr) => return .error (e, cErr)
      return .ok (n, cRest)

/-- Re-encrypt all rows in `tbl.newCol` from AAD `tbl.oldCol` to `tbl.newCol` in bulk PK keyset batches. -/
def reencryptRenamedColumn (url : String) (ssrfGuard hasBypass tableHasRls : Bool) (tbl : TableSchema)
    (oldCol newCol : String) (encMeta : EncColMeta) (batchSize : Nat := 1000)
    (lockTimeoutMs : Nat := 5000) (stmtTimeoutMs : Nat := 0) (retries : Nat := 3)
    (pingLock : IO Unit := pure ()) : IO (Except String Nat) := do
  let pkCols := tbl.effectivePk
  if pkCols.isEmpty then return .error s!"cannot re-encrypt `{tbl.name.raw}.{newCol}` without a primary key"
  let pkTypes := pkColTypesFor tbl pkCols
  let oldAad := s!"{tbl.name.raw}.{oldCol}".toUTF8
  let newAad := s!"{tbl.name.raw}.{newCol}".toUTF8
  let lim := max 1 batchSize
  let rec batchLoop (cursor? : Option (Array SqlVal)) (total : Nat) : Nat → IO (Except String Nat)
    | 0 => return .error s!"re-encryption on `{tbl.name.raw}.{newCol}` exceeded safety batch limit"
    | fuel + 1 => do
        pingLock
        let selSql := reencryptSelectSql tbl newCol pkCols pkTypes lim cursor?
        let selPs := cursor?.getD #[]
        let runOne := withRlsBypassTx url ssrfGuard hasBypass tableHasRls tbl.rlsUpdateTrigger?.isSome lockTimeoutMs stmtTimeoutMs tbl.name.raw fun c => do
          let (rRes, c1) ← PgWire.execOnConn c selSql selPs
          match rRes with
          | .error e => return .error (e, c1)
          | .ok (res, c2) =>
              if res.rows.isEmpty then return .ok ((0, none), c2)
              match ← runBulkReencryptRows c2 tbl newCol pkCols pkTypes encMeta oldAad newAad res.rows with
              | .error err => return .error err
              | .ok cDone =>
                  let lastRow := res.rows[res.rows.size - 1]!
                  return .ok ((res.rows.size, some (lastRow.extract 0 pkCols.length)), cDone)
        match ← retryLockLoop runOne 0 retries with
        | .error e => return .error e
        | .ok (0, _) => return .ok total
        | .ok (n, nextCur?) =>
            if n < lim then return .ok (total + n)
            else batchLoop nextCur? (total + n) fuel
  batchLoop none 0 10000000

private def resolveBackfillParts (spec : BackfillSpec) : Option (String × String) :=
  if !spec.setSql.isEmpty then
    some (spec.setSql, if spec.whereSql.isEmpty then "TRUE" else spec.whereSql)
  else
    match spec.sql.splitOn " SET " with
    | _ :: restSet@(_ :: _) =>
        let afterSet := " SET ".intercalate restSet
        match afterSet.splitOn " WHERE " with
        | setPart :: wRest => some (setPart, if wRest.isEmpty then "TRUE" else " WHERE ".intercalate wRest)
        | [] => none
    | _ => none

/-- Run a compiled `backfill` UPDATE in bounded PK keyset batches using `FOR UPDATE` (never `SKIP LOCKED`)
    with `SET LOCAL lock_timeout` + retry so zero rows are ever skipped and PK columns are never ambiguous. -/
def runBatchedBackfill (url : String) (ssrfGuard hasBypass tableHasRls : Bool) (tbl : TableSchema)
    (spec : BackfillSpec) (batchSize : Nat := 1000) (lockTimeoutMs : Nat := 5000)
    (stmtTimeoutMs : Nat := 0) (retries : Nat := 3) (pingLock : IO Unit := pure ()) : IO (Except String Nat) := do
  let pkCols := tbl.effectivePk
  match pkCols, resolveBackfillParts spec with
  | _ :: _, some (setClause, predSql) =>
      let baseParams := spec.params.toArray
      let pkTypes := pkColTypesFor tbl pkCols
      let pkList := ", ".intercalate (pkCols.map quotePgIdent)
      let retList := ", ".intercalate (pkCols.zipIdx.map fun (p, i) => s!"{quotePgIdent p} AS \"_k{i}\", {quotePgIdent p}::text AS \"_t{i}\"")
      let outTextCols := ", ".intercalate ((List.range pkCols.length).map fun i => s!"\"_t{i}\"")
      let outOrder := ", ".intercalate ((List.range pkCols.length).map fun i => s!"\"_k{i}\" ASC")
      let orderSql := ", ".intercalate (pkCols.map fun c => s!"{quotePgIdent c} ASC")
      let pkTuple := match pkCols with
        | [pk] => quotePgIdent pk
        | pks => "(" ++ ", ".intercalate (pks.map quotePgIdent) ++ ")"
      let lim := max 1 batchSize
      let rec loop (cursor? : Option (Array SqlVal)) (total : Nat) : Nat → IO (Except String Nat)
        | 0 => return .error s!"batched backfill on `{tbl.name.raw}` exceeded safety batch limit"
        | fuel + 1 => do
            pingLock
            let (whereAll, ps) := match cursor? with
              | none => (predSql, baseParams)
              | some cur => (s!"({mkKeysetGtClause pkCols (baseParams.size + 1) (some pkTypes)}) AND ({predSql})", baseParams ++ cur)
            let batchSql :=
              s!"WITH _qed_b AS (SELECT {pkList} FROM {tbl.name.quoteIdent} WHERE {whereAll} ORDER BY {orderSql} LIMIT {lim} FOR UPDATE), " ++
              s!"_qed_u AS (UPDATE {tbl.name.quoteIdent} SET {setClause} WHERE {pkTuple} IN (SELECT {pkList} FROM _qed_b) RETURNING {retList}) " ++
              s!"SELECT {outTextCols} FROM _qed_u ORDER BY {outOrder}"
            let runOne := withRlsBypassTx url ssrfGuard hasBypass tableHasRls tbl.rlsUpdateTrigger?.isSome lockTimeoutMs stmtTimeoutMs tbl.name.raw fun c => do
              let (qRes, cAfter) ← PgWire.execOnConn c batchSql ps
              match qRes with
              | .error e => return .error (e, cAfter)
              | .ok (res, cNext) =>
                  if res.rows.isEmpty then return .ok ((0, none), cNext)
                  else
                    let lastRow := res.rows[res.rows.size - 1]!
                    return .ok ((res.rows.size, some (lastRow.extract 0 pkCols.length)), cNext)
            match ← retryLockLoop runOne 0 retries with
            | .error e => return .error e
            | .ok (0, _) => return .ok total
            | .ok (n, nextCur?) =>
                if n < lim then return .ok (total + n)
                else loop nextCur? (total + n) fuel
      loop none 0 10000000
  | _, _ =>
      let runOne := withRlsBypassTx url ssrfGuard hasBypass tableHasRls tbl.rlsUpdateTrigger?.isSome lockTimeoutMs stmtTimeoutMs tbl.name.raw fun c => do
        let (qRes, cAfter) ← PgWire.execOnConn c spec.sql spec.params.toArray
        match qRes with | .error e => return .error (e, cAfter) | .ok (r, cNext) => return .ok (r.affected, cNext)
      retryLockLoop runOne 0 retries

/-! ### 6. Execute Migration Plan (`online` / `atomic` / `--file`) -/

structure ExecOpts where
  mode             : MigrationMode := .online
  lockTimeoutMs    : Nat := 5000
  stmtTimeoutMs    : Nat := 0
  batchSize        : Nat := 1000
  retries          : Nat := 3
  allowDestructive : Bool := false
  ssrfGuard        : Bool := false
  log              : String → IO Unit := fun _ => pure ()

/-- Execute a migration under the advisory lock: re-introspects and re-plans inside the lock
    (preventing TOCTOU races), validates encryption keys up front, runs pre-flight checks before
    constraint tightening, tracks applied backfills and per-table metadata in `_qed_migrations`. -/
def executeMigrationPlan (url : String) (target : DbSchemaSnap) (renames : List RenameSpec := [])
    (opts : ExecOpts := {}) : IO (Except String Nat) := do
  withMigrationLock url opts.ssrfGuard s!"qed_migrate:{target.name}" fun pingLock => do
    let live ← match ← introspectPgCatalog url opts.ssrfGuard (some target.name) with
      | .ok c => pure c | .error e => return .error e
    let plan ← match planMigrationChecked live target renames with
      | .ok p => pure p | .error e => return .error e
    if plan.isEmpty then return .ok 0
    if plan.hasDestructive && !opts.allowDestructive then
      return .error "migration plan includes destructive operations (DROP TABLE / DROP COLUMN / DROP INDEX); pass `--allow-destructive` to apply"
    if plan.hasPkRewrite then
      return .error "primary key changes cannot be applied automatically in-place; use `--emit-sql` to review/customize or `--from`/`--to` to migrate into a new DB"
    let encRenamePairs := plan.ops.filterMap fun | .renameColumn t _ n true => some (t, n) | _ => none
    if let .error e ← verifyEncryptionKeys target encRenamePairs then return .error e
    if let .error e ← ensureLocalPgvectorIfNeeded url target.extensions then return .error e
    let (immChecks, defChecks) := plan.preFlightChecks.partition fun ck => ck.deferredReason?.isNone
    let preImm ← match ← runPreFlightChecks url opts.ssrfGuard live immChecks (allowRlsFallback := true) (isDryRun := false) opts.lockTimeoutMs with
      | .ok p => pure p | .error e => return .error e
    if !preImm.failures.isEmpty then
      return .error (formatPreFlightFailures "pre-flight data checks failed (no schema changes applied)" preImm.failures)
    preImm.skipped.forM fun note => opts.log s!"  ! {note}"
    let hasBypass ← match ← probeRoleBypassRls url opts.ssrfGuard with | .ok b => pure b | .error _ => pure false
    let tblHasLiveRls (tn : String) : Bool :=
      (live.tables.find? (·.name == tn)).map (fun lt => lt.rlsEnabled || lt.rlsForced) |>.getD false
    let sqlText := plan.renderSql opts.mode opts.lockTimeoutMs opts.stmtTimeoutMs
    let ledgerId ← match ← ledgerBegin url opts.ssrfGuard target.name plan.targetHash opts.mode.toString sqlText with
      | .ok id => pure id | .error e => return .error e
    let (preOps, postOps) := plan.ops.partition fun op => op.phase ≤ 6
    let runBody : IO (Except String Nat) := match opts.mode with
      | .atomic => do
          withPgTxConn url opts.ssrfGuard (commit := true) fun cBegun => do
            let c0 ← match ← setLocalTimeouts cBegun opts.lockTimeoutMs opts.stmtTimeoutMs with
              | .ok c => pure c | .error err => return .error err
            let rec runAtomicSteps (cS : PgWire.PgConn) : List SqlExecStep → IO (Except (String × PgWire.PgConn) PgWire.PgConn)
              | [] => return .ok cS
              | st :: sts => do
                  match ← PgWire.execSimpleOnConn cS st.sql with
                  | (.ok cN, _) => runAtomicSteps cN sts
                  | (.error e, cErr) => return .error (s!"{st.label}: {e}", cErr)
            let rec runOpsAtomic (cCur : PgWire.PgConn) (cnt : Nat) : List SchemaOp → IO (Except (String × PgWire.PgConn) (Nat × PgWire.PgConn))
              | [] => return .ok (cnt, cCur)
              | op :: rest => do
                  pingLock
                  opts.log s!"  ▸ {op.summary}"
                  match op with
                  | .runBackfill bf =>
                      let some tbl := target.tables.find? (·.name.raw == bf.table)
                        | return .error (s!"unknown backfill table `{bf.table}`", cCur)
                      let toggleRls := tblHasLiveRls bf.table && !hasBypass
                      let toggleTrg := tbl.rlsUpdateTrigger?.isSome
                      let disStmts := toggleTableGuardsSql bf.table toggleRls toggleTrg false
                      let enStmts := toggleTableGuardsSql bf.table toggleRls toggleTrg true
                      let cD ← if disStmts.isEmpty then pure cCur else
                        match ← PgWire.execSimpleOnConn cCur ("; ".intercalate disStmts) with
                        | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
                      let (qRes, cAfterQ) ← PgWire.execOnConn cD bf.sql bf.params.toArray
                      match qRes with
                      | .error e => return .error (s!"backfill `{bf.table}` failed: {e}", cAfterQ)
                      | .ok (_, cAfter) =>
                          let cE ← if enStmts.isEmpty then pure cAfter else
                            match ← PgWire.execSimpleOnConn cAfter ("; ".intercalate enStmts) with
                            | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
                          runOpsAtomic cE (cnt + 1) rest
                  | .renameColumn tn oc nc true =>
                      let some tbl := target.tables.find? (·.name.raw == tn)
                        | return .error (s!"missing table `{tn}` for AEAD re-encryption", cCur)
                      let some encMeta := ((target.encCols.lookup tn).getD []).find? (·.colName == nc)
                        | return .error (s!"missing encryption metadata for `{tn}.{nc}`", cCur)
                      match ← runAtomicSteps cCur (op.toSqlSteps .atomic) with
                      | .error err => return .error err
                      | .ok cRen =>
                          opts.log s!"  ▸ re-encrypting AEAD `{tn}.{oc}` -> `{tn}.{nc}` (atomic tx)"
                          match ← reencryptRenamedColumnOnConn cRen hasBypass (tblHasLiveRls tn) tbl oc nc encMeta opts.batchSize pingLock with
                          | .error err => return .error err
                          | .ok (rows, cEnc) =>
                              opts.log s!"    re-encrypted {rows} row(s)"
                              runOpsAtomic cEnc (cnt + 1) rest
                  | _ =>
                      match ← runAtomicSteps cCur (op.toSqlSteps .atomic) with
                      | .error err => return .error err
                      | .ok cNext => runOpsAtomic cNext (cnt + 1) rest
            match ← runOpsAtomic c0 0 preOps with
            | .error err => return .error err
            | .ok (cnt1, cMid) =>
                let cAfterDef ← if defChecks.isEmpty then pure cMid else
                  match ← runPreFlightChecksOnConn cMid hasBypass live defChecks with
                  | .error err => return .error err
                  | .ok (preDef, cOk) =>
                      if !preDef.failures.isEmpty then
                        return .error (formatPreFlightFailures "post-backfill pre-flight checks failed (transaction rolled back)" preDef.failures, cOk)
                      pure cOk
                runOpsAtomic cAfterDef cnt1 postOps
      | .online => do
          let rec runOnlineSteps : List SqlExecStep → IO (Except String Unit)
            | [] => return .ok ()
            | st :: sts => do
                pingLock
                match ← execStepWithRetry url opts.ssrfGuard st opts.lockTimeoutMs opts.stmtTimeoutMs opts.retries with
                | .error e => return .error s!"{st.label}: {e}"
                | .ok () => runOnlineSteps sts
          let rec runOpsOnline (cnt : Nat) : List SchemaOp → IO (Except String Nat)
            | [] => return .ok cnt
            | op :: rest => do
                pingLock
                opts.log s!"  ▸ {op.summary}"
                match op with
                | .runBackfill bf =>
                    let some tbl := target.tables.find? (·.name.raw == bf.table) | return .error s!"unknown backfill table `{bf.table}`"
                    match ← runBatchedBackfill url opts.ssrfGuard hasBypass (tblHasLiveRls bf.table) tbl bf opts.batchSize opts.lockTimeoutMs opts.stmtTimeoutMs opts.retries pingLock with
                    | .error e => return .error s!"backfill `{bf.table}` failed: {e}"
                    | .ok rows => opts.log s!"    backfilled {rows} row(s)"; runOpsOnline (cnt + 1) rest
                | .renameColumn tn oc nc true =>
                    let some tbl := target.tables.find? (·.name.raw == tn) | return .error s!"missing table `{tn}` for AEAD re-encryption"
                    let some encMeta := ((target.encCols.lookup tn).getD []).find? (·.colName == nc) | return .error s!"missing encryption metadata for `{tn}.{nc}`"
                    match ← runOnlineSteps (op.toSqlSteps .online) with
                    | .error e => return .error e
                    | .ok () =>
                        opts.log s!"  ▸ re-encrypting AEAD `{tn}.{oc}` -> `{tn}.{nc}`"
                        match ← reencryptRenamedColumn url opts.ssrfGuard hasBypass (tblHasLiveRls tn) tbl oc nc encMeta opts.batchSize opts.lockTimeoutMs opts.stmtTimeoutMs opts.retries pingLock with
                        | .error e => return .error e
                        | .ok rows => opts.log s!"    re-encrypted {rows} row(s)"; runOpsOnline (cnt + 1) rest
                | _ =>
                    match ← runOnlineSteps (op.toSqlSteps .online) with
                    | .error e => return .error e
                    | .ok () => runOpsOnline (cnt + 1) rest
          match ← runOpsOnline 0 preOps with
          | .error e => return .error e
          | .ok cnt1 =>
              if !defChecks.isEmpty then
                let liveMid ← match ← introspectPgCatalog url opts.ssrfGuard (some target.name) with
                  | .ok c => pure c | .error e => return .error e
                let preDef ← match ← runPreFlightChecks url opts.ssrfGuard liveMid defChecks (allowRlsFallback := true) (isDryRun := false) opts.lockTimeoutMs with
                  | .ok p => pure p | .error e => return .error e
                if !preDef.failures.isEmpty then
                  return .error (formatPreFlightFailures "post-backfill pre-flight checks failed (stopped before constraint tightening)" preDef.failures)
                preDef.skipped.forM fun note => opts.log s!"  ! {note}"
              runOpsOnline cnt1 postOps
    match ← runBody with
    | .ok n =>
        let metaJson := (toJson (target.toAppliedMeta live.appliedBackfills)).render
        ledgerFinish url opts.ssrfGuard ledgerId "applied" none (some metaJson)
        return .ok n
    | .error e =>
        ledgerFinish url opts.ssrfGuard ledgerId "failed" (some e) none
        return .error e

/-- Execute a user-edited SQL migration file statement-by-statement on a dedicated non-pooled connection
    (so `CREATE INDEX CONCURRENTLY` runs outside implicit transactions and session GUCs never leak),
    then verify remaining schema diff and record `'applied'` only if the target schema is satisfied. -/
def executeSqlFile (url : String) (target : DbSchemaSnap) (sqlText : String)
    (renames : List RenameSpec := []) (opts : ExecOpts := {}) : IO (Except String MigrationPlan) := do
  let stmts := splitSqlStatements sqlText
  if stmts.isEmpty then return .error "SQL file contains no executable statements"
  withMigrationLock url opts.ssrfGuard s!"qed_migrate:{target.name}" fun pingLock => do
    let liveBefore ← match ← introspectPgCatalog url opts.ssrfGuard (some target.name) with
      | .ok c => pure c | .error e => return .error e
    if let .error e ← ensureLocalPgvectorIfNeeded url target.extensions then return .error e
    let ledgerId ← match ← ledgerBegin url opts.ssrfGuard target.name target.schemaHash "custom-file" sqlText with
      | .ok id => pure id | .error e => return .error e
    let pgCfg ← match PgWire.parsePgUrl url with
      | .ok c => pure c
      | .error e => ledgerFinish url opts.ssrfGuard ledgerId "failed" (some e) none; return .error e
    let (conn0, _) ← match ← PgWire.acquireConn { pgCfg with ssrfGuard := opts.ssrfGuard } with
      | .ok c => pure c
      | .error e => ledgerFinish url opts.ssrfGuard ledgerId "failed" (some e) none; return .error e
    let connRef ← IO.mkRef conn0
    let runFile : IO (Except String Unit) := do
      try
        if opts.stmtTimeoutMs > 0 then
          let c ← connRef.get
          let (res, cAfter) ← PgWire.execSimpleOnConn c s!"SET statement_timeout = '{opts.stmtTimeoutMs}ms'"
          connRef.set cAfter
          if let .error e := res then return .error s!"SET statement_timeout failed: {e}"
        let rec runStmts (idx : Nat) : List String → IO (Except String Unit)
          | [] => return .ok ()
          | s :: rest => do
              pingLock
              let c ← connRef.get
              let (res, cAfter) ← PgWire.execSimpleOnConn c s
              connRef.set cAfter
              match res with
              | .ok _ => runStmts (idx + 1) rest
              | .error e => return .error s!"statement #{idx + 1} failed: {e}"
        runStmts 0 stmts
      finally
        let cEnd ← connRef.get
        if cEnd.healthy && cEnd.txStatus != 0x49 then
          let (_, cRb) ← PgWire.execSimpleOnConn cEnd "ROLLBACK"
          PgWire.releaseConn { cRb with healthy := false }
        else
          -- Never return a connection that ran arbitrary user SQL back to the shared pool
          PgWire.releaseConn { cEnd with healthy := false }
    match ← runFile with
    | .error e =>
        ledgerFinish url opts.ssrfGuard ledgerId "failed" (some e) none
        return .error e
    | .ok () =>
        let liveAfter ← match ← introspectPgCatalog url opts.ssrfGuard (some target.name) with
          | .ok c => pure c | .error e =>
              ledgerFinish url opts.ssrfGuard ledgerId "partial" (some e) none
              return .error e
        let liveVerify := { liveAfter with appliedHash? := some target.schemaHash }
        let remPlan := planMigration liveVerify target renames
        if remPlan.isEmpty then
          let metaJson := (toJson (target.toAppliedMeta liveBefore.appliedBackfills)).render
          ledgerFinish url opts.ssrfGuard ledgerId "applied" none (some metaJson)
        else
          ledgerFinish url opts.ssrfGuard ledgerId "partial" none none
        return .ok remPlan

/-! ### 7. Resumable, Lossless, FK-Ordered `--from` -> `--to` New-DB Copy Engine -/

private def ensureCopyStateSql : String :=
  "CREATE TABLE IF NOT EXISTS \"_qed_migration_state\" (" ++
  "\"db_name\" TEXT NOT NULL, \"table_name\" TEXT NOT NULL, " ++
  "\"last_cursor\" TEXT, \"rows_copied\" BIGINT NOT NULL DEFAULT 0, " ++
  "\"completed\" BOOLEAN NOT NULL DEFAULT FALSE, " ++
  "PRIMARY KEY (\"db_name\", \"table_name\"))"

private def renderCreateTableBare (t : TableSchema) : String :=
  let hasTablePk := !t.primaryKey.isEmpty
  let colDefs := t.columns.map fun c =>
    c.name.quoteIdent ++ " " ++ c.colType.render ++
    (if c.nullable then "" else " NOT NULL") ++
    (if c.isPrimaryKey && !hasTablePk then " PRIMARY KEY" else "")
  let pkDefs := if hasTablePk then ["PRIMARY KEY (" ++ SqlIdent.joinQuoted t.primaryKey ++ ")"] else []
  "CREATE TABLE IF NOT EXISTS " ++ t.name.quoteIdent ++ " (" ++ String.intercalate ", " (colDefs ++ pkDefs) ++ ")"

private def parseCopyDefaultText (c : ColumnSchema) : SqlVal :=
  if c.nullable then .null
  else match c.colType with
    | .text => .text "" | .int => .text "0" | .bool => .text "false" | .bytes => .text "\\x"
    | .float => .text "0" | .timestamptz => .text "1970-01-01T00:00:00Z"
    | .uuid => .text "00000000-0000-0000-0000-000000000000" | .jsonb => .text "{}"
    | .array _ => .text "{}" | .vector _ => .null

private def mkBulkInsertSql (tbl : SqlIdent) (cols : List ColumnSchema) (rowCount : Nat) (pkCols : List String) : String :=
  let colNames := ", ".intercalate (cols.map (·.name.quoteIdent))
  let nCols := cols.length
  let mkRow (rIdx : Nat) : String :=
    let base := rIdx * nCols
    "(" ++ ", ".intercalate (cols.zipIdx.map fun (c, cIdx) => s!"CAST(${base + cIdx + 1} AS {c.colType.render})") ++ ")"
  let values := ", ".intercalate ((List.range rowCount).map mkRow)
  let conflict := if pkCols.isEmpty then "" else s!" ON CONFLICT ({", ".intercalate (pkCols.map quotePgIdent)}) DO NOTHING"
  s!"INSERT INTO {tbl.quoteIdent} ({colNames}) VALUES {values}{conflict}"

private def readSourceBatch (fromUrl : String) (ssrfGuard hasBypass hasRls : Bool)
    (lockTimeoutMs : Nat) (tblName sql : String) (params : Array SqlVal) :
    IO (Except String DbResult) :=
  withPgTxConn fromUrl ssrfGuard (commit := false) fun cBegun => do
    let cHex ← match ← PgWire.execSimpleOnConn cBegun "SET LOCAL bytea_output = 'hex'" with
      | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
    let cReady ← if !hasRls || hasBypass then pure cHex else
      let cTo ← match ← setLocalTimeouts cHex lockTimeoutMs 0 with
        | .ok c => pure c | .error err => return .error err
      match ← PgWire.execSimpleOnConn cTo s!"ALTER TABLE {quotePgIdent tblName} DISABLE ROW LEVEL SECURITY" with
      | (.ok cDis, _) => pure cDis
      | (.error e, cErr) =>
          return .error (s!"source table `{tblName}` has FORCE ROW LEVEL SECURITY and role lacks BYPASSRLS and owner privilege ({e})", cErr)
    let (qRes, cAfter) ← PgWire.execOnConn cReady sql params
    match qRes with
    | .error e => return .error (e, cAfter)
    | .ok (res, cOk) => return .ok (res, cOk)

private def countTableRows (url : String) (ssrfGuard hasBypass hasRls : Bool) (lockTimeoutMs : Nat) (tblName : String) :
    IO (Except String Int) := do
  match ← readSourceBatch url ssrfGuard hasBypass hasRls lockTimeoutMs tblName s!"SELECT COUNT(*) FROM {quotePgIdent tblName}" #[] with
  | .error e => return .error e
  | .ok res => return .ok ((res.rows[0]?.bind (cellInt? · 0)).getD 0)

private def copyAuthUsersIfPresent (fromUrl toUrl : String) (ssrfGuard : Bool) (batchSize : Nat)
    (log : String → IO Unit) (pingLock : IO Unit) : IO (Except String Nat) := ExceptT.run do
  let chk ← ExceptT.mk (PgWire.execParameterized fromUrl
    "SELECT 1 FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relname = '_qed_auth_users'"
    #[] ssrfGuard (isReadOnly := true))
  if chk.rows.isEmpty then return 0
  liftE (PgWire.execDdl toUrl "CREATE TABLE IF NOT EXISTS \"_qed_auth_users\" (\"sub\" TEXT PRIMARY KEY, \"created_at\" BIGINT NOT NULL)" ssrfGuard)
  let lim := max 1 batchSize
  let rec batchLoop (lastSub? : Option String) (total : Nat) : Nat → ExceptT String IO Nat
    | 0 => throw "copy of `_qed_auth_users` exceeded safety batch limit"
    | fuel + 1 => do
        liftM pingLock
        let (selSql, selPs) := match lastSub? with
          | none => (s!"SELECT \"sub\", \"created_at\"::text FROM \"_qed_auth_users\" ORDER BY \"sub\" ASC LIMIT {lim}", #[])
          | some s => (s!"SELECT \"sub\", \"created_at\"::text FROM \"_qed_auth_users\" WHERE \"sub\" > $1 ORDER BY \"sub\" ASC LIMIT {lim}", #[SqlVal.text s])
        let res ← ExceptT.mk (PgWire.execParameterized fromUrl selSql selPs ssrfGuard (isReadOnly := true))
        if res.rows.isEmpty then return total
        let pairs : Array (SqlVal × SqlVal) := res.rows.filterMap fun r =>
          match r[0]?, r[1]? with | some a, some b => some (a, b) | _, _ => none
        let n := pairs.size
        if n > 0 then
          let valsSql := ", ".intercalate ((List.range n).map fun i => s!"(${2 * i + 1}, CAST(${2 * i + 2} AS BIGINT))")
          let flat := pairs.foldl (init := #[]) fun acc (a, b) => (acc.push a).push b
          discard <| ExceptT.mk (PgWire.execParameterized toUrl
            s!"INSERT INTO \"_qed_auth_users\" (\"sub\", \"created_at\") VALUES {valsSql} ON CONFLICT (\"sub\") DO NOTHING"
            flat ssrfGuard)
        let nextTotal := total + n
        if res.rows.size < lim then return nextTotal
        else
          let nextSub? := res.rows[res.rows.size - 1]?.bind (cellStr? · 0)
          batchLoop nextSub? nextTotal fuel
  let copied ← batchLoop none 0 10000000
  log s!"  ▸ copied {copied} row(s) of `_qed_auth_users`"
  return copied

private def syncTableSequences (toUrl : String) (ssrfGuard : Bool) (tables : List TableSchema) : IO (Except String Unit) := ExceptT.run do
  tables.forM fun t => do
    t.columns.forM fun c => do
      if c.colType == .int then
        let tblLit := escapeSqlLit t.name.quoteIdent
        let colLit := escapeSqlLit c.name.raw
        let body := s!"DECLARE _seq text; _mx bigint; BEGIN SELECT pg_get_serial_sequence('{tblLit}', '{colLit}') INTO _seq; IF _seq IS NOT NULL THEN EXECUTE format('SELECT MAX(%I) FROM %I', '{colLit}', '{escapeSqlLit t.name.raw}') INTO _mx; IF _mx IS NOT NULL THEN PERFORM setval(_seq, _mx, true); END IF; END IF; END"
        let tag := mkDollarTag "qed_seq" body
        liftE (PgWire.execDdl toUrl s!"DO {tag} {body} {tag}" ssrfGuard)

private def samePgEndpoint (u1 u2 : String) : Bool :=
  match PgWire.parsePgUrl u1, PgWire.parsePgUrl u2 with
  | .ok p1, .ok p2 =>
      let normHost (h : String) :=
        let lo := h.toLower
        if lo == "localhost" || lo == "::1" || lo == "[::1]" then "127.0.0.1" else lo
      normHost p1.host == normHost p2.host && p1.port == p2.port && p1.database == p2.database
  | _, _ => u1.trimAscii.toString == u2.trimAscii.toString

/-- Validate that `fromLive` can be cleanly copied into `target` (used by `--from`/`--to --dry-run` and `copyDatabase`). -/
def validateCopyCompatibility (fromLive : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec := []) :
    Except String Unit := do
  validateRenames fromLive target renames
  target.tables.forM fun t => do
    if let some srcTbl := fromLive.tables.find? (·.name == t.name.raw) then
      let tblRenames := renames.filter (·.table == t.name.raw)
      t.columns.forM fun c => do
        let hasSrc := match tblRenames.find? (·.newCol == c.name.raw) with
          | some r => srcTbl.columns.any (·.name == r.oldCol)
          | none => srcTbl.columns.any (·.name == c.name.raw)
        if !hasSrc && !c.nullable && c.safeDefaultSql.isNone then
          throw s!"cannot copy table `{t.name.raw}`: target column `{c.name.raw}` is NOT NULL with no source column and no safe default (pass `--rename {t.name.raw}.<old>={c.name.raw}` if renamed)"

structure CopyReport where
  skipped       : Bool := false
  tablesCopied  : Nat := 0
  rowsCopied    : Nat := 0
  authUsersCopy : Nat := 0
deriving Inhabited

/-- Copy and transform all tables from `fromUrl` to a new target DB `toUrl` in FK topological order,
    with lossless text-cast streaming, keyset pagination, resumable checkpoints, transparent AEAD
    re-encryption, `try/finally` target RLS restoration, sequence sync, and row-count parity verification. -/
def copyDatabase (fromUrl toUrl : String) (target : DbSchemaSnap) (renames : List RenameSpec := [])
    (opts : ExecOpts := {}) (force : Bool := false) : IO (Except String CopyReport) := do
  if samePgEndpoint fromUrl toUrl then
    return .error "`--from` and `--to` point to the same PostgreSQL database (refusing to copy a database onto itself)"
  let targetHash := target.schemaHash
  withMigrationLock toUrl opts.ssrfGuard s!"qed_migrate:{target.name}" fun pingLock => do
    let fromLive ← match ← introspectPgCatalog fromUrl opts.ssrfGuard (some target.name) with
      | .ok c => pure c | .error e => return .error s!"failed introspecting source DB: {e}"
    let toLive ← match ← introspectPgCatalog toUrl opts.ssrfGuard (some target.name) with
      | .ok c => pure c | .error e => return .error s!"failed introspecting target DB: {e}"
    if let .error e := validateCopyCompatibility fromLive target renames then return .error e
    let toPlan := planMigration toLive target []
    if !force && toLive.appliedCopyHash? == some targetHash && toPlan.isEmpty then
      opts.log s!"  ✓ target DB `{target.name}` already completed copy for schema hash {targetHash}; skipping copy"
      return .ok { skipped := true }
    -- Pre-validate encryption keys for any re-encrypted columns (renamed or key-rotated)
    let neededEncKeys : List (String × String) := target.tables.flatMap fun t =>
      let tblRenames := renames.filter (·.table == t.name.raw)
      let encMetas := (target.encCols.lookup t.name.raw).getD []
      encMetas.filterMap fun em =>
        let isRen := tblRenames.any (·.newCol == em.colName)
        if isRen || !em.prevKeys.isEmpty then some (t.name.raw, em.colName) else none
    if let .error e ← verifyEncryptionKeys target neededEncKeys then return .error e
    if let .error e ← ensureLocalPgvectorIfNeeded toUrl target.extensions then return .error e
    let fromBypass ← match ← probeRoleBypassRls fromUrl opts.ssrfGuard with | .ok b => pure b | .error _ => pure false
    let toBypass ← match ← probeRoleBypassRls toUrl opts.ssrfGuard with | .ok b => pure b | .error _ => pure false
    let ledgerId ← match ← ledgerBegin toUrl opts.ssrfGuard target.name targetHash "copy-to-new-db" s!"-- copy {target.name} ({target.tables.length} tables)" with
      | .ok id => pure id | .error e => return .error e
    let disabledRlsRef ← IO.mkRef ([] : List String)
    let runCopy : IO (Except String CopyReport) := do
      try
        ExceptT.run do
          -- 1. Extensions & bare tables (load-first, index/FK/RLS-later)
          let extDdl := renderDatabaseExtensionsDdl target.extensions
          if !extDdl.isEmpty then liftE (PgWire.execDdl toUrl extDdl opts.ssrfGuard)
          liftE (PgWire.execDdl toUrl ensureCopyStateSql opts.ssrfGuard)
          let (orderedTables, _) := topoSortTables target.tables
          orderedTables.forM fun t => do
            liftE (PgWire.execDdl toUrl (renderCreateTableBare t) opts.ssrfGuard)
            if !toBypass then
              if (toLive.tables.find? (·.name == t.name.raw)).any fun lt => lt.rlsEnabled || lt.rlsForced then
                liftE (PgWire.execDdl toUrl s!"ALTER TABLE {t.name.quoteIdent} DISABLE ROW LEVEL SECURITY" opts.ssrfGuard)
                liftM (m := IO) (disabledRlsRef.modify (t.name.raw :: ·) : IO Unit)
          if force then
            let truncTbls := ", ".intercalate (orderedTables.reverse.map (·.name.quoteIdent))
            if !truncTbls.isEmpty then
              liftE (PgWire.execDdl toUrl s!"TRUNCATE TABLE {truncTbls} CASCADE" opts.ssrfGuard)
            discard <| ExceptT.mk (PgWire.execParameterized toUrl
              "DELETE FROM \"_qed_migration_state\" WHERE \"db_name\" = $1" #[.text target.name] opts.ssrfGuard)
          -- 2. Copy _qed_auth_users (paginated) if present
          let authCopied ← ExceptT.mk (copyAuthUsersIfPresent fromUrl toUrl opts.ssrfGuard opts.batchSize opts.log pingLock)
          -- 3. Stream each table in FK topological order with lossless text-cast & resumable cursor
          let lim := max 1 opts.batchSize
          let copyOneTable (t : TableSchema) : ExceptT String IO Nat := do
            let stRes ← ExceptT.mk (PgWire.execParameterized toUrl
              "SELECT \"last_cursor\", \"rows_copied\", \"completed\" FROM \"_qed_migration_state\" WHERE \"db_name\" = $1 AND \"table_name\" = $2"
              #[.text target.name, .text t.name.raw] opts.ssrfGuard)
            if !force && (stRes.rows[0]?.map (cellBool · 2) |>.getD false) then
              let prevRows := (stRes.rows[0]?.bind (cellInt? · 1)).getD 0 |>.toNat
              opts.log s!"  ▸ table `{t.name.raw}` already copied ({prevRows} rows, resumed)"
              return prevRows
            let some srcTbl := fromLive.tables.find? (·.name == t.name.raw)
              | do
                  opts.log s!"  ▸ table `{t.name.raw}` is new (not in source DB); created empty"
                  discard <| ExceptT.mk (PgWire.execParameterized toUrl
                    "INSERT INTO \"_qed_migration_state\" (\"db_name\", \"table_name\", \"rows_copied\", \"completed\") VALUES ($1, $2, 0, TRUE) ON CONFLICT (\"db_name\", \"table_name\") DO UPDATE SET \"completed\" = TRUE"
                    #[.text target.name, .text t.name.raw] opts.ssrfGuard)
                  return 0
            let tblRenames := renames.filter (·.table == t.name.raw)
            let encMetas := (target.encCols.lookup t.name.raw).getD []
            let colSources : List (ColumnSchema × Option (String × Option EncColMeta)) := t.columns.map fun c =>
              let srcName? :=
                match tblRenames.find? (·.newCol == c.name.raw) with
                | some r => if srcTbl.columns.any (·.name == r.oldCol) then some r.oldCol else none
                | none => if srcTbl.columns.any (·.name == c.name.raw) then some c.name.raw else none
              let reencMeta? := match srcName? with
                | some sn =>
                    match encMetas.find? (·.colName == c.name.raw) with
                    | some em => if sn != c.name.raw || !em.prevKeys.isEmpty then some em else none
                    | none => none
                | none => none
              (c, srcName?.map (·, reencMeta?))
            let srcPkCols := srcTbl.primaryKey
            let srcPkTypes : List String := srcPkCols.map fun pk =>
              (srcTbl.columns.find? (·.name == pk)).map (·.pgType) |>.getD "TEXT"
            let srcReadCols := (srcPkCols ++ colSources.filterMap fun (_, s?) => s?.map Prod.fst).eraseDups
            let srcColIdx (nm : String) : Nat := (srcReadCols.findIdx? (· == nm)).getD 0
            let srcHasRls := srcTbl.rlsEnabled || srcTbl.rlsForced
            let tgtPkCols := t.effectivePk
            let selColsSql := ", ".intercalate (srcReadCols.zipIdx.map fun (cn, i) => s!"{t.name.quoteIdent}.{quotePgIdent cn}::text AS \"_c{i}\"")
            let transformBatch (rows : Array DbRow) : ExceptT String IO (Array SqlVal) :=
              rows.foldlM (init := #[]) fun acc row => do
                colSources.foldlM (init := acc) fun a (col, src?) => do
                  match src? with
                  | none => return a.push (parseCopyDefaultText col)
                  | some (sn, none) => return a.push (row.getD (srcColIdx sn) .null)
                  | some (sn, some em) =>
                      let rawVal := row.getD (srcColIdx sn) .null
                      let encVal ← ExceptT.mk (reencryptCell em s!"{t.name.raw}.{sn}".toUTF8 s!"{t.name.raw}.{col.name.raw}".toUTF8 rawVal)
                      return a.push encVal
            let nCols := t.columns.length
            let chunkCap := max 1 (30000 / max 1 nCols)
            if srcPkCols.isEmpty then
              -- PK-less table: copy atomically inside one target transaction starting with TRUNCATE (zero duplicates on resume!)
              let totalCopied ← ExceptT.mk <| withPgTxConn toUrl opts.ssrfGuard (commit := true) fun cBegun => do
                let cTrunc ← match ← PgWire.execSimpleOnConn cBegun s!"TRUNCATE TABLE {t.name.quoteIdent}" with
                  | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
                let rec copyNoPk (cCur : PgWire.PgConn) (off copied : Nat) : Nat → IO (Except (String × PgWire.PgConn) (Nat × PgWire.PgConn))
                  | 0 => return .error (s!"copy of PK-less table `{t.name.raw}` exceeded safety batch limit", cCur)
                  | fuel + 1 => do
                      pingLock
                      let selSql := s!"SELECT {selColsSql} FROM {t.name.quoteIdent} ORDER BY ctid ASC LIMIT {lim} OFFSET {off}"
                      let srcRes ← match ← readSourceBatch fromUrl opts.ssrfGuard fromBypass srcHasRls opts.lockTimeoutMs t.name.raw selSql #[] with
                        | .ok r => pure r | .error e => return .error (e, cCur)
                      if srcRes.rows.isEmpty then return .ok (copied, cCur)
                      let flatParams ← match ← (transformBatch srcRes.rows).run with
                        | .ok a => pure a | .error e => return .error (e, cCur)
                      let nRows := srcRes.rows.size
                      let rec writeChunksConn (cW : PgWire.PgConn) (rowOff : Nat) : Nat → IO (Except (String × PgWire.PgConn) PgWire.PgConn)
                        | 0 => return .ok cW
                        | cfuel + 1 => do
                            if rowOff >= nRows then return .ok cW
                            let takeN := min chunkCap (nRows - rowOff)
                            let insSql := mkBulkInsertSql t.name t.columns takeN []
                            let slice := flatParams.extract (rowOff * nCols) ((rowOff + takeN) * nCols)
                            let (iRes, cAfter) ← PgWire.execOnConn cW insSql slice
                            match iRes with
                            | .error e => return .error (e, cAfter)
                            | .ok (_, cNext) => writeChunksConn cNext (rowOff + takeN) cfuel
                      match ← writeChunksConn cCur 0 (nRows + 1) with
                      | .error err => return .error err
                      | .ok cNext =>
                          let nextCopied := copied + nRows
                          if nRows < lim then return .ok (nextCopied, cNext)
                          else copyNoPk cNext (off + nRows) nextCopied fuel
                match ← copyNoPk cTrunc 0 0 10000000 with
                | .error err => return .error err
                | .ok (tot, cDone) =>
                    let (stUpd, cFin) ← PgWire.execOnConn cDone
                      "INSERT INTO \"_qed_migration_state\" (\"db_name\", \"table_name\", \"last_cursor\", \"rows_copied\", \"completed\") VALUES ($1, $2, NULL, $3, TRUE) ON CONFLICT (\"db_name\", \"table_name\") DO UPDATE SET \"last_cursor\" = NULL, \"rows_copied\" = EXCLUDED.\"rows_copied\", \"completed\" = TRUE"
                      #[.text target.name, .text t.name.raw, .int (Int.ofNat tot)]
                    match stUpd with
                    | .error e => return .error (e, cFin)
                    | .ok (_, cOk) => return .ok (tot, cOk)
              opts.log s!"  ▸ copied table `{t.name.raw}` (no PK, atomic): {totalCopied} row(s)"
              return totalCopied
            else
              let initCur? : Option (Array SqlVal) :=
                if force then none
                else stRes.rows[0]?.bind (cellStr? · 0) |>.bind fun raw =>
                  match Json.parse raw >>= (fromJson (α := Array SqlVal)) with
                  | .ok a => if a.size == srcPkCols.length && !a.isEmpty then some a else none
                  | .error _ => none
              let initRows : Nat :=
                if force || initCur?.isNone then 0
                else ((stRes.rows[0]?.bind (cellInt? · 1)).getD 0).toNat
              let orderSql := ", ".intercalate (srcPkCols.map fun c => s!"{t.name.quoteIdent}.{quotePgIdent c} ASC")
              let rec copyBatches (cur? : Option (Array SqlVal)) (copied : Nat) : Nat → ExceptT String IO Nat
                | 0 => throw s!"copy of table `{t.name.raw}` exceeded safety batch limit"
                | fuel + 1 => do
                    liftM pingLock
                    let (selSql, selPs) := match cur? with
                      | none => (s!"SELECT {selColsSql} FROM {t.name.quoteIdent} ORDER BY {orderSql} LIMIT {lim}", #[])
                      | some cVals => (s!"SELECT {selColsSql} FROM {t.name.quoteIdent} WHERE {mkKeysetGtClause srcPkCols 1 (some srcPkTypes)} ORDER BY {orderSql} LIMIT {lim}", cVals)
                    let srcRes ← ExceptT.mk (readSourceBatch fromUrl opts.ssrfGuard fromBypass srcHasRls opts.lockTimeoutMs t.name.raw selSql selPs)
                    if srcRes.rows.isEmpty then
                      discard <| ExceptT.mk (PgWire.execParameterized toUrl
                        "INSERT INTO \"_qed_migration_state\" (\"db_name\", \"table_name\", \"rows_copied\", \"completed\") VALUES ($1, $2, $3, TRUE) ON CONFLICT (\"db_name\", \"table_name\") DO UPDATE SET \"rows_copied\" = EXCLUDED.\"rows_copied\", \"completed\" = TRUE"
                        #[.text target.name, .text t.name.raw, .int (Int.ofNat copied)] opts.ssrfGuard)
                      return copied
                    let flatParams ← transformBatch srcRes.rows
                    let nRows := srcRes.rows.size
                    let rec writeChunks (rowOff : Nat) : Nat → ExceptT String IO Unit
                      | 0 => return ()
                      | cfuel + 1 => do
                          if rowOff >= nRows then return ()
                          let takeN := min chunkCap (nRows - rowOff)
                          let insSql := mkBulkInsertSql t.name t.columns takeN tgtPkCols
                          let slice := flatParams.extract (rowOff * nCols) ((rowOff + takeN) * nCols)
                          discard <| ExceptT.mk (PgWire.execParameterized toUrl insSql slice opts.ssrfGuard)
                          writeChunks (rowOff + takeN) cfuel
                    writeChunks 0 (nRows + 1)
                    let nextCopied := copied + nRows
                    let lastRow := srcRes.rows[nRows - 1]!
                    let nextCur := srcPkCols.toArray.map fun pk => lastRow.getD (srcColIdx pk) .null
                    let curJson := SqlVal.text (toJson nextCur).render
                    let done := nRows < lim
                    discard <| ExceptT.mk (PgWire.execParameterized toUrl
                      "INSERT INTO \"_qed_migration_state\" (\"db_name\", \"table_name\", \"last_cursor\", \"rows_copied\", \"completed\") VALUES ($1, $2, $3, $4, $5) ON CONFLICT (\"db_name\", \"table_name\") DO UPDATE SET \"last_cursor\" = EXCLUDED.\"last_cursor\", \"rows_copied\" = EXCLUDED.\"rows_copied\", \"completed\" = EXCLUDED.\"completed\""
                      #[.text target.name, .text t.name.raw, curJson, .int (Int.ofNat nextCopied), .bool done] opts.ssrfGuard)
                    if done then return nextCopied
                    else copyBatches (some nextCur) nextCopied fuel
              let totalRows ← copyBatches initCur? initRows 10000000
              opts.log s!"  ▸ copied table `{t.name.raw}`: {totalRows} row(s)"
              return totalRows
          let (tblsDone, totalRows) ← orderedTables.foldlM (init := (0, 0)) fun (tc, rc) t => do
            let n ← copyOneTable t
            return (tc + 1, rc + n)
          -- 4. Sync PostgreSQL sequences & run target backfills on new DB
          liftE (syncTableSequences toUrl opts.ssrfGuard orderedTables)
          target.backfills.forM fun bf => do
            if let some tbl := target.tables.find? (·.name.raw == bf.table) then
              let n ← ExceptT.mk (runBatchedBackfill toUrl opts.ssrfGuard toBypass false tbl bf opts.batchSize opts.lockTimeoutMs opts.stmtTimeoutMs opts.retries pingLock)
              opts.log s!"  ▸ backfill `{bf.table}` on target: {n} row(s)"
          -- 5. Build indexes, UNIQUE constraints, FKs, column CHECKs, table CHECKs (VALIDATED), RLS & triggers on target
          orderedTables.forM fun t => do
            t.columns.forM fun col => do
              if col.isUnique && !col.isPrimaryKey then
                ((SchemaOp.addUnique t.name.raw col.name.raw).toSqlSteps .atomic).forM fun st =>
                  liftE (PgWire.execDdl toUrl st.sql opts.ssrfGuard)
              if let some chk := col.checkSql? then
                let cn := colChkConName t.name.raw col.name.raw
                ((SchemaOp.addCheck t.name.raw cn chk).toSqlSteps .atomic).forM fun st =>
                  liftE (PgWire.execDdl toUrl st.sql opts.ssrfGuard)
            t.indexes.zipIdx.forM fun (idx, i) =>
              ((SchemaOp.createIndex t.name (t.idxName i) idx).toSqlSteps .atomic).forM fun st =>
                liftE (PgWire.execDdl toUrl st.sql opts.ssrfGuard)
          orderedTables.forM fun t => do
            t.columns.forM fun col => do
              if let some (rt, rc) := col.references? then
                ((SchemaOp.addForeignKey t.name.raw col.name.raw rt.raw rc.raw col.onDelete).toSqlSteps .atomic).forM fun st =>
                  liftE (PgWire.execDdl toUrl st.sql opts.ssrfGuard)
            t.checks.zipIdx.forM fun (expr, i) =>
              ((SchemaOp.addCheck t.name.raw (t.chkName i) expr).toSqlSteps .atomic).forM fun st =>
                liftE (PgWire.execDdl toUrl st.sql opts.ssrfGuard)
          orderedTables.forM fun t => do
            if t.hasAnyRls then
              let stmts := t.renderPostgresRlsSync []
              if !stmts.isEmpty then liftE (PgWire.execDdl toUrl (";\n".intercalate stmts ++ ";\n") opts.ssrfGuard)
          liftM (m := IO) (disabledRlsRef.set [] : IO Unit)
          -- 6. Verify row-count parity between source and target
          orderedTables.forM fun t => do
            if let some srcTbl := fromLive.tables.find? (·.name == t.name.raw) then
              let srcCnt ← ExceptT.mk (countTableRows fromUrl opts.ssrfGuard fromBypass (srcTbl.rlsEnabled || srcTbl.rlsForced) opts.lockTimeoutMs t.name.raw)
              let tgtCnt ← ExceptT.mk (countTableRows toUrl opts.ssrfGuard toBypass t.hasAnyRls opts.lockTimeoutMs t.name.raw)
              if srcCnt != tgtCnt then
                throw s!"row count parity mismatch on `{t.name.raw}`: source has {srcCnt}, target has {tgtCnt}"
          opts.log s!"  ✓ verified row-count parity across {tblsDone} table(s)"
          return { skipped := false, tablesCopied := tblsDone, rowsCopied := totalRows, authUsersCopy := authCopied }
      finally
        -- Restore RLS on any target table we temporarily disabled if copy failed mid-way
        let remDisabled ← disabledRlsRef.get
        remDisabled.forM fun tn =>
          discard <| PgWire.execDdl toUrl s!"ALTER TABLE {quotePgIdent tn} ENABLE ROW LEVEL SECURITY" opts.ssrfGuard
    match ← runCopy with
    | .ok rep =>
        let metaJson := (toJson (target.toAppliedMeta [])).render
        ledgerFinish toUrl opts.ssrfGuard ledgerId "applied" none (some metaJson)
        return .ok rep
    | .error e =>
        ledgerFinish toUrl opts.ssrfGuard ledgerId "failed" (some e) none
        return .error e

/-- Drop ALL live user tables, internal Qed tables, and Qed RLS trigger functions in `current_schema()`
    on a local dev database. Caller MUST verify target environment is strictly `dev` + localhost. -/
def resetDevDatabase (url : String) (ssrfGuard : Bool) (target : DbSchemaSnap) : IO (Except String Unit) := ExceptT.run do
  let liveRes ← ExceptT.mk (PgWire.execParameterized url
    "SELECT c.relname FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relkind IN ('r', 'p') ORDER BY c.relname"
    #[] ssrfGuard (isReadOnly := true))
  let liveTbls := liveRes.rows.toList.filterMap (cellStr? · 0)
  let allTbls := (liveTbls ++ target.tables.map (·.name.raw) ++ internalTableNames).eraseDups
  let fnRes ← ExceptT.mk (PgWire.execParameterized url
    "SELECT p.proname FROM pg_proc p JOIN pg_namespace n ON n.oid = p.pronamespace WHERE n.nspname = current_schema() AND p.proname LIKE 'qed_rls_upd_%'"
    #[] ssrfGuard (isReadOnly := true))
  let liveFns := (fnRes.rows.toList.filterMap (cellStr? · 0)).eraseDups
  let drops :=
    (allTbls.map fun tn => s!"DROP TABLE IF EXISTS {quotePgIdent tn} CASCADE") ++
    (liveFns.map fun fn => s!"DROP FUNCTION IF EXISTS {quotePgIdent fn}() CASCADE")
  if !drops.isEmpty then
    liftE (PgWire.execDdl url (";\n".intercalate drops ++ ";\n") ssrfGuard)

end Qed.Server.Db.MigrateExec
