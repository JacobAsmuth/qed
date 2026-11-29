import Qed.Base64
import Qed.Server.Db.Migrate
import Qed.Server.Db.PgWire

/-! ## PostgreSQL Migration Executor, Deep Catalog Introspection & Resumable DB Copy (`Qed.Server.Db.MigrateExec`) -/

namespace Qed.Server.Db.MigrateExec

open Qed Qed.Server Qed.Server.Db Qed.Server.Db.Migrate

/-! ### 1. Deep PostgreSQL Catalog Introspection -/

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

private def splitCsvCols (s : String) : List String :=
  if s.isEmpty then [] else (s.splitOn ",").filter (!·.isEmpty)

private def isLockTimeoutErr (msg : String) : Bool :=
  msg.contains "[55P03]" || msg.contains "lock timeout"

private def withPgTxConn {α : Type} (url : String) (ssrfGuard : Bool) (commit : Bool := true)
    (act : PgWire.PgConn → IO (Except (String × PgWire.PgConn) (α × PgWire.PgConn))) : IO (Except String α) := do
  let pgCfg ← match PgWire.parsePgUrl url with | .ok c => pure c | .error e => return .error e
  let (conn, _) ← match ← PgWire.acquireConn { pgCfg with ssrfGuard } with | .ok c => pure c | .error e => return .error e
  let (bRes, c1) ← PgWire.execSimpleOnConn conn "BEGIN"
  let cBegun ← match bRes with | .ok c => pure c | .error e => PgWire.releaseConn { c1 with healthy := false }; return .error e
  let rollback (c : PgWire.PgConn) : IO Unit := do
    let (_, cRb) ← PgWire.execSimpleOnConn c "ROLLBACK"; PgWire.releaseConn cRb
  match ← act cBegun with
  | .error (e, cErr) => rollback cErr; return .error e
  | .ok (val, cDone) =>
      if !commit then rollback cDone; return .ok val
      match ← PgWire.execSimpleOnConnTag cDone "COMMIT" with
      | (.ok (tag, cFin), _) =>
          PgWire.releaseConn cFin
          if !tag.isEmpty && tag != "COMMIT" then return .error s!"COMMIT rolled back ({tag})" else return .ok val
      | (.error e, cErr) => PgWire.releaseConn { cErr with healthy := false }; return .error e

/-- Check whether the connected PostgreSQL role has `SUPERUSER` or `BYPASSRLS`. -/
def probeRoleBypassRls (url : String) (ssrfGuard : Bool := false) : IO (Except String Bool) := do
  match ← PgWire.execParameterized url
      "SELECT COALESCE(rolsuper OR rolbypassrls, false) FROM pg_roles WHERE rolname = current_user"
      #[] ssrfGuard (isReadOnly := true) with
  | .error e => return .error e
  | .ok res => return .ok (res.rows[0]?.map (cellBool · 0) |>.getD false)

/-- Deeply introspect `current_schema()` in 7-8 catalog queries regardless of table count. -/
def introspectPgCatalog (url : String) (ssrfGuard : Bool := false) (dbName? : Option String := none) :
    IO (Except String LiveDbCatalog) := ExceptT.run do
  let qRead (sql : String) (ps : Array SqlVal := #[]) :=
    ExceptT.mk (PgWire.execParameterized url sql ps ssrfGuard (isReadOnly := true))
  let extRes ← qRead "SELECT extname FROM pg_extension ORDER BY extname"
  let extensions := extRes.rows.toList.filterMap (cellStr? · 0)
  let tblRes ← qRead
    "SELECT c.relname, c.relrowsecurity, c.relforcerowsecurity FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relkind IN ('r', 'p') ORDER BY c.relname"
  let colRes ← qRead
    "SELECT c.relname, a.attname, pg_catalog.format_type(a.atttypid, a.atttypmod), NOT a.attnotnull FROM pg_attribute a JOIN pg_class c ON c.oid = a.attrelid JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relkind IN ('r', 'p') AND a.attnum > 0 AND NOT a.attisdropped ORDER BY c.relname, a.attnum"
  let conRes ← qRead
    "SELECT c.relname, con.conname, con.contype::text, con.convalidated, COALESCE((SELECT string_agg(a.attname, ',' ORDER BY u.ord) FROM unnest(con.conkey) WITH ORDINALITY AS u(attnum, ord) JOIN pg_attribute a ON a.attrelid = con.conrelid AND a.attnum = u.attnum), ''), COALESCE(fc.relname, ''), COALESCE((SELECT string_agg(a.attname, ',' ORDER BY u.ord) FROM unnest(con.confkey) WITH ORDINALITY AS u(attnum, ord) JOIN pg_attribute a ON a.attrelid = con.confrelid AND a.attnum = u.attnum), ''), con.confdeltype::text, pg_catalog.pg_get_constraintdef(con.oid, true) FROM pg_constraint con JOIN pg_class c ON c.oid = con.conrelid JOIN pg_namespace n ON n.oid = c.relnamespace LEFT JOIN pg_class fc ON fc.oid = con.confrelid WHERE n.nspname = current_schema() AND c.relkind IN ('r', 'p') ORDER BY c.relname, con.conname"
  let idxRes ← qRead
    "SELECT t.relname, i.relname, ix.indisunique, ix.indisvalid, pg_catalog.pg_get_indexdef(ix.indexrelid) FROM pg_index ix JOIN pg_class t ON t.oid = ix.indrelid JOIN pg_class i ON i.oid = ix.indexrelid JOIN pg_namespace n ON n.oid = t.relnamespace WHERE n.nspname = current_schema() AND NOT ix.indisprimary ORDER BY t.relname, i.relname"
  let polRes ← qRead
    "SELECT tablename, policyname FROM pg_policies WHERE schemaname = current_schema() ORDER BY tablename, policyname"
  let trgRes ← qRead
    "SELECT c.relname, tr.tgname FROM pg_trigger tr JOIN pg_class c ON c.oid = tr.tgrelid JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND NOT tr.tgisinternal ORDER BY c.relname, tr.tgname"
  let hasMigrationsTbl := tblRes.rows.any fun r => cellStr? r 0 == some "_qed_migrations"
  let appliedHash? ←
    if !hasMigrationsTbl then pure none
    else
      let hSql := match dbName? with
        | some _ => "SELECT schema_hash FROM \"_qed_migrations\" WHERE db_name = $1 AND status = 'applied' ORDER BY id DESC LIMIT 1"
        | none => "SELECT schema_hash FROM \"_qed_migrations\" WHERE status = 'applied' ORDER BY id DESC LIMIT 1"
      let hPs := match dbName? with | some nm => #[SqlVal.text nm] | none => #[]
      match ← liftM (PgWire.execParameterized url hSql hPs ssrfGuard (isReadOnly := true)) with
      | .ok hr => pure (hr.rows[0]?.bind (cellStr? · 0))
      | .error _ => pure none
  let colsByTbl : Std.HashMap String (List LiveColumn) := colRes.rows.foldl (init := {}) fun m r =>
    match cellStr? r 0, cellStr? r 1, cellStr? r 2 with
    | some tn, some cn, some ty =>
        let lc : LiveColumn := { name := cn, pgType := ty, colType? := parsePgType ty, nullable := cellBool r 3 }
        m.insert tn ((m.getD tn []) ++ [lc])
    | _, _, _ => m
  let pksByTbl : Std.HashMap String (List String) := conRes.rows.foldl (init := {}) fun m r =>
    if cellStr? r 2 == some "p" then
      match cellStr? r 0, cellStr? r 4 with
      | some tn, some cols => m.insert tn (splitCsvCols cols)
      | _, _ => m
    else m
  let uqsByTbl : Std.HashMap String (List (List String)) := conRes.rows.foldl (init := {}) fun m r =>
    if cellStr? r 2 == some "u" then
      match cellStr? r 0, cellStr? r 4 with
      | some tn, some cols => m.insert tn ((m.getD tn []) ++ [splitCsvCols cols])
      | _, _ => m
    else m
  let fksByTbl : Std.HashMap String (List LiveFk) := conRes.rows.foldl (init := {}) fun m r =>
    if cellStr? r 2 == some "f" then
      match cellStr? r 0, cellStr? r 1, cellStr? r 4, cellStr? r 5, cellStr? r 6 with
      | some tn, some cn, some colsS, some refT, some refColsS =>
          let cols := splitCsvCols colsS; let refCols := splitCsvCols refColsS
          match cols, refCols with
          | [col], [refCol] =>
              let fk : LiveFk := { name := cn, col, refTable := refT, refCol, onDelete := parseOnDeleteCode ((cellStr? r 7).getD "a") }
              m.insert tn ((m.getD tn []) ++ [fk])
          | _, _ => m
      | _, _, _, _, _ => m
    else m
  let chksByTbl : Std.HashMap String (List LiveCheck) := conRes.rows.foldl (init := {}) fun m r =>
    if cellStr? r 2 == some "c" then
      match cellStr? r 0, cellStr? r 1, cellStr? r 8 with
      | some tn, some cn, some defSql =>
          let ck : LiveCheck := { name := cn, expr := defSql, validated := cellBool r 3 }
          m.insert tn ((m.getD tn []) ++ [ck])
      | _, _, _ => m
    else m
  let idxsByTbl : Std.HashMap String (List LiveIndex) := idxRes.rows.foldl (init := {}) fun m r =>
    match cellStr? r 0, cellStr? r 1, cellStr? r 4 with
    | some tn, some iname, some defSql =>
        let li : LiveIndex := { name := iname, defSql, isUnique := cellBool r 2, isValid := cellBool r 3 }
        m.insert tn ((m.getD tn []) ++ [li])
    | _, _, _ => m
  let polsByTbl : Std.HashMap String (List String) := polRes.rows.foldl (init := {}) fun m r =>
    match cellStr? r 0, cellStr? r 1 with
    | some tn, some pn => m.insert tn ((m.getD tn []) ++ [pn])
    | _, _ => m
  let trgsByTbl : Std.HashMap String (List String) := trgRes.rows.foldl (init := {}) fun m r =>
    match cellStr? r 0, cellStr? r 1 with
    | some tn, some trg => m.insert tn ((m.getD tn []) ++ [trg])
    | _, _ => m
  let tables := tblRes.rows.toList.filterMap fun r =>
    match cellStr? r 0 with
    | none => none
    | some tn =>
        if internalTableNames.contains tn then none
        else
          let expectedTrg := s!"qed_rls_upd_{tn}_trg"
          some {
            name := tn
            columns := colsByTbl.getD tn []
            primaryKey := pksByTbl.getD tn []
            uniques := uqsByTbl.getD tn []
            foreignKeys := fksByTbl.getD tn []
            checks := chksByTbl.getD tn []
            indexes := idxsByTbl.getD tn []
            rlsEnabled := cellBool r 1
            rlsForced := cellBool r 2
            policyNames := polsByTbl.getD tn []
            hasUpdateTrigger := (trgsByTbl.getD tn []).contains expectedTrg : LiveTable }
  return { extensions, tables, appliedHash? }

/-- Fast, lock-free read-only startup verification for production server binaries. -/
def verifyDatabaseSchema (url : String) (ssrfGuard : Bool) (cfg : DbConfig) : IO (Except ApiError Unit) := do
  if cfg.tables.isEmpty then return .ok ()
  match ← introspectPgCatalog url ssrfGuard (some cfg.name) with
  | .error e => return .error (ApiError.internal s!"database `{cfg.name}` read-only schema check failed: {e}")
  | .ok live =>
      let errs := verifyRuntimeCompat live cfg
      if errs.isEmpty then return .ok ()
      else
        let detail := "; ".intercalate (errs.take 6)
        let extra := if errs.length > 6 then s!" (+{errs.length - 6} more)" else ""
        return .error (ApiError.internal s!"database `{cfg.name}` schema mismatch in prod: {detail}{extra}. Run `qed migrate` before starting the server (or set QED_AUTO_MIGRATE=1).")

/-! ### 2. Advisory Lock, Migration Ledger & Lock-Timeout Retry Runner -/

private def ensureLedgerSql : String :=
  "CREATE TABLE IF NOT EXISTS \"_qed_migrations\" (" ++
  "\"id\" BIGSERIAL PRIMARY KEY, \"db_name\" TEXT NOT NULL, \"schema_hash\" TEXT NOT NULL, " ++
  "\"mode\" TEXT NOT NULL, \"status\" TEXT NOT NULL, \"sql_text\" TEXT NOT NULL, " ++
  "\"applied_at\" TIMESTAMPTZ NOT NULL DEFAULT NOW(), \"error_msg\" TEXT)"

/-- Hold a PostgreSQL session-level advisory lock for the full duration of `act`. -/
def withMigrationLock {α : Type} (url : String) (ssrfGuard : Bool) (lockKey : String)
    (act : IO (Except String α)) : IO (Except String α) := do
  let pgCfg ← match PgWire.parsePgUrl url with | .ok c => pure c | .error e => return .error e
  let (lockConn, _) ← match ← PgWire.acquireConn { pgCfg with ssrfGuard } with
    | .ok c => pure c | .error e => return .error s!"failed to acquire advisory lock connection: {e}"
  let (lockRes, c1) ← PgWire.execOnConn lockConn "SELECT pg_try_advisory_lock(hashtext($1))" #[.text lockKey]
  match lockRes with
  | .error e =>
      PgWire.releaseConn { c1 with healthy := false }
      return .error s!"failed acquiring PostgreSQL advisory lock: {e}"
  | .ok (res, cLocked) =>
      let acquired := res.rows[0]?.map (cellBool · 0) |>.getD false
      if !acquired then
        PgWire.releaseConn cLocked
        return .error s!"another migration is currently holding the advisory lock for `{lockKey}` (wait for it to finish and retry)"
      try
        act
      finally
        let (uRes, cAfter) ← PgWire.execOnConn cLocked "SELECT pg_advisory_unlock(hashtext($1))" #[.text lockKey]
        match uRes with
        | .ok (_, cDone) => PgWire.releaseConn cDone
        | .error _ => PgWire.releaseConn { cAfter with healthy := false }

private def ledgerBegin (url : String) (ssrfGuard : Bool) (dbName schemaHash modeStr sqlText : String) : IO (Except String Int) := ExceptT.run do
  liftE (PgWire.execDdl url ensureLedgerSql ssrfGuard)
  let res ← ExceptT.mk (PgWire.execParameterized url
    "INSERT INTO \"_qed_migrations\" (\"db_name\", \"schema_hash\", \"mode\", \"status\", \"sql_text\") VALUES ($1, $2, $3, 'running', $4) RETURNING \"id\""
    #[.text dbName, .text schemaHash, .text modeStr, .text sqlText] ssrfGuard)
  match res.rows[0]?.bind (cellInt? · 0) with
  | some id => return id
  | none => throw "failed to record migration start in `_qed_migrations`"

private def ledgerFinish (url : String) (ssrfGuard : Bool) (id : Int) (err? : Option String) : IO Unit := do
  let (st, msg) := match err? with | none => ("applied", SqlVal.null) | some e => ("failed", SqlVal.text e)
  discard <| PgWire.execParameterized url
    "UPDATE \"_qed_migrations\" SET \"status\" = $1, \"error_msg\" = $2, \"applied_at\" = NOW() WHERE \"id\" = $3"
    #[.text st, msg, .int id] ssrfGuard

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
      let preSql :=
        (if step.useLockTo && lockTimeoutMs > 0 then [s!"SET LOCAL lock_timeout = '{lockTimeoutMs}ms'"] else []) ++
        (if stmtTimeoutMs > 0 then [s!"SET LOCAL statement_timeout = '{stmtTimeoutMs}ms'"] else [])
      let cPre ← if preSql.isEmpty then pure cBegun else
        match ← PgWire.execSimpleOnConn cBegun ("; ".intercalate preSql) with
        | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
      match ← PgWire.execSimpleOnConn cPre step.sql with
      | (.error e, cErr) => return .error (e, cErr)
      | (.ok cDone, _) => return .ok ((), cDone)

private def execStepWithRetry (url : String) (ssrfGuard : Bool) (step : SqlExecStep)
    (lockTimeoutMs stmtTimeoutMs : Nat) : Nat → Nat → IO (Except String Unit)
  | _, 0 => execSqlOnce url ssrfGuard step lockTimeoutMs stmtTimeoutMs
  | attempt, retriesLeft + 1 => do
      match ← execSqlOnce url ssrfGuard step lockTimeoutMs stmtTimeoutMs with
      | .ok () => return .ok ()
      | .error e =>
          if isLockTimeoutErr e then
            let waitMs : UInt32 := UInt32.ofNat (min 4000 (250 * (2 ^ attempt)))
            IO.sleep waitMs
            execStepWithRetry url ssrfGuard step lockTimeoutMs stmtTimeoutMs (attempt + 1) retriesLeft
          else return .error e

/-! ### 3. Pre-Flight Data Verification -/

structure PreFlightOutcome where
  failures : List (PreFlightCheck × Int) := []
  skipped  : List String := []
deriving Inhabited

/-- Run read-only pre-flight data checks before mutating schema.
    Never takes table locks during `--dry-run`; when `allowRlsFallback = true` (during apply on a
    table-owner `NOBYPASSRLS` role), disables RLS inside a rolled-back transaction to audit all rows. -/
def runPreFlightChecks (url : String) (ssrfGuard : Bool) (live : LiveDbCatalog)
    (checks : List PreFlightCheck) (allowRlsFallback : Bool := false) : IO (Except String PreFlightOutcome) := ExceptT.run do
  if checks.isEmpty then return {}
  let hasBypass ← ExceptT.mk (probeRoleBypassRls url ssrfGuard)
  let runOne (chk : PreFlightCheck) : IO (Except String (Option (Int ⊕ String))) := do
    let tblHasRls := (live.tables.find? (·.name == chk.table)).map (fun t => t.rlsEnabled || t.rlsForced) |>.getD false
    if !tblHasRls || hasBypass then
      match ← PgWire.execParameterized url chk.sql #[] ssrfGuard (isReadOnly := true) with
      | .error e => return .error s!"pre-flight `{chk.label}` failed: {e}"
      | .ok res =>
          let cnt := (res.rows[0]?.bind (cellInt? · 0)).getD 0
          return .ok (if cnt > 0 then some (.inl cnt) else none)
    else if !allowRlsFallback then
      return .ok (some (.inr s!"skipped `{chk.label}` on RLS-protected table `{chk.table}` (connect as a BYPASSRLS role for lock-free full-table audit)"))
    else
      withPgTxConn url ssrfGuard (commit := false) fun cBegun => do
        match ← PgWire.execSimpleOnConn cBegun s!"ALTER TABLE {quoteRawIdent chk.table} DISABLE ROW LEVEL SECURITY" with
        | (.error _, cErr) =>
            return .ok (some (.inr s!"skipped `{chk.label}` (role lacks BYPASSRLS and table owner privilege on `{chk.table}`)"), cErr)
        | (.ok cDis, _) =>
            let (qRes, cAfter) ← PgWire.execOnConn cDis chk.sql #[]
            match qRes with
            | .error e => return .error (s!"pre-flight `{chk.label}` failed: {e}", cAfter)
            | .ok (res, cOk) =>
                let cnt := (res.rows[0]?.bind (cellInt? · 0)).getD 0
                return .ok (if cnt > 0 then some (.inl cnt) else none, cOk)
  let rec loop : List PreFlightCheck → PreFlightOutcome → ExceptT String IO PreFlightOutcome
    | [], out => return out
    | ck :: rest, out => do
        match ← ExceptT.mk (runOne ck) with
        | none => loop rest out
        | some (.inl cnt) => loop rest { out with failures := out.failures ++ [(ck, cnt)] }
        | some (.inr note) => loop rest { out with skipped := out.skipped ++ [note] }
  loop checks {}

/-! ### 4. Keyset-Batched Backfills & Transparent AEAD Re-Encryption -/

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

/-- Re-encrypt a single base64 AES-256-GCM cell from `oldAad` (trying current + `prevKeys`) to `newAad` under the current key. -/
def reencryptCell (encMeta : EncColMeta) (oldAad newAad : ByteArray) (v : SqlVal) : IO (Except String SqlVal) := do
  match v with
  | .null => return .ok .null
  | .text b64 =>
      let raw ← match Qed.Base64.decode b64 with
        | .ok bs => pure bs | .error e => return .error s!"encrypted column `{encMeta.colName}` invalid base64: {e}"
      let curKey ← match ← resolveEnvFallback encMeta.keyEnv encMeta.fallback? with
        | some k => pure k | none => return .error s!"missing encryption key `{encMeta.keyEnv}` for `{encMeta.colName}`"
      let pt ← match ← decryptTryKeys oldAad raw ((encMeta.keyEnv, encMeta.fallback?) :: encMeta.prevKeys) with
        | .ok p => pure p | .error e => return .error s!"failed decrypting `{encMeta.colName}`: {e}"
      match ← Prim.aeadEncrypt curKey.toUTF8 newAad pt with
      | .ok ct => return .ok (.text (Qed.Base64.encode ct))
      | .error e => return .error s!"failed re-encrypting `{encMeta.colName}`: {e}"
  | _ => return .error s!"encrypted column `{encMeta.colName}` expected TEXT or NULL"

private def mkKeysetGtClause (pkCols : List String) (startParamIdx : Nat) : String :=
  match pkCols with
  | [pk] => s!"{quoteRawIdent pk} > ${startParamIdx}"
  | pks =>
      let lhs := "(" ++ ", ".intercalate (pks.map quoteRawIdent) ++ ")"
      let rhs := "(" ++ ", ".intercalate ((List.range pks.length).map fun i => s!"${startParamIdx + i}") ++ ")"
      s!"{lhs} > {rhs}"

private def mkPkEqClause (pkCols : List String) (startParamIdx : Nat) : String :=
  " AND ".intercalate (pkCols.zipIdx.map fun (pk, i) => s!"{quoteRawIdent pk} = ${startParamIdx + i}")

private def withRlsBypassTx {α : Type} (url : String) (ssrfGuard hasBypass : Bool) (tbl : String)
    (disableUserTriggers : Bool := false) (act : PgWire.PgConn → IO (Except (String × PgWire.PgConn) (α × PgWire.PgConn))) :
    IO (Except String α) :=
  withPgTxConn url ssrfGuard (commit := true) fun cBegun => do
    let disStmts :=
      (if !hasBypass then [s!"ALTER TABLE {quoteRawIdent tbl} DISABLE ROW LEVEL SECURITY"] else []) ++
      (if disableUserTriggers then [s!"ALTER TABLE {quoteRawIdent tbl} DISABLE TRIGGER USER"] else [])
    let enStmts :=
      (if disableUserTriggers then [s!"ALTER TABLE {quoteRawIdent tbl} ENABLE TRIGGER USER"] else []) ++
      (if !hasBypass then [s!"ALTER TABLE {quoteRawIdent tbl} ENABLE ROW LEVEL SECURITY"] else [])
    let cReady ← if disStmts.isEmpty then pure cBegun else
      match ← PgWire.execSimpleOnConn cBegun ("; ".intercalate disStmts) with
      | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
    match ← act cReady with
    | .error err => return .error err
    | .ok (val, cMid) =>
        let cRestored ← if enStmts.isEmpty then pure cMid else
          match ← PgWire.execSimpleOnConn cMid ("; ".intercalate enStmts) with
          | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
        return .ok (val, cRestored)

/-- Re-encrypt all rows in `tbl.newCol` from AAD `tbl.oldCol` to `tbl.newCol` in PK keyset batches. -/
def reencryptRenamedColumn (url : String) (ssrfGuard hasBypass : Bool) (tbl : TableSchema)
    (oldCol newCol : String) (encMeta : EncColMeta) (batchSize : Nat := 1000) : IO (Except String Nat) := do
  let pkCols := tbl.effectivePk
  if pkCols.isEmpty then return .error s!"cannot re-encrypt `{tbl.name.raw}.{newCol}` without a primary key"
  let oldAad := s!"{tbl.name.raw}.{oldCol}".toUTF8
  let newAad := s!"{tbl.name.raw}.{newCol}".toUTF8
  let pkSelect := ", ".intercalate (pkCols.map quoteRawIdent)
  let orderSql := ", ".intercalate (pkCols.map fun c => s!"{quoteRawIdent c} ASC")
  let updSql := s!"UPDATE {tbl.name.quoteIdent} SET {quoteRawIdent newCol} = $1 WHERE {mkPkEqClause pkCols 2}"
  let lim := max 1 batchSize
  let rec batchLoop (cursor? : Option (Array SqlVal)) (total : Nat) : Nat → IO (Except String Nat)
    | 0 => return .error s!"re-encryption on `{tbl.name.raw}.{newCol}` exceeded safety batch limit"
    | fuel + 1 => do
        let selSql := match cursor? with
          | none => s!"SELECT {pkSelect}, {quoteRawIdent newCol} FROM {tbl.name.quoteIdent} ORDER BY {orderSql} LIMIT {lim}"
          | some _ => s!"SELECT {pkSelect}, {quoteRawIdent newCol} FROM {tbl.name.quoteIdent} WHERE {mkKeysetGtClause pkCols 1} ORDER BY {orderSql} LIMIT {lim}"
        let selPs := cursor?.getD #[]
        let batchRes ← withRlsBypassTx url ssrfGuard hasBypass tbl.name.raw (disableUserTriggers := true) fun c => do
          let (rRes, c1) ← PgWire.execOnConn c selSql selPs
          match rRes with
          | .error e => return .error (e, c1)
          | .ok (res, c2) =>
              if res.rows.isEmpty then return .ok ((0, none), c2)
              let rec updRows (cCur : PgWire.PgConn) (idx : Nat) : IO (Except (String × PgWire.PgConn) PgWire.PgConn) := do
                if h : idx < res.rows.size then
                  let row := res.rows[idx]
                  let pkVals := row.extract 0 pkCols.length
                  let cell := row.getD pkCols.length .null
                  match ← reencryptCell encMeta oldAad newAad cell with
                  | .error e => return .error (e, cCur)
                  | .ok newCell =>
                      let (uRes, cAfter) ← PgWire.execOnConn cCur updSql (#[newCell] ++ pkVals)
                      match uRes with
                      | .error e => return .error (e, cAfter)
                      | .ok (_, cNext) => updRows cNext (idx + 1)
                else return .ok cCur
              match ← updRows c2 0 with
              | .error err => return .error err
              | .ok cDone =>
                  let lastRow := res.rows[res.rows.size - 1]!
                  return .ok ((res.rows.size, some (lastRow.extract 0 pkCols.length)), cDone)
        match batchRes with
        | .error e => return .error e
        | .ok (0, _) => return .ok total
        | .ok (n, nextCur?) =>
            if n < lim then return .ok (total + n)
            else batchLoop nextCur? (total + n) fuel
  batchLoop none 0 100000

/-- Run a compiled `backfill` UPDATE in bounded PK keyset batches (no whole-table lock!). -/
def runBatchedBackfill (url : String) (ssrfGuard hasBypass : Bool) (tbl : TableSchema)
    (spec : BackfillSpec) (batchSize : Nat := 1000) : IO (Except String Nat) := do
  let pkCols := tbl.effectivePk
  let parts := spec.sql.splitOn " WHERE "
  match pkCols, parts with
  | _ :: _, headSql :: whereRest =>
      let predSql := if whereRest.isEmpty then "TRUE" else " WHERE ".intercalate whereRest
      let baseParams := spec.params.toArray
      let pkList := ", ".intercalate (pkCols.map quoteRawIdent)
      let orderSql := ", ".intercalate (pkCols.map fun c => s!"{quoteRawIdent c} ASC")
      let joinCond := " AND ".intercalate (pkCols.map fun c => s!"{tbl.name.quoteIdent}.{quoteRawIdent c} = _qed_b.{quoteRawIdent c}")
      let lim := max 1 batchSize
      let rec loop (cursor? : Option (Array SqlVal)) (total : Nat) : Nat → IO (Except String Nat)
        | 0 => return .error s!"batched backfill on `{tbl.name.raw}` exceeded safety batch limit"
        | fuel + 1 => do
            let (whereAll, ps) := match cursor? with
              | none => (predSql, baseParams)
              | some cur => (s!"({mkKeysetGtClause pkCols (baseParams.size + 1)}) AND ({predSql})", baseParams ++ cur)
            let batchSql :=
              s!"WITH _qed_b AS (SELECT {pkList} FROM {tbl.name.quoteIdent} WHERE {whereAll} ORDER BY {orderSql} LIMIT {lim} FOR UPDATE SKIP LOCKED), " ++
              s!"_qed_u AS ({headSql} FROM _qed_b WHERE {joinCond} RETURNING {pkCols.map (fun c => s!"{tbl.name.quoteIdent}.{quoteRawIdent c}") |> ", ".intercalate}) " ++
              s!"SELECT {pkList} FROM _qed_u ORDER BY {orderSql}"
            let stepRes ← withRlsBypassTx url ssrfGuard hasBypass tbl.name.raw (disableUserTriggers := tbl.rlsUpdateTrigger?.isSome) fun c => do
              let (qRes, cAfter) ← PgWire.execOnConn c batchSql ps
              match qRes with
              | .error e => return .error (e, cAfter)
              | .ok (res, cNext) =>
                  if res.rows.isEmpty then return .ok ((0, none), cNext)
                  else
                    let lastRow := res.rows[res.rows.size - 1]!
                    return .ok ((res.rows.size, some (lastRow.extract 0 pkCols.length)), cNext)
            match stepRes with
            | .error e => return .error e
            | .ok (0, _) => return .ok total
            | .ok (n, nextCur?) =>
                if n < lim then return .ok (total + n)
                else loop nextCur? (total + n) fuel
      loop none 0 100000
  | _, _ =>
      -- Fallback when table has no PK
      let res ← withRlsBypassTx url ssrfGuard hasBypass tbl.name.raw (disableUserTriggers := tbl.rlsUpdateTrigger?.isSome) fun c => do
        let (qRes, cAfter) ← PgWire.execOnConn c spec.sql spec.params.toArray
        match qRes with | .error e => return .error (e, cAfter) | .ok (r, cNext) => return .ok (r.affected, cNext)
      return res

/-! ### 5. Execute Migration Plan (`online` / `atomic` / `--file`) -/

structure ExecOpts where
  mode             : MigrationMode := .online
  lockTimeoutMs    : Nat := 5000
  stmtTimeoutMs    : Nat := 0
  batchSize        : Nat := 1000
  retries          : Nat := 3
  allowDestructive : Bool := false
  ssrfGuard        : Bool := false
  log              : String → IO Unit := fun _ => pure ()

/-- Execute a computed `MigrationPlan` under an advisory lock with pre-flight checks and `_qed_migrations` tracking. -/
def executeMigrationPlan (url : String) (target : DbSchemaSnap) (plan : MigrationPlan)
    (opts : ExecOpts := {}) : IO (Except String Nat) := do
  if plan.isEmpty then return .ok 0
  if plan.hasDestructive && !opts.allowDestructive then
    return .error "migration plan includes destructive operations (DROP TABLE / DROP COLUMN / DROP INDEX); pass `--allow-destructive` to apply"
  if plan.hasPkRewrite then
    return .error "primary key changes cannot be applied automatically in-place; use `--emit-sql` to review/customize or `--from`/`--to` to migrate into a new DB"
  withMigrationLock url opts.ssrfGuard s!"qed_migrate:{target.name}" do
    let live ← match ← introspectPgCatalog url opts.ssrfGuard (some target.name) with
      | .ok c => pure c | .error e => return .error e
    let pre ← match ← runPreFlightChecks url opts.ssrfGuard live plan.preFlightChecks (allowRlsFallback := true) with
      | .ok p => pure p | .error e => return .error e
    if !pre.failures.isEmpty then
      let lines := pre.failures.map fun (ck, cnt) => s!"  - {ck.label}: {cnt} violating row(s)"
      return .error ("pre-flight data checks failed (no schema changes applied):\n" ++ "\n".intercalate lines)
    pre.skipped.forM fun note => opts.log s!"  ! {note}"
    let hasBypass ← match ← probeRoleBypassRls url opts.ssrfGuard with | .ok b => pure b | .error _ => pure false
    let sqlText := plan.renderSql opts.mode opts.lockTimeoutMs opts.stmtTimeoutMs
    let ledgerId ← match ← ledgerBegin url opts.ssrfGuard target.name plan.targetHash opts.mode.toString sqlText with
      | .ok id => pure id | .error e => return .error e
    let runOneEncRename (tn oc nc : String) : IO (Except String Unit) := do
      let some tbl := target.tables.find? (·.name.raw == tn) | return .error s!"missing table `{tn}` for AEAD re-encryption"
      let some encMeta := ((target.encCols.lookup tn).getD []).find? (·.colName == nc) | return .error s!"missing encryption metadata for `{tn}.{nc}`"
      opts.log s!"  ▸ re-encrypting AEAD `{tn}.{oc}` -> `{tn}.{nc}`"
      match ← reencryptRenamedColumn url opts.ssrfGuard hasBypass tbl oc nc encMeta opts.batchSize with
      | .error e => return .error e
      | .ok rows => opts.log s!"    re-encrypted {rows} row(s)"; return .ok ()
    let runBody : IO (Except String Nat) := match opts.mode with
      | .atomic => do
          let txRes ← withPgTxConn url opts.ssrfGuard (commit := true) fun cBegun => do
            let preSet :=
              (if opts.lockTimeoutMs > 0 then [s!"SET LOCAL lock_timeout = '{opts.lockTimeoutMs}ms'"] else []) ++
              (if opts.stmtTimeoutMs > 0 then [s!"SET LOCAL statement_timeout = '{opts.stmtTimeoutMs}ms'"] else [])
            let c0 ← if preSet.isEmpty then pure cBegun else
              match ← PgWire.execSimpleOnConn cBegun ("; ".intercalate preSet) with
              | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
            let rec runOpsAtomic (cCur : PgWire.PgConn) (cnt : Nat) : List SchemaOp → IO (Except (String × PgWire.PgConn) (Nat × PgWire.PgConn))
              | [] => return .ok (cnt, cCur)
              | op :: rest => do
                  opts.log s!"  ▸ {op.summary}"
                  match op with
                  | .runBackfill bf =>
                      let disSql := s!"ALTER TABLE {quoteRawIdent bf.table} DISABLE ROW LEVEL SECURITY; ALTER TABLE {quoteRawIdent bf.table} DISABLE TRIGGER USER"
                      let enSql := s!"ALTER TABLE {quoteRawIdent bf.table} ENABLE TRIGGER USER; ALTER TABLE {quoteRawIdent bf.table} ENABLE ROW LEVEL SECURITY"
                      let cD ← if hasBypass then pure cCur else
                        match ← PgWire.execSimpleOnConn cCur disSql with | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
                      let (qRes, cAfterQ) ← PgWire.execOnConn cD bf.sql bf.params.toArray
                      match qRes with
                      | .error e => return .error (s!"backfill `{bf.table}` failed: {e}", cAfterQ)
                      | .ok (_, cAfter) =>
                          let cE ← if hasBypass then pure cAfter else
                            match ← PgWire.execSimpleOnConn cAfter enSql with | (.ok c, _) => pure c | (.error e, cErr) => return .error (e, cErr)
                          runOpsAtomic cE (cnt + 1) rest
                  | _ =>
                      let rec runSteps (cS : PgWire.PgConn) : List SqlExecStep → IO (Except (String × PgWire.PgConn) PgWire.PgConn)
                        | [] => return .ok cS
                        | st :: sts => do
                            match ← PgWire.execSimpleOnConn cS st.sql with
                            | (.ok cN, _) => runSteps cN sts
                            | (.error e, cErr) => return .error (s!"{st.label}: {e}", cErr)
                      match ← runSteps cCur (op.toSqlSteps .atomic) with
                      | .error err => return .error err
                      | .ok cNext => runOpsAtomic cNext (cnt + 1) rest
            runOpsAtomic c0 0 plan.ops
          match txRes with
          | .error e => return .error e
          | .ok n =>
              let encRenames := plan.ops.filterMap fun | .renameColumn t o n true => some (t, o, n) | _ => none
              let rec runEncList : List (String × String × String) → IO (Except String Unit)
                | [] => return .ok ()
                | (tn, oc, nc) :: rs => do
                    match ← runOneEncRename tn oc nc with | .error e => return .error e | .ok () => runEncList rs
              match ← runEncList encRenames with | .error e => return .error e | .ok () => return .ok n
      | .online => do
          let rec runOnlineSteps : List SqlExecStep → IO (Except String Unit)
            | [] => return .ok ()
            | st :: sts => do
                match ← execStepWithRetry url opts.ssrfGuard st opts.lockTimeoutMs opts.stmtTimeoutMs 0 opts.retries with
                | .error e => return .error s!"{st.label}: {e}"
                | .ok () => runOnlineSteps sts
          let rec runOpsOnline (cnt : Nat) : List SchemaOp → IO (Except String Nat)
            | [] => return .ok cnt
            | op :: rest => do
                opts.log s!"  ▸ {op.summary}"
                match op with
                | .runBackfill bf =>
                    let some tbl := target.tables.find? (·.name.raw == bf.table) | return .error s!"unknown backfill table `{bf.table}`"
                    match ← runBatchedBackfill url opts.ssrfGuard hasBypass tbl bf opts.batchSize with
                    | .error e => return .error s!"backfill `{bf.table}` failed: {e}"
                    | .ok rows => opts.log s!"    backfilled {rows} row(s)"; runOpsOnline (cnt + 1) rest
                | .renameColumn tn oc nc true =>
                    match ← runOnlineSteps (op.toSqlSteps .online) with
                    | .error e => return .error e
                    | .ok () =>
                        match ← runOneEncRename tn oc nc with
                        | .error e => return .error e
                        | .ok () => runOpsOnline (cnt + 1) rest
                | _ =>
                    match ← runOnlineSteps (op.toSqlSteps .online) with
                    | .error e => return .error e
                    | .ok () => runOpsOnline (cnt + 1) rest
          runOpsOnline 0 plan.ops
    match ← runBody with
    | .ok n => ledgerFinish url opts.ssrfGuard ledgerId none; return .ok n
    | .error e => ledgerFinish url opts.ssrfGuard ledgerId (some e); return .error e

/-- Execute a user-edited SQL migration file under the advisory lock and record it in `_qed_migrations`. -/
def executeSqlFile (url : String) (dbName schemaHash sqlText : String) (opts : ExecOpts := {}) : IO (Except String Unit) := do
  withMigrationLock url opts.ssrfGuard s!"qed_migrate:{dbName}" do
    let ledgerId ← match ← ledgerBegin url opts.ssrfGuard dbName schemaHash "custom-file" sqlText with
      | .ok id => pure id | .error e => return .error e
    let st : SqlExecStep := { label := "custom SQL file", sql := sqlText, outsideTx := true, useLockTo := false }
    match ← execSqlOnce url opts.ssrfGuard st opts.lockTimeoutMs opts.stmtTimeoutMs with
    | .ok () => ledgerFinish url opts.ssrfGuard ledgerId none; return .ok ()
    | .error e => ledgerFinish url opts.ssrfGuard ledgerId (some e); return .error e

/-! ### 6. Resumable, FK-Ordered `--from` -> `--to` New-DB Copy Engine -/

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

private def parseCopyDefault (c : ColumnSchema) : SqlVal :=
  if c.nullable then .null
  else match c.colType with
    | .text => .text "" | .int => .int 0 | .bool => .bool false | .bytes => .bytes ByteArray.empty
    | .float => SqlVal.ofFloat 0.0 | .timestamptz => .text "1970-01-01T00:00:00Z"
    | .uuid => .text "00000000-0000-0000-0000-000000000000" | .jsonb => .text "{}"
    | .array _ => .text "{}" | .vector _ => .null

private def mkBulkInsertSql (tbl : SqlIdent) (cols : List ColumnSchema) (rowCount : Nat) (pkCols : List String) : String :=
  let colNames := ", ".intercalate (cols.map (·.name.quoteIdent))
  let nCols := cols.length
  let mkRow (rIdx : Nat) : String :=
    let base := rIdx * nCols
    "(" ++ ", ".intercalate (cols.zipIdx.map fun (c, cIdx) => s!"CAST(${base + cIdx + 1} AS {c.colType.render})") ++ ")"
  let values := ", ".intercalate ((List.range rowCount).map mkRow)
  let conflict := if pkCols.isEmpty then "" else s!" ON CONFLICT ({", ".intercalate (pkCols.map quoteRawIdent)}) DO NOTHING"
  s!"INSERT INTO {tbl.quoteIdent} ({colNames}) VALUES {values}{conflict}"

private def readSourceBatch (fromUrl : String) (ssrfGuard hasBypass hasRls : Bool) (tblName sql : String) (params : Array SqlVal) :
    IO (Except String DbResult) := do
  if !hasRls || hasBypass then
    PgWire.execParameterized fromUrl sql params ssrfGuard (isReadOnly := true)
  else
    withPgTxConn fromUrl ssrfGuard (commit := false) fun cBegun => do
      match ← PgWire.execSimpleOnConn cBegun s!"ALTER TABLE {quoteRawIdent tblName} DISABLE ROW LEVEL SECURITY" with
      | (.error e, cErr) =>
          return .error (s!"source table `{tblName}` has FORCE ROW LEVEL SECURITY and role lacks BYPASSRLS and owner privilege ({e})", cErr)
      | (.ok cDis, _) =>
          let (qRes, cAfter) ← PgWire.execOnConn cDis sql params
          match qRes with
          | .error e => return .error (e, cAfter)
          | .ok (res, cOk) => return .ok (res, cOk)

private def countTableRows (url : String) (ssrfGuard hasBypass hasRls : Bool) (tblName : String) : IO (Except String Int) := do
  match ← readSourceBatch url ssrfGuard hasBypass hasRls tblName s!"SELECT COUNT(*) FROM {quoteRawIdent tblName}" #[] with
  | .error e => return .error e
  | .ok res => return .ok ((res.rows[0]?.bind (cellInt? · 0)).getD 0)

private def copyAuthUsersIfPresent (fromUrl toUrl : String) (ssrfGuard : Bool) (log : String → IO Unit) : IO (Except String Nat) := ExceptT.run do
  let chk ← ExceptT.mk (PgWire.execParameterized fromUrl
    "SELECT 1 FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relname = '_qed_auth_users'"
    #[] ssrfGuard (isReadOnly := true))
  if chk.rows.isEmpty then return 0
  liftE (PgWire.execDdl toUrl "CREATE TABLE IF NOT EXISTS \"_qed_auth_users\" (\"sub\" TEXT PRIMARY KEY, \"created_at\" BIGINT NOT NULL)" ssrfGuard)
  let rows ← ExceptT.mk (PgWire.execParameterized fromUrl "SELECT \"sub\", \"created_at\" FROM \"_qed_auth_users\"" #[] ssrfGuard (isReadOnly := true))
  let rec insLoop : List DbRow → Nat → ExceptT String IO Nat
    | [], n => return n
    | r :: rs, n => do
        match r[0]?, r[1]? with
        | some s, some ts =>
            discard <| ExceptT.mk (PgWire.execParameterized toUrl
              "INSERT INTO \"_qed_auth_users\" (\"sub\", \"created_at\") VALUES ($1, $2) ON CONFLICT (\"sub\") DO NOTHING"
              #[s, ts] ssrfGuard)
            insLoop rs (n + 1)
        | _, _ => insLoop rs n
  let copied ← insLoop rows.rows.toList 0
  log s!"  ▸ copied {copied} row(s) of `_qed_auth_users`"
  return copied

structure CopyReport where
  skipped       : Bool := false
  tablesCopied  : Nat := 0
  rowsCopied    : Nat := 0
  authUsersCopy : Nat := 0
deriving Inhabited

/-- Copy and transform all tables from `fromUrl` to a new target DB `toUrl` in FK topological order,
    with keyset pagination, resumable checkpoints, transparent AEAD re-encryption, post-load
    index/FK/CHECK/RLS hardening, and row-count parity verification. -/
def copyDatabase (fromUrl toUrl : String) (target : DbSchemaSnap) (renames : List RenameSpec := [])
    (opts : ExecOpts := {}) (force : Bool := false) : IO (Except String CopyReport) := do
  let targetHash := target.schemaHash
  withMigrationLock toUrl opts.ssrfGuard s!"qed_migrate_copy:{target.name}" do
    let fromLive ← match ← introspectPgCatalog fromUrl opts.ssrfGuard (some target.name) with
      | .ok c => pure c | .error e => return .error s!"failed introspecting source DB: {e}"
    let toLive ← match ← introspectPgCatalog toUrl opts.ssrfGuard (some target.name) with
      | .ok c => pure c | .error e => return .error s!"failed introspecting target DB: {e}"
    let toPlan := planMigration toLive target []
    if !force && toLive.appliedHash? == some targetHash && toPlan.isEmpty then
      opts.log s!"  ✓ target DB `{target.name}` already matches schema hash {targetHash}; skipping copy"
      return .ok { skipped := true }
    let fromBypass ← match ← probeRoleBypassRls fromUrl opts.ssrfGuard with | .ok b => pure b | .error _ => pure false
    let toBypass ← match ← probeRoleBypassRls toUrl opts.ssrfGuard with | .ok b => pure b | .error _ => pure false
    let ledgerId ← match ← ledgerBegin toUrl opts.ssrfGuard target.name targetHash "copy-to-new-db" s!"-- copy {target.name} ({target.tables.length} tables)" with
      | .ok id => pure id | .error e => return .error e
    let runCopy : IO (Except String CopyReport) := ExceptT.run do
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
      -- 2. Copy _qed_auth_users if present
      let authCopied ← ExceptT.mk (copyAuthUsersIfPresent fromUrl toUrl opts.ssrfGuard opts.log)
      -- 3. Stream each table in FK topological order with resumable PK keyset cursor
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
        -- Map each target column to either `some (srcColName, needsReencMeta?)` or `none` (default value)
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
        -- Verify every required non-defaultable target column has a source column
        colSources.forM fun (c, src?) => do
          if src?.isNone && !c.nullable && c.safeDefaultSql.isNone then
            throw s!"cannot copy table `{t.name.raw}`: target column `{c.name.raw}` is NOT NULL with no source column and no safe default (pass `--rename {t.name.raw}.<old>={c.name.raw}` if renamed)"
        let srcPkCols := if !srcTbl.primaryKey.isEmpty then srcTbl.primaryKey else []
        let srcReadCols := (srcPkCols ++ colSources.filterMap fun (_, s?) => s?.map Prod.fst).eraseDups
        let srcColIdx (nm : String) : Nat := (srcReadCols.findIdx? (· == nm)).getD 0
        let srcHasRls := srcTbl.rlsEnabled || srcTbl.rlsForced
        let tgtPkCols := t.effectivePk
        let initCur? : Option (Array SqlVal) :=
          if force then none
          else stRes.rows[0]?.bind (cellStr? · 0) |>.bind fun raw =>
            match Json.parse raw >>= (fromJson (α := Array SqlVal)) with | .ok a => if a.size == srcPkCols.length && !a.isEmpty then some a else none | .error _ => none
        let initRows : Nat := if force then 0 else ((stRes.rows[0]?.bind (cellInt? · 1)).getD 0).toNat
        let selColsSql := ", ".intercalate (srcReadCols.map quoteRawIdent)
        let orderSql := if srcPkCols.isEmpty then "ctid ASC" else ", ".intercalate (srcPkCols.map fun c => s!"{quoteRawIdent c} ASC")
        let rec copyBatches (cur? : Option (Array SqlVal)) (offsetFallback : Nat) (copied : Nat) : Nat → ExceptT String IO Nat
          | 0 => throw s!"copy of table `{t.name.raw}` exceeded safety batch limit"
          | fuel + 1 => do
              let (selSql, selPs) :=
                if !srcPkCols.isEmpty then
                  match cur? with
                  | none => (s!"SELECT {selColsSql} FROM {t.name.quoteIdent} ORDER BY {orderSql} LIMIT {lim}", #[])
                  | some cVals => (s!"SELECT {selColsSql} FROM {t.name.quoteIdent} WHERE {mkKeysetGtClause srcPkCols 1} ORDER BY {orderSql} LIMIT {lim}", cVals)
                else
                  (s!"SELECT {selColsSql} FROM {t.name.quoteIdent} ORDER BY ctid ASC LIMIT {lim} OFFSET {offsetFallback}", #[])
              let srcRes ← ExceptT.mk (readSourceBatch fromUrl opts.ssrfGuard fromBypass srcHasRls t.name.raw selSql selPs)
              if srcRes.rows.isEmpty then
                discard <| ExceptT.mk (PgWire.execParameterized toUrl
                  "INSERT INTO \"_qed_migration_state\" (\"db_name\", \"table_name\", \"rows_copied\", \"completed\") VALUES ($1, $2, $3, TRUE) ON CONFLICT (\"db_name\", \"table_name\") DO UPDATE SET \"rows_copied\" = EXCLUDED.\"rows_copied\", \"completed\" = TRUE"
                  #[.text target.name, .text t.name.raw, .int (Int.ofNat copied)] opts.ssrfGuard)
                return copied
              -- Transform rows (renames, defaults, AEAD re-encryption)
              let mutFlat : ExceptT String IO (Array SqlVal) :=
                srcRes.rows.foldlM (init := #[]) fun acc row => do
                  colSources.foldlM (init := acc) fun a (col, src?) => do
                    match src? with
                    | none => return a.push (parseCopyDefault col)
                    | some (sn, none) => return a.push (row.getD (srcColIdx sn) .null)
                    | some (sn, some em) =>
                        let rawVal := row.getD (srcColIdx sn) .null
                        let encVal ← ExceptT.mk (reencryptCell em s!"{t.name.raw}.{sn}".toUTF8 s!"{t.name.raw}.{col.name.raw}".toUTF8 rawVal)
                        return a.push encVal
              let flatParams ← mutFlat
              let chunkCap := max 1 (30000 / max 1 t.columns.length)
              let nRows := srcRes.rows.size
              let nCols := t.columns.length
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
              let nextCur? := if srcPkCols.isEmpty then none else
                let lastRow := srcRes.rows[nRows - 1]!
                some (srcPkCols.toArray.map fun pk => lastRow.getD (srcColIdx pk) .null)
              let curJson := match nextCur? with | some c => SqlVal.text (toJson c).render | none => SqlVal.null
              let done := nRows < lim
              discard <| ExceptT.mk (PgWire.execParameterized toUrl
                "INSERT INTO \"_qed_migration_state\" (\"db_name\", \"table_name\", \"last_cursor\", \"rows_copied\", \"completed\") VALUES ($1, $2, $3, $4, $5) ON CONFLICT (\"db_name\", \"table_name\") DO UPDATE SET \"last_cursor\" = EXCLUDED.\"last_cursor\", \"rows_copied\" = EXCLUDED.\"rows_copied\", \"completed\" = EXCLUDED.\"completed\""
                #[.text target.name, .text t.name.raw, curJson, .int (Int.ofNat nextCopied), .bool done] opts.ssrfGuard)
              if done then return nextCopied
              else copyBatches nextCur? (offsetFallback + nRows) nextCopied fuel
        let totalRows ← copyBatches initCur? initRows initRows 100000
        opts.log s!"  ▸ copied table `{t.name.raw}`: {totalRows} row(s)"
        return totalRows
      let (tblsDone, totalRows) ← orderedTables.foldlM (init := (0, 0)) fun (tc, rc) t => do
        let n ← copyOneTable t
        return (tc + 1, rc + n)
      -- 4. Run target backfills on new DB
      target.backfills.forM fun bf => do
        if let some tbl := target.tables.find? (·.name.raw == bf.table) then
          let n ← ExceptT.mk (runBatchedBackfill toUrl opts.ssrfGuard toBypass tbl bf opts.batchSize)
          opts.log s!"  ▸ backfill `{bf.table}` on target: {n} row(s)"
      -- 5. Build indexes, UNIQUE constraints, FKs, column CHECKs, table CHECKs (VALIDATED), RLS & triggers on target
      orderedTables.forM fun t => do
        t.columns.forM fun col => do
          if col.isUnique && !col.isPrimaryKey then
            ((SchemaOp.addUnique t.name.raw col.name.raw).toSqlSteps .atomic).forM fun st =>
              liftE (PgWire.execDdl toUrl st.sql opts.ssrfGuard)
          if let some chk := col.checkSql? then
            let cn := s!"qed_colchk_{t.name.raw}_{col.name.raw}"
            let sql := s!"DO $qed_cc$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_constraint WHERE conname = '{cn}' AND conrelid = '{t.name.quoteIdent}'::regclass) THEN ALTER TABLE {t.name.quoteIdent} ADD CONSTRAINT \"{cn}\" CHECK ({chk}); END IF; END $qed_cc$"
            liftE (PgWire.execDdl toUrl sql opts.ssrfGuard)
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
      let rlsDdl := renderDatabaseRlsDdl target.tables
      if !rlsDdl.isEmpty then liftE (PgWire.execDdl toUrl rlsDdl opts.ssrfGuard)
      -- 6. Verify row-count parity between source and target
      orderedTables.forM fun t => do
        if let some srcTbl := fromLive.tables.find? (·.name == t.name.raw) then
          let srcCnt ← ExceptT.mk (countTableRows fromUrl opts.ssrfGuard fromBypass (srcTbl.rlsEnabled || srcTbl.rlsForced) t.name.raw)
          let tgtCnt ← ExceptT.mk (countTableRows toUrl opts.ssrfGuard toBypass t.hasAnyRls t.name.raw)
          if srcCnt != tgtCnt then
            throw s!"row count parity mismatch on `{t.name.raw}`: source has {srcCnt}, target has {tgtCnt}"
      opts.log s!"  ✓ verified row-count parity across {tblsDone} table(s)"
      return { skipped := false, tablesCopied := tblsDone, rowsCopied := totalRows, authUsersCopy := authCopied }
    match ← runCopy with
    | .ok rep => ledgerFinish toUrl opts.ssrfGuard ledgerId none; return .ok rep
    | .error e => ledgerFinish toUrl opts.ssrfGuard ledgerId (some e); return .error e

/-- Drop all declared user tables (plus migration ledger) on a local dev database.
    Caller MUST verify target environment is strictly `dev` before invoking. -/
def resetDevDatabase (url : String) (ssrfGuard : Bool) (target : DbSchemaSnap) : IO (Except String Unit) := ExceptT.run do
  let drops := (target.tables.map fun t => s!"DROP TABLE IF EXISTS {t.name.quoteIdent} CASCADE") ++
    ["DROP TABLE IF EXISTS \"_qed_migrations\" CASCADE",
     "DROP TABLE IF EXISTS \"_qed_migration_state\" CASCADE",
     "DROP TABLE IF EXISTS \"_qed_auth_users\" CASCADE"]
  liftE (PgWire.execDdl url (";\n".intercalate drops ++ ";\n") ssrfGuard)

end Qed.Server.Db.MigrateExec
