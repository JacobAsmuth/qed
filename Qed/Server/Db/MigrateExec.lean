module
prelude
public import Qed.Prelude
public import Qed.Base64
public import Qed.Server.Db.Migrate
public import Qed.Server.Db.PgWire

public section

/-! ## PostgreSQL Migration Executor, Deep Catalog Introspection & Resumable DB Copy (`Qed.Server.Db.MigrateExec`) -/

namespace Qed.Server.Db.MigrateExec

open Qed Qed.Server Qed.Server.Db Qed.Server.Db.Migrate

/-! ### 1. Catalog Helpers & Connection Utilities -/

open Qed.Server.Net (liftE liftP liftIO)
private abbrev EM := ExceptT String IO
abbrev TxM := ExceptT String (StateT PgWire.PgConn IO)
private def mapErrE {α : Type} (pfx : String) (x : IO (Except String α)) : EM α := ExceptT.mk ((·.mapError fun e => s!"{pfx}: {e}") <$> x)

private def cellStr? (r : DbRow) (i : Nat) : Option String := match r[i]? with | some (.text s) => some s | _ => none
private def cellBool (r : DbRow) (i : Nat) : Bool := match r[i]? with | some (.bool b) => b | some (.text "t") | some (.text "true") => true | _ => false
private def cellInt? (r : DbRow) (i : Nat) : Option Int := match r[i]? with | some (.int n) => some n | some (.text s) => s.toInt? | _ => none
private def parseOnDeleteCode : String → OnDeleteAction | "c" => .cascade | "n" => .setNull | "r" => .restrict | _ => .noAction
private def parseJsonStrList (s : String) : List String := (Json.parse s >>= (fromJson (α := List String))).toOption.getD []
private def isRetryableLockErr (msg : String) : Bool := msg.contains "[55P03]" || msg.contains "[40P01]" || msg.contains "lock timeout" || msg.contains "deadlock detected"
private def hasAuthUsersSql : String := "SELECT 1 FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relname = '_qed_auth_users'"

def isLoopbackPgUrl (url : String) : Bool :=
  match PgWire.parsePgUrl url with | .ok p => PgWire.isLoopbackHost p.host | .error _ => false

def ensureLocalPgvectorIfNeeded (url : String) (exts : List String) : IO (Except String Unit) :=
  if exts.contains "vector" && isLoopbackPgUrl url then PgWire.LocalPg.ensurePgvectorInstalled else pure (.ok ())

private def clearPoolForUrl (url : String) (ssrfGuard : Bool) : IO Unit := do
  if let .ok cfg := PgWire.parsePgUrl url then PgWire.clearPoolKey ({ cfg with ssrfGuard }).poolKey

private def acquirePgUrl (url : String) (ssrfGuard : Bool) (errPfx : String := "") : EM PgWire.PgConn := do
  let pgCfg ← liftP (PgWire.parsePgUrl url)
  let acq := PgWire.acquireConn { pgCfg with ssrfGuard }
  let (conn, _) ← if errPfx.isEmpty then liftE acq else mapErrE errPfx acq
  return conn

private def rollbackAndRelease (c : PgWire.PgConn) (markBad : Bool := false) : IO Unit := do
  if c.healthy && (!markBad || c.txStatus != 0x49) then
    let (_, cRb) ← PgWire.execSimpleOnConn c "ROLLBACK"
    PgWire.releaseConn (if markBad then { cRb with healthy := false } else cRb)
  else PgWire.releaseConn (if markBad then { c with healthy := false } else c)

@[noinline] def txSimple (sql : String) (errPfx : String := "") : TxM Unit := do
  let (res, c') ← PgWire.execSimpleOnConn (← get) sql; set c'
  match res with | .ok cOk => set cOk | .error e => throw (if errPfx.isEmpty then e else s!"{errPfx}: {e}")

@[noinline] def txQuery (sql : String) (ps : Array SqlVal := #[]) (errPfx : String := "") : TxM DbResult := do
  let (res, c') ← PgWire.execOnConn (← get) sql ps; set c'
  match res with | .ok (r, cOk) => set cOk; return r | .error e => throw (if errPfx.isEmpty then e else s!"{errPfx}: {e}")

@[noinline, nospecialize] def withPgTxConn {α : Type} (url : String) (ssrfGuard : Bool) (commit : Bool := true)
    (act : TxM α) (readOnly : Bool := false) : IO (Except String α) := ExceptT.run do
  let conn ← acquirePgUrl url ssrfGuard
  let cBegun ← match ← liftIO (PgWire.execSimpleOnConn conn (if readOnly then "BEGIN READ ONLY" else "BEGIN")) with
    | (.ok c, _) => pure c | (.error e, c1) => liftIO (PgWire.releaseConn { c1 with healthy := false }); throw e
  match ← liftIO (act.run.run cBegun) with
  | (.error e, cErr) => liftIO (rollbackAndRelease cErr); throw e
  | (.ok val, cDone) =>
      if !commit then liftIO (rollbackAndRelease cDone); return val
      match ← liftIO (PgWire.execSimpleOnConnTag cDone "COMMIT") with
      | (.ok (tag, cFin), _) => liftIO (PgWire.releaseConn cFin); if !tag.isEmpty && tag != "COMMIT" then throw s!"COMMIT rolled back ({tag})" else return val
      | (.error e, cErr) => liftIO (PgWire.releaseConn { cErr with healthy := false }); throw e

private def setLocalTimeouts (lockTimeoutMs stmtTimeoutMs : Nat) : TxM Unit := do
  let stmts := (if lockTimeoutMs > 0 then [s!"SET LOCAL lock_timeout = '{lockTimeoutMs}ms'"] else []) ++
    (if stmtTimeoutMs > 0 then [s!"SET LOCAL statement_timeout = '{stmtTimeoutMs}ms'"] else [])
  if !stmts.isEmpty then txSimple ("; ".intercalate stmts)

def probeRoleBypassRls (url : String) (ssrfGuard : Bool := false) : IO (Except String Bool) :=
  (·.map fun res => res.rows[0]?.map (cellBool · 0) |>.getD false) <$>
    PgWire.execParameterized url "SELECT COALESCE(rolsuper OR rolbypassrls, false) FROM pg_roles WHERE rolname = current_user" #[] ssrfGuard (isReadOnly := true)

private def parseIdentityArgTypes? (argSig : String) : Option (List SqlColType) :=
  let t := argSig.trimAscii.toString
  if t.isEmpty then some []
  else (t.splitOn ",").mapM fun seg =>
    let s := seg.trimAscii.toString
    (parsePgType s).orElse fun _ => match s.splitOn " " with | _ :: rest => parsePgType (" ".intercalate rest).trimAscii.toString | _ => none

private def isSearchPathPinned (proconfigRaw : String) : Bool :=
  (proconfigRaw.splitOn "\n").any fun line =>
    let norm := (line.trimAscii.toString.replace "\"" "").replace " " ""
    norm == "search_path=pg_catalog,public,pg_temp"

private def isSecurityBarrierSet (reloptsRaw : String) : Bool :=
  (reloptsRaw.splitOn "\n").any fun line =>
    let norm := ((line.trimAscii.toString.replace "\"" "").replace " " "").toLower
    norm == "security_barrier=true" || norm == "security_barrier=on" || norm == "security_barrier=1"

/-- Fail closed if the two-role migrator and runtime PostgreSQL roles are not cleanly separated
    (distinct roles, runtime role is not a member of migrator role, and runtime role has neither
    `SUPERUSER` nor `BYPASSRLS`). -/
def verifyTwoRoleSeparation (migUrl : String) (ssrfGuard : Bool) (runtimeRole : String) : IO (Except String Unit) := ExceptT.run do
  unless isSafeSqlIdent runtimeRole do throw s!"invalid PostgreSQL runtime role identifier `{runtimeRole}`"
  let res ← liftE (PgWire.execParameterized migUrl
    "SELECT current_user::text, EXISTS (SELECT 1 FROM pg_roles WHERE rolname = $1), COALESCE((SELECT rolsuper OR rolbypassrls FROM pg_roles WHERE rolname = $1), false), COALESCE((SELECT pg_has_role($1, current_user, 'MEMBER') FROM pg_roles WHERE rolname = $1), false)"
    #[.text runtimeRole] ssrfGuard (isReadOnly := true))
  let some row := res.rows[0]? | throw "failed to inspect PostgreSQL roles for two-role separation"
  let migUser := (cellStr? row 0).getD ""
  let roleExists := cellBool row 1
  let runtimeBypass := cellBool row 2
  let runtimeIsMember := cellBool row 3
  if !roleExists then throw s!"two-role RLS error: runtime PostgreSQL role `{runtimeRole}` does not exist"
  if migUser == runtimeRole then
    throw s!"security violation: two-role `migrationUrl` and runtime `url` connect as the same PostgreSQL role `{runtimeRole}` (which would bypass RLS without FORCE ROW LEVEL SECURITY)"
  if runtimeIsMember then
    throw s!"security violation: runtime role `{runtimeRole}` is a member of migrator/owner role `{migUser}` (which would bypass RLS without FORCE ROW LEVEL SECURITY)"
  if runtimeBypass then
    throw s!"security violation: runtime role `{runtimeRole}` has SUPERUSER or BYPASSRLS (which bypasses PostgreSQL RLS)"

/-- Grant minimum required runtime privileges (`USAGE` on schema, CRUD on tables, `EXECUTE` on
    `SECURITY DEFINER` helpers, and read access on `_qed_migrations` / CRUD on `_qed_auth_users`). -/
def grantTwoRoleRuntimePrivileges (migUrl : String) (ssrfGuard : Bool) (runtimeRole : String)
    (tables : List TableSchema) (rlsFns : List RlsFnSchema) (skipVerify : Bool := false) : IO (Except String Unit) := ExceptT.run do
  if !skipVerify then liftE (verifyTwoRoleSeparation migUrl ssrfGuard runtimeRole)
  let metaRes ← liftE (PgWire.execParameterized migUrl
    "SELECT current_schema()::text, EXISTS (SELECT 1 FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relname = '_qed_migrations'), EXISTS (SELECT 1 FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relname = '_qed_auth_users')"
    #[] ssrfGuard (isReadOnly := true))
  let curSchema := (metaRes.rows[0]?.bind (cellStr? · 0)).getD "public"
  let hasMigTbl := metaRes.rows[0]?.map (cellBool · 1) |>.getD false
  let hasAuthTbl := metaRes.rows[0]?.map (cellBool · 2) |>.getD false
  let qRole := quotePgIdent runtimeRole
  let narrowGrants : List String := tables.flatMap fun t => t.rlsNarrows.map fun n =>
    if n.isView then s!"GRANT SELECT ON TABLE \"public\".{n.sqlName.quoteIdent} TO {qRole}"
    else s!"GRANT EXECUTE ON FUNCTION \"public\".{n.sqlName.quoteIdent}({n.paramSig}) TO {qRole}"
  let stmts : List String :=
    (if isSafeSqlIdent curSchema then [s!"GRANT USAGE ON SCHEMA {quotePgIdent curSchema} TO {qRole}"] else []) ++
    (tables.map fun t => s!"GRANT SELECT, INSERT, UPDATE, DELETE ON TABLE {t.name.quoteIdent} TO {qRole}") ++
    (rlsFns.map fun fn => s!"GRANT EXECUTE ON FUNCTION \"public\".{quotePgIdent fn.sqlName}({fn.paramSig}) TO {qRole}") ++
    narrowGrants ++
    (if hasMigTbl then [s!"GRANT SELECT ON TABLE \"_qed_migrations\" TO {qRole}"] else []) ++
    (if hasAuthTbl then [s!"GRANT SELECT, INSERT, DELETE ON TABLE \"_qed_auth_users\" TO {qRole}"] else [])
  if !stmts.isEmpty then liftE (PgWire.execDdl migUrl (";\n".intercalate stmts ++ ";\n") ssrfGuard)

/-! ### 2. Deep PostgreSQL Catalog Introspection & Startup Verification -/

private def groupRowsBy {α : Type} (rows : Array DbRow) (f : DbRow → Option (String × α)) : Std.HashMap String (List α) :=
  rows.foldl (init := {}) fun m r => match f r with | some (k, v) => m.insert k (v :: m.getD k []) | none => m

def introspectPgCatalog (url : String) (ssrfGuard : Bool := false) (dbName? : Option String := none) : IO (Except String LiveDbCatalog) := ExceptT.run do
  let (roleBypassRes, extRes, tblRes, colRes, conRes, idxRes, polRes, trgRes, fnRes, viewRes) ←
    liftE <| withPgTxConn url ssrfGuard false (readOnly := true) do
      let roleBypassRes ← txQuery "SELECT COALESCE(rolsuper OR rolbypassrls, false) FROM pg_roles WHERE rolname = current_user"
      let extRes ← txQuery "SELECT extname FROM pg_extension ORDER BY extname"
      let tblRes ← txQuery "SELECT c.relname, c.relrowsecurity, c.relforcerowsecurity, pg_has_role(current_user, c.relowner, 'MEMBER') FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relkind IN ('r', 'p') ORDER BY c.relname"
      let colRes ← txQuery "SELECT c.relname, a.attname, pg_catalog.format_type(a.atttypid, a.atttypmod), NOT a.attnotnull, a.atthasdef FROM pg_attribute a JOIN pg_class c ON c.oid = a.attrelid JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relkind IN ('r', 'p') AND a.attnum > 0 AND NOT a.attisdropped ORDER BY c.relname, a.attnum"
      let conRes ← txQuery "SELECT c.relname, con.conname, con.contype::text, con.convalidated, COALESCE((SELECT json_agg(a.attname ORDER BY u.ord)::text FROM unnest(con.conkey) WITH ORDINALITY AS u(attnum, ord) JOIN pg_attribute a ON a.attrelid = con.conrelid AND a.attnum = u.attnum), '[]'), COALESCE(fc.relname, ''), COALESCE((SELECT json_agg(a.attname ORDER BY u.ord)::text FROM unnest(con.confkey) WITH ORDINALITY AS u(attnum, ord) JOIN pg_attribute a ON a.attrelid = con.confrelid AND a.attnum = u.attnum), '[]'), con.confdeltype::text, pg_catalog.pg_get_constraintdef(con.oid, true) FROM pg_constraint con JOIN pg_class c ON c.oid = con.conrelid JOIN pg_namespace n ON n.oid = c.relnamespace LEFT JOIN pg_class fc ON fc.oid = con.confrelid WHERE n.nspname = current_schema() AND c.relkind IN ('r', 'p') ORDER BY c.relname, con.conname"
      let idxRes ← txQuery "SELECT t.relname, i.relname, ix.indisunique, ix.indisvalid, pg_catalog.pg_get_indexdef(ix.indexrelid) FROM pg_index ix JOIN pg_class t ON t.oid = ix.indrelid JOIN pg_class i ON i.oid = ix.indexrelid JOIN pg_namespace n ON n.oid = t.relnamespace WHERE n.nspname = current_schema() AND NOT ix.indisprimary ORDER BY t.relname, i.relname"
      let polRes ← txQuery "SELECT tablename, policyname FROM pg_policies WHERE schemaname = current_schema() ORDER BY tablename, policyname"
      let trgRes ← txQuery "SELECT c.relname, tr.tgname, COALESCE(array_to_string(p.proconfig, E'\\n'), '') FROM pg_trigger tr JOIN pg_class c ON c.oid = tr.tgrelid JOIN pg_namespace n ON n.oid = c.relnamespace JOIN pg_proc p ON p.oid = tr.tgfoid WHERE n.nspname = current_schema() AND NOT tr.tgisinternal ORDER BY c.relname, tr.tgname"
      let fnRes ← txQuery "SELECT p.proname, pg_catalog.pg_get_function_identity_arguments(p.oid), p.prosecdef, COALESCE(array_to_string(p.proconfig, E'\\n'), ''), pg_catalog.has_function_privilege('public', p.oid, 'EXECUTE'), pg_catalog.has_function_privilege(current_user, p.oid, 'EXECUTE'), pg_has_role(current_user, p.proowner, 'MEMBER') FROM pg_proc p JOIN pg_namespace n ON n.oid = p.pronamespace WHERE n.nspname = current_schema() AND (p.proname LIKE 'qed_fn_%' OR p.proname LIKE 'qed_by_%' OR p.proname LIKE 'qed_cnt_%') ORDER BY p.proname"
      let viewRes ← txQuery "SELECT c.relname, COALESCE(array_to_string(c.reloptions, E'\\n'), ''), pg_catalog.has_table_privilege('public', c.oid, 'SELECT'), pg_catalog.has_table_privilege(current_user, c.oid, 'SELECT'), pg_has_role(current_user, c.relowner, 'MEMBER') FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relkind = 'v' AND c.relname LIKE 'qed_v_%' ORDER BY c.relname"
      return (roleBypassRes, extRes, tblRes, colRes, conRes, idxRes, polRes, trgRes, fnRes, viewRes)
  let runtimeRoleBypass := roleBypassRes.rows[0]?.map (cellBool · 0) |>.getD false
  let hasMigrationsTbl := tblRes.rows.any (cellStr? · 0 == some "_qed_migrations")
  let hasAuthUsers := tblRes.rows.any (cellStr? · 0 == some "_qed_auth_users")
  let hasMetaCol := colRes.rows.any fun r => cellStr? r 0 == some "_qed_migrations" && cellStr? r 1 == some "meta_json"
  let (appliedHash?, appliedMeta?, appliedCopyHash?) ←
    if !hasMigrationsTbl then pure (none, none, none)
    else
      let hPs := dbName?.elim #[] fun nm => #[SqlVal.text nm]; let whereDb := if dbName?.isSome then "db_name = $1 AND " else ""
      let (aHash?, aMeta?) := match ← liftIO (PgWire.execParameterized url s!"SELECT schema_hash{if hasMetaCol then ", meta_json" else ""} FROM \"_qed_migrations\" WHERE {whereDb}status = 'applied' ORDER BY id DESC LIMIT 1" hPs ssrfGuard (isReadOnly := true)) with
        | .ok hr => (hr.rows[0]?.bind (cellStr? · 0), if hasMetaCol then hr.rows[0]?.bind (cellStr? · 1) |>.bind fun raw => (Json.parse raw >>= (fromJson (α := AppliedDbMeta))).toOption else none)
        | .error _ => (none, none)
      let cHash? := (← liftIO (PgWire.execParameterized url s!"SELECT schema_hash FROM \"_qed_migrations\" WHERE {whereDb}mode = 'copy-to-new-db' AND status = 'applied' ORDER BY id DESC LIMIT 1" hPs ssrfGuard (isReadOnly := true))).toOption.bind fun cr => cr.rows[0]?.bind (cellStr? · 0)
      pure (aHash?, aMeta?, cHash?)
  let colsByTbl := groupRowsBy colRes.rows fun r => match cellStr? r 0, cellStr? r 1, cellStr? r 2 with
    | some tn, some cn, some ty => some (tn, { name := cn, pgType := ty, colType? := parsePgType ty, nullable := cellBool r 3, hasDefault := cellBool r 4 : LiveColumn }) | _, _, _ => none
  let pksByTbl : Std.HashMap String (List String) := conRes.rows.foldl (init := {}) fun m r =>
    if cellStr? r 2 == some "p" then match cellStr? r 0, cellStr? r 4 with | some tn, some cols => m.insert tn (parseJsonStrList cols) | _, _ => m else m
  let uqsByTbl := groupRowsBy conRes.rows fun r => if cellStr? r 2 == some "u" then match cellStr? r 0, cellStr? r 1, cellStr? r 4 with
    | some tn, some cn, some cols => some (tn, { name := cn, cols := parseJsonStrList cols : LiveUnique }) | _, _, _ => none else none
  let fksByTbl := groupRowsBy conRes.rows fun r => if cellStr? r 2 == some "f" then match cellStr? r 0, cellStr? r 1, cellStr? r 4, cellStr? r 5, cellStr? r 6 with
    | some tn, some cn, some colsS, some refT, some refColsS => match parseJsonStrList colsS, parseJsonStrList refColsS with
      | [col], [refCol] => some (tn, { name := cn, col, refTable := refT, refCol, onDelete := parseOnDeleteCode ((cellStr? r 7).getD "a"), validated := cellBool r 3 : LiveFk }) | _, _ => none
    | _, _, _, _, _ => none else none
  let chksByTbl := groupRowsBy conRes.rows fun r => if cellStr? r 2 == some "c" then match cellStr? r 0, cellStr? r 1, cellStr? r 8 with
    | some tn, some cn, some defSql => some (tn, { name := cn, expr := defSql, validated := cellBool r 3, cols := parseJsonStrList ((cellStr? r 4).getD "[]") : LiveCheck }) | _, _, _ => none else none
  let idxsByTbl := groupRowsBy idxRes.rows fun r => match cellStr? r 0, cellStr? r 1, cellStr? r 4 with
    | some tn, some iname, some defSql => some (tn, { name := iname, defSql, isUnique := cellBool r 2, isValid := cellBool r 3 : LiveIndex }) | _, _, _ => none
  let pairByTbl (rows : Array DbRow) := groupRowsBy rows fun r => match cellStr? r 0, cellStr? r 1 with | some tn, some v => some (tn, v) | _, _ => none
  let trgsByTbl := groupRowsBy trgRes.rows fun r => match cellStr? r 0, cellStr? r 1 with
    | some tn, some tg => some (tn, (tg, isSearchPathPinned ((cellStr? r 2).getD ""))) | _, _ => none
  let (polsByTbl, metaTbls) := (pairByTbl polRes.rows, (appliedMeta?.map (·.tables)).getD [])
  let tables := tblRes.rows.toList.filterMap fun r => match cellStr? r 0 with
    | none => none
    | some tn => if internalTableNames.contains tn then none else
        let updTrg? := (trgsByTbl.getD tn []).find? (·.1 == fitPgIdent ("qed_rls_upd_" ++ tn ++ "_trg"))
        some {
          name := tn, columns := (colsByTbl.getD tn []).reverse, primaryKey := pksByTbl.getD tn [],
          uniques := (uqsByTbl.getD tn []).reverse, foreignKeys := (fksByTbl.getD tn []).reverse,
          checks := (chksByTbl.getD tn []).reverse, indexes := (idxsByTbl.getD tn []).reverse,
          rlsEnabled := cellBool r 1, rlsForced := cellBool r 2, runtimeIsOwner := cellBool r 3,
          policyNames := (polsByTbl.getD tn []).reverse,
          hasUpdateTrigger := updTrg?.isSome, updateTriggerPinned := updTrg?.elim true Prod.snd,
          appliedMeta? := metaTbls.find? (·.table == tn) : LiveTable }
  let rlsFns := fnRes.rows.toList.filterMap fun r => match cellStr? r 0 with
    | none => none
    | some nm =>
        let sig := (cellStr? r 1).getD ""
        some { name := nm, argSig := sig, argTypes? := parseIdentityArgTypes? sig,
               isSecDef := cellBool r 2, searchPathPinned := isSearchPathPinned ((cellStr? r 3).getD ""),
               publicExecutable := cellBool r 4, runtimeExecutable := cellBool r 5, ownedByRuntime := cellBool r 6 : LiveRlsFn }
  let rlsViews := viewRes.rows.toList.filterMap fun r => match cellStr? r 0 with
    | none => none
    | some nm => some { name := nm, securityBarrier := isSecurityBarrierSet ((cellStr? r 1).getD ""),
                        publicSelectable := cellBool r 2, runtimeSelectable := cellBool r 3, ownedByRuntime := cellBool r 4 : LiveRlsView }
  return { extensions := extRes.rows.toList.filterMap (cellStr? · 0), tables, appliedHash?, appliedCopyHash?,
           appliedBackfills := (appliedMeta?.map (·.backfills)).getD [], hasAuthUsers,
           runtimeRoleBypass, rlsFns, rlsViews, appliedRlsFns := (appliedMeta?.map (·.rlsFns)).getD [] }

def verifyDatabaseSchema (url : String) (ssrfGuard : Bool) (cfg : DbConfig) (requireAuthUsers : Bool := false) : IO (Except ApiError Unit) := do
  if cfg.tables.isEmpty && !requireAuthUsers then return .ok ()
  match ← introspectPgCatalog url ssrfGuard (some cfg.name) with
  | .error e => return .error (ApiError.internal s!"database `{cfg.name}` read-only schema check failed: {e}")
  | .ok live =>
      let errs := verifyRuntimeCompat live cfg requireAuthUsers
      if errs.isEmpty then return .ok ()
      let extra := if errs.length > 6 then s!" (+{errs.length - 6} more)" else ""
      return .error (ApiError.internal s!"database `{cfg.name}` schema mismatch: {"; ".intercalate (errs.take 6)}{extra}. Run `qed migrate` before starting the server.")

def verifyAuthUsersTable (url : String) (ssrfGuard : Bool) (dbName : String) : IO (Except ApiError Unit) := do
  let sql := "SELECT has_table_privilege(current_user, c.oid, 'INSERT') AND has_table_privilege(current_user, c.oid, 'DELETE') " ++
    "FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relname = '_qed_auth_users'"
  match ← PgWire.execParameterized url sql #[] ssrfGuard (isReadOnly := true) with
  | .error e => return .error (ApiError.internal s!"database `{dbName}` read-only `_qed_auth_users` check failed: {e}")
  | .ok res =>
      if res.rows.isEmpty then
        return .error (ApiError.internal s!"database `{dbName}` missing required table `_qed_auth_users`. Run `qed migrate` before starting the server.")
      else if !(res.rows[0]?.map (cellBool · 0) |>.getD false) then
        return .error (ApiError.internal s!"database `{dbName}` runtime role lacks INSERT/DELETE privileges on `_qed_auth_users`. Run `qed migrate` before starting the server.")
      else return .ok ()

/-! ### 3. Advisory Lock (64-bit + Heartbeat), Migration Ledger & Retry Runner -/

private def ensureLedgerSql : String :=
  "CREATE TABLE IF NOT EXISTS \"_qed_migrations\" (" ++
  "\"id\" BIGSERIAL PRIMARY KEY, \"db_name\" TEXT NOT NULL, \"schema_hash\" TEXT NOT NULL, " ++
  "\"mode\" TEXT NOT NULL, \"status\" TEXT NOT NULL, \"sql_text\" TEXT NOT NULL, " ++
  "\"applied_at\" TIMESTAMPTZ NOT NULL DEFAULT NOW(), \"error_msg\" TEXT, \"meta_json\" TEXT);\n" ++
  "ALTER TABLE \"_qed_migrations\" ADD COLUMN IF NOT EXISTS \"meta_json\" TEXT"

def withMigrationLock {α : Type} (url : String) (ssrfGuard : Bool) (lockKey : String)
    (act : IO Unit → IO (Except String α)) : IO (Except String α) := ExceptT.run do
  let lockConn ← acquirePgUrl url ssrfGuard "failed to acquire advisory lock connection"
  let (res, cLocked) ← match ← liftIO (PgWire.execOnConn lockConn "SELECT pg_try_advisory_lock(hashtextextended($1, 0))" #[.text lockKey]) with
    | (.error e, c1) => liftIO (PgWire.releaseConn { c1 with healthy := false }); throw s!"failed acquiring PostgreSQL advisory lock: {e}"
    | (.ok p, _) => pure p
  if !(res.rows[0]?.map (cellBool · 0) |>.getD false) then
    liftIO (PgWire.releaseConn cLocked)
    throw s!"another migration is currently holding the advisory lock for `{lockKey}` (wait for it to finish and retry)"
  let connRef ← liftIO (IO.mkRef cLocked); let lastPingRef ← liftIO (IO.mkRef (← Prim.nowMs).toNat)
  let pingLock : IO Unit := do
    let now := (← Prim.nowMs).toNat
    if now - (← lastPingRef.get) >= 15000 then
      lastPingRef.set now; let cur ← connRef.get
      if cur.healthy then
        let (pRes, cAfter) ← PgWire.execOnConn cur "SELECT 1" #[]
        connRef.set (match pRes with | .ok (_, cOk) => cOk | .error _ => { cAfter with healthy := false })
  try liftE (act pingLock)
  finally liftIO do
    let cur ← connRef.get
    if cur.healthy then
      let (uRes, cAfter) ← PgWire.execOnConn cur "SELECT pg_advisory_unlock(hashtextextended($1, 0))" #[.text lockKey]
      PgWire.releaseConn (match uRes with | .ok (_, cDone) => cDone | .error _ => { cAfter with healthy := false })
    else PgWire.releaseConn cur

private def ledgerBegin (url : String) (ssrfGuard : Bool) (dbName schemaHash modeStr sqlText : String) : IO (Except String Int) := ExceptT.run do
  liftE (PgWire.execDdl url ensureLedgerSql ssrfGuard)
  let res ← liftE (PgWire.execParameterized url
    "INSERT INTO \"_qed_migrations\" (\"db_name\", \"schema_hash\", \"mode\", \"status\", \"sql_text\") VALUES ($1, $2, $3, 'running', $4) RETURNING \"id\""
    #[.text dbName, .text schemaHash, .text modeStr, .text sqlText] ssrfGuard)
  match res.rows[0]?.bind (cellInt? · 0) with | some id => return id | none => throw "failed to record migration start in `_qed_migrations`"

private def ledgerFinish (url : String) (ssrfGuard : Bool) (id : Int) (status : String)
    (err? : Option String := none) (metaJson? : Option String := none) : IO Unit := do
  discard <| PgWire.execParameterized url
    "UPDATE \"_qed_migrations\" SET \"status\" = $1, \"error_msg\" = $2, \"meta_json\" = $3, \"applied_at\" = NOW() WHERE \"id\" = $4"
    #[.text status, err?.elim .null .text, metaJson?.elim .null .text, .int id] ssrfGuard

private def execSqlOnce (url : String) (ssrfGuard : Bool) (step : SqlExecStep) (lockTimeoutMs stmtTimeoutMs : Nat) : IO (Except String Unit) :=
  if step.outsideTx then ExceptT.run do
    let conn ← acquirePgUrl url ssrfGuard
    let setStmt := if stmtTimeoutMs > 0 then s!"SET statement_timeout = '{stmtTimeoutMs}ms'" else ""
    let c0 ← if setStmt.isEmpty then pure conn else
      match ← liftIO (PgWire.execSimpleOnConn conn setStmt) with
      | (.ok c, _) => pure c | (.error e, cErr) => liftIO (PgWire.releaseConn { cErr with healthy := false }); throw e
    let (res, cAfter) ← liftIO (PgWire.execSimpleOnConn c0 step.sql)
    liftIO do
      let cFin ← if !setStmt.isEmpty && cAfter.healthy then Prod.snd <$> PgWire.execSimpleOnConn cAfter "RESET statement_timeout" else pure cAfter
      PgWire.releaseConn { cFin with closeOnRelease := true }
    match res with | .ok _ => return () | .error e => throw e
  else withPgTxConn url ssrfGuard true do setLocalTimeouts (if step.useLockTo then lockTimeoutMs else 0) stmtTimeoutMs; txSimple step.sql

private def retryLockLoop {α : Type} (act : IO (Except String α)) : Nat → Nat → IO (Except String α)
  | _, 0 => act
  | attempt, retriesLeft + 1 => do
      match ← act with
      | .ok v => return .ok v
      | .error e => if isRetryableLockErr e then IO.sleep (UInt32.ofNat (min 4000 (250 * (2 ^ attempt)))); retryLockLoop act (attempt + 1) retriesLeft else return .error e

private def execStepWithRetry (url : String) (ssrfGuard : Bool) (step : SqlExecStep) (lockTimeoutMs stmtTimeoutMs retries : Nat) : IO (Except String Unit) :=
  retryLockLoop (execSqlOnce url ssrfGuard step lockTimeoutMs stmtTimeoutMs) 0 retries

/-! ### 4. Pre-Flight Data Verification & Guard Helpers -/

structure PreFlightOutcome where (failures : List (PreFlightCheck × Int) := []) (skipped : List String := []) deriving Inhabited

private def liveTableHasRls (live : LiveDbCatalog) (tbl : String) : Bool :=
  (live.tables.find? (·.name == tbl)).map (fun t => t.rlsEnabled || t.rlsForced) |>.getD false

def toggleTableGuardsSql (tbl : String) (toggleRls toggleTrg enable : Bool) : List String :=
  let verb := if enable then "ENABLE" else "DISABLE"
  let rls := if toggleRls then [s!"ALTER TABLE {quotePgIdent tbl} {verb} ROW LEVEL SECURITY"] else []
  let trg := if toggleTrg then [s!"ALTER TABLE {quotePgIdent tbl} {verb} TRIGGER USER"] else []
  if enable then trg ++ rls else rls ++ trg

@[noinline, nospecialize] private def withTableGuardsOnConn {α : Type} (tbl : String) (toggleRls toggleTrg : Bool) (act : TxM α) : TxM α := do
  let (dis, en) := (toggleTableGuardsSql tbl toggleRls toggleTrg false, toggleTableGuardsSql tbl toggleRls toggleTrg true)
  if !dis.isEmpty then txSimple ("; ".intercalate dis)
  let val ← act
  if !en.isEmpty then txSimple ("; ".intercalate en)
  return val

def runPreFlightChecks (url : String) (ssrfGuard : Bool) (live : LiveDbCatalog) (checks : List PreFlightCheck)
    (allowRlsFallback : Bool := false) (isDryRun : Bool := false) (lockTimeoutMs : Nat := 5000) : IO (Except String PreFlightOutcome) := ExceptT.run do
  if checks.isEmpty then return {}
  let hasBypass ← liftE (probeRoleBypassRls url ssrfGuard)
  let runOne (chk : PreFlightCheck) : EM (Option (Int ⊕ String)) := do
    if isDryRun then if let some reason := chk.deferredReason? then return some (.inr s!"deferred `{chk.label}` on --dry-run ({reason})")
    let effSql := if isDryRun then chk.dryRunSql?.getD chk.sql else chk.sql
    let checkRes (res : DbResult) := let cnt := (res.rows[0]?.bind (cellInt? · 0)).getD 0; if cnt > 0 then some (.inl cnt) else none
    if !liveTableHasRls live chk.table || hasBypass then
      checkRes <$> mapErrE s!"pre-flight `{chk.label}` failed" (PgWire.execParameterized url effSql #[] ssrfGuard (isReadOnly := true))
    else if !allowRlsFallback then
      return some (.inr s!"skipped `{chk.label}` on RLS-protected table `{chk.table}` (connect as a BYPASSRLS role for lock-free full-table audit)")
    else liftE <| withPgTxConn url ssrfGuard false do
      setLocalTimeouts lockTimeoutMs 0
      try txSimple s!"ALTER TABLE {quotePgIdent chk.table} DISABLE ROW LEVEL SECURITY"
      catch _ => return some (.inr s!"skipped `{chk.label}` (role lacks BYPASSRLS and table owner privilege on `{chk.table}`)")
      return checkRes (← txQuery effSql #[] s!"pre-flight `{chk.label}` failed")
  let (failsRev, skipsRev) ← checks.foldlM (init := ([], [])) fun (fs, ss) ck => do
    match ← runOne ck with | none => return (fs, ss) | some (.inl cnt) => return ((ck, cnt) :: fs, ss) | some (.inr note) => return (fs, note :: ss)
  return { failures := failsRev.reverse, skipped := skipsRev.reverse }

private def runPreFlightChecksOnConn (hasBypass : Bool) (live : LiveDbCatalog) (checks : List PreFlightCheck) : TxM PreFlightOutcome := do
  let failsRev ← checks.foldlM (init := []) fun fs ck => do
    let res ← withTableGuardsOnConn ck.table (liveTableHasRls live ck.table && !hasBypass) false (txQuery ck.sql #[] s!"pre-flight `{ck.label}` failed")
    let cnt := (res.rows[0]?.bind (cellInt? · 0)).getD 0
    return if cnt > 0 then (ck, cnt) :: fs else fs
  return { failures := failsRev.reverse }

private def formatPreFlightFailures (hdr : String) (fails : List (PreFlightCheck × Int)) : String :=
  hdr ++ ":\n" ++ "\n".intercalate (fails.map fun (ck, cnt) => s!"  - {ck.label}: {cnt} violating row(s)")

/-! ### 5. Keyset-Batched Backfills & Idempotent Bulk AEAD Re-Encryption -/

private def resolveEnvFallback (keyEnv : String) (fb? : Option String) : IO (Option String) := do
  if let some v ← Prim.getEnv keyEnv then if !v.isEmpty then return some v
  return fb?.bind fun s => if s.isEmpty then none else some s

private def decryptTryKeys (aad raw : ByteArray) : List (String × Option String) → IO (Except String ByteArray)
  | [] => return .error "no encryption key succeeded"
  | (kEnv, fb?) :: rest => do
      match ← resolveEnvFallback kEnv fb? with
      | none => decryptTryKeys aad raw rest
      | some k => match ← Prim.aeadDecrypt k.toUTF8 aad raw with
          | .ok pt => return .ok pt | .error e => if rest.isEmpty then return .error e else decryptTryKeys aad raw rest

def reencryptCell (encMeta : EncColMeta) (oldAad newAad : ByteArray) (v : SqlVal) : IO (Except String SqlVal) := ExceptT.run do
  match v with
  | .null => return .null
  | .text b64 =>
      let raw ← ExceptT.mk (pure ((Qed.Base64.decode b64).mapError fun e => s!"encrypted column `{encMeta.colName}` invalid base64: {e}"))
      let some curKey ← liftIO (resolveEnvFallback encMeta.keyEnv encMeta.fallback?) | throw s!"missing encryption key `{encMeta.keyEnv}` for `{encMeta.colName}`"
      match ← liftIO (decryptTryKeys oldAad raw ((encMeta.keyEnv, encMeta.fallback?) :: encMeta.prevKeys)) with
      | .ok pt => return .text (Qed.Base64.encode (← mapErrE s!"failed re-encrypting `{encMeta.colName}`" (Prim.aeadEncrypt curKey.toUTF8 newAad pt)))
      | .error origErr =>
          if oldAad != newAad then if (← liftIO (Prim.aeadDecrypt curKey.toUTF8 newAad raw)).isOk then return .text b64
          throw s!"failed decrypting `{encMeta.colName}`: {origErr}"
  | _ => throw s!"encrypted column `{encMeta.colName}` expected TEXT or NULL"

private def verifyEncryptionKeys (target : DbSchemaSnap) (encColsNeeded : List (String × String)) : IO (Except String Unit) := ExceptT.run do
  encColsNeeded.forM fun (tn, nc) => do
    let some encMeta := ((target.encCols.lookup tn).getD []).find? (·.colName == nc) | throw s!"missing encryption metadata for `{tn}.{nc}`"
    if (← liftIO (resolveEnvFallback encMeta.keyEnv encMeta.fallback?)).isNone then
      throw s!"missing required encryption key env var `{encMeta.keyEnv}` for `{tn}.{nc}` (set it before migrating)"

private def mkKeysetGtClause (pkCols : List String) (startParamIdx : Nat) (castTypes? : Option (List String) := none) : String :=
  let mkP (i : Nat) := castTypes?.elim s!"${startParamIdx + i}" fun tys => s!"CAST(${startParamIdx + i} AS {tys.getD i "TEXT"})"
  match pkCols with | [pk] => s!"{quotePgIdent pk} > {mkP 0}" | pks => s!"({", ".intercalate (pks.map quotePgIdent)}) > ({", ".intercalate ((List.range pks.length).map mkP)})"

@[noinline, nospecialize] private def withRlsBypassTx {α : Type} (url : String) (ssrfGuard hasBypass tableHasRls disableUserTriggers : Bool)
    (lockTimeoutMs stmtTimeoutMs : Nat) (tbl : String) (act : TxM α) : IO (Except String α) :=
  withPgTxConn url ssrfGuard true do setLocalTimeouts lockTimeoutMs stmtTimeoutMs; withTableGuardsOnConn tbl (tableHasRls && !hasBypass) disableUserTriggers act

private def pkColTypesFor (tbl : TableSchema) (pkCols : List String) : List String :=
  pkCols.map fun pk => (tbl.columns.find? (·.name.raw == pk)).map (·.colType.render) |>.getD "TEXT"

@[noinline, nospecialize] private def writeParamChunks {m : Type → Type} [Monad m] (nRows stride : Nat) (flat : Array SqlVal)
    (mkSql : Nat → String) (exec : String → Array SqlVal → m Unit) : m Unit :=
  let chunkCap := max 1 (30000 / max 1 stride)
  let rec go (rowOff : Nat) : Nat → m Unit
    | 0 => pure ()
    | fuel + 1 => do
        if rowOff >= nRows then pure ()
        else let takeN := min chunkCap (nRows - rowOff); exec (mkSql takeN) (flat.extract (rowOff * stride) ((rowOff + takeN) * stride)); go (rowOff + takeN) fuel
  go 0 (nRows + 1)

private def mkBulkReencryptSql (tbl : TableSchema) (newCol : String) (pkCols pkTypes : List String) (rowCount : Nat) : String :=
  let stride := 1 + pkCols.length
  let vals := ", ".intercalate ((List.range rowCount).map fun rIdx =>
    let base := rIdx * stride
    "(" ++ ", ".intercalate (s!"CAST(${base + 1} AS TEXT)" :: pkTypes.zipIdx.map fun (ty, i) => s!"CAST(${base + 2 + i} AS {ty})") ++ ")")
  let aliases := "\"_val\"" :: (List.range pkCols.length).map fun i => s!"\"_pk{i}\""
  let joinCond := " AND ".intercalate (pkCols.zipIdx.map fun (pk, i) => s!"{tbl.name.quoteIdent}.{quotePgIdent pk} = _v.\"_pk{i}\"")
  s!"UPDATE {tbl.name.quoteIdent} SET {quotePgIdent newCol} = _v.\"_val\" FROM (VALUES {vals}) AS _v({", ".intercalate aliases}) WHERE {joinCond}"

private def reencryptOneBatch (tbl : TableSchema) (newCol : String) (pkCols pkTypes : List String)
    (encMeta : EncColMeta) (oldAad newAad : ByteArray) (lim : Nat) (cursor? : Option (Array SqlVal)) : TxM (Nat × Option (Array SqlVal)) := do
  let pkSel := ", ".intercalate (pkCols.zipIdx.map fun (p, i) => s!"{tbl.name.quoteIdent}.{quotePgIdent p}::text AS \"_pk{i}\"")
  let ordSql := ", ".intercalate (pkCols.map fun p => s!"{tbl.name.quoteIdent}.{quotePgIdent p} ASC")
  let whereCl := if cursor?.isSome then s!" WHERE {mkKeysetGtClause pkCols 1 (some pkTypes)}" else ""
  let res ← txQuery s!"SELECT {pkSel}, {quotePgIdent newCol} FROM {tbl.name.quoteIdent}{whereCl} ORDER BY {ordSql} LIMIT {lim}" (cursor?.getD #[])
  if res.rows.isEmpty then return (0, none)
  let pkLen := pkCols.length
  let rec pushPk (row : DbRow) (i : Nat) (a : Array SqlVal) : Nat → Array SqlVal
    | 0 => a | rem + 1 => pushPk row (i + 1) (a.push (row.getD i .null)) rem
  let flat ← res.rows.foldlM (init := Array.mkEmpty (res.rows.size * (1 + pkLen))) fun acc row => do
    return pushPk row 0 (acc.push (← ExceptT.mk (reencryptCell encMeta oldAad newAad (row.getD pkLen .null)))) pkLen
  writeParamChunks res.rows.size (1 + pkLen) flat (mkBulkReencryptSql tbl newCol pkCols pkTypes) fun sql ps => discard <| txQuery sql ps
  return (res.rows.size, some (res.rows[res.rows.size - 1]!.extract 0 pkLen))

@[noinline, nospecialize] private def runKeysetBatches {m : Type → Type} [Monad m] [MonadExcept String m] (lim : Nat) (errLabel : String)
    (step : Option (Array SqlVal) → Nat → m (Nat × Option (Array SqlVal))) (initCur? : Option (Array SqlVal) := none) (initTotal : Nat := 0) : m Nat :=
  let rec go (cursor? : Option (Array SqlVal)) (total : Nat) : Nat → m Nat
    | 0 => throw s!"{errLabel} exceeded safety batch limit"
    | fuel + 1 => do
        let (n, nextCur?) ← step cursor? total
        if n == 0 then return total else if n < lim then return total + n else go nextCur? (total + n) fuel
  go initCur? initTotal 10000000

private def reencryptRenamedColumnOnConn (hasBypass tableHasRls : Bool) (tbl : TableSchema)
    (oldCol newCol : String) (encMeta : EncColMeta) (batchSize : Nat := 1000) (pingLock : IO Unit := pure ()) : TxM Nat := do
  let pkCols := tbl.effectivePk; if pkCols.isEmpty then throw s!"cannot re-encrypt `{tbl.name.raw}.{newCol}` without a primary key"
  let (pkTypes, oldAad, newAad, lim) := (pkColTypesFor tbl pkCols, s!"{tbl.name.raw}.{oldCol}".toUTF8, s!"{tbl.name.raw}.{newCol}".toUTF8, max 1 batchSize)
  withTableGuardsOnConn tbl.name.raw (tableHasRls && !hasBypass) tbl.rlsUpdateTrigger?.isSome do
    runKeysetBatches lim s!"re-encryption on `{tbl.name.raw}.{newCol}`" fun cur? _ => do
      pingLock; reencryptOneBatch tbl newCol pkCols pkTypes encMeta oldAad newAad lim cur?

def reencryptRenamedColumn (url : String) (ssrfGuard hasBypass tableHasRls : Bool) (tbl : TableSchema)
    (oldCol newCol : String) (encMeta : EncColMeta) (batchSize : Nat := 1000)
    (lockTimeoutMs : Nat := 5000) (stmtTimeoutMs : Nat := 0) (retries : Nat := 3) (pingLock : IO Unit := pure ()) : IO (Except String Nat) := ExceptT.run do
  let pkCols := tbl.effectivePk; if pkCols.isEmpty then throw s!"cannot re-encrypt `{tbl.name.raw}.{newCol}` without a primary key"
  let (pkTypes, oldAad, newAad, lim) := (pkColTypesFor tbl pkCols, s!"{tbl.name.raw}.{oldCol}".toUTF8, s!"{tbl.name.raw}.{newCol}".toUTF8, max 1 batchSize)
  runKeysetBatches lim s!"re-encryption on `{tbl.name.raw}.{newCol}`" fun cur? _ => do
    liftIO pingLock
    liftE <| retryLockLoop (withRlsBypassTx url ssrfGuard hasBypass tableHasRls tbl.rlsUpdateTrigger?.isSome lockTimeoutMs stmtTimeoutMs tbl.name.raw
      (reencryptOneBatch tbl newCol pkCols pkTypes encMeta oldAad newAad lim cur?)) 0 retries

private def resolveBackfillParts (spec : BackfillSpec) : Option (String × String) :=
  if !spec.setSql.isEmpty then some (spec.setSql, if spec.whereSql.isEmpty then "TRUE" else spec.whereSql)
  else match spec.sql.splitOn " SET " with
    | _ :: restSet@(_ :: _) => match (" SET ".intercalate restSet).splitOn " WHERE " with
      | setPart :: wRest => some (setPart, if wRest.isEmpty then "TRUE" else " WHERE ".intercalate wRest) | [] => none
    | _ => none

def runBatchedBackfill (url : String) (ssrfGuard hasBypass tableHasRls : Bool) (tbl : TableSchema)
    (spec : BackfillSpec) (batchSize : Nat := 1000) (lockTimeoutMs : Nat := 5000)
    (stmtTimeoutMs : Nat := 0) (retries : Nat := 3) (pingLock : IO Unit := pure ()) : IO (Except String Nat) :=
  let pkCols := tbl.effectivePk
  match pkCols, resolveBackfillParts spec with
  | _ :: _, some (setClause, predSql) => ExceptT.run do
      let baseParams := spec.params.toArray; let pkTypes := pkColTypesFor tbl pkCols; let lim := max 1 batchSize
      let pkList := ", ".intercalate (pkCols.map quotePgIdent)
      let retList := ", ".intercalate (pkCols.zipIdx.map fun (p, i) => s!"{quotePgIdent p} AS \"_k{i}\", {quotePgIdent p}::text AS \"_t{i}\"")
      let outTextCols := ", ".intercalate ((List.range pkCols.length).map fun i => s!"\"_t{i}\"")
      let outOrder := ", ".intercalate ((List.range pkCols.length).map fun i => s!"\"_k{i}\" ASC")
      let orderSql := ", ".intercalate (pkCols.map fun c => s!"{quotePgIdent c} ASC")
      let pkTuple := match pkCols with | [pk] => quotePgIdent pk | pks => s!"({", ".intercalate (pks.map quotePgIdent)})"
      runKeysetBatches lim s!"batched backfill on `{tbl.name.raw}`" fun cursor? _ => do
        liftIO pingLock
        let (whereAll, ps) := match cursor? with
          | none => (predSql, baseParams) | some cur => (s!"({mkKeysetGtClause pkCols (baseParams.size + 1) (some pkTypes)}) AND ({predSql})", baseParams ++ cur)
        let batchSql := s!"WITH _qed_b AS (SELECT {pkList} FROM {tbl.name.quoteIdent} WHERE {whereAll} ORDER BY {orderSql} LIMIT {lim} FOR UPDATE), " ++
          s!"_qed_u AS (UPDATE {tbl.name.quoteIdent} SET {setClause} WHERE {pkTuple} IN (SELECT {pkList} FROM _qed_b) RETURNING {retList}) " ++
          s!"SELECT {outTextCols} FROM _qed_u ORDER BY {outOrder}"
        liftE <| retryLockLoop (withRlsBypassTx url ssrfGuard hasBypass tableHasRls tbl.rlsUpdateTrigger?.isSome lockTimeoutMs stmtTimeoutMs tbl.name.raw do
          let res ← txQuery batchSql ps; if res.rows.isEmpty then return (0, none) else return (res.rows.size, some (res.rows[res.rows.size - 1]!.extract 0 pkCols.length))) 0 retries
  | _, _ => retryLockLoop (withRlsBypassTx url ssrfGuard hasBypass tableHasRls tbl.rlsUpdateTrigger?.isSome lockTimeoutMs stmtTimeoutMs tbl.name.raw do
      return (← txQuery spec.sql spec.params.toArray).affected) 0 retries

/-! ### 6. Execute Migration Plan (`online` / `atomic` / `--file`) -/

structure ExecOpts where
  (mode : MigrationMode := .online) (lockTimeoutMs : Nat := 5000) (stmtTimeoutMs : Nat := 0) (batchSize : Nat := 1000)
  (retries : Nat := 3) (allowDestructive ssrfGuard : Bool := false) (runtimeRole? : Option String := none)
  (log : String → IO Unit := fun _ => pure ())

@[noinline, nospecialize] private def runMigrationOps {m : Type → Type} [Monad m] [MonadLiftT IO m] [MonadExcept String m]
    (target : DbSchemaSnap) (mode : MigrationMode) (log : String → IO Unit) (pingLock : IO Unit)
    (runSteps : List SqlExecStep → m Unit) (runBf : TableSchema → BackfillSpec → m (Option Nat))
    (runReenc : TableSchema → String → String → EncColMeta → m Nat) (ops : List SchemaOp) : m Nat :=
  ops.foldlM (init := 0) fun cnt op => do
    pingLock; log s!"  ▸ {op.summary}"
    match op with
    | .runBackfill bf =>
        let some tbl := target.tables.find? (·.name.raw == bf.table) | throw s!"unknown backfill table `{bf.table}`"
        if let some rows ← runBf tbl bf then log s!"    backfilled {rows} row(s)"
        return cnt + 1
    | .renameColumn tn oc nc true =>
        let some tbl := target.tables.find? (·.name.raw == tn) | throw s!"missing table `{tn}` for AEAD re-encryption"
        let some encMeta := ((target.encCols.lookup tn).getD []).find? (·.colName == nc) | throw s!"missing encryption metadata for `{tn}.{nc}`"
        runSteps (op.toSqlSteps mode); log s!"  ▸ re-encrypting AEAD `{tn}.{oc}` -> `{tn}.{nc}`{if mode == .atomic then " (atomic tx)" else ""}"
        let rows ← runReenc tbl oc nc encMeta; log s!"    re-encrypted {rows} row(s)"; return cnt + 1
    | _ => runSteps (op.toSqlSteps mode); return cnt + 1

def executeMigrationPlan (url : String) (target : DbSchemaSnap) (renames : List RenameSpec := []) (opts : ExecOpts := {}) : IO (Except String Nat) :=
  withMigrationLock url opts.ssrfGuard s!"qed_migrate:{target.name}" fun pingLock => ExceptT.run do
    if target.usesTwoRoleRls then
      if let some rRole := opts.runtimeRole? then liftE (verifyTwoRoleSeparation url opts.ssrfGuard rRole)
    let live ← liftE (introspectPgCatalog url opts.ssrfGuard (some target.name))
    let plan ← liftP (planMigrationChecked live target renames)
    if plan.isEmpty then
      if target.usesTwoRoleRls then
        if let some rRole := opts.runtimeRole? then liftE (grantTwoRoleRuntimePrivileges url opts.ssrfGuard rRole target.tables target.rlsFns (skipVerify := true))
      return 0
    if plan.hasDestructive && !opts.allowDestructive then throw "migration plan includes destructive operations (DROP TABLE / DROP COLUMN / DROP INDEX); pass `--allow-destructive` to apply"
    if plan.hasPkRewrite then throw "primary key changes cannot be applied automatically in-place; use `--emit-sql` to review/customize or `--from`/`--to` to migrate into a new DB"
    liftE (verifyEncryptionKeys target (plan.ops.filterMap fun | .renameColumn t _ n true => some (t, n) | _ => none))
    liftE (ensureLocalPgvectorIfNeeded url target.extensions)
    let (immChecks, defChecks) := plan.preFlightChecks.partition (·.deferredReason?.isNone)
    let preImm ← liftE (runPreFlightChecks url opts.ssrfGuard live immChecks true false opts.lockTimeoutMs)
    if !preImm.failures.isEmpty then throw (formatPreFlightFailures "pre-flight data checks failed (no schema changes applied)" preImm.failures)
    liftIO (preImm.skipped.forM fun note => opts.log s!"  ! {note}")
    let hasBypass := live.runtimeRoleBypass
    let ledgerId ← liftE (ledgerBegin url opts.ssrfGuard target.name plan.targetHash opts.mode.toString (plan.renderSql opts.mode opts.lockTimeoutMs opts.stmtTimeoutMs))
    let (preOps, postOps) := plan.ops.partition (·.phase ≤ 6)
    let runBody : IO (Except String Nat) := match opts.mode with
      | .atomic => withPgTxConn url opts.ssrfGuard true do
          setLocalTimeouts opts.lockTimeoutMs opts.stmtTimeoutMs
          let runSteps (sts : List SqlExecStep) : TxM Unit := sts.forM fun st => txSimple st.sql st.label
          let runBf (tbl : TableSchema) (bf : BackfillSpec) : TxM (Option Nat) := do
            withTableGuardsOnConn bf.table (liveTableHasRls live bf.table && !hasBypass) tbl.rlsUpdateTrigger?.isSome do
              discard <| txQuery bf.sql bf.params.toArray s!"backfill `{bf.table}` failed"
            return none
          let runReenc (tbl : TableSchema) (oc nc : String) (em : EncColMeta) := reencryptRenamedColumnOnConn hasBypass (liveTableHasRls live tbl.name.raw) tbl oc nc em opts.batchSize pingLock
          let n1 ← runMigrationOps target .atomic opts.log pingLock runSteps runBf runReenc preOps
          if !defChecks.isEmpty then
            let preDef ← runPreFlightChecksOnConn hasBypass live defChecks
            if !preDef.failures.isEmpty then throw (formatPreFlightFailures "post-backfill pre-flight checks failed (transaction rolled back)" preDef.failures)
          return n1 + (← runMigrationOps target .atomic opts.log pingLock runSteps runBf runReenc postOps)
      | .online => ExceptT.run do
          let runSteps (sts : List SqlExecStep) : EM Unit := sts.forM fun st => do
            liftIO pingLock; mapErrE st.label (execStepWithRetry url opts.ssrfGuard st opts.lockTimeoutMs opts.stmtTimeoutMs opts.retries)
          let runBf (tbl : TableSchema) (bf : BackfillSpec) : EM (Option Nat) :=
            some <$> mapErrE s!"backfill `{bf.table}` failed" (runBatchedBackfill url opts.ssrfGuard hasBypass (liveTableHasRls live bf.table) tbl bf opts.batchSize opts.lockTimeoutMs opts.stmtTimeoutMs opts.retries pingLock)
          let runReenc (tbl : TableSchema) (oc nc : String) (em : EncColMeta) := liftE (reencryptRenamedColumn url opts.ssrfGuard hasBypass (liveTableHasRls live tbl.name.raw) tbl oc nc em opts.batchSize opts.lockTimeoutMs opts.stmtTimeoutMs opts.retries pingLock)
          let n1 ← runMigrationOps target .online opts.log pingLock runSteps runBf runReenc preOps
          if !defChecks.isEmpty then
            let liveMid ← liftE (introspectPgCatalog url opts.ssrfGuard (some target.name))
            let preDef ← liftE (runPreFlightChecks url opts.ssrfGuard liveMid defChecks true false opts.lockTimeoutMs)
            if !preDef.failures.isEmpty then throw (formatPreFlightFailures "post-backfill pre-flight checks failed (stopped before constraint tightening)" preDef.failures)
            liftIO (preDef.skipped.forM fun note => opts.log s!"  ! {note}")
          return n1 + (← runMigrationOps target .online opts.log pingLock runSteps runBf runReenc postOps)
    let res ← liftIO runBody; liftIO (clearPoolForUrl url opts.ssrfGuard)
    match res with
    | .ok n =>
        liftIO (ledgerFinish url opts.ssrfGuard ledgerId "applied" none (some (toJson (target.toAppliedMeta live.appliedBackfills)).render))
        if target.usesTwoRoleRls then
          if let some rRole := opts.runtimeRole? then liftE (grantTwoRoleRuntimePrivileges url opts.ssrfGuard rRole target.tables target.rlsFns (skipVerify := true))
        return n
    | .error e => liftIO (ledgerFinish url opts.ssrfGuard ledgerId "failed" (some e) none); throw e

def executeSqlFile (url : String) (target : DbSchemaSnap) (sqlText : String) (renames : List RenameSpec := []) (opts : ExecOpts := {}) : IO (Except String MigrationPlan) := do
  let stmts := splitSqlStatements sqlText
  if stmts.isEmpty then return .error "SQL file contains no executable statements"
  withMigrationLock url opts.ssrfGuard s!"qed_migrate:{target.name}" fun pingLock => ExceptT.run do
    let liveBefore ← liftE (introspectPgCatalog url opts.ssrfGuard (some target.name))
    liftE (ensureLocalPgvectorIfNeeded url target.extensions)
    let ledgerId ← liftE (ledgerBegin url opts.ssrfGuard target.name target.schemaHash "custom-file" sqlText)
    let failLedger {α : Type} (e : String) : EM α := do liftIO (ledgerFinish url opts.ssrfGuard ledgerId "failed" (some e) none); throw e
    let conn0 ← match ← liftIO (acquirePgUrl url opts.ssrfGuard).run with | .ok c => pure c | .error e => failLedger e
    let connRef ← liftIO (IO.mkRef conn0)
    let fileRes ← liftIO do
      try ExceptT.run do
        let execOne (sql errPfx : String) : EM Unit := do
          let (res, cAfter) ← liftIO (PgWire.execSimpleOnConn (← connRef.get) sql); liftIO (connRef.set cAfter)
          if let .error e := res then throw s!"{errPfx}: {e}"
        if opts.stmtTimeoutMs > 0 then execOne s!"SET statement_timeout = '{opts.stmtTimeoutMs}ms'" "SET statement_timeout failed"
        stmts.zipIdx.forM fun (s, idx) => do liftIO pingLock; execOne s s!"statement #{idx + 1} failed"
      finally rollbackAndRelease (← connRef.get) true
    liftIO (clearPoolForUrl url opts.ssrfGuard)
    if let .error e := fileRes then failLedger e
    let liveAfter ← match ← liftIO (introspectPgCatalog url opts.ssrfGuard (some target.name)) with
      | .ok c => pure c | .error e => liftIO (ledgerFinish url opts.ssrfGuard ledgerId "partial" (some e) none); throw e
    let remPlan := planMigration { liveAfter with appliedHash? := some target.schemaHash } target renames
    liftIO (ledgerFinish url opts.ssrfGuard ledgerId (if remPlan.isEmpty then "applied" else "partial") none
      (if remPlan.isEmpty then some (toJson (target.toAppliedMeta liveBefore.appliedBackfills)).render else none))
    return remPlan

/-! ### 7. Resumable, Lossless, FK-Ordered `--from` -> `--to` New-DB Copy Engine -/

private def ensureCopyStateSql : String :=
  "CREATE TABLE IF NOT EXISTS \"_qed_migration_state\" (\"db_name\" TEXT NOT NULL, \"table_name\" TEXT NOT NULL, " ++
  "\"last_cursor\" TEXT, \"rows_copied\" BIGINT NOT NULL DEFAULT 0, \"completed\" BOOLEAN NOT NULL DEFAULT FALSE, PRIMARY KEY (\"db_name\", \"table_name\"))"

private def renderCreateTableBare (t : TableSchema) : String :=
  let hasTablePk := !t.primaryKey.isEmpty
  let colDefs := t.columns.map fun c =>
    c.name.quoteIdent ++ " " ++ c.colType.render ++ (if c.nullable then "" else " NOT NULL") ++ (if c.isPrimaryKey && !hasTablePk then " PRIMARY KEY" else "")
  let pkDefs := if hasTablePk then ["PRIMARY KEY (" ++ SqlIdent.joinQuoted t.primaryKey ++ ")"] else []
  "CREATE TABLE IF NOT EXISTS " ++ t.name.quoteIdent ++ " (" ++ String.intercalate ", " (colDefs ++ pkDefs) ++ ")"

private def parseCopyDefaultText (c : ColumnSchema) : SqlVal :=
  if c.nullable then .null else match c.colType with
    | .text => .text "" | .int | .float => .text "0" | .bool => .text "false" | .bytes => .text "\\x"
    | .timestamptz => .text "1970-01-01T00:00:00Z" | .uuid => .text "00000000-0000-0000-0000-000000000000"
    | .jsonb | .array _ => .text "{}" | .vector _ => .null

private def mkBulkInsertSql (tbl : SqlIdent) (cols : List ColumnSchema) (rowCount : Nat) (pkCols : List String) : String :=
  let nCols := cols.length
  let values := ", ".intercalate ((List.range rowCount).map fun rIdx =>
    "(" ++ ", ".intercalate (cols.zipIdx.map fun (c, cIdx) => s!"CAST(${rIdx * nCols + cIdx + 1} AS {c.colType.render})") ++ ")")
  let conflict := if pkCols.isEmpty then "" else s!" ON CONFLICT ({", ".intercalate (pkCols.map quotePgIdent)}) DO NOTHING"
  s!"INSERT INTO {tbl.quoteIdent} ({", ".intercalate (cols.map (·.name.quoteIdent))}) VALUES {values}{conflict}"

private def readSourceBatch (fromUrl : String) (ssrfGuard hasBypass hasRls : Bool) (lockTimeoutMs : Nat)
    (tblName sql : String) (params : Array SqlVal) : IO (Except String DbResult) :=
  withPgTxConn fromUrl ssrfGuard false do
    txSimple "SET LOCAL bytea_output = 'hex'"
    if hasRls && !hasBypass then
      setLocalTimeouts lockTimeoutMs 0
      try txSimple s!"ALTER TABLE {quotePgIdent tblName} DISABLE ROW LEVEL SECURITY"
      catch e => throw s!"source table `{tblName}` has FORCE ROW LEVEL SECURITY and role lacks BYPASSRLS and owner privilege ({e})"
    txQuery sql params

private def countTableRows (url : String) (ssrfGuard hasBypass hasRls : Bool) (lockTimeoutMs : Nat) (tblName : String) : IO (Except String Int) :=
  (·.map fun res => (res.rows[0]?.bind (cellInt? · 0)).getD 0) <$>
    readSourceBatch url ssrfGuard hasBypass hasRls lockTimeoutMs tblName s!"SELECT COUNT(*) FROM {quotePgIdent tblName}" #[]

private def copyAuthUsersIfPresent (fromUrl toUrl : String) (ssrfGuard : Bool) (batchSize : Nat) (log : String → IO Unit) (pingLock : IO Unit) : IO (Except String Nat) := ExceptT.run do
  if (← liftE (PgWire.execParameterized fromUrl hasAuthUsersSql #[] ssrfGuard (isReadOnly := true))).rows.isEmpty then return 0
  liftE (PgWire.execDdl toUrl "CREATE TABLE IF NOT EXISTS \"_qed_auth_users\" (\"sub\" TEXT PRIMARY KEY, \"created_at\" BIGINT NOT NULL)" ssrfGuard)
  let lim := max 1 batchSize
  let copied ← runKeysetBatches lim "copy of `_qed_auth_users`" fun cur? _ => do
    liftIO pingLock
    let (selSql, selPs) := match cur? with
      | none => (s!"SELECT \"sub\", \"created_at\"::text FROM \"_qed_auth_users\" ORDER BY \"sub\" ASC LIMIT {lim}", #[])
      | some ps => (s!"SELECT \"sub\", \"created_at\"::text FROM \"_qed_auth_users\" WHERE \"sub\" > $1 ORDER BY \"sub\" ASC LIMIT {lim}", ps)
    let res ← liftE (PgWire.execParameterized fromUrl selSql selPs ssrfGuard (isReadOnly := true))
    if res.rows.isEmpty then return (0, none)
    let flat := res.rows.foldl (init := Array.mkEmpty (res.rows.size * 2)) fun acc r =>
      match r[0]?, r[1]? with | some a, some b => (acc.push a).push b | _, _ => acc
    let nPairs := flat.size / 2
    if nPairs > 0 then
      let valsSql := ", ".intercalate ((List.range nPairs).map fun i => s!"(${2 * i + 1}, CAST(${2 * i + 2} AS BIGINT))")
      discard <| liftE (PgWire.execParameterized toUrl s!"INSERT INTO \"_qed_auth_users\" (\"sub\", \"created_at\") VALUES {valsSql} ON CONFLICT (\"sub\") DO NOTHING" flat ssrfGuard)
    return (nPairs, res.rows[res.rows.size - 1]?.bind (cellStr? · 0) |>.map fun s => #[.text s])
  liftIO (log s!"  ▸ copied {copied} row(s) of `_qed_auth_users`"); return copied

private def syncTableSequences (toUrl : String) (ssrfGuard : Bool) (tables : List TableSchema) : IO (Except String Unit) := ExceptT.run do
  tables.forM fun t => t.columns.forM fun c => do
    if c.colType == .int then
      let body := s!"DECLARE _seq text; _mx bigint; BEGIN SELECT pg_get_serial_sequence('{escapeSqlLit t.name.quoteIdent}', '{escapeSqlLit c.name.raw}') INTO _seq; IF _seq IS NOT NULL THEN EXECUTE format('SELECT MAX(%I) FROM %I', '{escapeSqlLit c.name.raw}', '{escapeSqlLit t.name.raw}') INTO _mx; IF _mx IS NOT NULL THEN PERFORM setval(_seq, _mx, true); END IF; END IF; END"
      let tag := mkDollarTag "qed_seq" body; liftE (PgWire.execDdl toUrl s!"DO {tag} {body} {tag}" ssrfGuard)

private def samePgEndpoint (u1 u2 : String) : Bool :=
  match PgWire.parsePgUrl u1, PgWire.parsePgUrl u2 with
  | .ok p1, .ok p2 =>
      let norm (h : String) := if PgWire.isLoopbackHost h then "127.0.0.1" else h.toLower
      norm p1.host == norm p2.host && p1.port == p2.port && p1.database == p2.database
  | _, _ => u1.trimAscii.toString == u2.trimAscii.toString

def validateCopyCompatibility (fromLive : LiveDbCatalog) (target : DbSchemaSnap) (renames : List RenameSpec := []) : Except String Unit := do
  validateRenames fromLive target renames
  target.tables.forM fun t => do
    if let some srcTbl := fromLive.tables.find? (·.name == t.name.raw) then
      let tblRenames := renames.filter (·.table == t.name.raw)
      t.columns.forM fun c => do
        let srcCol := (tblRenames.find? (·.newCol == c.name.raw)).elim c.name.raw (·.oldCol)
        if !srcTbl.columns.any (·.name == srcCol) && !c.nullable && c.safeDefaultSql.isNone then
          throw s!"cannot copy table `{t.name.raw}`: target column `{c.name.raw}` is NOT NULL with no source column and no safe default (pass `--rename {t.name.raw}.<old>={c.name.raw}` if renamed)"

structure CopyReport where (skipped : Bool := false) (tablesCopied rowsCopied authUsersCopy : Nat := 0) deriving Inhabited

private def copyStateUpsertSql : String :=
  "INSERT INTO \"_qed_migration_state\" (\"db_name\", \"table_name\", \"last_cursor\", \"rows_copied\", \"completed\") " ++
  "VALUES ($1, $2, $3, $4, $5) ON CONFLICT (\"db_name\", \"table_name\") DO UPDATE SET " ++
  "\"last_cursor\" = EXCLUDED.\"last_cursor\", \"rows_copied\" = EXCLUDED.\"rows_copied\", \"completed\" = EXCLUDED.\"completed\""

def copyDatabase (fromUrl toUrl : String) (target : DbSchemaSnap) (renames : List RenameSpec := [])
    (opts : ExecOpts := {}) (force : Bool := false) : IO (Except String CopyReport) := do
  if samePgEndpoint fromUrl toUrl then return .error "`--from` and `--to` point to the same PostgreSQL database (refusing to copy a database onto itself)"
  let targetHash := target.schemaHash
  withMigrationLock toUrl opts.ssrfGuard s!"qed_migrate:{target.name}" fun pingLock => ExceptT.run do
    let fromLive ← mapErrE "failed introspecting source DB" (introspectPgCatalog fromUrl opts.ssrfGuard (some target.name))
    let toLive ← mapErrE "failed introspecting target DB" (introspectPgCatalog toUrl opts.ssrfGuard (some target.name))
    liftP (validateCopyCompatibility fromLive target renames)
    if !force && toLive.appliedCopyHash? == some targetHash && (planMigration toLive target []).isEmpty then
      liftIO (opts.log s!"  ✓ target DB `{target.name}` already completed copy for schema hash {targetHash}; skipping copy"); return { skipped := true }
    let neededEncKeys := target.tables.flatMap fun t =>
      let tblRenames := renames.filter (·.table == t.name.raw)
      ((target.encCols.lookup t.name.raw).getD []).filterMap fun em => if tblRenames.any (·.newCol == em.colName) || !em.prevKeys.isEmpty then some (t.name.raw, em.colName) else none
    liftE (verifyEncryptionKeys target neededEncKeys); liftE (ensureLocalPgvectorIfNeeded toUrl target.extensions)
    let fromBypass := fromLive.runtimeRoleBypass
    let toBypass := toLive.runtimeRoleBypass
    let ledgerId ← liftE (ledgerBegin toUrl opts.ssrfGuard target.name targetHash "copy-to-new-db" s!"-- copy {target.name} ({target.tables.length} tables)")
    let disabledRlsRef ← liftIO (IO.mkRef ([] : List String))
    let toDdl (s : String) : EM Unit := liftE (PgWire.execDdl toUrl s opts.ssrfGuard)
    let toExec (s : String) (ps : Array SqlVal := #[]) : EM DbResult := liftE (PgWire.execParameterized toUrl s ps opts.ssrfGuard)
    let saveState (tbl : String) (cur : SqlVal) (rows : Nat) (done : Bool) : EM Unit :=
      discard <| toExec copyStateUpsertSql #[.text target.name, .text tbl, cur, .int (Int.ofNat rows), .bool done]
    let execOp (op : SchemaOp) : EM Unit := (op.toSqlSteps .atomic).forM fun st => toDdl st.sql
    let res ← liftIO do
      try ExceptT.run do
        let extDdl := renderDatabaseExtensionsDdl target.extensions
        if !extDdl.isEmpty then toDdl extDdl
        toDdl ensureCopyStateSql
        let (orderedTables, _) := topoSortTables target.tables
        orderedTables.forM fun t => do
          toDdl (renderCreateTableBare t)
          if !toBypass && liveTableHasRls toLive t.name.raw then
            toDdl s!"ALTER TABLE {t.name.quoteIdent} DISABLE ROW LEVEL SECURITY"; liftIO (disabledRlsRef.modify (t.name.raw :: ·))
        if force then
          let truncTbls := ", ".intercalate (orderedTables.reverse.map (·.name.quoteIdent))
          if !truncTbls.isEmpty then toDdl s!"TRUNCATE TABLE {truncTbls} CASCADE"
          discard <| toExec "DELETE FROM \"_qed_migration_state\" WHERE \"db_name\" = $1" #[.text target.name]
        let authCopied ← liftE (copyAuthUsersIfPresent fromUrl toUrl opts.ssrfGuard opts.batchSize opts.log pingLock)
        let lim := max 1 opts.batchSize
        let copyOneTable (t : TableSchema) : EM Nat := do
          let stRes ← toExec "SELECT \"last_cursor\", \"rows_copied\", \"completed\" FROM \"_qed_migration_state\" WHERE \"db_name\" = $1 AND \"table_name\" = $2" #[.text target.name, .text t.name.raw]
          if !force && (stRes.rows[0]?.map (cellBool · 2) |>.getD false) then
            let prevRows := ((stRes.rows[0]?.bind (cellInt? · 1)).getD 0).toNat
            liftIO (opts.log s!"  ▸ table `{t.name.raw}` already copied ({prevRows} rows, resumed)"); return prevRows
          let some srcTbl := fromLive.tables.find? (·.name == t.name.raw)
            | do liftIO (opts.log s!"  ▸ table `{t.name.raw}` is new (not in source DB); created empty"); saveState t.name.raw .null 0 true; return 0
          let tblRenames := renames.filter (·.table == t.name.raw); let encMetas := (target.encCols.lookup t.name.raw).getD []
          let colSources : List (ColumnSchema × Option (String × Option EncColMeta)) := t.columns.map fun c =>
            let cand := (tblRenames.find? (·.newCol == c.name.raw)).elim c.name.raw (·.oldCol)
            let srcName? := if srcTbl.columns.any (·.name == cand) then some cand else none
            (c, srcName?.map fun sn => (sn, (encMetas.find? (·.colName == c.name.raw)).bind fun em => if sn != c.name.raw || !em.prevKeys.isEmpty then some em else none))
          let srcPkCols := srcTbl.primaryKey
          let srcPkTypes := srcPkCols.map fun pk => (srcTbl.columns.find? (·.name == pk)).map (·.pgType) |>.getD "TEXT"
          let srcReadCols := (srcPkCols ++ colSources.filterMap fun (_, s?) => s?.map Prod.fst).eraseDups
          let srcColIdx (nm : String) : Nat := (srcReadCols.findIdx? (· == nm)).getD 0
          let srcPkIdxs : Array Nat := srcPkCols.toArray.map srcColIdx
          let colPlans : Array (SqlVal ⊕ (Nat × Option (EncColMeta × ByteArray × ByteArray))) :=
            (colSources.map fun (col, src?) => match src? with
              | none => Sum.inl (parseCopyDefaultText col)
              | some (sn, none) => Sum.inr (srcColIdx sn, none)
              | some (sn, some em) => Sum.inr (srcColIdx sn, some (em, s!"{t.name.raw}.{sn}".toUTF8, s!"{t.name.raw}.{col.name.raw}".toUTF8))).toArray
          let srcHasRls := srcTbl.rlsEnabled || srcTbl.rlsForced
          let selColsSql := ", ".intercalate (srcReadCols.zipIdx.map fun (cn, i) => s!"{t.name.quoteIdent}.{quotePgIdent cn}::text AS \"_c{i}\"")
          let transformBatch (rows : Array DbRow) : EM (Array SqlVal) :=
            rows.foldlM (init := Array.mkEmpty (rows.size * colPlans.size)) fun acc row => colPlans.foldlM (init := acc) fun a plan => match plan with
              | .inl defVal => return a.push defVal
              | .inr (idx, none) => return a.push (row.getD idx .null)
              | .inr (idx, some (em, oldAad, newAad)) => a.push <$> liftE (reencryptCell em oldAad newAad (row.getD idx .null))
          if srcPkCols.isEmpty then
            let totalCopied ← liftE <| withPgTxConn toUrl opts.ssrfGuard true do
              txSimple s!"TRUNCATE TABLE {t.name.quoteIdent}"
              let tot ← runKeysetBatches lim s!"copy of PK-less table `{t.name.raw}`" fun _ off => do
                pingLock
                let srcRes ← ExceptT.mk (readSourceBatch fromUrl opts.ssrfGuard fromBypass srcHasRls opts.lockTimeoutMs t.name.raw s!"SELECT {selColsSql} FROM {t.name.quoteIdent} ORDER BY ctid ASC LIMIT {lim} OFFSET {off}" #[])
                if srcRes.rows.isEmpty then return (0, none)
                let flatParams ← ExceptT.mk (transformBatch srcRes.rows).run
                writeParamChunks srcRes.rows.size t.columns.length flatParams (mkBulkInsertSql t.name t.columns · []) fun sql ps => discard <| txQuery sql ps
                return (srcRes.rows.size, none)
              discard <| txQuery copyStateUpsertSql #[.text target.name, .text t.name.raw, .null, .int (Int.ofNat tot), .bool true]
              return tot
            liftIO (opts.log s!"  ▸ copied table `{t.name.raw}` (no PK, atomic): {totalCopied} row(s)"); return totalCopied
          else
            let initCur? : Option (Array SqlVal) := if force then none else stRes.rows[0]?.bind (cellStr? · 0) |>.bind fun raw =>
              (Json.parse raw >>= (fromJson (α := Array SqlVal))).toOption.bind fun a => if a.size == srcPkCols.length && !a.isEmpty then some a else none
            let initRows := if force || initCur?.isNone then 0 else ((stRes.rows[0]?.bind (cellInt? · 1)).getD 0).toNat
            let orderSql := ", ".intercalate (srcPkCols.map fun c => s!"{t.name.quoteIdent}.{quotePgIdent c} ASC")
            let totalRows ← runKeysetBatches lim s!"copy of table `{t.name.raw}`" (initCur? := initCur?) (initTotal := initRows) fun cur? copied => do
              liftIO pingLock
              let whereCl := if cur?.isSome then s!" WHERE {mkKeysetGtClause srcPkCols 1 (some srcPkTypes)}" else ""
              let srcRes ← liftE (readSourceBatch fromUrl opts.ssrfGuard fromBypass srcHasRls opts.lockTimeoutMs t.name.raw s!"SELECT {selColsSql} FROM {t.name.quoteIdent}{whereCl} ORDER BY {orderSql} LIMIT {lim}" (cur?.getD #[]))
              if srcRes.rows.isEmpty then saveState t.name.raw .null copied true; return (0, none)
              let flatParams ← transformBatch srcRes.rows; let nRows := srcRes.rows.size
              writeParamChunks nRows t.columns.length flatParams (mkBulkInsertSql t.name t.columns · t.effectivePk) fun sql ps => discard <| toExec sql ps
              let nextCur := srcPkIdxs.map fun idx => srcRes.rows[nRows - 1]!.getD idx .null
              saveState t.name.raw (.text (toJson nextCur).render) (copied + nRows) (nRows < lim)
              return (nRows, some nextCur)
            liftIO (opts.log s!"  ▸ copied table `{t.name.raw}`: {totalRows} row(s)"); return totalRows
        let (tblsDone, totalRows) ← orderedTables.foldlM (init := (0, 0)) fun (tc, rc) t => return (tc + 1, rc + (← copyOneTable t))
        liftE (syncTableSequences toUrl opts.ssrfGuard orderedTables)
        target.backfills.forM fun bf => do
          if let some tbl := target.tables.find? (·.name.raw == bf.table) then
            let n ← liftE (runBatchedBackfill toUrl opts.ssrfGuard toBypass false tbl bf opts.batchSize opts.lockTimeoutMs opts.stmtTimeoutMs opts.retries pingLock)
            liftIO (opts.log s!"  ▸ backfill `{bf.table}` on target: {n} row(s)")
        orderedTables.forM fun t => do
          t.columns.forM fun col => do
            if col.isUnique && !col.isPrimaryKey then execOp (.addUnique t.name.raw col.name.raw)
            if let some chk := col.checkSql? then execOp (.addCheck t.name.raw (colChkConName t.name.raw col.name.raw) chk)
          t.indexes.zipIdx.forM fun (idx, i) => execOp (.createIndex t.name (t.idxName i) idx)
        orderedTables.forM fun t => do
          t.columns.forM fun col => do if let some (rt, rc) := col.references? then execOp (.addForeignKey t.name.raw col.name.raw rt.raw rc.raw col.onDelete)
          t.checks.zipIdx.forM fun (expr, i) => execOp (.addCheck t.name.raw (t.chkName i) expr)
        if !target.rlsFns.isEmpty then
          let fnStmts := target.rlsFns.flatMap (·.renderCreateSql opts.runtimeRole?)
          if !fnStmts.isEmpty then toDdl (";\n".intercalate fnStmts ++ ";\n")
        orderedTables.forM fun t => do
          if t.hasAnyRls then let stmts := t.renderPostgresRlsSync [] (!target.usesTwoRoleRls); if !stmts.isEmpty then toDdl (";\n".intercalate stmts ++ ";\n")
        if target.usesTwoRoleRls then
          if let some rRole := opts.runtimeRole? then liftE (grantTwoRoleRuntimePrivileges toUrl opts.ssrfGuard rRole target.tables target.rlsFns)
        liftIO (disabledRlsRef.set [])
        orderedTables.forM fun t => do
          if let some srcTbl := fromLive.tables.find? (·.name == t.name.raw) then
            let srcCnt ← liftE (countTableRows fromUrl opts.ssrfGuard fromBypass (srcTbl.rlsEnabled || srcTbl.rlsForced) opts.lockTimeoutMs t.name.raw)
            let tgtCnt ← liftE (countTableRows toUrl opts.ssrfGuard toBypass t.hasAnyRls opts.lockTimeoutMs t.name.raw)
            if srcCnt != tgtCnt then throw s!"row count parity mismatch on `{t.name.raw}`: source has {srcCnt}, target has {tgtCnt}"
        liftIO (opts.log s!"  ✓ verified row-count parity across {tblsDone} table(s)")
        return { skipped := false, tablesCopied := tblsDone, rowsCopied := totalRows, authUsersCopy := authCopied }
      finally (← disabledRlsRef.get).forM fun tn => discard <| PgWire.execDdl toUrl s!"ALTER TABLE {quotePgIdent tn} ENABLE ROW LEVEL SECURITY" opts.ssrfGuard
    liftIO (clearPoolForUrl toUrl opts.ssrfGuard)
    match res with
    | .ok rep => liftIO (ledgerFinish toUrl opts.ssrfGuard ledgerId "applied" none (some (toJson (target.toAppliedMeta [])).render)); return rep
    | .error e => liftIO (ledgerFinish toUrl opts.ssrfGuard ledgerId "failed" (some e) none); throw e

def resetDevDatabase (url : String) (ssrfGuard : Bool) (target : DbSchemaSnap) : IO (Except String Unit) := ExceptT.run do
  let liveRes ← liftE (PgWire.execParameterized url
    "SELECT c.relname FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relkind IN ('r', 'p') ORDER BY c.relname" #[] ssrfGuard (isReadOnly := true))
  let allTbls := (liveRes.rows.toList.filterMap (cellStr? · 0) ++ target.tables.map (·.name.raw) ++ internalTableNames).eraseDups
  let fnRes ← liftE (PgWire.execParameterized url
    "SELECT p.proname, pg_catalog.pg_get_function_identity_arguments(p.oid) FROM pg_proc p JOIN pg_namespace n ON n.oid = p.pronamespace WHERE n.nspname = current_schema() AND (p.proname LIKE 'qed_rls_upd_%' OR p.proname LIKE 'qed_fn_%' OR p.proname LIKE 'qed_by_%' OR p.proname LIKE 'qed_cnt_%')" #[] ssrfGuard (isReadOnly := true))
  let drops := (allTbls.map fun tn => s!"DROP TABLE IF EXISTS {quotePgIdent tn} CASCADE") ++
    ((fnRes.rows.toList.filterMap fun r => (cellStr? r 0).map fun nm => (nm, (cellStr? r 1).getD "")).eraseDups.map fun (fn, sig) => s!"DROP FUNCTION IF EXISTS {quotePgIdent fn}({sig}) CASCADE")
  if !drops.isEmpty then liftE (PgWire.execDdl url (";\n".intercalate drops ++ ";\n") ssrfGuard)

end Qed.Server.Db.MigrateExec

end
