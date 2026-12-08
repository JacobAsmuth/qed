module
prelude
public import Qed
import QedTests.DbChecksCore
import QedTests.CheckHelper

@[expose] public section
open Qed

namespace DbChecks

/-! ## Issue #22 Item 2: `SqlIdent.ofString?`, `sql!"..."`, Dynamic Read-Only `Db.postgres`, & `pg_catalog` Introspection -/

fn parseDbIdent(s: String) -> SqlIdent?:
  ensures result.isSome == Qed.Server.Db.isSafeSqlIdent(s)
  example okIdent: parseDbIdent("public_users_2").isSome == true
  example rejectEmpty: parseDbIdent("") == none
  example rejectInject: parseDbIdent("users; DROP TABLE users") == none
  example rejectLeadDigit: parseDbIdent("1users") == none
  example rejectTooLong: parseDbIdent("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa") == none
  return Db.sqlIdent?(s)

fn parseDbIdentDirect(s: String) -> SqlIdent?:
  ensures result.isSome == Qed.Server.Db.isSafeSqlIdent(s)
  return SqlIdent.ofString?(s)

fn defaultBrowserCols() -> SqlIdent[]:
  example colCount: defaultBrowserCols.size == 3
  return [sql!"id", sql!"email", sql!"created_at"]

example : (Qed.Server.Db.SqlQuery.countSchema sql!"public" sql!"users" .litTrue).compile.1 ==
    "SELECT COUNT(*) FROM \"public\".\"users\" WHERE TRUE" := rfl
example : (Qed.Server.Db.SqlQuery.selectSchema sql!"public" sql!"users" [sql!"id", sql!"email"] .litTrue [] (some 25) none).compile.1 ==
    "SELECT \"id\", \"email\" FROM \"public\".\"users\" WHERE TRUE LIMIT 25" := by dsimp only [Qed.Server.Db.SqlQuery.compile]; cbv
example : (Qed.Server.Db.SqlQuery.selectSchema sql!"public" sql!"users" [] .litTrue [] none none).compile.1 ==
    "SELECT * FROM \"public\".\"users\" WHERE TRUE" := rfl
example : (Qed.fromJson (α := Qed.Server.Db.SqlIdent) (Qed.toJson sql!"audit_logs")) = .ok sql!"audit_logs" := rfl
example : (Qed.fromJson (α := Qed.Server.Db.SqlIdent) (.str "bad;ident")).isOk = false := rfl
example : (Qed.FromProto.fromProtoMsg (α := Qed.Server.Db.SqlIdent) (Qed.ToProto.toProtoMsg sql!"audit_logs")) = .ok sql!"audit_logs" := rfl

server stateless PgBrowserApi:
  readOnly rpc listSchemas(url: String) -> String[]!:
    noDbWrite, noHttp
    let pg = Db.postgres(url)
    return await pg.listSchemas()?

  readOnly rpc listPublicTables(url: String) -> PgTableInfo[]!:
    noDbWrite, noHttp
    let pg = Db.postgres(url, ssrfGuard = true)
    return await pg.listTables("public")?

  readOnly rpc inspectTable(url: String, scName: String, tblName: String) -> (PgColumnInfo[], PgIndexInfo[], PgConstraintInfo[], PgTableStat[], Nat)!:
    noDbWrite, noHttp
    let pg = Db.postgres(url, ssrfGuard = true, name = "browser_pg")
    let sc = Db.sqlIdent?(scName)?
    let tn = Db.sqlIdent?(tblName)?
    let cols = await pg.listColumns(tn, scName)?
    let idxs = await pg.listIndexes(tn, scName)?
    let keys = await pg.listKeyColumns(tn, scName)?
    let stats = await pg.listTableStats(scName)?
    let n = await pg.countRowsInSchema(sc, tn)?
    return (cols, idxs, keys, stats, n)

  readOnly rpc previewTable(url: String, sc: SqlIdent, tbl: SqlIdent) -> DbRow[]!:
    noDbWrite, noHttp
    let pg = Db.postgres(url)
    return await pg.selectSchema(sc, tbl, [sql!"id", sql!"email"])?

service PgBrowserSvc:
  readOnly fn listTablesIn(url: String, scName: String) -> PgTableInfo[]!:
    noDbWrite, noHttp
    let pg = Db.postgres(url)
    return await pg.listTables(scName)?

  readOnly fn sampleRows(url: String, tbl: SqlIdent) -> (Nat, DbRow[])!:
    noDbWrite, noHttp
    let pg = Db.postgres(url)
    let n = await pg.countRows(tbl)?
    let rows = await pg.selectRows(tbl, 10, 0)?
    return (n, rows)

private def pgBrowserEvalState : Qed.Server.Eval.EvalState Unit :=
  let db0 : Qed.Server.Eval.MemDb := {}
  let db1 := db0.seedEncoded "information_schema.schemata" ["schema_name"]
    [[(sql!"schema_name", .text "public")]]
  let db2 := db1.seedEncoded "pg_catalog.pg_tables" ["schemaname", "tablename", "tableowner"]
    [[(sql!"schemaname", .text "public"), (sql!"tablename", .text "users"), (sql!"tableowner", .text "postgres")]]
  let db3 := db2.seedEncoded "information_schema.columns"
    ["table_schema", "table_name", "column_name", "data_type", "is_nullable", "column_default", "ordinal_position"]
    [[(sql!"table_schema", .text "public"), (sql!"table_name", .text "users"),
      (sql!"column_name", .text "id"), (sql!"data_type", .text "bigint"),
      (sql!"is_nullable", .text "NO"), (sql!"column_default", .null), (sql!"ordinal_position", .int 1)]]
  let db4 := db3.seedEncoded "pg_catalog.pg_indexes" ["schemaname", "tablename", "indexname", "indexdef"]
    [[(sql!"schemaname", .text "public"), (sql!"tablename", .text "users"),
      (sql!"indexname", .text "users_pkey"), (sql!"indexdef", .text "CREATE UNIQUE INDEX users_pkey ON public.users (id)")]]
  let db5 := db4.seedEncoded "information_schema.key_column_usage" ["table_schema", "table_name", "constraint_name", "column_name", "ordinal_position"]
    [[(sql!"table_schema", .text "public"), (sql!"table_name", .text "users"),
      (sql!"constraint_name", .text "users_pkey"), (sql!"column_name", .text "id"), (sql!"ordinal_position", .int 1)]]
  let db6 := db5.seedEncoded "pg_catalog.pg_stat_user_tables" ["schemaname", "relname", "n_live_tup"]
    [[(sql!"schemaname", .text "public"), (sql!"relname", .text "users"), (sql!"n_live_tup", .int 2)]]
  let db7 := db6.seedEncoded "public.users" ["id", "email"]
    [[(sql!"id", .int 1), (sql!"email", .text "ada@qed.dev")],
     [(sql!"id", .int 2), (sql!"email", .text "grace@qed.dev")]]
  let db8 := db7.seedEncoded "users" ["id", "email"]
    [[(sql!"id", .int 1), (sql!"email", .text "ada@qed.dev")]]
  { shared := (), db := db8 }

example :
    (Qed.Server.Eval.evalProg {} pgBrowserEvalState (PgBrowserApi.listSchemas_handler {} "postgres://localhost/app")).value
      = .ok #["public"] := by
  simp only [PgBrowserApi.listSchemas_handler, Qed.Server.Db.PgHandle.listSchemas, Qed.Server.Db.PgHandle.runReadOnly, Qed.Server.Db.PgHandle.connect_config]; rfl
example :
    (Qed.Server.Eval.evalProg {} pgBrowserEvalState (PgBrowserApi.listPublicTables_handler {} "postgres://localhost/app")).value
      = .ok #[{ schemaName := "public", name := "users", owner := "postgres" }] := by
  simp only [PgBrowserApi.listPublicTables_handler, Qed.Server.Db.PgHandle.listTables, Qed.Server.Db.PgHandle.runReadOnly, Qed.Server.Db.PgHandle.connect_config]; rfl
example :
    (Qed.Server.Eval.evalProg {} pgBrowserEvalState (PgBrowserApi.inspectTable_handler {} "postgres://localhost/app" "public" "users")).value
      = .ok (#[{ name := "id", dataType := "bigint", nullable := false, defaultExpr := none, ordinalPos := 1 }],
             #[{ name := "users_pkey", definition := "CREATE UNIQUE INDEX users_pkey ON public.users (id)" }],
             #[{ name := "users_pkey", columnName := "id", ordinalPos := 1 }],
             #[{ schemaName := "public", name := "users", liveRows := 2 }],
             2) := by
  simp only [PgBrowserApi.inspectTable_handler, Qed.Server.Db.PgHandle.listColumns, Qed.Server.Db.PgHandle.listIndexes, Qed.Server.Db.PgHandle.listKeyColumns, Qed.Server.Db.PgHandle.listTableStats, Qed.Server.Db.PgHandle.countRowsInSchema, Qed.Server.Db.PgHandle.runReadOnly, Qed.Server.Db.PgHandle.connect_config]; rfl
example :
    (Qed.Server.Eval.evalProg {} pgBrowserEvalState (PgBrowserApi.inspectTable_handler {} "postgres://localhost/app" "public; DROP TABLE users" "users")).value
      = .error (Qed.Server.ApiError.notFound "optional value was empty") := by
  simp only [PgBrowserApi.inspectTable_handler, Qed.Server.Db.PgHandle.listColumns, Qed.Server.Db.PgHandle.listIndexes, Qed.Server.Db.PgHandle.listKeyColumns, Qed.Server.Db.PgHandle.listTableStats, Qed.Server.Db.PgHandle.countRowsInSchema, Qed.Server.Db.PgHandle.runReadOnly, Qed.Server.Db.PgHandle.connect_config]; rfl
example :
    (Qed.Server.Eval.evalProg {} pgBrowserEvalState (PgBrowserApi.previewTable_handler {} "postgres://localhost/app" sql!"public" sql!"users")).value
      = .ok #[#[.int 1, .text "ada@qed.dev"], #[.int 2, .text "grace@qed.dev"]] := by
  simp only [PgBrowserApi.previewTable_handler, Qed.Server.Db.PgHandle.selectSchema, Qed.Server.Db.PgHandle.runReadOnly, Qed.Server.Db.PgHandle.connect_config]; rfl
example :
    (Qed.Server.Eval.evalProg {} pgBrowserEvalState (PgBrowserSvc.listTablesIn "postgres://localhost/app" "public")).value
      = .ok #[{ schemaName := "public", name := "users", owner := "postgres" }] := by
  simp only [PgBrowserSvc.listTablesIn, Qed.Server.Db.PgHandle.listTables, Qed.Server.Db.PgHandle.runReadOnly, Qed.Server.Db.PgHandle.connect_config]; rfl
example :
    (Qed.Server.Eval.evalProg {} pgBrowserEvalState (PgBrowserSvc.sampleRows "postgres://localhost/app" sql!"users")).value
      = .ok (1, #[#[.int 1, .text "ada@qed.dev"]]) := by
  simp only [PgBrowserSvc.sampleRows, Qed.Server.Db.PgHandle.countRows, Qed.Server.Db.PgHandle.selectRows, Qed.Server.Db.PgHandle.runReadOnly, Qed.Server.Db.PgHandle.connect_config]; rfl

check_decls [parseDbIdent_ensures, parseDbIdent_example_okIdent, parseDbIdent_example_rejectEmpty,
  parseDbIdent_example_rejectInject, parseDbIdent_example_rejectLeadDigit, parseDbIdent_example_rejectTooLong,
  parseDbIdentDirect_ensures, defaultBrowserCols_example_colCount,
  PgBrowserApi.listSchemas_contract_1, PgBrowserApi.listPublicTables_contract_1,
  PgBrowserApi.inspectTable_contract_1, PgBrowserApi.previewTable_contract_1,
  PgBrowserSvc.listTablesIn_contract_1, PgBrowserSvc.sampleRows_contract_1]

expect_err "Server.Db.isSafeSqlIdent \"users; DROP TABLE users\" = true" in
  fn badSqlIdentLit() -> SqlIdent:
    return sql!"users; DROP TABLE users"

expect_err "Tactic `decide` proved that the proposition" in
  def badPgWriteQuery : Qed.Server.ThreadProg Unit (Except Qed.Server.ApiError Qed.Server.Db.DbResult) :=
    (Qed.Server.Db.postgres "postgres://localhost/app").queryReadOnly (.delete sql!"users" .litTrue [])

/-! ## Phase 1 Policy Expressiveness: `database fn`, Two-State `policy update`, `policy count`, `policy readMeta`, `policy read(cols) [by ...]` -/
database CloudPolicyDb:
  local
  migrationUrl local
  fn isOperator() -> Bool:
    any op in operators: some(op.userId) == ctx.userId
  fn accountExists(uid: String) -> Bool:
    any a in accounts: a.id == uid
  fn canReadApp(appId: String, ownerId: String) -> Bool:
    some(ownerId) == ctx.userId or
    (any m in app_members: m.appId == appId and some(m.userId) == ctx.userId and m.status == "accepted")
  fn canAdminApp(appId: String, ownerId: String) -> Bool:
    some(ownerId) == ctx.userId or
    (any m in app_members: m.appId == appId and some(m.userId) == ctx.userId and m.status == "accepted" and m.role == "admin")
  fn canReadOrOp(appId: String, ownerId: String) -> Bool:
    return canReadApp(appId, ownerId) or isOperator()

  table operators:
    userId : String primaryKey immutable where 1 <= userId.length <= 64
    policy read requires some(row.userId) == ctx.userId
    policy insert, update, delete requires ctx.principal == .system("ops")
  table accounts:
    id       : String primaryKey immutable where 1 <= id.length <= 64
    email    : String unique where 3 <= email.length <= 128
    spendCap : Nat
    policy read requires some(row.id) == ctx.userId or isOperator()
    policy read(id, email) by email requires ctx.userId != none
    policy read(id, spendCap) requires
      some(row.id) == ctx.userId or
      (any a in apps: a.ownerId == row.id and canReadApp(a.id, a.ownerId))
    policy insert, update, delete requires some(row.id) == ctx.userId or isOperator()
  table apps:
    id        : String primaryKey immutable where 1 <= id.length <= 64
    ownerId   : String where 1 <= ownerId.length <= 64
    name      : String where 1 <= name.length <= 120
    suspended : Bool
    policy read requires canReadOrOp(row.id, row.ownerId)
    policy insert requires some(row.ownerId) == ctx.userId
    policy update requires
      (canAdminApp(old.id, old.ownerId) and row.ownerId == old.ownerId) or
      (some(old(row.ownerId)) == ctx.userId and accountExists(row.ownerId)) or
      isOperator()
    policy delete requires some(row.ownerId) == ctx.userId or isOperator()
    example app1: id = "a1", ownerId = "alice", name = "Alpha", suspended = false
    example app1ForBob from app1: ownerId = "bob"
    example app1ForCharlie from app1: ownerId = "charlie"
    example update ownerCanTransfer:
      user = "alice"
      old = app1
      row = app1ForBob
      db accounts = [{ id = "bob", email = "bob@qed.dev", spendCap = 5000 }]
    rejects update adminCannotHijackOwner:
      user = "charlie"
      old = app1
      row = app1ForCharlie
      db app_members = [{ id = "m1", appId = "a1", userId = "charlie", role = "admin", status = "accepted" }]
      db accounts = [{ id = "charlie", email = "c@qed.dev", spendCap = 0 }]
    example update operatorCanSuspend:
      user = "op1"
      old = app1
      row = app1
      db operators = [{ userId = "op1" }]
  table app_members:
    id     : String primaryKey immutable where 1 <= id.length <= 64
    appId  : String immutable references apps(id) onDelete cascade
    userId : String immutable where 1 <= userId.length <= 64
    role   : String where role in ["admin", "viewer"]
    status : String where status in ["accepted", "pending"]
    policy read, write requires ctx.userId != none
  table app_dbs:
    id      : String primaryKey immutable where 1 <= id.length <= 64
    appId   : String immutable references apps(id) onDelete cascade
    ownerId : String where 1 <= ownerId.length <= 64
    managed : Bool
    policy read requires canReadApp(row.appId, row.ownerId)
    policy count requires
      canReadApp(row.appId, row.ownerId) or
      (any a in apps: a.ownerId == row.ownerId and canReadApp(a.id, a.ownerId))
    policy insert, update, delete requires canAdminApp(row.appId, row.ownerId)
    example db2: id = "db2", appId = "a2", ownerId = "alice", managed = true
    example count collabCanCountOwnersOtherAppDb:
      user = "dave"
      row = db2
      db apps = [{ id = "a1", ownerId = "alice", name = "Alpha", suspended = false }]
      db app_members = [{ id = "m2", appId = "a1", userId = "dave", role = "viewer", status = "accepted" }]
    rejects read collabCannotReadOwnersOtherAppDb:
      user = "dave"
      row = db2
      db apps = [CloudPolicyDb.apps.mk("a1", "alice", "Alpha", false)]
      db app_members = [CloudPolicyDb.app_members.mk("m2", "a1", "dave", "viewer", "accepted")]
  table app_secrets:
    id      : String primaryKey immutable where 1 <= id.length <= 64
    appId   : String immutable references apps(id) onDelete cascade
    ownerId : String where 1 <= ownerId.length <= 64
    label   : String where 1 <= label.length <= 64
    secret  : encrypted(String, key = env("CP_SEC_KEY", "cp-dev-secret-key-32")) where 1 <= secret.length <= 200
    policy read requires canAdminApp(row.appId, row.ownerId)
    policy readMeta requires canReadApp(row.appId, row.ownerId)
    policy insert, update, delete requires canAdminApp(row.appId, row.ownerId)
    example sec1:
      id = "s1"
      appId = "a1"
      ownerId = "alice"
      label = "API_KEY"
      secret = "shh"
    example readMeta viewerCanReadSecretMeta:
      user = "dave"
      row = sec1
      db app_members = [{ id = "m2", appId = "a1", userId = "dave", role = "viewer", status = "accepted" }]
    rejects read viewerCannotReadSecretValue:
      user = "dave"
      row = sec1
      db app_members = [{ id = "m2", appId = "a1", userId = "dave", role = "viewer", status = "accepted" }]

server stateless CloudPolicyApi:
  use db : CloudPolicyDb
  rpc seedOperator(userId: String) -> CloudPolicyDb.operators!:
    requires ctx.principal == .system("ops"), 1 <= userId.length <= 64
    return await db.operators.insert(userId = userId)?
  rpc seedAccount(id: String, email: String, spendCap: Nat) -> CloudPolicyDb.accounts!:
    requires auth, 1 <= id.length <= 64, 3 <= email.length <= 128
    return await db.accounts
      .where(r => some(r.id) == ctx.userId or db.isOperator())
      .insert(id = id, email = email, spendCap = spendCap)?
  rpc createApp(id: String, name: String) -> CloudPolicyDb.apps!:
    requires auth(uid), 1 <= id.length <= 64, 1 <= name.length <= 120, 1 <= uid.length <= 64
    return await db.apps.insert(id = id, ownerId = uid, name = name, suspended = false)?
  rpc addMember(id: String, appId: String, userId: String, role: String, status: String) -> CloudPolicyDb.app_members!:
    requires auth, 1 <= id.length <= 64, 1 <= userId.length <= 64, role in ["admin", "viewer"], status in ["accepted", "pending"]
    return await db.app_members.insert(id = id, appId = appId, userId = userId, role = role, status = status)?
  rpc addAppDb(id: String, appId: String, ownerId: String, managed: Bool) -> CloudPolicyDb.app_dbs!:
    requires auth, 1 <= id.length <= 64, 1 <= ownerId.length <= 64
    return await db.app_dbs.where(r => db.canAdminApp(r.appId, r.ownerId)).insert(id = id, appId = appId, ownerId = ownerId, managed = managed)?
  rpc addSecret(id: String, appId: String, ownerId: String, label: String, secretVal: String) -> CloudPolicyDb.app_secrets!:
    requires auth, 1 <= id.length <= 64, 1 <= ownerId.length <= 64, 1 <= label.length <= 64, 1 <= secretVal.length <= 200
    return await db.app_secrets.where(r => db.canAdminApp(r.appId, r.ownerId)).insert(id = id, appId = appId, ownerId = ownerId, label = label, secret = secretVal)?
  -- Uses `fn` inside `.where` + two-state `policy update` keeping `ownerId` unchanged
  rpc renameApp(appId: String, newName: String) -> CloudPolicyDb.apps?!:
    requires auth, 1 <= newName.length <= 120
    return await db.apps.where(r => r.id == appId and db.canAdminApp(r.id, r.ownerId)).updateOne({ name = newName })?
  -- Two-state `policy update` transferring ownership to a verified existing account
  rpc transferApp(appId: String, nextOwnerId: String) -> CloudPolicyDb.apps?!:
    requires auth, 1 <= nextOwnerId.length <= 64
    return await db.apps
      .where(r => r.id == appId and some(r.ownerId) == ctx.userId and db.accountExists(nextOwnerId))
      .updateOne({ ownerId = nextOwnerId })?
  -- Operator suspension via `database fn isOperator()`
  rpc operatorSuspendApp(appId: String, suspended: Bool) -> CloudPolicyDb.apps?!:
    requires auth
    return await db.apps.where(r => r.id == appId and db.isOperator()).updateOne({ suspended = suspended })?
  -- Exact-key email lookup via `policy read(id, email) by email`
  readOnly rpc lookupUserIdByEmail(email: String) -> (String, String)?!:
    requires auth
    return await db.accounts.where(r => r.email == email).columns(["id", "email"]).findOne()?
  -- Collaborator reads owner's spendCap via `policy read(id, spendCap)` (nested `db.canReadApp` inside `any a in apps:`)
  readOnly rpc getOwnerSpendCap(ownerId: String) -> (String, Nat)?!:
    requires auth
    return await db.accounts
      .where(r => r.id == ownerId and (any a in apps: a.ownerId == r.id and db.canReadApp(a.id, a.ownerId)))
      .columns(["id", "spendCap"]).findOne()?
  -- Full-row read disjunct still works when selecting a column subset
  readOnly rpc getSelfAccountId() -> String?!:
    requires auth(uid)
    return await db.accounts.where(r => r.id == uid).columns("id").findOne()?
  -- Operator reads all accounts via `db.isOperator()`
  readOnly rpc listAllAccountsAsOp() -> CloudPolicyDb.accounts[]!:
    requires auth
    return await db.accounts.where(r => db.isOperator()).orderBy("id").select()?
  -- Collaborator counts ALL of owner's managed DBs via `policy count`
  readOnly rpc countOwnerManagedDbs(ownerId: String) -> Nat!:
    requires auth
    return await db.app_dbs.where(r => r.ownerId == ownerId and r.managed == true and (any a in apps: a.ownerId == r.ownerId and db.canReadApp(a.id, a.ownerId))).count()?
  -- Viewer reads secret metadata via `policy readMeta`
  readOnly rpc listSecretMeta(appId: String) -> CloudPolicyDb.app_secrets.Meta[]!:
    requires auth
    return await db.app_secrets.where(r => r.appId == appId and db.canReadApp(r.appId, r.ownerId)).orderBy("id").selectMeta()?
  -- Multi-row `ColReadPolicy` (`policy read(id, spendCap)`) authorizes `groupBy("id").sum("spendCap")`
  readOnly rpc sumSpendCapByOwner(ownerId: String) -> (String, Nat)[]!:
    requires auth
    return await db.accounts
      .where(r => r.id == ownerId and (any a in apps: a.ownerId == r.id and db.canReadApp(a.id, a.ownerId)))
      .groupBy("id").sum("spendCap")?
  example ownerTransfersAppToExistingAccount:
    with user = "alice"
    with db db.accounts = [{ id = "alice", email = "a@qed.dev", spendCap = 1000 }, { id = "bob", email = "b@qed.dev", spendCap = 2000 }]
    with db db.apps = [{ id = "a1", ownerId = "alice", name = "Alpha", suspended = false }]
    call transferApp("a1", "bob")
    expect ok
    expect result.map(o => o.map(a => a.ownerId)) == .ok(some("bob"))
  example transferToNonexistentAccountNoOps:
    with user = "alice"
    with db db.accounts = [{ id = "alice", email = "a@qed.dev", spendCap = 1000 }]
    with db db.apps = [{ id = "a1", ownerId = "alice", name = "Alpha", suspended = false }]
    call transferApp("a1", "ghost")
    expect ok(none)
  example lookupEmailAndCollabSpendCapAndCount:
    with user = "dave"
    with db db.apps = [{ id = "a1", ownerId = "alice", name = "Alpha", suspended = false }]
    with db db.app_members = [{ id = "m1", appId = "a1", userId = "dave", role = "viewer", status = "accepted" }]
    with db db.app_dbs = [{ id = "db1", appId = "a1", ownerId = "alice", managed = true }, { id = "db2", appId = "a2", ownerId = "alice", managed = true }]
    call countOwnerManagedDbs("alice")
    expect ok(2)

-- Negative compile-time tests for Phase 1 policy expressiveness & groupBy RLS
bad_db_auth "update policy `CloudPolicyDb.apps.update`" CloudPolicyDb adminHijackOwner(appId: String) -> CloudPolicyDb.apps?! || 1 <= uid.length <= 64 : return await db.apps.where(r => r.id == appId and db.canAdminApp(r.id, r.ownerId)).updateOne({ ownerId = uid })?
bad_db_auth "update policy `CloudPolicyDb.apps.update`" CloudPolicyDb transferWithoutTargetCheck(appId: String, nextOwnerId: String) -> CloudPolicyDb.apps?! || 1 <= nextOwnerId.length <= 64 : return await db.apps.where(r => r.id == appId and some(r.ownerId) == ctx.userId).updateOne({ ownerId = nextOwnerId })?
bad_db_auth "requires `.findOne()` with an exact top-level `r.<col> == <val>` filter" CloudPolicyDb enumerateEmailsSelect(email: String) -> (String, String)[]! : return await db.accounts.where(r => r.email == email).columns(["id", "email"]).select()?
bad_db_auth "requires `.findOne()` with an exact top-level `r.<col> == <val>` filter" CloudPolicyDb enumerateEmailsOr(email: String) -> (String, String)?! : return await db.accounts.where(r => r.email == email or r.id != "").columns(["id", "email"]).findOne()?
bad_db_auth "read policy `CloudPolicyDb.accounts.read`" CloudPolicyDb leakSpendCapByEmail(email: String) -> (String, String, Nat)?! : return await db.accounts.where(r => r.email == email).columns(["id", "email", "spendCap"]).findOne()?
bad_db_auth "read policy `CloudPolicyDb.accounts.read`" CloudPolicyDb leakFullAccountByEmail(email: String) -> CloudPolicyDb.accounts?! : return await db.accounts.where(r => r.email == email).findOne()?
bad_db_auth "read policy `CloudPolicyDb.app_dbs.read`" CloudPolicyDb collabSelectOtherAppDbs(ownerId: String) -> CloudPolicyDb.app_dbs[]! : return await db.app_dbs.where(r => r.ownerId == ownerId and (any a in apps: a.ownerId == r.ownerId and db.canReadApp(a.id, a.ownerId))).select()?
bad_db_auth "read policy `CloudPolicyDb.app_dbs.read`" CloudPolicyDb collabGroupByCountOnlyPolicy(ownerId: String) -> (String, Nat)[]! : return await db.app_dbs.where(r => r.ownerId == ownerId and (any a in apps: a.ownerId == r.ownerId and db.canReadApp(a.id, a.ownerId))).groupBy("appId").count()?
bad_db_auth "read policy `CloudPolicyDb.accounts.read`" CloudPolicyDb groupByByColPolicy(email: String) -> (String, Nat)[]! : return await db.accounts.where(r => r.email == email).groupBy("email").count()?
bad_db_auth "read policy `CloudPolicyDb.app_secrets.read`" CloudPolicyDb viewerSelectSecrets(appId: String) -> CloudPolicyDb.app_secrets[]! : return await db.app_secrets.where(r => r.appId == appId and db.canReadApp(r.appId, r.ownerId)).select()?
bad_db_auth "cannot use encrypted column `app_secrets.secret` in `.groupBy(...)`" CloudPolicyDb groupByEncrypted() -> (String, Nat)[]! : return await db.app_secrets.where(r => db.canAdminApp(r.appId, r.ownerId)).groupBy("secret").count()?
bad_db_auth "must reference a grouped column" CloudPolicyDb groupByBadOrderBy() -> (String, Nat)[]! : return await db.apps.where(r => db.canReadOrOp(r.id, r.ownerId)).groupBy("ownerId").orderBy("name").count()?
bad_db_auth "takes no arguments; chain `.where(r => ...)`" CloudPolicyDb rejectOldWhereKw() -> CloudPolicyDb.apps[]! : return await db.apps.select(where = r => db.canReadOrOp(r.id, r.ownerId))?
bad_db_auth "`.join(...)` is a chain modifier; follow it with `.select()` or `.findOne()`" ShopDb rejectTerminalJoin() -> (ShopDb.items, ShopDb.authors)[]! : return await db.items.where(r => r.ownerId == uid).join(authors)?
bad_db_def "expansion limit exceeded" BadRecDbFn :
  fn loopA(x: String) -> Bool: loopB(x)
  || fn loopB(x: String) -> Bool: loopA(x)
  || table t: id : String primaryKey
bad_db_tbl "`policy readMeta` on `table plain` requires both encrypted and non-encrypted columns" BadReadMetaDb plain : id : String primaryKey || policy readMeta requires ctx.userId != none
bad_db_tbl "unknown column `bogus` in `policy read(...)`" BadColReadDb items : id : String primaryKey || policy read(bogus) requires ctx.userId != none
bad_db_tbl "cannot use encrypted column `vault.sec` in `policy read(...) by ...`" BadByEncDb vault : id : String primaryKey || sec : encrypted(String, key = secret("K")) || policy read(id) by sec requires ctx.userId != none
bad_db_def "`row` is not in scope inside `database` `fn`" BadRowInDbFn :
  fn badFn() -> Bool: row.id == "x"
  || table t: id : String primaryKey

/-! ## Phase 2: Typed Principals, Cryptographic Webhook/Cron Route Guards & Job Principals -/

database PrincipalDb:
  local
  fn isBuildSystem() -> Bool:
    ctx.principal in [.system("BuildJobSrv.poll"), .system("reap-and-sweep")]
  table billing_events:
    id     : String primaryKey immutable where 1 <= id.length <= 64
    status : String where status in ["paid", "failed"]
    policy read, insert, update requires ctx.principal == .system("stripe")
    policy delete requires false
    example ev1: id = "evt_1", status = "paid"
    example insert stripeCanInsert:
      principal = .system("stripe")
      row = ev1
    rejects insert userCannotInsert:
      user = "alice"
      row = ev1
    rejects insert githubCannotInsert:
      principal = .system("github")
      row = ev1
  table deployments:
    id      : String primaryKey immutable where 1 <= id.length <= 64
    ownerId : String immutable where 1 <= ownerId.length <= 64
    status  : String where status in ["queued", "building", "live", "stale"]
    policy read, update requires
      some(row.ownerId) == ctx.userId or
      isBuildSystem() or
      ctx.principal == .system("github")
    policy insert requires
      some(row.ownerId) == ctx.userId or
      ctx.principal == .system("github")
    policy delete requires ctx.principal == .system("cleanup")
    example dep1: id = "dep_1", ownerId = "alice", status = "queued"
    example update jobCanClaim:
      principal = .system("BuildJobSrv.poll")
      row = dep1
    example delete cronCanCleanup:
      principal = .system("cleanup")
      row = dep1
    rejects delete jobCannotCleanup:
      principal = .system("BuildJobSrv.poll")
      row = dep1
    rejects delete userCannotCleanup:
      user = "alice"
      row = dep1

service PrincipalOps:
  use db : PrincipalDb
  fn recordStripeEvent(id: String, status: String) -> PrincipalDb.billing_events!:
    requires ctx.principal == .system("stripe"), 1 <= id.length <= 64, status in ["paid", "failed"]
    return await db.billing_events.insert(id = id, status = status)?
  fn listStripeEvents() -> PrincipalDb.billing_events[]!:
    requires ctx.principal == .system("stripe")
    return await db.billing_events.orderBy("id").select()?
  example stripeCanRecord:
    with principal = .system("stripe")
    call recordStripeEvent("evt_1", "paid")
    expect ok
    expect dbCount("billing_events") == 1
  example userRejected403:
    with user = "alice"
    call recordStripeEvent("evt_1", "paid")
    expect error(403)
    expect dbCount("billing_events") == 0
  example wrongSystemRejected403:
    with principal = .system("github")
    call recordStripeEvent("evt_1", "paid")
    expect error(403)

private def testMockHmacHex (key msg : String) : String :=
  Qed.Crypto.hmacSha256Hex key msg

-- Heavy multi-step Stripe webhook `cbv` stress test (~60k Expr objs in `example_stripeValidMultiV1Sig200`).
set_option linter.qedProofSize false in
server stateless PrincipalApi:
  use db : PrincipalDb
  use ops : PrincipalOps
  let stripeSecret = env("TEST_STRIPE_WH_SECRET", "")
  let githubSecret = env("TEST_GITHUB_WH_SECRET", "")
  let cronSecret   = env("TEST_CRON_SECRET", "")
  let bearerSecret = env("TEST_BEARER_SECRET", "")

  post "/webhooks/stripe":
    requires system("stripe", stripe = stripeSecret)
    let ev = await ops.recordStripeEvent("evt_stripe_1", "paid")?
    return json({ id = ev.id, status = ev.status })

  post "/webhooks/github":
    requires system("github", hmacSha256 = githubSecret, header = "x-hub-signature-256", prefix = "sha256=")
    let dep = await db.deployments.insert(id = "dep_gh_1", ownerId = "alice", status = "queued")?
    return json({ id = dep.id, status = dep.status })

  post "/cron/reap":
    requires system("reap-and-sweep", bearer = bearerSecret)
    let upd = await db.deployments.where(r => r.status == "building").updateOne({ status = "stale" })?
    return json({ reaped = upd != none })

  post "/cron/cleanup":
    requires system("cleanup", secret = cronSecret, header = "x-qed-cron-secret")
    let n = await db.deployments.where(r => r.status == "stale").delete()?
    return json({ deleted = n })

  example stripeMissingSecret500:
    with now = 1700000050000
    with body = "{\"type\":\"invoice.paid\"}"
    with header "stripe-signature" = "t=1700000000,v1=0000"
    post "/webhooks/stripe"
    expect status == 500
    expect dbCount("billing_events") == 0

  example stripeBadSig401:
    with env "TEST_STRIPE_WH_SECRET" = "whsec_test"
    with now = 1700000050000
    with body = "{\"type\":\"invoice.paid\"}"
    with header "stripe-signature" = "t=1700000000,v1=deadbeef"
    post "/webhooks/stripe"
    expect status == 401
    expect dbCount("billing_events") == 0

  example stripeExpiredReplay401:
    with env "TEST_STRIPE_WH_SECRET" = "whsec_test"
    with now = 1700000500000
    with body = "{\"type\":\"invoice.paid\"}"
    with header "stripe-signature" = "t=1700000000,v1=" ++ testMockHmacHex("whsec_test", "1700000000.{\"type\":\"invoice.paid\"}")
    post "/webhooks/stripe"
    expect status == 401
    expect dbCount("billing_events") == 0

  example stripeValidMultiV1Sig200:
    with env "TEST_STRIPE_WH_SECRET" = "whsec_test"
    with now = 1700000050000
    with body = "{\"type\":\"invoice.paid\"}"
    with header "stripe-signature" = "t=1700000000,v0=bad,v1=deadbeef,v1=" ++ testMockHmacHex("whsec_test", "1700000000.{\"type\":\"invoice.paid\"}") ++ ",v2=abc=="
    post "/webhooks/stripe"
    expect status == 200
    expect dbCount("billing_events") == 1

  example githubValidAndInvalidHmac:
    with env "TEST_GITHUB_WH_SECRET" = "ghsec_test"
    with body = "{\"ref\":\"main\"}"
    with header "x-hub-signature-256" = "sha1=" ++ testMockHmacHex("ghsec_test", "{\"ref\":\"main\"}")
    post "/webhooks/github"
    expect status == 401
    with header "x-hub-signature-256" = "sha256=" ++ testMockHmacHex("ghsec_test", "{\"ref\":\"main\"}")
    post "/webhooks/github"
    expect status == 200
    expect dbCount("deployments") == 1

  example cronHeaderAndBearerRoutes:
    with db db.deployments = [{ id = "d1", ownerId = "alice", status = "building" }]
    post "/cron/cleanup"
    expect status == 500
    with env "TEST_BEARER_SECRET" = "cron_bearer_secret"
    with header "authorization" = "Bearer wrong_secret"
    post "/cron/reap"
    expect status == 401
    with header "authorization" = "Bearer cron_bearer_secret"
    post "/cron/reap"
    expect status == 200
    with env "TEST_CRON_SECRET" = "cron_hdr_secret"
    with header "x-qed-cron-secret" = "wrong"
    post "/cron/cleanup"
    expect status == 401
    with header "x-qed-cron-secret" = "cron_hdr_secret"
    post "/cron/cleanup"
    expect status == 200
    expect dbCount("deployments") == 0

server stateless BuildJobSrv:
  use db : PrincipalDb
  every 1s poll -> Bool!:
    let claimed = await db.deployments.where(r => r.status == "queued").updateOne({ status = "building" })?
    return claimed != none
  example pollClaimsQueuedDeployment:
    with db db.deployments = [{ id = "d1", ownerId = "alice", status = "queued" }]
    call poll()
    expect ok(true)
    call poll()
    expect ok(false)

server stateless OidcSystemApi:
  use db : PrincipalDb
  let cronAudience = env("TEST_OIDC_AUDIENCE", "")
  let cronEmail    = env("TEST_OIDC_EMAIL", "")
  let ciSub        = env("TEST_CI_SUB", "")
  invariant allRoutesAuthed: all r in routes: r.requiresAuth

  post "/cron/oidc-cleanup":
    requires system("cleanup",
      oidc = "https://accounts.google.com",
      audience = cronAudience,
      email = cronEmail)
    noHttp
    let n = await db.deployments.where(r => r.status == "stale").delete()?
    return json({ deleted = n })

  post "/ci/oidc-deploy":
    requires system("github",
      oidc = "https://token.actions.githubusercontent.com",
      audience = "https://api.example.com",
      sub = ciSub,
      header = "x-serverless-authorization")
    let dep = await db.deployments.insert(id = "dep_oidc_1", ownerId = "alice", status = "queued")?
    return json({ id = dep.id })

  post "/ci/oidc-both":
    requires system("github",
      oidc = "https://accounts.google.com",
      audience = "https://api.example.com",
      email = "ci@proj.iam.gserviceaccount.com",
      sub = "103948273615243546576")
    let dep = await db.deployments.insert(id = "dep_oidc_2", ownerId = "alice", status = "queued")?
    return json({ id = dep.id })

  example oidcFailClosedAndHeaderChecks:
    with db db.deployments = [{ id = "d1", ownerId = "alice", status = "stale" }]
    post "/cron/oidc-cleanup"
    expect status == 500
    with env "TEST_OIDC_AUDIENCE" = "https://svc.example.com"
    post "/cron/oidc-cleanup"
    expect status == 500
    with env "TEST_OIDC_EMAIL" = "scheduler@proj.iam.gserviceaccount.com"
    post "/cron/oidc-cleanup"
    expect status == 401
    with header "authorization" = "Bearer unknown-tok"
    post "/cron/oidc-cleanup"
    expect status == 401
    expect dbCount("deployments") == 1

  example oidcEmailVerificationAndExpiry:
    with db db.deployments = [{ id = "d1", ownerId = "alice", status = "stale" }]
    with env "TEST_OIDC_AUDIENCE" = "https://svc.example.com"
    with env "TEST_OIDC_EMAIL" = "scheduler@proj.iam.gserviceaccount.com"
    with header "authorization" = "Bearer tok-unver"
    with oidc "tok-unver" => { issuer = "https://accounts.google.com", audience = "https://svc.example.com", email = "scheduler@proj.iam.gserviceaccount.com" }
    post "/cron/oidc-cleanup"
    expect status == 401
    with header "authorization" = "Bearer tok-wrong-email"
    with oidc "tok-wrong-email" => { issuer = "https://accounts.google.com", audience = "https://svc.example.com", email = "evil@gmail.com", emailVerified = true }
    post "/cron/oidc-cleanup"
    expect status == 401
    with header "authorization" = "Bearer tok-wrong-aud"
    with oidc "tok-wrong-aud" => { issuer = "https://accounts.google.com", audience = "https://other.example.com", email = "scheduler@proj.iam.gserviceaccount.com", emailVerified = true }
    post "/cron/oidc-cleanup"
    expect status == 401
    with header "authorization" = "Bearer tok-expired"
    with oidc "tok-expired" => { issuer = "https://accounts.google.com", audience = "https://svc.example.com", email = "scheduler@proj.iam.gserviceaccount.com", emailVerified = true, exp = 1699999000 }
    post "/cron/oidc-cleanup"
    expect status == 401
    with header "authorization" = "Bearer tok-outage"
    with oidc "tok-outage" => error(503, "OIDC provider unavailable")
    post "/cron/oidc-cleanup"
    expect status == 503
    with header "authorization" = "Bearer tok-good"
    with oidc "tok-good" => { issuer = "https://accounts.google.com", audience = "https://svc.example.com", email = "scheduler@proj.iam.gserviceaccount.com", emailVerified = true }
    post "/cron/oidc-cleanup"
    expect status == 200
    expect dbCount("deployments") == 0

  example oidcSubCustomHeaderAndDualPin:
    with env "TEST_CI_SUB" = "repo:myorg/myrepo:ref:refs/heads/main"
    with oidc "gh-tok" => { issuer = "https://token.actions.githubusercontent.com", audience = "https://api.example.com", sub = "repo:myorg/myrepo:ref:refs/heads/main" }
    with header "authorization" = "Bearer gh-tok"
    post "/ci/oidc-deploy"
    expect status == 401
    with header "x-serverless-authorization" = "Bearer gh-tok"
    post "/ci/oidc-deploy"
    expect status == 200
    expect dbCount("deployments") == 1
    with header "authorization" = "Bearer bad-sub"
    with oidc "bad-sub" => { issuer = "https://accounts.google.com", audience = "https://api.example.com", email = "ci@proj.iam.gserviceaccount.com", emailVerified = true, sub = "wrong-sub" }
    post "/ci/oidc-both"
    expect status == 401
    with header "authorization" = "Bearer both-ok"
    with oidc "both-ok" => { issuer = "https://accounts.google.com", audience = "https://api.example.com", email = "ci@proj.iam.gserviceaccount.com", emailVerified = true, sub = "103948273615243546576" }
    post "/ci/oidc-both"
    expect status == 200
    expect dbCount("deployments") == 2

-- Negative compile-time tests for Phase 2 principals & route guards
bad_srv "`requires system(...)` is only supported on HTTP routes" [stateless] BadSystemOnRpc :
  use db : PrincipalDb || let s = env("S", "") ||
  rpc bad() -> Bool!:
    requires system("stripe", stripe = s)
    return true
bad_svc "`ctx` is already implicitly available as `RequestCtx`" BadExplicitCtxSvc :
  use db : PrincipalDb ||
  fn spoof(ctx: RequestCtx) -> Bool:
    return ctx.userId != none
bad_srv "forbids hardcoded string literals" [stateless] BadLiteralSystemSecret :
  use db : PrincipalDb ||
  post "/hook":
    requires system("stripe", stripe = "hardcoded")
    return text("ok")
bad_srv "unknown `secret` or `env` variable `missingSec`" [stateless] BadUnknownSystemSecret :
  use db : PrincipalDb ||
  post "/hook":
    requires system("stripe", stripe = missingSec)
    return text("ok")
bad_srv "cannot combine `requires auth` with `requires system(...)`" [stateless] BadMixedAuthSystem :
  use db : PrincipalDb || let s = env("S", "") ||
  post "/hook":
    requires auth, system("stripe", stripe = s)
    return text("ok")
bad_srv "Database insert policy `PrincipalDb.billing_events.insert` failed" [stateless] BadGithubWritesBilling :
  use db : PrincipalDb || let s = env("S", "") ||
  post "/webhooks/github":
    requires system("github", hmacSha256 = s, header = "x-hub-signature-256", prefix = "sha256=")
    let _ = await db.billing_events.insert(id = "e1", status = "paid")?
    return text("ok")
bad_srv "Database update policy `PrincipalDb.deployments.update` failed" [stateless] WrongJobSrv :
  use db : PrincipalDb ||
  every 1s poll -> Bool!:
    let upd = await db.deployments.where(r => r.status == "queued").updateOne({ status = "building" })?
    return upd != none
bad_srv "Database delete policy `PrincipalDb.deployments.delete` failed" [stateless] BadJobDeletesDeployments :
  use db : PrincipalDb ||
  every 1s poll -> Bool!:
    let _ = await db.deployments.where(r => r.status == "stale").delete()?
    return true
bad_srv "`oidc` issuer URL in `requires system(\"cron\", ...)` must start with `https://`" [stateless] BadOidcHttpIssuer :
  use db : PrincipalDb ||
  post "/hook":
    requires system("cron", oidc = "http://accounts.google.com", audience = "https://api.example.com", email = "a@b.com")
    return text("ok")
bad_srv "`oidc = ...` in `requires system(\"cron\", ...)` requires `audience = ...`" [stateless] BadOidcMissingAud :
  use db : PrincipalDb ||
  post "/hook":
    requires system("cron", oidc = "https://accounts.google.com", email = "a@b.com")
    return text("ok")
bad_srv "`oidc = ...` in `requires system(\"cron\", ...)` requires `email = ...` or `sub = ...`" [stateless] BadOidcMissingIdentity :
  use db : PrincipalDb ||
  post "/hook":
    requires system("cron", oidc = "https://accounts.google.com", audience = "https://api.example.com")
    return text("ok")
bad_srv "`prefix`/`tolerance` are not valid with `oidc = ...`" [stateless] BadOidcWithTolerance :
  use db : PrincipalDb ||
  post "/hook":
    requires system("cron", oidc = "https://accounts.google.com", audience = "https://api.example.com", sub = "s1", tolerance = 5m)
    return text("ok")
bad_srv "`audience`/`email`/`sub` are only valid with `oidc = ...`" [stateless] BadBearerWithAud :
  use db : PrincipalDb || let s = env("S", "") ||
  post "/hook":
    requires system("cron", bearer = s, audience = "https://api.example.com")
    return text("ok")
bad_srv "`oidc` in `requires system(\"cron\", ...)` must be non-empty" [stateless] BadOidcEmptyIssuer :
  use db : PrincipalDb ||
  post "/hook":
    requires system("cron", oidc = "", audience = "https://api.example.com", sub = "s1")
    return text("ok")
bad_srv "`header` in `requires system(\"cron\", ...)` must be a non-empty HTTP header name" [stateless] BadOidcBadHeader :
  use db : PrincipalDb ||
  post "/hook":
    requires system("cron", oidc = "https://accounts.google.com", audience = "https://api.example.com", sub = "s1", header = "bad header")
    return text("ok")
bad_srv "unknown `secret` or `env` variable `missingAud`" [stateless] BadOidcUnknownAud :
  use db : PrincipalDb ||
  post "/hook":
    requires system("cron", oidc = "https://accounts.google.com", audience = missingAud, sub = "s1")
    return text("ok")
bad_db_tbl "cannot combine `principal = ...` with `user`/`role`/`session`" BadMixedPrincipalEx docs :
  id : String primaryKey || policy read requires ctx.principal == .system("stripe") || example d1: id = "d1" ||
  example read badMix:
    user = "alice"
    principal = .system("stripe")
    row = d1

/-! ## Phase 3: Default-Deny Omitted Table Policies -/
database DefaultDenyLockedDb:
  local
  table locked:
    id     : String primaryKey where 1 <= id.length <= 64
    secret : String where 1 <= secret.length <= 128

database DefaultDenyDb:
  local
  migrationUrl local
  table locked:
    id     : String primaryKey where 1 <= id.length <= 64
    secret : String where 1 <= secret.length <= 128
  table narrow:
    id      : String primaryKey where 1 <= id.length <= 64
    ownerId : String immutable where 1 <= ownerId.length <= 64
    secret  : encrypted(String, key = env("DD_KEY", "dd-dev-key-material-32bytes!")) where 1 <= secret.length <= 128
    policy count requires some(row.ownerId) == ctx.userId
    policy readMeta requires some(row.ownerId) == ctx.userId
    policy read(id) by id requires ctx.userId != none

server stateless DefaultDenyPartialApi:
  use db : DefaultDenyDb
  rpc countOwn() -> Nat!:
    requires auth(uid)
    return await db.narrow.where(r => r.ownerId == uid).count()?
  rpc listMeta() -> DefaultDenyDb.narrow.Meta[]!:
    requires auth(uid)
    return await db.narrow.where(r => r.ownerId == uid).selectMeta()?
  rpc lookupId(targetId: String) -> String?!:
    requires auth
    return await db.narrow.where(r => r.id == targetId).columns("id").findOne()?

bad_db_auth "omitted policies default to deny" DefaultDenyDb denyLockedRead() -> DefaultDenyDb.locked[]! : return await db.locked.select()?
bad_db_auth "omitted policies default to deny" DefaultDenyDb denyLockedInsert(id: String) -> DefaultDenyDb.locked! || 1 <= id.length <= 64 : return await db.locked.insert(id = id, secret = "x")?
bad_db_auth "omitted policies default to deny" DefaultDenyDb denyLockedUpdate(id: String) -> DefaultDenyDb.locked?! : return await db.locked.where(r => r.id == id).updateOne({ secret = "y" })?
bad_db_auth "omitted policies default to deny" DefaultDenyDb denyLockedDelete(id: String) -> Nat! : return await db.locked.where(r => r.id == id).delete()?
bad_db_auth "omitted policies default to deny" DefaultDenyDb denyNarrowFullRead() -> DefaultDenyDb.narrow[]! : return await db.narrow.where(r => r.ownerId == uid).select()?
bad_db_auth "omitted policies default to deny" DefaultDenyDb denyNarrowUnlistedCol(targetId: String) -> (String, String)?! : return await db.narrow.where(r => r.id == targetId).columns(["id", "ownerId"]).findOne()?
bad_db_auth "omitted policies default to deny" DefaultDenyDb denyNarrowMultiRowBy(targetId: String) -> String[]! : return await db.narrow.where(r => r.id == targetId).columns("id").select()?

/-! ## Issue #23: PostgreSQL RLS Cycle Detection & Sealed Claims Forwarding -/

-- Item 1: Single-role Postgres 42P17 cycle & dead-ref rejection + non-cycling positive control
bad_db_def "PostgreSQL RLS infinite recursion (42P17) in `database BadSelfCycleDb`:\n  cycle: accounts (read) -> accounts" BadSelfCycleDb :
  table accounts:
    id : String primaryKey where 1 <= id.length <= 64
    isOp : Bool
    policy read requires some(row.id) == ctx.userId or (any a in accounts: some(a.id) == ctx.userId and a.isOp)
bad_db_def "PostgreSQL RLS infinite recursion (42P17) in `database BadTransCycleDb`:\n  cycle: alpha (read) -> beta (read) -> alpha" BadTransCycleDb :
  table alpha:
    id : String primaryKey where 1 <= id.length <= 64
    policy read requires any b in beta: b.id == row.id
  || table beta:
      id : String primaryKey where 1 <= id.length <= 64
      policy read requires any a in alpha: a.id == row.id
bad_db_def "PostgreSQL RLS infinite recursion (42P17) in `database BadSelfInsertCycleDb`:\n  cycle: members (insert) -> members" BadSelfInsertCycleDb :
  table members:
    id : String primaryKey where 1 <= id.length <= 64
    policy read requires some(row.id) == ctx.userId
    policy insert requires any m in members: m.id == row.id
bad_db_def "PostgreSQL RLS infinite recursion (42P17) in `database BadInsertReadCycleDb`:\n  cycle: alpha (insert) -> beta (read) -> alpha" BadInsertReadCycleDb :
  table alpha:
    id : String primaryKey where 1 <= id.length <= 64
    policy read requires true
    policy insert requires any b in beta: b.id == row.id
  || table beta:
      id : String primaryKey where 1 <= id.length <= 64
      policy read requires any a in alpha: a.id == row.id
bad_db_def "queries `secret_roles`, which has no `policy read` (default-deny `USING (FALSE)`)" BadDeadRefDb :
  table secret_roles:
    userId : String primaryKey where 1 <= userId.length <= 64
    policy insert requires ctx.principal == .system("ops")
  || table docs:
      id : String primaryKey where 1 <= id.length <= 64
      policy read requires any r in secret_roles: some(r.userId) == ctx.userId

-- Positive control: cross-insert A (insert) -> B and B (insert) -> A with leaf read policies is NOT a Postgres 42P17 cycle
database NonCyclicInsertDb:
  local
  table alpha:
    id : String primaryKey where 1 <= id.length <= 64
    policy read requires some(row.id) == ctx.userId
    policy insert requires any b in beta: b.id == row.id
  table beta:
    id : String primaryKey where 1 <= id.length <= 64
    policy read requires some(row.id) == ctx.userId
    policy insert requires any a in alpha: a.id == row.id

-- Sealed claims forwarding in PostgreSQL RLS
database ClaimsRlsDb:
  url secret("QED_TEST_CLAIMS_DB_URL")
  dev local
  table tenant_docs:
    id       : String primaryKey immutable where 1 <= id.length <= 64
    tenantId : String immutable where 1 <= tenantId.length <= 64
    title    : String where 1 <= title.length <= 120
    policy read requires
      (ctx.isAuthenticated and ctx.claim("tenant") == some(row.tenantId) and ctx.emailVerified and ctx.claim("suspended") == none) or
      ctx.hasClaim("role", "admin")
    policy insert requires
      ctx.claim("tenant") == some(row.tenantId) and
      ctx.claim("tier") in [some("pro"), some("enterprise")] and
      ctx.claim("region") not in [some("blocked")]
    policy update requires ctx.claim("verified") == some("true") and ctx.claim("tenant") == some(row.tenantId)
    policy delete requires ctx.hasClaim("role", "admin")

server stateless ClaimsRlsApi:
  use db : ClaimsRlsDb
  rpc createDoc(id: String, tenantId: String, title: String) -> ClaimsRlsDb.tenant_docs!:
    requires auth, 1 <= id.length <= 64, 1 <= tenantId.length <= 64, 1 <= title.length <= 120,
      ctx.claim("tenant") == some(tenantId),
      ctx.claim("tier") in [some("pro"), some("enterprise")],
      ctx.claim("region") not in [some("blocked")]
    return await db.tenant_docs.insert(id = id, tenantId = tenantId, title = title)?
  readOnly rpc listTenantDocs(tenantId: String) -> ClaimsRlsDb.tenant_docs[]!:
    requires auth, ctx.claim("tenant") == some(tenantId), ctx.emailVerified, ctx.claim("suspended") == none
    return await db.tenant_docs.where(r => r.tenantId == tenantId).orderBy("id").select()?
  readOnly rpc listAllDocsAdmin() -> ClaimsRlsDb.tenant_docs[]!:
    requires ctx.hasClaim("role", "admin")
    return await db.tenant_docs.orderBy("id").select()?

-- Phase A.1: Fail-closed Postgres RLS rejects unrenderable policy expressions at compile time (no silent TRUE fallback)
def customOpaqueCheck (_s : String) : Bool := true
bad_db_tbl "cannot compile `policy read` on `items` to PostgreSQL RLS SQL" BadUnrenderableRlsDb items :
  id : String primaryKey where 1 <= id.length <= 64 ||
  policy read requires customOpaqueCheck(row.id)
bad_db_tbl "cannot compile `policy update` on `items` to PostgreSQL RLS SQL" BadUnrenderableTwoStateDb items :
  id : String primaryKey where 1 <= id.length <= 64 ||
  ownerId : String where 1 <= ownerId.length <= 64 ||
  policy read requires some(row.ownerId) == ctx.userId ||
  policy update requires some(old.ownerId) == ctx.userId and customOpaqueCheck(row.id)

-- Regression: `noHttp` across all DB query wrappers (including chained `abbrev`s `dbCount`/`dbSumNat`/`dbSumInt`/`dbAggOpt`/`dbDelete` -> `dbRun` -> `dbRunChecked`)
database NoHttpAllDb:
  local
  table metrics:
    id : String primaryKey where 1 <= id.length <= 64
    qty : Nat
    delta : Int
    tag : String
    policy read, write requires true

server stateless NoHttpAllApi:
  use db : NoHttpAllDb
  post "/all-db":
    noHttp
    let _ = await db.metrics.select()?
    let _ = await db.metrics.where(r => r.tag == "a").findOne()?
    let _ = await db.metrics.where(r => r.tag == "a").count()?
    let _ = await db.metrics.where(r => r.tag == "a").sum(r => r.qty)?
    let _ = await db.metrics.where(r => r.tag == "a").sum(r => r.delta)?
    let _ = await db.metrics.where(r => r.tag == "a").min(r => r.qty)?
    let _ = await db.metrics.where(r => r.tag == "a").max(r => r.qty)?
    let _ = await db.metrics.where(r => r.tag == "a").delete()?
    let _ = await db.metrics.insert(id = "m1", qty = 1, delta = -1, tag = "b")?
    let _ = await db.metrics.where(r => r.tag == "b").updateOne({ qty = 2 })?
    return text("ok")

end DbChecks
