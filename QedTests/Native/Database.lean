module
prelude
public import Qed
import QedTests.CheckHelper
import QedTests.Native.Harness
import QedTests.DbChecks
public import QedTests.DbChecksPolicies
public import Qed.Server.Native
open Qed.Server Qed.Server.Db

namespace QedTests.Native.Database

@[noinline] private def hasSubstr (hay needle : String) : Bool := hay.contains needle

private def runMovedDbChecks (c : TestChecker) : IO Unit := do
  let mk (p1 p2 i1 i2 : String) := SqlQuery.select (sql!"items") [sql!"id"]
    (.binOp .and (.startsWith (.col (sql!"title")) (.param (.text p1))) (.binOp .and (.contains (.col (sql!"title")) (.param (.text p2))) (.inList (.col (sql!"id")) [.text i1, .text i2])))
    (limit := some 10) (offset := some 5)
  let (oldTbl, newTbl, _) := DbChecks.mkMigrationFixture (sql!"items")
  let steps := diffTableSchemas [oldTbl] [newTbl]; let pgDdl := renderMigrationDdl steps
  c.checkAll [
    ("[ddl] VaultDb postgres/rls DDL",
      hasAll DbChecks.VaultDb.ddl ["CREATE TABLE IF NOT EXISTS \"notes\"", "CHECK (1 <= LENGTH(\"body\") AND LENGTH(\"body\") <= 2000)",
        "CREATE INDEX IF NOT EXISTS \"idx_notes_0\" ON \"notes\" (\"ownerId\", \"version\")"] &&
      hasAll DbChecks.VaultDb.rlsDdl ["ENABLE ROW LEVEL SECURITY", "FORCE ROW LEVEL SECURITY", "FOR SELECT", "FOR INSERT", "FOR UPDATE", "FOR DELETE", "NULLIF(current_setting('qed.user_id', true), '')"] &&
      hasAll DbChecks.DefaultDenyLockedDb.rlsDdl ["ENABLE ROW LEVEL SECURITY", "FORCE ROW LEVEL SECURITY", "USING (FALSE)", "WITH CHECK (FALSE)"] &&
      hasAll DbChecks.DefaultDenyDb.rlsDdl ["NO FORCE ROW LEVEL SECURITY", "WITH (security_barrier = true)", "qed_cnt_narrow", "qed_v_meta_narrow", "qed_by_narrow_0"] &&
      hasSubstr (((DbChecks.DefaultDenyDb.rlsDdl.splitOn "\n").find? (·.startsWith "CREATE POLICY \"qed_read_narrow\"")).getD "") "USING (FALSE)"),
    ("[ddl] ShopDb migration DDL & SQLi parameterization",
      DbChecks.sameCompiledSql (mk "Rust" "Lean" "a" "b") (mk "'; DROP TABLE items; --" "%' OR 1=1 --" "'; DELETE FROM items;" "x") &&
      hasAll pgDdl ["ADD COLUMN IF NOT EXISTS \"notes\" TEXT", "ADD COLUMN IF NOT EXISTS \"views\" BIGINT NOT NULL DEFAULT 0", "CREATE INDEX IF NOT EXISTS \"idx_items_0\""]),
    ("[ddl] EncVaultDb derived ciphertext CHECK bounds",
      hasAll DbChecks.EncVaultDb.ddl ["\"body\" TEXT NOT NULL CHECK (40 <= LENGTH(\"body\") AND LENGTH(\"body\") <= 304)", "\"note\" TEXT NOT NULL CHECK (40 <= LENGTH(\"note\") AND LENGTH(\"note\") <= 1104)", "\"raw\" TEXT CHECK (40 <= LENGTH(\"raw\"))"]),
    ("[ddl] RoadmapDb FK/enum/field/scaling CHECK & NOT VALID DDL + backfill",
      hasAll DbChecks.RoadmapDb.ddl ["ON DELETE CASCADE", "ON DELETE SET NULL", "ON DELETE RESTRICT", "CHECK (\"stage\" IN ('queued', 'in-progress', 'live', 'failed'))",
        "\"slug\" TEXT NOT NULL PRIMARY KEY", "\"port\" BIGINT NOT NULL CHECK (\"port\" >= 0)", "\"altPort\" BIGINT", "CONSTRAINT \"qed_chk_scaling_0\" CHECK (\"minInstances\" <= \"maxInstances\")",
        "CONSTRAINT \"qed_chk_scaling_1\" CHECK ((((\"plan\" = 'pro' OR \"plan\" = 'enterprise')) OR ((\"minInstances\" = 0 AND \"maxInstances\" <= 1))))"] &&
      hasAll (renderDatabaseCheckDdl DbChecks.RoadmapDb.config.tables) ["ADD CONSTRAINT \"qed_chk_scaling_1\" CHECK", "NOT VALID"] &&
      (DbChecks.RoadmapDb.config.backfills[0]?.map fun q => hasSubstr q.compile.1 "UPDATE \"projects\" SET \"note\" = $1 WHERE (\"note\" IS NULL)") == some true),
    ("[ddl] MultiTenantDb cross-table EXISTS RLS DDL",
      hasAll DbChecks.MultiTenantDb.rlsDdl ["EXISTS (SELECT 1 FROM \"public\".\"app_members\" AS \"m\" WHERE", "\"apps\".\"id\"", "EXISTS (SELECT 1 FROM \"public\".\"org_members\" AS \"om\" WHERE", "\"m\".\"role\" IN ('owner', 'admin')"]),
    ("[ddl] CompositeIdxDb composite PK + partial/expression/unique/search DDL",
      hasAll DbChecks.CompositeIdxDb.ddl [
        "PRIMARY KEY (\"orgId\", \"userId\")",
        "CREATE UNIQUE INDEX IF NOT EXISTS \"idx_memberships_0\" ON \"memberships\" (\"orgId\", \"slug\")",
        "CREATE UNIQUE INDEX IF NOT EXISTS \"idx_memberships_1\" ON \"memberships\" (\"orgId\", LOWER(\"email\")) WHERE ((\"deletedAt\" IS NULL))",
        "CREATE INDEX IF NOT EXISTS \"idx_memberships_2\" ON \"memberships\" (\"orgId\", \"role\") WHERE ((\"deletedAt\" IS NULL))",
        "CREATE INDEX IF NOT EXISTS \"idx_memberships_3\" ON \"memberships\" (LOWER(\"email\"))",
        "CREATE INDEX IF NOT EXISTS \"idx_articles_0\" ON \"articles\" USING GIN (to_tsvector('english', COALESCE(\"title\", '') || ' ' || COALESCE(\"body\", '')))",
        "CREATE INDEX IF NOT EXISTS \"idx_articles_1\" ON \"articles\" USING GIN (to_tsvector('simple', COALESCE(\"title\", '')))"] &&
      !(hasSubstr DbChecks.CompositeIdxDb.ddl "\"orgId\" TEXT NOT NULL PRIMARY KEY")),
    ("[ddl] TxLeaseDb RLS DDL", hasAll DbChecks.TxLeaseDb.rlsDdl ["ENABLE ROW LEVEL SECURITY", "current_setting('qed.user_id', true)"]),
    ("[ddl] VerifiedExamplesDb & ClaimsRlsDb claim-based RLS DDL",
      hasAll DbChecks.VerifiedExamplesDb.rlsDdl ["current_setting('qed.claims', true)", "IS NOT DISTINCT FROM 'admin'"] &&
      !(hasSubstr DbChecks.VerifiedExamplesDb.rlsDdl "FOR SELECT USING (TRUE)") &&
      hasAll DbChecks.ClaimsRlsDb.rlsDdl [
        "current_setting('qed.claims', true)", "->> 'tenant') IS NOT DISTINCT FROM \"tenant_docs\".\"tenantId\"",
        "->> 'email_verified') IS NOT DISTINCT FROM 'true'", "->> 'suspended') IS NULL",
        "->> 'role') IS NOT DISTINCT FROM 'admin'", "->> 'tier') IN ('pro', 'enterprise')",
        "->> 'region') IS NULL OR", "NOT IN ('blocked')", "COALESCE((COALESCE(NULLIF(current_setting('qed.claims', true), ''), '{}')::jsonb ->> 'verified')"]),
    ("[db-pure] AuthToken.rlsClaimsJson first-wins dedup",
      let dupTok := AuthToken.ofUser "u1" [("role", "admin"), ("tenant", "acme"), ("role", "guest")]
      AuthToken.anonymous.rlsClaimsJson == "{}" &&
      dupTok.rlsClaimsJson == "{\"role\":\"admin\",\"tenant\":\"acme\"}"),
    ("[db-pure] SQLi parameterization, migration safety, codecs, Date/Int FromSql, empty select, & Meta codecs",
      let mkN (v : String) := SqlQuery.select (sql!"notes") [sql!"id"] (.binOp .eq (.col (sql!"ownerId")) (.param (.text v)))
      let (_, _, unsafeCol) := DbChecks.mkMigrationFixture (sql!"items")
      let d? := Qed.Date.mk? 2026 11 25
      let (tbl, col) := (sql!"projects", sql!"owner_id")
      let emptySel := (SqlQuery.select tbl [] .litTrue).compile
      let cents := DbChecks.dollarsToCents (DbChecks.BoundedDollars.make 25)
      let m : DbChecks.RotatingVaultDb.entries.Meta := { id := 7, ownerId := "u1", label := "api-key" }
      DbChecks.sameCompiledSql (mkN "alice") (mkN "' OR 1=1; DROP TABLE notes; --") &&
      steps.length == 3 && (verifyMigrationSafe steps).isOk && (diffTableSchemas [newTbl] [newTbl]).isEmpty &&
      !(verifyMigrationSafe [.addColumn (sql!"items") unsafeCol none]).isOk &&
      (match DbChecks.SecretNoteInput.parse { body := "hello" } with | some s => let ct := DbChecks.encodeSealedNote s; 40 <= ct.val.length && ct.val.length <= 304 && (match DbChecks.decodeSealedNote ct.val with | .ok d => d.body.val == "hello" | .error _ => false) | none => false) &&
      cents.val == 2500 && (match DbChecks.centsToDollars cents.val with | .ok d => d.val == 25 | .error _ => false) &&
      (match DbChecks.centsToDollars 2550 with | .error msg => msg == "must be whole dollars" | .ok _ => false) &&
      !(DbChecks.centsToDollars 1000100).isOk && !DbChecks.EncVaultDb.secrets.contains "QED_TEST_ENC_KEY" &&
      (match d?.map fun d => FromSql.fromSql (α := Qed.Date) (ToSql.toSql d) with | some (.ok d') => some d' == d? | _ => false) &&
      DbChecks.RoadmapDb.config.backfills.length == 1 && FromSql.fromSql (α := Int) (.text "-42") == .ok (-42) && !(FromSql.fromSql (α := Int) (.text "not_int")).isOk &&
      !hasSubstr emptySel.1 "*" && hasSubstr emptySel.1 "0 = 1" && (SqlQuery.selectAll tbl .litTrue).compile.1 == "SELECT * FROM \"projects\" WHERE TRUE" &&
      (SqlQuery.insertOrIgnore tbl [(col, .text "a")] [] [col]).compile.1 == "INSERT INTO \"projects\" (\"owner_id\") VALUES ($1) ON CONFLICT DO NOTHING RETURNING \"owner_id\"" &&
      (let g := SqlExpr.existsSubquery (sql!"app_members") (sql!"m") (.binOp .eq (.col (sql!"appId")) (.param (.text "app1")))
       let gBad := SqlExpr.existsSubquery (sql!"app_members") (sql!"m") (.binOp .eq (.col (sql!"appId")) (.param (.text "'; DROP TABLE apps; --")))
       let q1 := SqlQuery.insert (sql!"deployments") [(sql!"id", .text "d1"), (sql!"seq", .int 1), (sql!"active", .bool true), (sql!"blob", .null)] [sql!"id"] (some g) [.text, .int, .bool, .bytes]
       let q2 := SqlQuery.insert (sql!"deployments") [(sql!"id", .text "' OR 1=1"), (sql!"seq", .int 99), (sql!"active", .bool false), (sql!"blob", .bytes ByteArray.empty)] [sql!"id"] (some gBad) [.text, .int, .bool, .bytes]
       let qIgn := SqlQuery.insertOrIgnore (sql!"deployments") [(sql!"id", .text "d1")] [sql!"id"] [sql!"id"] (some g) [.text]
       q1.compile.1 == "INSERT INTO \"deployments\" (\"id\", \"seq\", \"active\", \"blob\") SELECT CAST($1 AS TEXT), CAST($2 AS BIGINT), CAST($3 AS BOOLEAN), CAST($4 AS BYTEA) WHERE EXISTS (SELECT 1 FROM \"app_members\" AS \"m\" WHERE (\"appId\" = $5)) RETURNING \"id\"" &&
       qIgn.compile.1 == "INSERT INTO \"deployments\" (\"id\") SELECT CAST($1 AS TEXT) WHERE EXISTS (SELECT 1 FROM \"app_members\" AS \"m\" WHERE (\"appId\" = $2)) ON CONFLICT (\"id\") DO NOTHING RETURNING \"id\"" &&
       DbChecks.sameCompiledSql q1 q2) &&
      DbChecks.RotatingVaultDb.secrets == #["VAULT_PRIMARY_KEY"] && DbChecks.RotatingVaultDb.entries.metaColNames == ["id", "ownerId", "label"] &&
      Qed.fromJson (α := DbChecks.RotatingVaultDb.entries.Meta) (Qed.toJson m) == .ok m &&
      Qed.Proto.decode (α := DbChecks.RotatingVaultDb.entries.Meta) (Qed.Proto.encode m) == .ok m)]

private def runVaultSuite (c : TestChecker) (label : String) (srv : NativeServerProc) (dbUrl aliceTok bobTok : String) (testRestart : Bool := false) : IO Unit := do
  let (sqli, lbl) := ("' OR 1=1; DROP TABLE notes; --", fun s => s!"[{label}] {s}")
  let call (fn : String) (req := ByteArray.empty) (tok? : Option String := none) := httpRpc srv.port "VaultApi" fn req tok?
  let alice (fn : String) (req := ByteArray.empty) := call fn req (some aliceTok)
  let bob   (fn : String) (req := ByteArray.empty) := call fn req (some bobTok)
  let encNote (id : Nat) (body : String) := Qed.Proto.encode (id, body)
  let (id1, id2) := (Qed.Proto.encode (1 : Nat), Qed.Proto.encode (2 : Nat))
  let publishedNote1 : DbChecks.VaultDb.notes := { id := 1, ownerId := "alice", body := "updated text", version := 2, status := "published" }
  c.checkStatusAll [(lbl "unauthenticated createNote rejected (401)", call "createNote" (encNote 1 "hi"), 401), (lbl "empty body rejected by requires (400)", alice "createNote" (encNote 1 ""), 400)]
  let checkCreate (tag : String) (id : Nat) (body : String) (k : DbChecks.VaultDb.notes → IO Unit) : IO Unit := do
    c.checkHttp (lbl tag) (← alice "createNote" (encNote id body)) (extra := fun r =>
      c.checkRpcDomainOk (E := DbChecks.VaultApi.createNote.Error) (α := DbChecks.VaultDb.notes) (lbl s!"{tag} payload") (.ok (ε := String) r.body) k)
  checkCreate "alice createNote(1)" 1 "hello verified db" (c.checkEq (lbl "alice createNote(1) payload") · { id := 1, ownerId := "alice", body := "hello verified db", version := 0, status := "draft" })
  checkCreate "alice createNote(2) SQLi stored safely" 2 sqli fun got => c.checkEq (lbl "alice createNote(2) verbatim body") got.body sqli
  -- Verify real PostgreSQL FORCE ROW LEVEL SECURITY on `notes`
  c.checkOkBy (lbl "real Postgres relrowsecurity & relforcerowsecurity enabled on notes")
    (← PgWire.execParameterized dbUrl "SELECT relrowsecurity, relforcerowsecurity FROM pg_class WHERE relname = 'notes'" #[])
    (·.rows == #[#[.bool true, .bool true]]) true
  c.checkOkBy (lbl "real Postgres FORCE RLS hides notes without qed.user_id session var")
    (← PgWire.execParameterized dbUrl "SELECT COUNT(*) FROM \"notes\"" #[])
    (fun r => match r.rows[0]?.bind (·[0]?) with | some (SqlVal.int n) => n | _ => -1) (0 : Int)
  c.checkOkBy (lbl "real Postgres FORCE RLS returns alice's 2 notes when qed.user_id = alice")
    (← PgWire.execParameterizedWithSession dbUrl "SELECT COUNT(*) FROM \"notes\"" #[] "alice" "user:alice")
    (fun r => match r.rows[0]?.bind (·[0]?) with | some (SqlVal.int n) => n | _ => -1) (2 : Int)
  forList [("alice countMyNotes == 2", alice "countMyNotes", 2), ("bob countMyNotes == 0 (RLS)", bob "countMyNotes", 0), ("bob deleteNote(1) == 0 (RLS)", bob "deleteNote" id1, 0)] fun (tag, act, want) => do c.checkRpcProto (lbl tag) (← act) (want : Nat)
  forList [("alice listMyNotes returns 2 notes", alice "listMyNotes", 2), ("bob listMyNotes == 0 (RLS)", bob "listMyNotes", 0)] fun (tag, act, want) => do c.checkRpcProtoBy (α := Array DbChecks.VaultDb.notes) (lbl tag) (← act) (·.size) want
  forList [("bob getNote(1) == none (RLS)", bob "getNote" id1, (none : Option DbChecks.VaultDb.notes)), ("bob editNote(1) == none (RLS)", bob "editNote" (encNote 1 "pwned"), none),
      ("alice editNote(1) updated", alice "editNote" (encNote 1 "updated text"), some { id := 1, ownerId := "alice", body := "updated text", version := 1, status := "draft" }),
      ("alice publishNote(1) draft -> published", alice "publishNote" id1, some publishedNote1), ("alice publishNote(1) twice returns none", alice "publishNote" id1, none)] fun (tag, act, want) => do
    c.checkRpcProto (lbl tag) (← act) want
  if testRestart then
    c.check (lbl "server restarted cleanly") (← srv.restart)
    c.checkRpcProto (lbl "note 1 persisted across restart") (← alice "getNote" id1) (some publishedNote1)
    c.checkRpcProtoBy (α := Option DbChecks.VaultDb.notes) (lbl "SQLi note 2 persisted verbatim across restart") (← alice "getNote" id2) (·.map (·.body)) (some sqli)
  forList [("alice deleteNote(2) == 1", alice "deleteNote" id2, 1), ("alice countMyNotes == 1 after delete", alice "countMyNotes", 1)] fun (tag, act, want) => do c.checkRpcProto (lbl tag) (← act) (want : Nat)
  c.checkStatus (lbl "seedBook status 200") (← alice "seedBook" (Qed.Proto.encode ("lean4", ("Theorem Proving in Lean 4", (10 : Nat))))) 200
  c.checkRpcProto (lbl "listBooks returns 1 book") (← call "listBooks") (#[{ id := "lean4", title := "Theorem Proving in Lean 4", stock := 10 }] : Array DbChecks.VaultDb.books)
  c.checkRpcProtoBy (α := Option DbChecks.VaultDb.books) (lbl "orderBook(3) stock 10 -> 7") (← alice "orderBook" (Qed.Proto.encode ("lean4", (3 : Nat)))) (·.map (·.stock)) (some 7)
  c.checkRpcProto (lbl "orderBook(10) when stock=7 returns none") (← alice "orderBook" (Qed.Proto.encode ("lean4", (10 : Nat)))) (none : Option DbChecks.VaultDb.books)

private def withTwoRoleCfg (cfg : DbConfig) (migUrl appUrl : String) : DbConfig :=
  { cfg with endpoint := .postgresUrl appUrl false, devFallback? := none, envEndpoints? := none,
             migrationEndpoint? := some (.postgresUrl migUrl false), migrationEnvEndpoints? := none }
private def withTestTwoRolePgDb (c : TestChecker) (lbl pfx : String) (f : String → String → IO Unit) : IO Unit := do
  let rand ← Prim.randomHex 4
  c.expectOk lbl (← PgWire.LocalPg.resolveLocalTwoRoleUrls s!"{pfx}_{rand}") fun (m, a) => f m a

set_option warn.classDefReducibility false in
@[noinline, nospecialize]
private def withRedirectedDb (ep : DbEndpoint) (migEp? : Option DbEndpoint := none) : MonadServer IO :=
  let (base, r) := (Native.mkNativeServerInst none none, fun cfg : DbConfig =>
    { cfg with endpoint := ep, devFallback? := none, envEndpoints? := none,
               migrationEndpoint? := migEp?.orElse fun _ => cfg.migrationEndpoint?, migrationEnvEndpoints? := none })
  { exec := fun
      | .dbExec c q auth => base.exec (.dbExec (r c) q auth) | .dbExecDdl c => base.exec (.dbExecDdl (r c)) | .dbTxBegin c auth => base.exec (.dbTxBegin (r c) auth)
      | .dbTxExec c t q => base.exec (.dbTxExec (r c) t q) | .dbTxCommit c t => base.exec (.dbTxCommit (r c) t) | .dbTxRollback c t => base.exec (.dbTxRollback (r c) t) | eff => base.exec eff }

@[noinline, nospecialize]
private def runShopDirectSuite (c : TestChecker) (label : String) (dbUrl : String) : IO Unit := do
  let srvInst := withRedirectedDb (.postgresUrl dbUrl (ssrfGuard := false))
  let lbl (s : String) := s!"[{label}] {s}"; let stBox ← Prim.mkStateBox DbChecks.ShopApi.initState; let atomicInst : MonadAtomic DbChecks.ShopApi.State IO := Native.withStateBox stBox
  c.expectOk (lbl "ShopDb schema init") (← @MonadServer.dbExecDdl IO srvInst DbChecks.ShopDb.config) fun () => do
    c.check (lbl "ShopDb schema initialized") true
    let alice (fn : String) (req := ByteArray.empty) := @DbChecks.ShopApi.dispatchM IO _ srvInst atomicInst (RequestCtx.forUser "alice") fn req
    let bob   (fn : String) (req := ByteArray.empty) := @DbChecks.ShopApi.dispatchM IO _ srvInst atomicInst (RequestCtx.forUser "bob") fn req
    let mkTxReq (aid aname iid title : String) (price : Nat) := Qed.Proto.encode (aid, (aname, (iid, (title, price))))
    c.checkProto (lbl "empty sum == 0") (← alice "totalInventoryValue") (0 : Nat)
    c.checkProto (lbl "empty min == none") (← alice "cheapestPrice") (none : Option Nat)
    c.checkRpcDomainOk (E := DbChecks.ShopApi.createAuthorAndItem.Error) (α := DbChecks.ShopDb.items) (lbl "db.transaction: committed author + item")
      (← alice "createAuthorAndItem" (mkTxReq "a1" "Ada Lovelace" "i1" "Lean 4 Proofs" 100)) fun it => c.check (lbl "db.transaction: committed author + item") (it.id == "i1" && it.price == 100)
    forList [("a2", "Alan Turing", "i2", "Lean 4 Compilers", 250), ("a3", "Grace Hopper", "i3", "Rust Systems 100%", 50)] fun (aid, aname, iid, title, price) => do
      c.expectOk (lbl s!"createAuthorAndItem({iid})") (← alice "createAuthorAndItem" (mkTxReq aid aname iid title price)) fun _ => pure ()
    c.checkEq (lbl "atomic txOps incremented 3 times inside transactions") (← Prim.atomicRead stBox (·.txOps)) 3
    c.checkRpcDomainErr (E := DbChecks.ShopApi.createPairDotSyntax.Error) (α := DbChecks.ShopDb.items) (lbl "db.transaction: returned fail(.aborted)")
      (← alice "createPairDotSyntax" (mkTxReq "a_rolled_back" "Ghost Author" "i_ghost" "Ghost Item" 99999)) (·.tag == .aborted)
    c.checkOkBy (lbl "rolled-back author does NOT exist in DB")
      (← @MonadServer.dbExec IO srvInst DbChecks.ShopDb.config (SqlQuery.count (sql!"authors") (.binOp .eq (.col (sql!"id")) (.param (.text "a_rolled_back")))) (AuthToken.ofUser "alice"))
      (fun res => match res.rows[0]?.bind (·[0]?) with | some (SqlVal.int n) => n | _ => -1) (0 : Int)
    forList [("startsWith+contains+orderBy(-price) returns [i2, i1]", "Lean", "4", 0, #["i2", "i1"]), ("offset=1 returns [i1]", "Lean", "4", 1, #["i1"]), ("LIKE escapes literal % safely", "Rust", "100%", 0, #["i3"])] fun (tag, pfx, sub, off, want) => do
      c.checkProtoBy (α := Array DbChecks.ShopDb.items) (lbl tag) (← alice "searchItems" (Qed.Proto.encode (pfx, (sub, off)))) (·.map (·.id)) want
    c.checkProtoBy (α := Array DbChecks.ShopDb.items) (lbl "IN list returns [i1, i3]") (← alice "filterByIds" (Qed.Proto.encode (#["i3", "i1"] : Array String))) (·.map (·.id)) #["i1", "i3"]
    c.checkProtoBy (α := Array DbChecks.ShopDb.items) (lbl "empty IN list returns 0 rows") (← alice "filterByIds" (Qed.Proto.encode (#[] : Array String))) (·.size) 0
    forList [("alice sum(price) == 400", alice "totalInventoryValue", 400), ("bob sum(price) == 0 (RLS)", bob "totalInventoryValue", 0)] fun (tag, act, want) => do c.checkProto (lbl tag) (← act) (want : Nat)
    forList [("alice min(price) == some 50", "cheapestPrice", some (50 : Nat)), ("alice max(price) == some 250", "highestPrice", some 250)] fun (tag, fn, want) => do c.checkProto (lbl tag) (← alice fn) want
    c.checkProtoBy (α := Array (DbChecks.ShopDb.items × DbChecks.ShopDb.authors)) (lbl "FK join returns [(i2, Alan Turing), (i1, Ada Lovelace), (i3, Grace Hopper)]")
      (← alice "itemsWithAuthors") (·.map fun (it, au) => (it.id, au.name)) #[("i2", "Alan Turing"), ("i1", "Ada Lovelace"), ("i3", "Grace Hopper")]
    c.checkProtoBy (α := Array (DbChecks.ShopDb.items × DbChecks.ShopDb.authors)) (lbl "bob FK join returns 0 (RLS)") (← bob "itemsWithAuthors") (·.size) 0
    c.checkProtoBy (α := Option (DbChecks.ShopDb.items × DbChecks.ShopDb.authors)) (lbl "FK join findOne returns some (i2, Alan Turing)")
      (← alice "topItemWithAuthor") (·.map fun (it, au) => (it.id, au.name)) (some ("i2", "Alan Turing"))
    c.checkProtoBy (α := Option (DbChecks.ShopDb.items × DbChecks.ShopDb.authors)) (lbl "bob FK join findOne returns none (RLS)") (← bob "topItemWithAuthor") Option.isNone true
    c.check (lbl "8 concurrent pooled Postgres queries succeeded") (← runParallelAll 8 do return match ← alice "totalInventoryValue" with | .ok bs => Qed.Proto.decode (α := Nat) bs == .ok 400 | .error _ => false)
    forList [("i4", "a1", "Lean 4 Tactics", 200), ("i5", "a1", "Lean 4 Metaprogramming", 300), ("i6", "a2", "Compiler Design", 100)] fun (iid, aid, title, price) => do
      c.expectOk (lbl s!"addItem({iid})") (← alice "addItem" (Qed.Proto.encode (iid, (aid, (title, price))))) fun _ => pure ()
    c.checkProto (lbl "groupBy(authorId).orderBy(-count).count() == [(a1,3),(a2,2),(a3,1)]") (← alice "countItemsByAuthor") (#[("a1", 3), ("a2", 2), ("a3", 1)] : Array (String × Nat))
    c.checkProto (lbl "bob groupBy(authorId).count() == [] (RLS)") (← bob "countItemsByAuthor") (#[] : Array (String × Nat))
    c.checkProto (lbl "groupBy(authorId).orderBy(-sum).sum(price) == [(a1,600),(a2,350),(a3,50)]") (← alice "sumPriceByAuthor") (#[("a1", 600), ("a2", 350), ("a3", 50)] : Array (String × Nat))
    c.checkProto (lbl "groupBy(authorId).orderBy(authorId).min(price) == [(a1,100),(a2,100),(a3,50)]") (← alice "minPriceByAuthor") (#[("a1", 100), ("a2", 100), ("a3", 50)] : Array (String × Nat))
    c.checkProto (lbl "groupBy(authorId).orderBy(authorId).max(price) == [(a1,300),(a2,250),(a3,50)]") (← alice "maxPriceByAuthor") (#[("a1", 300), ("a2", 250), ("a3", 50)] : Array (String × Nat))
    c.checkProto (lbl "groupBy([ownerId,authorId]).count() == [(alice,a1,3),(alice,a2,2),(alice,a3,1)]") (← alice "countByOwnerAndAuthor") (#[("alice", "a1", 3), ("alice", "a2", 2), ("alice", "a3", 1)] : Array (String × String × Nat))
    -- Real Postgres 25P02 aborted transaction + insertOrIgnore inside tx
    let _ ← alice "insertAuthorOrIgnore" (Qed.Proto.encode ("pg_25p02_a", "Author"))
    let abortedTxRes ← alice "abortedDupAuthorTx" (Qed.Proto.encode "pg_25p02_a")
    c.check "[pg-25p02] COMMIT on aborted Postgres tx returns error (never silent .ok)" (!abortedTxRes.isOk) "expected finishPgTx error on aborted tx"
    c.checkProtoBy (α := Option DbChecks.ShopDb.authors) "[pg-25p02] insertOrIgnore inside Postgres tx commits cleanly & ignores dup"
      (← alice "txInsertAuthorOrIgnore" (Qed.Proto.encode ("pg_25p02_a", "dup-ignored"))) Option.isNone true
    -- Real Postgres SSRF guard & app-DB lock checks
    let ssrfRes ← PgWire.execParameterized dbUrl "SELECT 1" #[] (ssrfGuard := true)
    c.check "[pg-ssrf] dynamic postgresUrl SSRF guard rejects loopback 127.0.0.1" (match ssrfRes with | .error _ => true | .ok _ => false) "expected SSRF rejection"
    withTestPgDb c "[pg-ext-lock] provision external PG DB" "ext_pg" fun extUrl => do
      discard <| PgWire.execDdl extUrl "CREATE TABLE IF NOT EXISTS \"ext_items\" (\"id\" TEXT PRIMARY KEY)"
      let rawInst := Native.mkNativeServerInst none none
      let rSelf ← @PgHandle.queryReadOnly IO _ rawInst (PgHandle.connect dbUrl (ssrfGuard := false)) (SqlQuery.count (sql!"authors") .litTrue) rfl
      let rLocalhost ← @PgHandle.queryReadOnly IO _ rawInst (PgHandle.connect (dbUrl.replace "127.0.0.1" "localhost") (ssrfGuard := false)) (SqlQuery.count (sql!"authors") .litTrue) rfl
      let rExt ← @PgHandle.queryReadOnly IO _ rawInst (PgHandle.connect extUrl (ssrfGuard := false)) (SqlQuery.count (sql!"ext_items") .litTrue) rfl
      let rExtTbls ← @PgHandle.listTables IO _ rawInst (PgHandle.connect extUrl (ssrfGuard := false)) "public"
      c.checkAll [
        ("[pg-app-lock] Db.postgres/PgHandle targeting app DB rejected with 403", match rSelf with | .error e => e.code == 403 && hasSubstr e.message "application-owned database" | .ok _ => false),
        ("[pg-app-lock] Db.postgres/PgHandle localhost alias to app DB rejected with 403", match rLocalhost with | .error e => e.code == 403 && hasSubstr e.message "application-owned database" | .ok _ => false),
        ("[pg-app-lock] Db.postgres/PgHandle targeting separate external DB succeeds", rExt.isOk),
        ("[pg-app-lock] PgHandle.listTables reads real pg_catalog.pg_tables", match rExtTbls with | .ok ts => ts.any (·.name == "ext_items") | .error _ => false)]

private def runMigrationSuite (c : TestChecker) (dbUrl : String) : IO Unit := do
  let (v1Table, v2Table, unsafeCol) := DbChecks.mkMigrationFixture (sql!"widgets") [{ name := sql!"name", colType := .text }] (sql!"sku")
  let mkCfg (t : TableSchema) : DbConfig := { name := "MigDb", endpoint := .postgresUrl dbUrl false, tables := [t] }
  c.expectOk "[migrate] v1 init" (← Native.migrateDatabase (mkCfg v1Table)) fun steps => do
    c.checkEq "[migrate] v1 initial creates 1 table" steps.length 1
    let (insSql, insParams) := (SqlQuery.insert (sql!"widgets") [(sql!"id", .text "w1"), (sql!"name", .text "Sprocket")] []).compile
    c.expectOk "[migrate] insert v1 row" (← PgWire.execParameterized dbUrl insSql insParams) fun _ => pure ()
    let v2Cfg := mkCfg v2Table
    c.checkOkBy "[migrate] v1 -> v2 applied 3 additive steps (2 cols + 1 idx)" (← Native.migrateDatabase v2Cfg) List.length 3
    c.checkOkBy "[migrate] existing row preserved with NULL + default 0"
      (← PgWire.execParameterized dbUrl "SELECT \"id\", \"name\", \"notes\", \"views\" FROM \"widgets\" WHERE \"id\" = $1" #[.text "w1"])
      (·.rows == #[#[.text "w1", .text "Sprocket", .null, .int 0]]) true
    c.checkOkBy "[migrate] v2 re-run is idempotent (0 steps)" (← Native.migrateDatabase v2Cfg) List.length 0
    c.checkErrContains "[migrate] unsafe v3 migration rejected" (← Native.migrateDatabase (mkCfg { v2Table with columns := v2Table.columns ++ [unsafeCol] })) "unsafe additive migration"

private def runProdMigrationPureChecks (c : TestChecker) : IO Unit := do
  let orgTbl : TableSchema := {
    name := sql!"orgs"
    columns := [
      { name := sql!"id", colType := .text, isPrimaryKey := true },
      { name := sql!"name", colType := .text }]
    rlsRead? := some "TRUE" }
  let itemTblV1 : TableSchema := {
    name := sql!"items"
    columns := [
      { name := sql!"id", colType := .int, isPrimaryKey := true },
      { name := sql!"org_id", colType := .text, references? := some (sql!"orgs", sql!"id"), onDelete := .cascade },
      { name := sql!"summary", colType := .text, nullable := true },
      { name := sql!"secret", colType := .text, nullable := true },
      { name := sql!"score", colType := .int }]
    indexes := [IndexSchema.ofCols [sql!"org_id"]]
    rlsRead? := some "TRUE", rlsInsert? := some "TRUE", rlsUpdate? := some "TRUE", rlsDelete? := some "TRUE" }
  let itemTblV2 : TableSchema := {
    itemTblV1 with
    columns := [
      { name := sql!"id", colType := .int, isPrimaryKey := true },
      { name := sql!"org_id", colType := .text, references? := some (sql!"orgs", sql!"id"), onDelete := .cascade },
      { name := sql!"summary", colType := .text, nullable := false },
      { name := sql!"secret_v2", colType := .text, nullable := true },
      { name := sql!"score", colType := .int },
      { name := sql!"views", colType := .int, nullable := false }]
    checks := ["\"score\" >= 10"] }
  let bfSpec : Migrate.BackfillSpec := {
    table := "items", sql := "UPDATE \"items\" SET \"summary\" = $1 WHERE (\"summary\" IS NULL)",
    setSql := "\"summary\" = $1", whereSql := "(\"summary\" IS NULL)", params := [.text "none"] }
  let snapV1 : Migrate.DbSchemaSnap := {
    name := "ProdMigDb", endpoint := .postgresUrl "postgres://u:supersecret@db.internal:5432/prod" true,
    tables := [itemTblV1, orgTbl],
    backfills := [bfSpec],
    encCols := [("items", [{ colName := "secret", keyEnv := "QED_MIG_TEST_KEY", fallback? := some "migrate-test-aead-key-32bytes!!!" }])] }
  let snapV2 : Migrate.DbSchemaSnap := {
    snapV1 with
    tables := [itemTblV2, orgTbl],
    encCols := [("items", [{ colName := "secret_v2", keyEnv := "QED_MIG_TEST_KEY", fallback? := some "migrate-test-aead-key-32bytes!!!" }])] }
  let snapOther : Migrate.DbSchemaSnap := { name := "AnalyticsDb", endpoint := .localPostgres "an", tables := [orgTbl] }
  let base := Migrate.SchemaBaseline.mkChecked "TestMod" [snapV1.redactedForBaseline]
  let mergedBase := Migrate.SchemaBaseline.mergeUpdate (some base) "TestMod" [snapOther]
  let baseJson := (Qed.toJson mergedBase).render
  let rtOk := match Qed.Json.parse (Qed.toJson base).render >>= Qed.fromJson (α := Migrate.SchemaBaseline) with
    | .ok b => b.schemaHash == base.schemaHash && b.databases.length == 1 && b.databases[0]!.tables.length == 2
    | .error _ => false
  let (sorted, hasCyc) := Migrate.topoSortTables [itemTblV1, orgTbl]
  let cycA : TableSchema := { name := sql!"a", columns := [{ name := sql!"id", colType := .int, isPrimaryKey := true }, { name := sql!"b_id", colType := .int, references? := some (sql!"b", sql!"id") }] }
  let cycB : TableSchema := { name := sql!"b", columns := [{ name := sql!"id", colType := .int, isPrimaryKey := true }, { name := sql!"a_id", colType := .int, references? := some (sql!"a", sql!"id") }] }
  let (cycSorted, cycFlag) := Migrate.topoSortTables [cycA, cycB]
  let selfPlan := Migrate.planMigration (Migrate.LiveDbCatalog.ofSchemaSnap snapV1) snapV1 []
  let ren := match Migrate.parseRenameSpec "items.secret=secret_v2" with | .ok r => [r] | .error _ => []
  let diffV2 := Migrate.planMigration (Migrate.LiveDbCatalog.ofSchemaSnap snapV1) snapV2 ren
  let onlineSql := diffV2.renderSql .online 5000 0
  let atomicSql := diffV2.renderSql .atomic 5000 0
  let liveV1 := Migrate.LiveDbCatalog.ofSchemaSnap snapV1
  let compatSame := Migrate.verifyRuntimeCompat liveV1 snapV1.toDbConfig
  let compatMiss := Migrate.verifyRuntimeCompat liveV1 snapV2.toDbConfig
  -- Check verifyRuntimeCompat catches nullable-in-code/NOT-NULL-in-DB, extra NOT NULL col without DEFAULT, stale RLS policy
  let liveStrictNull : Migrate.LiveDbCatalog := {
    liveV1 with
    tables := liveV1.tables.map fun lt =>
      if lt.name == "items" then
        { lt with
          columns := lt.columns.map (fun c => if c.name == "summary" then { c with nullable := false } else c) ++
            [{ name := "extra_req", pgType := "TEXT", colType? := some .text, nullable := false, hasDefault := false }],
          policyNames := lt.policyNames ++ ["qed_delete_stale"] }
      else lt }
  let compatStrictErrs := Migrate.verifyRuntimeCompat liveStrictNull snapV1.toDbConfig (requireAuthUsers := true)
  -- SQL statement splitter checks (dollar quotes, single/double quotes, nested block comments, line comments)
  let splitScript :=
    "-- header comment only;\n" ++
    "BEGIN;\nSET LOCAL lock_timeout = '5000ms';\n" ++
    "DO $qed_chk$ BEGIN /* nested /* ; */ comment */ PERFORM 'a;b''c'; END $qed_chk$;\n" ++
    "COMMIT;\n" ++
    "CREATE INDEX CONCURRENTLY IF NOT EXISTS \"idx_a;b\" ON \"t\" (\"x\");\n" ++
    "-- trailing comment only"
  let splitStmts := Migrate.splitSqlStatements splitScript
  -- Untouched orgs table must NOT get syncRls when only items changes
  let orgsSynced := diffV2.ops.any fun | .syncRls t _ => t.name.raw == "orgs" | _ => false
  -- syncRls emits ONE atomic SqlExecStep per table
  let rlsSteps := (Migrate.SchemaOp.syncRls itemTblV1 []).toSqlSteps .online
  -- Backfill scheduled before SET NOT NULL (phase 4 < phase 6)
  let liveNoBf : Migrate.LiveDbCatalog := { liveV1 with appliedBackfills := [] }
  let bfPlan := Migrate.planMigration liveNoBf snapV2 ren
  let bfIdx := bfPlan.ops.findIdx? fun | .runBackfill _ => true | _ => false
  let nnIdx := bfPlan.ops.findIdx? fun | .setColumnNotNull _ _ => true | _ => false
  -- Long identifier capped cleanly to <= 63 bytes
  let longName := fitPgIdent ("qed_fk_" ++ String.ofList (List.replicate 40 'a') ++ "_" ++ String.ofList (List.replicate 40 'b'))
  let longName2 := fitPgIdent ("qed_fk_" ++ String.ofList (List.replicate 40 'a') ++ "_" ++ String.ofList (List.replicate 40 'c'))
  c.checkAll [
    ("[prod-mig-pure] parsePgType handles PG format_type, arbitrary schemas, and whitespace before []",
      Migrate.parsePgType "timestamp with time zone" == some .timestamptz &&
      Migrate.parsePgType "double precision" == some .float &&
      Migrate.parsePgType "bigint[]" == some (.array .int) &&
      Migrate.parsePgType " public.vector(1536) " == some (.vector 1536) &&
      Migrate.parsePgType "extensions.vector(768)" == some (.vector 768) &&
      Migrate.parsePgType "text []" == some (.array .text) &&
      Migrate.parsePgType "TEXT[][]" == some (.array (.array .text))),
    ("[prod-mig-pure] isSafeExtName allows hyphenated PG extensions and rejects SQLi",
      isSafeExtName "uuid-ossp" && isSafeExtName "pg_trgm" && isSafeExtName "vector" && !isSafeExtName "a;DROP"),
    ("[prod-mig-pure] fitPgIdent keeps short names verbatim and caps long names to <= 63 chars without collision",
      fitPgIdent "qed_fk_items_org_id" == "qed_fk_items_org_id" &&
      longName.length <= 63 && longName2.length <= 63 && longName != longName2),
    ("[prod-mig-pure] SchemaBaseline merge preserves untouched DBs and redacts URLs & encryption fallbacks",
      rtOk && mergedBase.databases.length == 2 &&
      !hasSubstr baseJson "supersecret" && !hasSubstr baseJson "migrate-test-aead-key-32bytes!!!"),
    ("[prod-mig-pure] parseRenameSpec & validateRenames reject SQLi and unmatched renames",
      (Migrate.parseRenameSpec "items.old_col=new_col").isOk &&
      !(Migrate.parseRenameSpec "items.a;DROP=b").isOk &&
      !(Migrate.parseRenameSpec "items.a=a").isOk &&
      !(Migrate.parseRenameSpec "badformat").isOk &&
      (Migrate.validateRenames liveV1 snapV2 ren).isOk &&
      !(Migrate.validateRenames liveV1 snapV2 [{ table := "items", oldCol := "typo_col", newCol := "secret_v2" }]).isOk),
    ("[prod-mig-pure] topoSortTables orders parent before child and flags FK cycles",
      !hasCyc && sorted.map (·.name.raw) == ["orgs", "items"] && cycFlag && cycSorted.length == 2),
    ("[prod-mig-pure] self-diff against own snapshot (with backfills) is 0-op idempotent", selfPlan.isEmpty),
    ("[prod-mig-pure] v1->v2 diff flags breaking, encrypted rename, does not lock untouched orgs, and orders backfill before SET NOT NULL",
      diffV2.hasBreaking && !diffV2.hasDestructive && diffV2.hasEncryptedRename &&
      diffV2.preFlightChecks.length == 2 && !orgsSynced && rlsSteps.length == 1 &&
      match bfIdx, nnIdx with | some bi, some ni => bi < ni | _, _ => false),
    ("[prod-mig-pure] online SQL scopes SET LOCAL lock_timeout per tx (never global before CONCURRENTLY/VALIDATE)",
      hasAll onlineSql ["SET LOCAL lock_timeout = '5000ms'", "qed_nn_items_summary", "VALIDATE CONSTRAINT", "RENAME COLUMN \"secret\" TO \"secret_v2\""] &&
      !hasSubstr onlineSql "\nSET lock_timeout ="),
    ("[prod-mig-pure] atomic SQL wraps plan in BEGIN/COMMIT",
      hasAll atomicSql ["BEGIN;", "COMMIT;", "SET LOCAL lock_timeout", "SET NOT NULL"]),
    ("[prod-mig-pure] splitSqlStatements splits multi-statement scripts respecting quotes, comments, and dollar tags",
      splitStmts.length == 5 &&
      splitStmts[0]! == "BEGIN" &&
      splitStmts[2]!.startsWith "DO $qed_chk$" &&
      splitStmts[4]!.startsWith "CREATE INDEX CONCURRENTLY"),
    ("[prod-mig-pure] verifyRuntimeCompat passes on matching catalog and catches both nullability directions, extra NOT NULL, stale RLS, and missing auth_users",
      compatSame.isEmpty && !compatMiss.isEmpty &&
      compatStrictErrs.any (hasSubstr · "NOT NULL in DB, expected nullable") &&
      compatStrictErrs.any (hasSubstr · "extra column `items.extra_req`") &&
      compatStrictErrs.any (hasSubstr · "stale Qed RLS policies") &&
      compatStrictErrs.any (hasSubstr · "_qed_auth_users"))]

private def runProdMigrationHardeningSuite (c : TestChecker) (tmpDir : String) : IO Unit := do
  -- 1. Real --emit-sql -> --file roundtrip with CREATE INDEX CONCURRENTLY, CHECK, RLS & verify 0-op after!
  let idxTbl : TableSchema := {
    name := sql!"articles"
    columns := [
      { name := sql!"id", colType := .int, isPrimaryKey := true },
      { name := sql!"slug", colType := .text, isUnique := true },
      { name := sql!"views", colType := .int, checkSql? := some "\"views\" >= 0" },
      { name := sql!"title", colType := .text }]
    indexes := [IndexSchema.ofCols [sql!"title"]]
    checks := ["LENGTH(\"title\") > 0"]
    rlsRead? := some "TRUE", rlsInsert? := some "TRUE", rlsUpdate? := some "TRUE", rlsDelete? := some "TRUE" }
  let snapArt : Migrate.DbSchemaSnap := { name := "ArtDb", endpoint := .localPostgres "art", tables := [idxTbl] }
  withTestPgDb c "[prod-mig-hard] provision ArtDb for --emit-sql -> --file roundtrip" "pm_hard_1" fun artUrl => do
    c.expectOk "[prod-mig-hard] introspect empty ArtDb" (← MigrateExec.introspectPgCatalog artUrl false (some "ArtDb")) fun live0 => do
      let plan := Migrate.planMigration live0 snapArt []
      let emitted := plan.renderSql .online 5000 0
      c.check "[prod-mig-hard] emitted SQL contains CREATE INDEX CONCURRENTLY" (hasSubstr emitted "CREATE INDEX CONCURRENTLY")
      c.expectOk "[prod-mig-hard] executeSqlFile runs emitted online SQL with CONCURRENTLY cleanly"
        (← MigrateExec.executeSqlFile artUrl snapArt emitted [] { lockTimeoutMs := 5000 }) fun rem => do
          c.checkEq "[prod-mig-hard] post---file remaining plan is 0 ops" rem.ops.length 0
    -- Test partial SQL file records 'partial' (NOT 'applied')
    c.expectOk "[prod-mig-hard] partial SQL file leaves non-empty remaining plan and does not mark applied"
      (← MigrateExec.executeSqlFile artUrl { snapArt with tables := [{ idxTbl with columns := idxTbl.columns ++ [{ name := sql!"tag", colType := .text, nullable := true }] }] } "SELECT 1;" []) fun rem => do
        c.check "[prod-mig-hard] partial SQL file reports remaining ops" (!rem.isEmpty)
    -- Test RLS removal (drop rlsDelete?, then drop ALL RLS) + alterColumnType on RLS-referenced column + CHECK/index/FK edits!
    let idxTblDropDel : TableSchema := { idxTbl with rlsDelete? := none }
    let snapDropDel : Migrate.DbSchemaSnap := { snapArt with tables := [idxTblDropDel] }
    c.expectOk "[prod-mig-hard] remove rlsDelete? drops qed_delete_articles"
      (← MigrateExec.executeMigrationPlan artUrl snapDropDel [] { mode := .online }) fun _ => pure ()
    c.expectOk "[prod-mig-hard] verify qed_delete_articles gone & 0-op idempotent" (← MigrateExec.introspectPgCatalog artUrl false (some "ArtDb")) fun liveD => do
      let pols := (liveD.tables.find? (·.name == "articles")).map (·.policyNames) |>.getD []
      c.checkAll [
        ("[prod-mig-hard] qed_delete_articles dropped from pg_policies", !pols.contains "qed_delete_articles"),
        ("[prod-mig-hard] re-plan after rlsDelete? removal is 0 ops", (Migrate.planMigration liveD snapDropDel []).ops.length == 0)]
    -- Alter column type on a column referenced by an RLS policy (views: BIGINT -> TEXT) without [0A000]!
    let idxTblRlsCol : TableSchema := {
      idxTblDropDel with
      rlsRead? := some "\"views\" IS NOT NULL" }
    c.expectOk "[prod-mig-hard] set RLS referencing views column"
      (← MigrateExec.executeMigrationPlan artUrl { snapArt with tables := [idxTblRlsCol] } [] { mode := .online }) fun _ => pure ()
    let idxTblAlterType : TableSchema := {
      idxTblRlsCol with
      columns := idxTblRlsCol.columns.map fun col =>
        if col.name.raw == "views" then { col with colType := .text, checkSql? := some "LENGTH(\"views\") > 0" } else col
      indexes := [IndexSchema.ofCols [sql!"title"] (isUnique := true)]
      checks := ["LENGTH(\"title\") >= 2"] }
    c.expectOk "[prod-mig-hard] alterColumnType on RLS-referenced col + edit CHECK + edit index succeeds"
      (← MigrateExec.executeMigrationPlan artUrl { snapArt with tables := [idxTblAlterType] } [] { mode := .online }) fun _ => pure ()
    c.expectOk "[prod-mig-hard] post-alter/edit re-plan is 0 ops" (← MigrateExec.introspectPgCatalog artUrl false (some "ArtDb")) fun liveA => do
      c.checkEq "[prod-mig-hard] 0 ops after type+CHECK+index edits" (Migrate.planMigration liveA { snapArt with tables := [idxTblAlterType] } []).ops.length 0
    -- Remove ALL RLS from table -> relrowsecurity = false, 0 policies
    let idxTblNoRls : TableSchema := {
      idxTblAlterType with rlsRead? := none, rlsInsert? := none, rlsUpdate? := none, rlsDelete? := none, rlsUpdateTrigger? := none }
    c.expectOk "[prod-mig-hard] removing all RLS disables RLS cleanly"
      (← MigrateExec.executeMigrationPlan artUrl { snapArt with tables := [idxTblNoRls] } [] { mode := .online }) fun _ => pure ()
    c.expectOk "[prod-mig-hard] verify RLS disabled on articles" (← MigrateExec.introspectPgCatalog artUrl false (some "ArtDb")) fun liveN => do
      let tbl? := liveN.tables.find? (·.name == "articles")
      c.check "[prod-mig-hard] relrowsecurity=false and 0 policies" (tbl?.any fun t => !t.rlsEnabled && !t.rlsForced && t.policyNames.isEmpty)
    -- Backfill on a NON-RLS table as NOBYPASSRLS (qed_app) must NOT enable RLS lockout!
    discard <| PgWire.execParameterized artUrl "INSERT INTO \"articles\" (\"id\", \"slug\", \"views\", \"title\") VALUES (1, 's1', '0', 'ab'), (2, 's2', '0', 'cd')" #[]
    let bfNonRls : Migrate.BackfillSpec := {
      table := "articles",
      sql := "UPDATE \"articles\" SET \"views\" = $1 WHERE (\"id\" > $2)",
      setSql := "\"views\" = $1", whereSql := "(\"id\" > $2)", params := [.text "42", .int 0] }
    let snapWithBf : Migrate.DbSchemaSnap := { snapArt with tables := [idxTblNoRls], backfills := [bfNonRls] }
    c.expectOk "[prod-mig-hard] executeMigrationPlan with backfill on non-RLS table succeeds"
      (← MigrateExec.executeMigrationPlan artUrl snapWithBf [] { mode := .online, batchSize := 1 }) fun _ => pure ()
    c.expectOk "[prod-mig-hard] non-RLS table stays RLS-disabled & backfill is idempotent (0 ops on re-plan)"
      (← MigrateExec.introspectPgCatalog artUrl false (some "ArtDb")) fun liveBf => do
        let tbl? := liveBf.tables.find? (·.name == "articles")
        let cntRes ← PgWire.execParameterized artUrl "SELECT COUNT(*) FROM \"articles\" WHERE \"views\" = '42'" #[]
        let cnt := match cntRes with | .ok r => (r.rows[0]?.bind (·[0]?)) == some (.int 2) | .error _ => false
        c.checkAll [
          ("[prod-mig-hard] non-RLS table did NOT get locked out by ENABLE RLS", tbl?.any fun t => !t.rlsEnabled && !t.rlsForced),
          ("[prod-mig-hard] backfill referencing PK column updated all 2 rows", cnt),
          ("[prod-mig-hard] re-plan with applied backfill is 0-op idempotent", (Migrate.planMigration liveBf snapWithBf []).ops.length == 0)]

  -- 2. FK cycle on fresh DB + FK onDelete edit + >63-char long table/col names + resetDevDatabase stale table cleanup!
  let longTblName := sql!"very_long_table_name_for_postgresql_namedatalen_boundary_test"
  let longColName := sql!"very_long_column_name_for_postgresql_namedatalen_boundary"
  let cycA : TableSchema := {
    name := sql!"cyc_a"
    columns := [
      { name := sql!"id", colType := .int, isPrimaryKey := true },
      { name := sql!"b_id", colType := .int, nullable := true, references? := some (sql!"cyc_b", sql!"id"), onDelete := .noAction }] }
  let cycB : TableSchema := {
    name := sql!"cyc_b"
    columns := [
      { name := sql!"id", colType := .int, isPrimaryKey := true },
      { name := sql!"a_id", colType := .int, nullable := true, references? := some (sql!"cyc_a", sql!"id"), onDelete := .noAction }] }
  let longTbl : TableSchema := {
    name := longTblName
    columns := [
      { name := sql!"id", colType := .int, isPrimaryKey := true },
      { name := longColName, colType := .int, isUnique := true, nullable := true,
        references? := some (sql!"cyc_a", sql!"id"), checkSql? := some s!"\"{longColName.raw}\" >= 0" }]
    checks := [s!"\"{longColName.raw}\" < 1000"]
    rlsRead? := some "TRUE", rlsUpdateTrigger? := some "TRUE" }
  let snapCyc : Migrate.DbSchemaSnap := { name := "CycDb", endpoint := .localPostgres "cyc", tables := [cycA, cycB, longTbl] }
  withTestPgDb c "[prod-mig-hard] provision CycDb" "pm_hard_2" fun cycUrl => do
    c.expectOk "[prod-mig-hard] FK cycle + >63-byte names migrate cleanly on fresh DB"
      (← MigrateExec.executeMigrationPlan cycUrl snapCyc [] { mode := .online }) fun _ => pure ()
    c.expectOk "[prod-mig-hard] FK cycle + >63-byte names re-plan is 0-op idempotent"
      (← MigrateExec.introspectPgCatalog cycUrl false (some "CycDb")) fun liveC => do
        c.checkEq "[prod-mig-hard] 0 ops on CycDb re-plan" (Migrate.planMigration liveC snapCyc []).ops.length 0
    -- Change FK onDelete from noAction -> cascade on cyc_a.b_id
    let cycACasc : TableSchema := {
      cycA with columns := cycA.columns.map fun col => if col.name.raw == "b_id" then { col with onDelete := .cascade } else col }
    let snapCyc2 : Migrate.DbSchemaSnap := { snapCyc with tables := [cycACasc, cycB, longTbl] }
    c.expectOk "[prod-mig-hard] FK onDelete edit (noAction -> cascade) applies cleanly"
      (← MigrateExec.executeMigrationPlan cycUrl snapCyc2 [] { mode := .online }) fun _ => pure ()
    c.expectOk "[prod-mig-hard] FK onDelete edit verified in catalog & 0-op on re-plan"
      (← MigrateExec.introspectPgCatalog cycUrl false (some "CycDb")) fun liveC2 => do
        let fkCasc := (liveC2.tables.find? (·.name == "cyc_a")).any fun t =>
          t.foreignKeys.any fun fk => fk.col == "b_id" && fk.onDelete == .cascade && fk.validated
        c.checkAll [
          ("[prod-mig-hard] cyc_a.b_id FK now ON DELETE CASCADE & validated", fkCasc),
          ("[prod-mig-hard] 0 ops after FK onDelete change", (Migrate.planMigration liveC2 snapCyc2 []).ops.length == 0)]
    -- Drop cyc_b from target snap, then resetDevDatabase must STILL drop stale cyc_b + trigger functions!
    let snapReduced : Migrate.DbSchemaSnap := { snapCyc2 with tables := [cycA] }
    c.expectOk "[prod-mig-hard] resetDevDatabase drops stale live tables and trigger functions"
      (← MigrateExec.resetDevDatabase cycUrl false snapReduced) fun _ => pure ()
    c.expectOk "[prod-mig-hard] post-reset catalog has 0 user tables"
      (← MigrateExec.introspectPgCatalog cycUrl false (some "CycDb")) fun liveRst => do
        c.checkEq "[prod-mig-hard] 0 tables after resetDevDatabase" liveRst.tables.length 0

  -- 3. Lossless copyDatabase: DOUBLE PRECISION (15+ digits, 1e-9, NaN, Infinity, -Infinity), BYTEA,
  --    same-URL rejection, pre-migrated empty target NOT skipped, --force refresh, PK-less table, sequence sync!
  let lossTbl : TableSchema := {
    name := sql!"metrics"
    columns := [
      { name := sql!"id", colType := .int, isPrimaryKey := true },
      { name := sql!"val", colType := .float },
      { name := sql!"raw", colType := .bytes }] }
  let noPkTbl : TableSchema := {
    name := sql!"events_nopk"
    columns := [
      { name := sql!"tag", colType := .text },
      { name := sql!"n", colType := .int }] }
  let snapLoss : Migrate.DbSchemaSnap := { name := "LossDb", endpoint := .localPostgres "loss", tables := [lossTbl, noPkTbl] }
  withTestPgDb c "[prod-mig-hard] provision LossDb src" "pm_hard_loss_src" fun lSrc => do
    -- Create metrics with BIGSERIAL id to test sequence sync + events_nopk without PK
    discard <| PgWire.execDdl lSrc "CREATE TABLE \"metrics\" (\"id\" BIGSERIAL PRIMARY KEY, \"val\" DOUBLE PRECISION NOT NULL, \"raw\" BYTEA NOT NULL); CREATE TABLE \"events_nopk\" (\"tag\" TEXT NOT NULL, \"n\" BIGINT NOT NULL);"
    discard <| PgWire.execDdl lSrc
      "INSERT INTO \"metrics\" (\"id\", \"val\", \"raw\") VALUES (10, 1.234567890123456, '\\x0001feff'), (20, 1e-9, '\\xdeadbeef'), (30, 'NaN'::double precision, '\\x'), (40, 'Infinity'::double precision, '\\x42'), (50, '-Infinity'::double precision, '\\x99');"
    discard <| PgWire.execDdl lSrc "INSERT INTO \"events_nopk\" (\"tag\", \"n\") VALUES ('a', 1), ('b', 2), ('b', 2);"
    c.checkErrContains "[prod-mig-hard] copyDatabase rejects fromUrl == toUrl"
      (← MigrateExec.copyDatabase lSrc lSrc snapLoss []) "same PostgreSQL database"
    withTestPgDb c "[prod-mig-hard] provision LossDb dst" "pm_hard_loss_dst" fun lDst => do
      -- Pre-migrate empty target DB via online mode -> copyDatabase MUST NOT falsely skip it!
      c.expectOk "[prod-mig-hard] pre-migrate empty target schema"
        (← MigrateExec.executeMigrationPlan lDst snapLoss [] { mode := .online }) fun _ => pure ()
      -- Also attach a BIGSERIAL sequence to metrics.id on target to test sequence sync
      discard <| PgWire.execDdl lDst "CREATE SEQUENCE IF NOT EXISTS metrics_id_seq OWNED BY \"metrics\".\"id\"; ALTER TABLE \"metrics\" ALTER COLUMN \"id\" SET DEFAULT nextval('metrics_id_seq');"
      c.expectOk "[prod-mig-hard] copyDatabase does NOT skip pre-migrated empty target & preserves floats/NaN/Inf/bytes/no-PK"
        (← MigrateExec.copyDatabase lSrc lDst snapLoss [] { batchSize := 2 }) fun rep => do
          c.checkAll [
            ("[prod-mig-hard] pre-migrated empty target was copied (not skipped)", !rep.skipped),
            ("[prod-mig-hard] copied 5 metrics + 3 PK-less events = 8 rows", rep.rowsCopied == 8)]
      c.expectOk "[prod-mig-hard] verify exact DOUBLE PRECISION + NaN/Inf + BYTEA on target"
        (← PgWire.execParameterized lDst "SELECT \"id\", \"val\"::text, encode(\"raw\", 'hex') FROM \"metrics\" ORDER BY \"id\" ASC" #[]) fun res => do
          let ok1 := res.rows[0]? == some #[.int 10, .text "1.234567890123456", .text "0001feff"]
          let ok2 := res.rows[1]? == some #[.int 20, .text "1e-09", .text "deadbeef"]
          let ok3 := res.rows[2]? == some #[.int 30, .text "NaN", .text ""]
          let ok4 := res.rows[3]? == some #[.int 40, .text "Infinity", .text "42"]
          let ok5 := res.rows[4]? == some #[.int 50, .text "-Infinity", .text "99"]
          c.check "[prod-mig-hard] all 5 float/NaN/Inf/bytea rows preserved bit-for-bit" (ok1 && ok2 && ok3 && ok4 && ok5)
      -- Verify sequence synced past MAX(id)=50
      c.expectOk "[prod-mig-hard] BIGSERIAL sequence synced past MAX(id)=50"
        (← PgWire.execParameterized lDst "INSERT INTO \"metrics\" (\"val\", \"raw\") VALUES (3.5, '\\x01') RETURNING \"id\"" #[]) fun res => do
          let nextId : Nat := match res.rows[0]?.bind (·[0]?) with | some (SqlVal.int n) => n.toNat | _ => 0
          c.check "[prod-mig-hard] nextval > 50" (Nat.blt 50 nextId)
      -- Verify --force refreshes target cleanly (removes the extra row id=51 and produces exact 3 PK-less rows, zero duplicates!)
      c.expectOk "[prod-mig-hard] copyDatabase --force refreshes stale rows and avoids PK-less duplicates"
        (← MigrateExec.copyDatabase lSrc lDst snapLoss [] { batchSize := 2 } (force := true)) fun rep => do
          c.check "[prod-mig-hard] --force copied exact 8 rows" (!rep.skipped && rep.rowsCopied == 8)

  -- 4. Missing encryption key fails BEFORE RENAME COLUMN, and interrupted AEAD re-encryption is idempotent!
  let encTblV1 : TableSchema := {
    name := sql!"secrets"
    columns := [{ name := sql!"id", colType := .int, isPrimaryKey := true }, { name := sql!"s1", colType := .text }] }
  let encTblV2 : TableSchema := {
    name := sql!"secrets"
    columns := [{ name := sql!"id", colType := .int, isPrimaryKey := true }, { name := sql!"s2", colType := .text }] }
  let encKey := "hardening-aead-key-32bytes!!!!!!"
  let snapEnc1 : Migrate.DbSchemaSnap := {
    name := "EncHardDb", endpoint := .localPostgres "eh", tables := [encTblV1],
    encCols := [("secrets", [{ colName := "s1", keyEnv := "QED_NONEXISTENT_KEY_XYZ" }])] }
  let snapEnc2NoKey : Migrate.DbSchemaSnap := {
    name := "EncHardDb", endpoint := .localPostgres "eh", tables := [encTblV2],
    encCols := [("secrets", [{ colName := "s2", keyEnv := "QED_NONEXISTENT_KEY_XYZ" }])] }
  let encMetaOk : Migrate.EncColMeta := { colName := "s2", keyEnv := "QED_NONEXISTENT_KEY_XYZ", fallback? := some encKey }
  let snapEnc2Ok : Migrate.DbSchemaSnap := {
    name := "EncHardDb", endpoint := .localPostgres "eh", tables := [encTblV2],
    encCols := [("secrets", [encMetaOk])] }
  withTestPgDb c "[prod-mig-hard] provision EncHardDb" "pm_hard_enc" fun encUrl => do
    c.expectOk "[prod-mig-hard] init EncHardDb" (← MigrateExec.executeMigrationPlan encUrl snapEnc1 [] { mode := .online }) fun _ => pure ()
    let ct1 ← match ← Prim.aeadEncrypt encKey.toUTF8 "secrets.s1".toUTF8 "alpha".toUTF8 with | .ok b => pure (Qed.Base64.encode b) | .error _ => pure ""
    let ct2 ← match ← Prim.aeadEncrypt encKey.toUTF8 "secrets.s2".toUTF8 "beta".toUTF8 with | .ok b => pure (Qed.Base64.encode b) | .error _ => pure ""
    discard <| PgWire.execParameterized encUrl "INSERT INTO \"secrets\" (\"id\", \"s1\") VALUES (1, $1), (2, $2)" #[.text ct1, .text ct2]
    let renS : List Migrate.RenameSpec := [{ table := "secrets", oldCol := "s1", newCol := "s2" }]
    c.checkErrContains "[prod-mig-hard] missing encryption key aborts BEFORE RENAME COLUMN"
      (← MigrateExec.executeMigrationPlan encUrl snapEnc2NoKey renS { mode := .atomic }) "missing required encryption key"
    c.expectOk "[prod-mig-hard] column s1 still intact after key pre-flight abort"
      (← MigrateExec.introspectPgCatalog encUrl false (some "EncHardDb")) fun liveE => do
        let hasS1 := (liveE.tables.find? (·.name == "secrets")).any fun t => t.columns.any (·.name == "s1")
        c.check "[prod-mig-hard] s1 was not renamed before key check" hasS1
    -- Row 1 has oldAad (secrets.s1) while row 2 ALREADY has newAad (secrets.s2) -> atomic rename + idempotent resume succeeds!
    c.expectOk "[prod-mig-hard] --atomic encrypted rename with mixed oldAad/newAad rows succeeds idempotently"
      (← MigrateExec.executeMigrationPlan encUrl snapEnc2Ok renS { mode := .atomic }) fun _ => pure ()
    c.expectOk "[prod-mig-hard] both rows decrypt cleanly under secrets.s2"
      (← PgWire.execParameterized encUrl "SELECT \"s2\" FROM \"secrets\" ORDER BY \"id\" ASC" #[]) fun res => do
        let decAt (i : Nat) : IO (Option String) := do
          match res.rows[i]?.bind (·[0]?) with
          | some (SqlVal.text b64) =>
              let raw := (Qed.Base64.decode b64).toOption.getD ByteArray.empty
              match ← Prim.aeadDecrypt encKey.toUTF8 "secrets.s2".toUTF8 raw with
              | .ok pt => return String.fromUTF8? pt
              | .error _ => return none
          | _ => return none
        let p1 ← decAt 0
        let p2 ← decAt 1
        c.check "[prod-mig-hard] row 1='alpha', row 2='beta' under new AAD" (p1 == some "alpha" && p2 == some "beta")

  -- 5. CLI flag conflict rejection + multi-DB baseline merge + secret redaction
  let (cwd, qedBin, lp) := (← IO.currentDir, ← qedBinPath, ← getLeanPath)
  let cliEnv := #[("QED_HOME", some cwd.toString), ("LEAN_PATH", some lp)]
  let conflictCases : List (String × Array String) := [
    ("--file --dry-run", #["migrate", "--file", s!"{tmpDir}/x.sql", "--dry-run", "--skip-build"]),
    ("--snapshot --dry-run", #["migrate", "--snapshot", "--dry-run", "--skip-build"]),
    ("--dev --reset --emit-sql", #["migrate", "--dev", "--reset", "--emit-sql", s!"{tmpDir}/x.sql", "--skip-build"]),
    ("--dry-run --check", #["migrate", "--dry-run", "--check", "--skip-build"]),
    ("--from/--to --offline", #["migrate", "--from", "postgres://127.0.0.1/a", "--to", "postgres://127.0.0.1/b", "--offline", "--skip-build"])]
  forList conflictCases fun (lbl, args) => do
    let (code, _, err) ← runCmd qedBin args (cwd := some cwd) (env := cliEnv)
    c.check s!"[cli-migrate-hard] rejects conflicting flags `{lbl}`" (code != 0) err
  -- Multi-DB snapshot merge: snapshotting VaultDb then EncVaultDb preserves BOTH DBs and redacts secrets!
  let multiSnap := s!"{tmpDir}/multi_schema.json"
  let (c1, _, e1) ← runCmd qedBin #["migrate", "--snapshot", "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--skip-build", "--baseline", multiSnap] (cwd := some cwd) (env := cliEnv)
  let (c2, _, e2) ← runCmd qedBin #["migrate", "--snapshot", "--mod", "QedTests.DbChecks", "--db", "EncVaultDb", "--skip-build", "--baseline", multiSnap] (cwd := some cwd) (env := cliEnv)
  let multiTxt ← IO.FS.readFile multiSnap
  let hasBoth := hasSubstr multiTxt "\"VaultDb\"" && hasSubstr multiTxt "\"EncVaultDb\""
  let noFallbackSecret := !hasSubstr multiTxt "dev-enc-vault-key"
  c.check "[cli-migrate-hard] --snapshot --db merges without wiping other DBs and redacts encryption fallbacks"
    (c1 == 0 && c2 == 0 && hasBoth && noFallbackSecret) (e1 ++ e2)

private def runProdMigrationPgSuite (c : TestChecker) (tmpDir : String) : IO Unit := do
  runProdMigrationPureChecks c
  runProdMigrationHardeningSuite c tmpDir
  let encKey := "migrate-test-aead-key-32bytes!!!"
  let encMetaV1 : Migrate.EncColMeta := { colName := "secret", keyEnv := "QED_MIG_TEST_KEY", fallback? := some encKey }
  let encMetaV2 : Migrate.EncColMeta := { colName := "secret_v2", keyEnv := "QED_MIG_TEST_KEY", fallback? := some encKey }
  let orgTbl : TableSchema := {
    name := sql!"orgs"
    columns := [
      { name := sql!"id", colType := .text, isPrimaryKey := true },
      { name := sql!"name", colType := .text }]
    rlsRead? := some "TRUE", rlsInsert? := some "TRUE", rlsUpdate? := some "TRUE", rlsDelete? := some "TRUE" }
  let itemTblV1 : TableSchema := {
    name := sql!"items"
    columns := [
      { name := sql!"id", colType := .int, isPrimaryKey := true },
      { name := sql!"org_id", colType := .text, references? := some (sql!"orgs", sql!"id"), onDelete := .cascade },
      { name := sql!"summary", colType := .text, nullable := true },
      { name := sql!"secret", colType := .text, nullable := true },
      { name := sql!"score", colType := .int }]
    indexes := [IndexSchema.ofCols [sql!"org_id"]]
    rlsRead? := some "current_setting('qed.user_id', true) = \"org_id\"",
    rlsInsert? := some "current_setting('qed.user_id', true) = \"org_id\"",
    rlsUpdate? := some "current_setting('qed.user_id', true) = \"org_id\"",
    rlsDelete? := some "current_setting('qed.user_id', true) = \"org_id\"" }
  let itemTblV2 : TableSchema := {
    itemTblV1 with
    columns := [
      { name := sql!"id", colType := .int, isPrimaryKey := true },
      { name := sql!"org_id", colType := .text, references? := some (sql!"orgs", sql!"id"), onDelete := .cascade },
      { name := sql!"summary", colType := .text, nullable := false },
      { name := sql!"secret_v2", colType := .text, nullable := true },
      { name := sql!"score", colType := .int },
      { name := sql!"views", colType := .int, nullable := false }]
    checks := ["\"score\" >= 10"] }
  let snapV1 : Migrate.DbSchemaSnap := {
    name := "ProdMigDb", endpoint := .localPostgres "pm1",
    tables := [itemTblV1, orgTbl], encCols := [("items", [encMetaV1])] }
  let snapV2 : Migrate.DbSchemaSnap := {
    name := "ProdMigDb", endpoint := .localPostgres "pm1",
    tables := [itemTblV2, orgTbl], encCols := [("items", [encMetaV2])] }
  withTestPgDb c "[prod-mig] provision source PG DB" "pm_src" fun srcUrl => do
    -- 1. Online initial creation + idempotent no-op + read-only startup verify
    c.expectOk "[prod-mig] online v1 init" (← MigrateExec.executeMigrationPlan srcUrl snapV1 [] { mode := .online }) fun n => do
      c.check "[prod-mig] online v1 applied ops" (n >= 4)
    c.expectOk "[prod-mig] introspect after v1" (← MigrateExec.introspectPgCatalog srcUrl false (some "ProdMigDb")) fun live1 => do
      let pNoop := Migrate.planMigration live1 snapV1 []
      c.checkEq "[prod-mig] re-plan v1 is empty no-op (0 ops)" pNoop.ops.length 0
      c.checkEq "[prod-mig] ledger recorded applied schema hash" live1.appliedHash? (some snapV1.schemaHash)
    c.check "[prod-mig] verifyDatabaseSchema passes for v1" (← MigrateExec.verifyDatabaseSchema srcUrl false snapV1.toDbConfig).isOk
    c.checkErrContains "[prod-mig] verifyDatabaseSchema rejects mismatched v2 in prod"
      (← MigrateExec.verifyDatabaseSchema srcUrl false snapV2.toDbConfig) "Run `qed migrate`"
    -- 2. Seed orgs + 12 RLS-protected items (some with NULL summary, one with score=5 violating v2 CHECK, plus encrypted secret)
    discard <| PgWire.execParameterizedWithSession srcUrl "INSERT INTO \"orgs\" (\"id\", \"name\") VALUES ('alice', 'Alice Org'), ('bob', 'Bob Org')" #[] "alice" "user:alice"
    discard <| PgWire.execDdl srcUrl "CREATE TABLE IF NOT EXISTS \"_qed_auth_users\" (\"sub\" TEXT PRIMARY KEY, \"created_at\" BIGINT NOT NULL)"
    discard <| PgWire.execParameterized srcUrl "INSERT INTO \"_qed_auth_users\" (\"sub\", \"created_at\") VALUES ('alice', 100), ('bob', 200)" #[]
    let seedRow (id : Nat) (owner : String) (sum? : Option String) (score : Int) (plainSec : String) : IO Unit := do
      let ct ← match ← Prim.aeadEncrypt encKey.toUTF8 "items.secret".toUTF8 plainSec.toUTF8 with
        | .ok bs => pure (Qed.Base64.encode bs) | .error _ => pure ""
      let sumVal := sum?.elim SqlVal.null SqlVal.text
      discard <| PgWire.execParameterizedWithSession srcUrl
        "INSERT INTO \"items\" (\"id\", \"org_id\", \"summary\", \"secret\", \"score\") VALUES ($1, $2, $3, $4, $5)"
        #[.int (Int.ofNat id), .text owner, sumVal, .text ct, .int score] owner s!"user:{owner}"
    forList (List.range 12) fun i => do
      let id := i + 1
      let owner := if i % 2 == 0 then "alice" else "bob"
      let sum? := if i < 6 then none else some s!"note-{id}"
      let score : Int := if i == 0 then 5 else Int.ofNat (20 + i)
      seedRow id owner sum? score s!"top-secret-{id}"
    -- 3. Pre-flight catches NULL summary (6 rows) AND score < 10 (1 row) BEFORE mutating schema!
    let renV2 : List Migrate.RenameSpec := [{ table := "items", oldCol := "secret", newCol := "secret_v2" }]
    c.checkErrContains "[prod-mig] pre-flight aborts v2 before mutating on violating rows"
      (← MigrateExec.executeMigrationPlan srcUrl snapV2 renV2 { mode := .online }) "pre-flight data checks failed"
    -- 4. Fix violating rows using keyset-batched backfill (batchSize := 3 across 12 rows!)
    let bfSum : Migrate.BackfillSpec := { table := "items", sql := "UPDATE \"items\" SET \"summary\" = $1 WHERE (\"summary\" IS NULL)", params := [.text "backfilled"] }
    let bfScore : Migrate.BackfillSpec := { table := "items", sql := "UPDATE \"items\" SET \"score\" = $1 WHERE (\"score\" < $2)", params := [.int 10, .int 10] }
    c.checkOkBy "[prod-mig] keyset-batched backfill updates all 6 NULL summaries (batchSize=3)"
      (← MigrateExec.runBatchedBackfill srcUrl false false true itemTblV1 bfSum (batchSize := 3)) id 6
    c.checkOkBy "[prod-mig] keyset-batched backfill fixes score < 10 row"
      (← MigrateExec.runBatchedBackfill srcUrl false false true itemTblV1 bfScore (batchSize := 3)) id 1
    -- 5. Now online v2 migration succeeds (PG 12+ NOT NULL, VALIDATE CHECK, add column, rename + AEAD re-encryption!)
    c.expectOk "[prod-mig] online v1->v2 apply succeeds" (← MigrateExec.executeMigrationPlan srcUrl snapV2 renV2 { mode := .online, batchSize := 4 }) fun n => do
      c.check "[prod-mig] v1->v2 applied ops" (n >= 4)
    c.expectOk "[prod-mig] post-v2 catalog matches cleanly" (← MigrateExec.introspectPgCatalog srcUrl false (some "ProdMigDb")) fun livePost => do
      let pAfter := Migrate.planMigration livePost snapV2 []
      c.checkEq "[prod-mig] post-v2 re-plan is 0-op no-op" pAfter.ops.length 0
      let hasValidChk := (livePost.tables.find? (·.name == "items")).any fun t =>
        t.checks.any fun ck => ck.name == "qed_chk_items_0" && ck.validated
      let noHelperNn := (livePost.tables.find? (·.name == "items")).any fun t =>
        !t.checks.any fun ck => ck.name == "qed_nn_items_summary"
      c.checkAll [
        ("[prod-mig] CHECK constraint is validated (convalidated=true)", hasValidChk),
        ("[prod-mig] PG 12+ helper NOT NULL constraint cleaned up", noHelperNn)]
    -- Verify renamed encrypted column decrypts under NEW AAD `items.secret_v2` and fails under OLD AAD `items.secret`
    c.expectOk "[prod-mig] read renamed encrypted row as alice"
      (← PgWire.execParameterizedWithSession srcUrl "SELECT \"secret_v2\", \"summary\", \"views\" FROM \"items\" WHERE \"id\" = 1" #[] "alice" "user:alice") fun res => do
        match res.rows[0]?.bind (·[0]?), res.rows[0]?.bind (·[1]?), res.rows[0]?.bind (·[2]?) with
        | some (SqlVal.text b64), some (SqlVal.text sumS), some (SqlVal.int v) =>
            let raw := (Qed.Base64.decode b64).toOption.getD ByteArray.empty
            let decNew ← Prim.aeadDecrypt encKey.toUTF8 "items.secret_v2".toUTF8 raw
            let decOld ← Prim.aeadDecrypt encKey.toUTF8 "items.secret".toUTF8 raw
            c.checkAll [
              ("[prod-mig] renamed encrypted column decrypts with new AAD items.secret_v2",
                (decNew.toOption.bind String.fromUTF8?) == some "top-secret-1"),
              ("[prod-mig] renamed encrypted column rejects old AAD items.secret", !decOld.isOk),
              ("[prod-mig] backfilled summary & default views preserved", sumS == "backfilled" && v == 0)]
        | _, _, _ => c.check "[prod-mig] expected row 1 columns" false
    -- 6. Destructive gate + atomic mode test
    let snapV3 : Migrate.DbSchemaSnap := {
      snapV2 with tables := [{ itemTblV2 with columns := itemTblV2.columns.filter (·.name.raw != "views") }, orgTbl] }
    c.expectOk "[prod-mig] introspect before v3 drop" (← MigrateExec.introspectPgCatalog srcUrl false (some "ProdMigDb")) fun liveV2 => do
      let pDrop := Migrate.planMigration liveV2 snapV3 []
      c.check "[prod-mig] v3 plan marked destructive" pDrop.hasDestructive
      c.checkErrContains "[prod-mig] destructive plan rejected without --allow-destructive"
        (← MigrateExec.executeMigrationPlan srcUrl snapV3 [] { mode := .atomic, allowDestructive := false }) "allow-destructive"
      c.expectOk "[prod-mig] destructive drop succeeds in --atomic mode with --allow-destructive"
        (← MigrateExec.executeMigrationPlan srcUrl snapV3 [] { mode := .atomic, allowDestructive := true }) fun _ => pure ()
    -- 7. Resumable FK-ordered `--from` -> `--to` new-DB copy (with RLS source + AEAD rename + `_qed_auth_users` + resume!)
    let itemTblNewDb : TableSchema := {
      itemTblV2 with
      columns := [
        { name := sql!"id", colType := .int, isPrimaryKey := true },
        { name := sql!"org_id", colType := .text, references? := some (sql!"orgs", sql!"id"), onDelete := .cascade },
        { name := sql!"summary", colType := .text, nullable := false },
        { name := sql!"secret_v3", colType := .text, nullable := true },
        { name := sql!"score", colType := .int },
        { name := sql!"extra_flag", colType := .bool, nullable := false }] }
    let snapNewDb : Migrate.DbSchemaSnap := {
      name := "ProdMigDb", endpoint := .localPostgres "pm_dst",
      tables := [itemTblNewDb, orgTbl],
      encCols := [("items", [{ colName := "secret_v3", keyEnv := "QED_MIG_TEST_KEY", fallback? := some encKey }])] }
    let copyRen : List Migrate.RenameSpec := [{ table := "items", oldCol := "secret_v2", newCol := "secret_v3" }]
    withTestPgDb c "[prod-mig] provision fresh target PG DB" "pm_dst" fun dstUrl => do
      c.expectOk "[prod-mig] copyDatabase src->dst (batchSize=4, RLS + FK + AEAD + auth_users)"
        (← MigrateExec.copyDatabase srcUrl dstUrl snapNewDb copyRen { batchSize := 4 }) fun rep => do
          c.checkAll [
            ("[prod-mig] copy did not skip fresh target", !rep.skipped),
            ("[prod-mig] copy moved 2 tables, 14 total rows (2 orgs + 12 items)", rep.tablesCopied == 2 && rep.rowsCopied == 14),
            ("[prod-mig] copy preserved 2 _qed_auth_users", rep.authUsersCopy == 2)]
      -- Verify RLS enforced on new DB AND Alice's 6 items decrypt under new AAD `items.secret_v3`
      c.checkOkBy "[prod-mig] target DB FORCE RLS blocks anonymous reads (0 rows)"
        (← PgWire.execParameterized dstUrl "SELECT COUNT(*) FROM \"items\"" #[])
        (fun r => match r.rows[0]?.bind (·[0]?) with | some (SqlVal.int n) => n | _ => -1) (0 : Int)
      c.expectOk "[prod-mig] target DB Alice sees 6 rows with re-encrypted secret_v3 & default extra_flag"
        (← PgWire.execParameterizedWithSession dstUrl "SELECT \"id\", \"secret_v3\", \"extra_flag\" FROM \"items\" ORDER BY \"id\" ASC" #[] "alice" "user:alice") fun res => do
          let okCnt := res.rows.size == 6
          let okDec ← match res.rows[0]?.bind (·[1]?), res.rows[0]?.bind (·[2]?) with
            | some (SqlVal.text b64), some (SqlVal.bool f) =>
                let raw := (Qed.Base64.decode b64).toOption.getD ByteArray.empty
                let pt ← Prim.aeadDecrypt encKey.toUTF8 "items.secret_v3".toUTF8 raw
                pure ((pt.toOption.bind String.fromUTF8?) == some "top-secret-1" && f == false)
            | _, _ => pure false
          c.check "[prod-mig] target DB Alice rows + AEAD v3 verified" (okCnt && okDec)
      -- Re-running copyDatabase is an instant idempotent no-op!
      c.checkOkBy "[prod-mig] copyDatabase re-run skips already-migrated target"
        (← MigrateExec.copyDatabase srcUrl dstUrl snapNewDb copyRen { batchSize := 4 }) (·.skipped) true
      -- Crash-resume test: delete half the rows + mark partial cursor in `_qed_migration_state`, then resume!
      discard <| PgWire.execParameterizedWithSession dstUrl "DELETE FROM \"items\" WHERE \"id\" > 6" #[] "alice" "user:alice"
      discard <| PgWire.execParameterizedWithSession dstUrl "DELETE FROM \"items\" WHERE \"id\" > 6" #[] "bob" "user:bob"
      discard <| PgWire.execParameterized dstUrl
        "UPDATE \"_qed_migration_state\" SET \"last_cursor\" = '[\"6\"]', \"rows_copied\" = 6, \"completed\" = FALSE WHERE \"db_name\" = 'ProdMigDb' AND \"table_name\" = 'items'" #[]
      discard <| PgWire.execParameterized dstUrl "DELETE FROM \"_qed_migrations\"" #[]
      c.expectOk "[prod-mig] copyDatabase resumes cleanly from partial cursor"
        (← MigrateExec.copyDatabase srcUrl dstUrl snapNewDb copyRen { batchSize := 3 }) fun rep => do
          c.check "[prod-mig] resumed copy reached 14 rows total with parity" (!rep.skipped && rep.rowsCopied == 14)
    -- 8. Real `qed migrate` CLI binary end-to-end test against VaultDb in QedTests.DbChecks
    let (cwd, qedBin, lp) := (← IO.currentDir, ← qedBinPath, ← getLeanPath)
    let cliEnv := #[("QED_HOME", some cwd.toString), ("LEAN_PATH", some lp)]
    let snapFile := s!"{tmpDir}/vault_schema.json"
    let sqlFile := s!"{tmpDir}/vault_plan.sql"
    let (snCode, snOut, snErr) ← runCmd qedBin #["migrate", "--snapshot", "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--skip-build", "--baseline", snapFile] (cwd := some cwd) (env := cliEnv)
    let snapExists ← System.FilePath.pathExists snapFile
    c.check "[cli-migrate] --snapshot writes qed_schema.json" (snCode == 0 && snapExists) (snOut ++ snErr)
    let (rstCode, _, rstErr) ← runCmd qedBin #["migrate", "--reset", "--env", "prod", "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--skip-build"] (cwd := some cwd) (env := cliEnv)
    c.check "[cli-migrate] --reset strictly rejected on --env prod" (rstCode != 0 && hasSubstr rstErr "strictly restricted to `--env dev`") rstErr
    withTestPgDb c "[cli-migrate] provision VaultDb live DB" "cli_vault_1" fun v1Url => do
      let (dryCode, dryOut, dryErr) ← runCmd qedBin #["migrate", "--dry-run", "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--url", v1Url, "--skip-build"] (cwd := some cwd) (env := cliEnv)
      c.check "[cli-migrate] --dry-run prints plan & SQL" (dryCode == 0 && hasSubstr dryOut "CREATE TABLE IF NOT EXISTS \"notes\"") (dryOut ++ dryErr)
      let (chkPreCode, _, _) ← runCmd qedBin #["migrate", "--check", "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--url", v1Url, "--skip-build"] (cwd := some cwd) (env := cliEnv)
      c.check "[cli-migrate] --check exits 1 before migration" (chkPreCode != 0)
      let (emCode, _, emErr) ← runCmd qedBin #["migrate", "--emit-sql", sqlFile, "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--url", v1Url, "--skip-build"] (cwd := some cwd) (env := cliEnv)
      let sqlExists ← System.FilePath.pathExists sqlFile
      c.check "[cli-migrate] --emit-sql writes SQL file" (emCode == 0 && sqlExists) emErr
      -- Apply the emitted SQL file directly via `--file` (real end-to-end roundtrip with CREATE INDEX CONCURRENTLY!)
      let (fEmCode, fEmOut, fEmErr) ← runCmd qedBin #["migrate", "--file", sqlFile, "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--url", v1Url, "--skip-build"] (cwd := some cwd) (env := cliEnv)
      c.check "[cli-migrate] --emit-sql -> --file roundtrip succeeds on VaultDb with CONCURRENTLY" (fEmCode == 0 && hasSubstr fEmOut "matches compiled schema") (fEmOut ++ fEmErr)
      let (chkPostCode, chkPostOut, chkPostErr) ← runCmd qedBin #["migrate", "--check", "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--url", v1Url, "--skip-build"] (cwd := some cwd) (env := cliEnv)
      c.check "[cli-migrate] --check exits 0 after --file migration" (chkPostCode == 0 && hasSubstr chkPostOut "up to date") (chkPostOut ++ chkPostErr)
      let (noopCode, noopOut, noopErr) ← runCmd qedBin #["migrate", "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--url", v1Url, "--skip-build"] (cwd := some cwd) (env := cliEnv)
      c.check "[cli-migrate] second run is clean no-op" (noopCode == 0 && hasSubstr noopOut "no migration needed") (noopOut ++ noopErr)
      -- Seed 1 note and test CLI `--from` -> `--to` with `--check` (before & after) into a fresh DB!
      discard <| PgWire.execParameterizedWithSession v1Url
        "INSERT INTO \"notes\" (\"id\", \"ownerId\", \"body\", \"version\", \"status\") VALUES (1, 'alice', 'cli-copied-note', 0, 'draft')" #[] "alice" "user:alice"
      withTestPgDb c "[cli-migrate] provision VaultDb target DB" "cli_vault_2" fun v2Url => do
        let (cpChkPre, _, _) ← runCmd qedBin #["migrate", "--from", v1Url, "--to", v2Url, "--check", "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--skip-build"] (cwd := some cwd) (env := cliEnv)
        c.check "[cli-migrate] --from/--to --check exits 1 before copy (read-only)" (cpChkPre != 0)
        let (cpCode, cpOut, cpErr) ← runCmd qedBin #["migrate", "--from", v1Url, "--to", v2Url, "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--skip-build"] (cwd := some cwd) (env := cliEnv)
        c.check "[cli-migrate] --from -> --to migrates live VaultDb via CLI" (cpCode == 0 && hasSubstr cpOut "migrated `VaultDb` to new DB") (cpOut ++ cpErr)
        let (cpChkPost, _, cpChkPostErr) ← runCmd qedBin #["migrate", "--from", v1Url, "--to", v2Url, "--check", "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--skip-build"] (cwd := some cwd) (env := cliEnv)
        c.check "[cli-migrate] --from/--to --check exits 0 after copy" (cpChkPost == 0) cpChkPostErr
        c.checkOkBy "[cli-migrate] copied VaultDb note readable under FORCE RLS"
          (← PgWire.execParameterizedWithSession v2Url "SELECT \"body\" FROM \"notes\" WHERE \"id\" = 1" #[] "alice" "user:alice")
          (·.rows == #[#[.text "cli-copied-note"]]) true
      -- Test `--offline --check` against matching baseline (exit 0) and modified baseline (exit 1)
      let (offOkCode, _, offOkErr) ← runCmd qedBin #["migrate", "--offline", "--check", "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--skip-build", "--baseline", snapFile] (cwd := some cwd) (env := cliEnv)
      c.check "[cli-migrate] --offline --check exits 0 against matching baseline" (offOkCode == 0) offOkErr
      let staleSnap := (← IO.FS.readFile snapFile).replace "\"body\"" "\"old_body\""
      let staleFile := s!"{tmpDir}/stale_schema.json"
      IO.FS.writeFile staleFile staleSnap
      let (offBadCode, _, offBadErr) ← runCmd qedBin #["migrate", "--offline", "--check", "--mod", "QedTests.DbChecks", "--db", "VaultDb", "--skip-build", "--baseline", staleFile] (cwd := some cwd) (env := cliEnv)
      c.check "[cli-migrate] --offline --check exits 1 on breaking baseline drift" (offBadCode != 0 && hasSubstr offBadErr "migration required") offBadErr

@[noinline, nospecialize]
private def runEncryptedColumnSuite (c : TestChecker) (dbUrl : String) : IO Unit := do
  let srvInst := withRedirectedDb (.postgresUrl dbUrl (ssrfGuard := false))
  let cfg := DbChecks.EncVaultDb.config
  c.expectOk "[enc-db] schema init" (← @MonadServer.dbExecDdl IO srvInst cfg) fun () => do
    let alice (fn : String) (req := ByteArray.empty) := @DbChecks.EncVaultApi.dispatchM IO _ srvInst (RequestCtx.forUser "alice") fn req
    let some inp1 := DbChecks.SecretNoteInput.parse { body := "top-secret payload 🔐" } | c.check "[enc-db] parse inp1" false; return
    let some inp2 := DbChecks.SecretNoteInput.parse { body := "updated secret 🔑" } | c.check "[enc-db] parse inp2" false; return
    let blob := ByteArray.mk #[1, 2, 3, 255]
    c.checkRpcDomainOk (E := DbChecks.EncVaultApi.save.Error) (α := DbChecks.EncVaultDb.entries) "[enc-db] insert row 1"
      (← alice "save" (Qed.Proto.encode ((1 : Nat), (inp1, (some blob : Option ByteArray))))) fun r1 =>
      c.check "[enc-db] insert returns plaintext" (r1.body == "top-secret payload 🔐" && r1.raw == some blob)
    c.expectOk "[enc-db] insert row 2 (same plaintext)" (← alice "save" (Qed.Proto.encode ((2 : Nat), (inp1, (none : Option ByteArray))))) fun _ => pure ()
    let rawQ := SqlQuery.select (sql!"entries") [sql!"id", sql!"body"] .litTrue [(sql!"id", .asc)] none none
    c.checkOkBy "[enc-db] anonymous raw read blocked by Postgres FORCE RLS (0 rows)"
      (← @MonadServer.dbExec IO srvInst cfg rawQ AuthToken.anonymous) (·.rows.size) 0
    c.expectOk "[enc-db] alice raw Postgres read" (← @MonadServer.dbExec IO srvInst cfg rawQ (AuthToken.ofUser "alice")) fun res => do
      c.check "[enc-db] 2 raw rows stored" (res.rows.size == 2)
      match res.rows[0]?.bind (·[1]?), res.rows[1]?.bind (·[1]?) with
      | some (SqlVal.text ct1), some (SqlVal.text ct2) =>
          c.checkAll [("[enc-db] ciphertext hides plaintext", !hasSubstr ct1 "top-secret" && !hasSubstr ct2 "top-secret"),
            ("[enc-db] ciphertext satisfies derived CHECK bounds", 40 <= ct1.length && ct1.length <= 304 && 40 <= ct2.length && ct2.length <= 304),
            ("[enc-db] randomized AES-GCM nonces differ", ct1 != ct2)]
      | _, _ => c.check "[enc-db] raw body cells are TEXT" false
    c.checkProtoBy (α := Option DbChecks.EncVaultDb.entries) "[enc-db] findOne decrypts row 1" (← alice "get" (Qed.Proto.encode (1 : Nat))) (fun opt => opt.map fun r => (r.body, r.raw)) (some ("top-secret payload 🔐", some blob))
    c.checkProtoBy (α := Array DbChecks.EncVaultDb.entries) "[enc-db] select decrypts all rows" (← alice "list") (fun rs => rs.map fun r => (r.id, r.body, r.raw)) #[(1, "top-secret payload 🔐", some blob), (2, "top-secret payload 🔐", none)]
    c.checkProtoBy (α := Option DbChecks.EncVaultDb.entries) "[enc-db] updateOne re-encrypts" (← alice "edit" (Qed.Proto.encode ((1 : Nat), inp2))) (fun opt => opt.map (·.body)) (some "updated secret 🔑")
    let tamperQ := SqlQuery.update (sql!"entries") [(sql!"body", .param (.text (String.ofList (List.replicate 44 'A'))))] (.binOp .eq (.col (sql!"id")) (.param (.int 2))) []
    c.expectOk "[enc-db] raw tamper update as alice" (← @MonadServer.dbExec IO srvInst cfg tamperQ (AuthToken.ofUser "alice")) fun _ => do
      c.check "[enc-db] tampered ciphertext rejected on read" (!(← alice "get" (Qed.Proto.encode (2 : Nat))).isOk)
    let badLenQ := SqlQuery.insert (sql!"entries") [(sql!"id", .int 99), (sql!"ownerId", .text "alice"), (sql!"body", .text (String.ofList (List.replicate 308 'A'))), (sql!"note", .text (String.ofList (List.replicate 44 'A'))), (sql!"raw", .null)] []
    c.check "[enc-db] Postgres CHECK rejects oversized ciphertext" (!(← @MonadServer.dbExec IO srvInst cfg badLenQ (AuthToken.ofUser "alice")).isOk)

private def runRoadmapSuite (c : TestChecker) (dbUrl : String) : IO Unit := do
  let cfg := { DbChecks.RoadmapDb.config with endpoint := .postgresUrl dbUrl false, devFallback? := none, envEndpoints? := none }
  let srvInst := withRedirectedDb (.postgresUrl dbUrl (ssrfGuard := false))
  let asUser (u fn : String) (req := ByteArray.empty) := @DbChecks.RoadmapApi.dispatchM IO _ srvInst (RequestCtx.forUser u) fn req
  c.expectOk "[roadmap] migrateDatabase creates tables" (← Native.migrateDatabase cfg) fun _ => do
    c.checkProtoBy (α := DbChecks.RoadmapDb.orgs) "[roadmap] org inserted" (← asUser "alice" "insertOrg" (Qed.Proto.encode ("org1", "Acme"))) (·.name) "Acme"
    c.checkProtoBy (α := DbChecks.RoadmapDb.projects) "[roadmap] enum roundtrip (.queued)" (← asUser "alice" "insertProject" (Qed.Proto.encode ("p1", "org1"))) (·.stage) DbChecks.DeployStage.queued
    c.expectOk "[roadmap] migrateDatabase runs backfill" (← Native.migrateDatabase cfg) fun _ => do
      c.checkProtoBy (α := Option DbChecks.RoadmapDb.projects) "[roadmap] backfill updated null note to migrated" (← asUser "alice" "getProject" (Qed.Proto.encode "p1")) (·.bind (·.note)) (some "migrated")
    c.checkProtoBy (α := DbChecks.RoadmapDb.projects) "[roadmap] upsert updated stage & note"
      (← asUser "alice" "upsertBuilding" (Qed.Proto.encode ("p1", ("org1", (some "v2" : Option String)))))
      (fun p => (p.stage, p.note)) (DbChecks.DeployStage.building, some "v2")
    c.check "[roadmap] conflict where filtered out bob's hijack upsert" (!(← asUser "bob" "upsertBuilding" (Qed.Proto.encode ("p1", ("org1", (some "hijack" : Option String))))).isOk)
    c.checkProtoBy (α := Option DbChecks.RoadmapDb.projects) "[roadmap] updateOne promoted project to live" (← asUser "alice" "promoteToLive" (Qed.Proto.encode "p1")) (·.map (·.stage)) (some DbChecks.DeployStage.live)
    c.checkProto (α := Nat) "[roadmap] alice live count == 1" (← asUser "alice" "countLive") 1
    c.checkProto (α := Nat) "[roadmap] bob live count == 0 (RLS)" (← asUser "bob" "countLive") 0
    c.checkRpcDomainErr (E := DbChecks.RoadmapApi.abortTxInsertOrg.Error) (α := Bool) "[roadmap] transaction returned fail(.aborted)"
      (← asUser "alice" "abortTxInsertOrg" (Qed.Proto.encode ("org_rb", "Rolled Back"))) (·.tag == .aborted)
    c.checkProtoBy (α := Option DbChecks.RoadmapDb.orgs) "[roadmap] rollback verified" (← asUser "alice" "getOrg" (Qed.Proto.encode "org_rb")) Option.isNone true
    forList [("[roadmap] insertOrIgnore returned some", "First", some "First"), ("[roadmap] duplicate ignored", "Second", none)] fun (lbl, name, want) => do
      c.checkProtoBy (α := Option DbChecks.RoadmapDb.orgs) lbl (← asUser "alice" "idempotentOrg" (Qed.Proto.encode ("org_ign", name))) (·.map (·.name)) want
    c.checkProtoBy (α := DbChecks.RoadmapDb.services) "[roadmap] registerService Field roundtrip" (← asUser "alice" "registerService" (Qed.Proto.encode ("web", (8080 : Nat)))) (·.port.val) 8080
    c.expectOk "[roadmap] insert scaling row for atomic +=" (← asUser "alice" "insertScaling" (Qed.Proto.encode ("s1", ((1 : Nat), (2 : Nat))))) fun _ => do
      c.checkProtoBy (α := Option DbChecks.RoadmapDb.scaling) "[roadmap] maxInstances incremented atomically" (← asUser "alice" "bumpScalingMax" (Qed.Proto.encode ("s1", (5 : Nat)))) (·.map (·.maxInstances)) (some 7)
      c.checkProtoBy (α := Option DbChecks.RoadmapDb.scaling) "[roadmap] maxInstances decremented atomically" (← asUser "alice" "decScalingMax" (Qed.Proto.encode ("s1", (3 : Nat)))) (·.map (·.maxInstances)) (some 4)
    c.checkProto (α := Nat) "[roadmap] deleted 1 row" (← asUser "alice" "deleteProject" (Qed.Proto.encode "p1")) 1

private def runKeyRotationAndMetaSuite (c : TestChecker) (dbUrl : String) : IO Unit := do
  let (envRef, decCountRef) := (← IO.mkRef [("VAULT_PRIMARY_KEY", "key-v1-initial-material-32bytes!")], ← IO.mkRef 0)
  let srvInst := withMockEnvInst (withRedirectedDb (.postgresUrl dbUrl (ssrfGuard := false))) (fun v => return (← envRef.get).lookup v) (onDecrypt? := some (decCountRef.modify (· + 1)))
  let cfg := DbChecks.RotatingVaultDb.config
  c.expectOk "[enc-rot] schema init" (← @MonadServer.dbExecDdl IO srvInst cfg) fun () => do
    let alice (fn : String) (req := ByteArray.empty) := @DbChecks.RotatingVaultApi.dispatchM IO _ srvInst (RequestCtx.forUser "alice") fn req
    forList [(1, "stripe-live", "sk_live_alpha"), (2, "github-pat", "ghp_secret_beta")] fun (id, label, sec) => do
      c.expectOk s!"[enc-rot] save row {id} under K1" (← alice "save" (Qed.Proto.encode (id, (label, sec)))) fun _ => pure ()
    envRef.set []; decCountRef.set 0
    c.checkProtoBy (α := Array DbChecks.RotatingVaultDb.entries.Meta) "[enc-meta] selectMeta succeeds without encryption key" (← alice "listMeta") (·.map fun m => (m.id, m.label)) #[(1, "stripe-live"), (2, "github-pat")]
    c.checkProtoBy (α := Option DbChecks.RotatingVaultDb.entries.Meta) "[enc-meta] findOneMeta succeeds without encryption key" (← alice "getMeta" (Qed.Proto.encode (2 : Nat))) (·.map (·.label)) (some "github-pat")
    c.checkProto (α := Array (Nat × String)) "[enc-meta] .columns([id, label]).select() succeeds without key" (← alice "listLabels") #[(1, "stripe-live"), (2, "github-pat")]
    c.checkProto (α := Option String) "[enc-meta] .columns(label).findOne() succeeds without key" (← alice "getLabel" (Qed.Proto.encode (1 : Nat))) (some "stripe-live")
    c.checkEq "[enc-meta] ZERO aeadDecrypt calls across all metadata projections" (← decCountRef.get) 0
    envRef.set [("VAULT_PREV_KEY", "key-v1-initial-material-32bytes!")]
    c.check "[enc-rot] missing primary key fails closed even when prevKey is set" (!(← alice "get" (Qed.Proto.encode (1 : Nat))).isOk)
    envRef.set [("VAULT_PRIMARY_KEY", "key-v2-rotated-material-32bytes!"), ("VAULT_PREV_KEY", "key-v1-initial-material-32bytes!")]
    c.checkProtoBy (α := Option DbChecks.RotatingVaultDb.entries) "[enc-rot] K1 row 1 decrypts via prevKeys fallback" (← alice "get" (Qed.Proto.encode (1 : Nat))) (·.map (·.secret)) (some "sk_live_alpha")
    c.checkProtoBy (α := Option DbChecks.RotatingVaultDb.entries) "[enc-rot] updateOne re-encrypts row 1 under K2" (← alice "rotateValue" (Qed.Proto.encode ((1 : Nat), "sk_live_alpha_v2"))) (·.map (·.secret)) (some "sk_live_alpha_v2")
    envRef.set [("VAULT_PRIMARY_KEY", "key-v2-rotated-material-32bytes!")]
    c.checkProtoBy (α := Option DbChecks.RotatingVaultDb.entries) "[enc-rot] rotated row 1 reads with K2 alone" (← alice "get" (Qed.Proto.encode (1 : Nat))) (·.map (·.secret)) (some "sk_live_alpha_v2")
    c.check "[enc-rot] unrotated K1 row 2 fails once K1 removed" (!(← alice "get" (Qed.Proto.encode (2 : Nat))).isOk)

private def runMultiTenantCrossTableSuite (c : TestChecker) (dbUrl : String) : IO Unit := do
  let srvInst := withRedirectedDb (.postgresUrl dbUrl (ssrfGuard := false))
  c.expectOk "[cross-rls] schema init" (← @MonadServer.dbExecDdl IO srvInst DbChecks.MultiTenantDb.config) fun () => do
    let asUser (u fn : String) (req := ByteArray.empty) := @DbChecks.MultiTenantApi.dispatchM IO _ srvInst (RequestCtx.forUser u) fn req
    forList [("alice", "app1", "Alpha", none), ("alice", "app2", "Beta Org", some "org1"), ("bob", "app3", "Bob Private", none)] fun (u, id, name, orgId) => do
      c.expectOk s!"[cross-rls] {u} creates {id}" (← asUser u "createApp" (Qed.Proto.encode (id, (name, orgId)))) fun _ => pure ()
    forList [("m1", "app1", "charlie", "admin", "accepted"), ("m2", "app1", "dave", "viewer", "accepted"), ("m3", "app1", "eve", "admin", "pending")] fun (id, appId, u, role, status) => do
      c.expectOk s!"[cross-rls] add {u} ({status} {role}) on {appId}" (← asUser "alice" "addMember" (Qed.Proto.encode (id, (appId, (u, (role, status)))))) fun _ => pure ()
    c.expectOk "[cross-rls] add frank in org1" (← asUser "alice" "addOrgMember" (Qed.Proto.encode ("om1", ("org1", "frank")))) fun _ => pure ()
    forList [("alice sees own app1, app2", "alice", #["app1", "app2"]), ("charlie sees shared app1", "charlie", #["app1"]),
        ("dave sees shared app1", "dave", #["app1"]), ("eve (pending) sees nothing", "eve", #[]),
        ("frank (org1) sees org app2", "frank", #["app2"]), ("bob sees only own app3", "bob", #["app3"]), ("outsider sees nothing", "mallory", #[])] fun (tag, u, want) => do
      c.checkProtoBy (α := Array DbChecks.MultiTenantDb.apps) s!"[cross-rls] {tag}" (← asUser u "listAccessibleApps") (·.map (·.id)) want
    c.checkProtoBy (α := Array DbChecks.MultiTenantDb.apps) "[cross-rls] listSharedApps for charlie returns [app1]" (← asUser "charlie" "listSharedApps") (·.map (·.id)) #["app1"]
    forList [("dave (viewer) cannot rename app1", "dave", "renameAppAsAdmin", "Hacked", none),
        ("eve (pending admin) cannot rename app1", "eve", "renameAppAsAdmin", "PendingHack", none),
        ("charlie (accepted admin) renames app1 via role in [owner, admin]", "charlie", "renameAppAsAdmin", "Alpha v2", some "Alpha v2"),
        ("charlie renames app1 via role == admin", "charlie", "renameAppAsSpecificAdmin", "Alpha v3", some "Alpha v3")] fun (tag, u, fn, newName, want) => do
      c.checkProtoBy (α := Option DbChecks.MultiTenantDb.apps) s!"[cross-rls] {tag}" (← asUser u fn (Qed.Proto.encode ("app1", newName))) (·.map (·.name)) want
    -- Cross-table `policy insert` (unguarded owner, guarded admin/bare/nested/row/insertOrIgnore/encrypted)
    c.expectOk "[cross-rls-ins] alice (owner) deploys without guard" (← asUser "alice" "deployAsOwner" (Qed.Proto.encode ("d_own", ("app1", "owner-v1")))) fun _ => pure ()
    c.expectOk "[cross-rls-ins] charlie (admin) deploys via cross-table where" (← asUser "charlie" "deployAsAdmin" (Qed.Proto.encode ("d_adm", ("app1", ("alice", "admin-v1"))))) fun _ => pure ()
    c.expectOk "[cross-rls-ins] charlie (admin) deploys via bare where" (← asUser "charlie" "deployAsAdminBareWhere" (Qed.Proto.encode ("d_bare", ("app1", ("alice", "bare-v1"))))) fun _ => pure ()
    c.expectOk "[cross-rls-ins] charlie (admin) deploys via row struct" (← asUser "charlie" "deployRowAsAdmin" (Qed.Proto.encode ({ id := "d_row", appId := "app1", ownerId := "alice", label := "row-v1", active := true : DbChecks.MultiTenantDb.deployments }))) fun _ => pure ()
    forList [("dave (viewer) rejected 403 on deployAsAdmin", "dave", "deployAsAdmin", "d_v", "app1"),
        ("eve (pending admin) rejected 403 on deployAsAdmin", "eve", "deployAsAdmin", "d_p", "app1"),
        ("mallory (outsider) rejected 403 on deployAsOrgMember", "mallory", "deployAsOrgMember", "d_m", "app2"),
        ("frank (org1) rejected 403 on non-org app1", "frank", "deployAsOrgMember", "d_f1", "app1")] fun (tag, u, fn, depId, appId) => do
      match ← asUser u fn (Qed.Proto.encode (depId, (appId, ("alice", "denied")))) with
      | .error e => c.check s!"[cross-rls-ins] {tag}" (e.code == 403) s!"expected 403, got {e.code}: {e.message}"
      | .ok _ => c.check s!"[cross-rls-ins] {tag}" false "expected 403 error, got ok"
    c.expectOk "[cross-rls-ins] frank (org1) deploys on app2 via nested any" (← asUser "frank" "deployAsOrgMember" (Qed.Proto.encode ("d_org", ("app2", ("alice", "org-v1"))))) fun _ => pure ()
    c.checkProtoBy (α := Option DbChecks.MultiTenantDb.deployments) "[cross-rls-ins] charlie insertOrIgnore inserts first time" (← asUser "charlie" "deployIdempotentAsAdmin" (Qed.Proto.encode ("d_ign", ("app1", ("alice", "ign-v1"))))) (·.map (·.id)) (some "d_ign")
    c.checkProtoBy (α := Option DbChecks.MultiTenantDb.deployments) "[cross-rls-ins] charlie insertOrIgnore duplicate returns none" (← asUser "charlie" "deployIdempotentAsAdmin" (Qed.Proto.encode ("d_ign", ("app1", ("alice", "ign-v1"))))) (·.map (·.id)) none
    c.checkProtoBy (α := Option DbChecks.MultiTenantDb.deployments) "[cross-rls-ins] dave (viewer) insertOrIgnore returns none without inserting" (← asUser "dave" "deployIdempotentAsAdmin" (Qed.Proto.encode ("d_ign_bad", ("app1", ("alice", "ign-bad"))))) (·.map (·.id)) none
    c.checkProtoBy (α := Array DbChecks.MultiTenantDb.deployments) "[cross-rls-ins] app1 has exactly 5 authorized deployments" (← asUser "alice" "listDeployments" (Qed.Proto.encode "app1")) (·.map (·.id)) #["d_adm", "d_bare", "d_ign", "d_own", "d_row"]
    c.checkProtoBy (α := Array DbChecks.MultiTenantDb.deployments) "[cross-rls-ins] app2 has exactly 1 org deployment" (← asUser "alice" "listDeployments" (Qed.Proto.encode "app2")) (·.map (·.id)) #["d_org"]
    c.expectOk "[cross-rls-ins] charlie (admin) inserts encrypted app_secret" (← asUser "charlie" "createSecretAsAdmin" (Qed.Proto.encode ("s1", ("app1", ("alice", "sk_live_cross_table"))))) fun _ => pure ()
    match ← asUser "dave" "createSecretAsAdmin" (Qed.Proto.encode ("s2", ("app1", ("alice", "sk_denied")))) with
    | .error e => c.check "[cross-rls-ins] dave (viewer) rejected 403 on encrypted app_secret" (e.code == 403) s!"expected 403, got {e.code}"
    | .ok _ => c.check "[cross-rls-ins] dave (viewer) rejected 403 on encrypted app_secret" false "expected 403"
    c.checkProtoBy (α := Array DbChecks.MultiTenantDb.app_secrets) "[cross-rls-ins] encrypted secret roundtrips cleanly" (← asUser "charlie" "listSecrets" (Qed.Proto.encode "app1")) (·.map fun s => (s.id, s.secret)) #[("s1", "sk_live_cross_table")]
    c.checkOkBy "[cross-rls-ins] anonymous raw SQL on app_secrets returns 0 rows (Postgres FORCE RLS)"
      (← PgWire.execParameterized dbUrl "SELECT \"secret\" FROM \"app_secrets\" WHERE \"id\" = $1" #[.text "s1"]) (·.rows.size) 0
    match ← PgWire.execParameterizedWithSession dbUrl "SELECT \"secret\" FROM \"app_secrets\" WHERE \"id\" = $1" #[.text "s1"] "alice" "user:alice" with
    | .ok r => c.check "[cross-rls-ins] encrypted secret ciphertext on disk != plaintext" (match r.rows[0]?.bind (·[0]?) with | some (SqlVal.text ct) => ct != "sk_live_cross_table" && ct.length >= 40 | _ => false)
    | .error e => c.check "[cross-rls-ins] raw Postgres inspect secret" false e

private def runCloudPolicySuite (c : TestChecker) (migUrl appUrl : String) : IO Unit := do
  let cpCfg := withTwoRoleCfg DbChecks.CloudPolicyDb.config migUrl appUrl
  let srvInst := withRedirectedDb (.postgresUrl appUrl false) (some (.postgresUrl migUrl false))
  c.expectOk "[cloud-pol] schema init (two-role)" (← Native.migrateDatabase cpCfg) fun _ => do
    c.expectOk "[cloud-pol] verifyDatabaseSchema passes as qed_app" (← MigrateExec.verifyDatabaseSchema appUrl false cpCfg) fun () => pure ()
    let asUser (u fn : String) (req := ByteArray.empty) := @DbChecks.CloudPolicyApi.dispatchM IO _ srvInst (RequestCtx.forUser u) fn req
    let asOps (fn : String) (req := ByteArray.empty) := @DbChecks.CloudPolicyApi.dispatchM IO _ srvInst (RequestCtx.forPrincipal (.system "ops")) fn req
    c.expectOk "[cloud-pol] seed operator op1" (← asOps "seedOperator" (Qed.Proto.encode "op1")) fun _ => pure ()
    forList [("alice", "alice@qed.dev", 5000), ("bob", "bob@qed.dev", 2000),
        ("charlie", "charlie@qed.dev", 0), ("dave", "dave@qed.dev", 0), ("op1", "op@qed.dev", 0)] fun (id, email, cap) => do
      c.expectOk s!"[cloud-pol] seed account {id}" (← asUser id "seedAccount" (Qed.Proto.encode (id, (email, cap)))) fun _ => pure ()
    forList [("a1", "Alpha"), ("a2", "Beta")] fun (id, name) => do
      c.expectOk s!"[cloud-pol] alice creates {id}" (← asUser "alice" "createApp" (Qed.Proto.encode (id, name))) fun _ => pure ()
    forList [("m1", "a1", "charlie", "admin", "accepted"), ("m2", "a1", "dave", "viewer", "accepted")] fun (id, appId, u, role, status) => do
      c.expectOk s!"[cloud-pol] add member {u}" (← asUser "alice" "addMember" (Qed.Proto.encode (id, (appId, (u, (role, status)))))) fun _ => pure ()
    c.expectOk "[cloud-pol] add db1 on a1" (← asUser "charlie" "addAppDb" (Qed.Proto.encode ("db1", ("a1", ("alice", true))))) fun _ => pure ()
    c.expectOk "[cloud-pol] add db2 on a2" (← asUser "alice" "addAppDb" (Qed.Proto.encode ("db2", ("a2", ("alice", true))))) fun _ => pure ()
    c.expectOk "[cloud-pol] add secret on a1" (← asUser "charlie" "addSecret" (Qed.Proto.encode ("s1", ("a1", ("alice", ("STRIPE_KEY", "sk_live_123")))))) fun _ => pure ()
    c.checkProtoBy (α := Option (String × String)) "[cloud-pol] lookupUserIdByEmail resolves bob" (← asUser "dave" "lookupUserIdByEmail" (Qed.Proto.encode "bob@qed.dev")) id (some ("bob", "bob@qed.dev"))
    c.checkProtoBy (α := Option (String × Nat)) "[cloud-pol] collaborator dave reads alice spendCap" (← asUser "dave" "getOwnerSpendCap" (Qed.Proto.encode "alice")) id (some ("alice", 5000))
    c.checkProtoBy (α := Option (String × Nat)) "[cloud-pol] outsider bob gets none for alice spendCap" (← asUser "bob" "getOwnerSpendCap" (Qed.Proto.encode "alice")) id none
    c.checkProto (α := Array (String × Nat)) "[cloud-pol] collaborator dave groupBy(id).sum(spendCap) for alice" (← asUser "dave" "sumSpendCapByOwner" (Qed.Proto.encode "alice")) #[("alice", 5000)]
    c.checkProto (α := Array (String × Nat)) "[cloud-pol] outsider bob groupBy(id).sum(spendCap) returns []" (← asUser "bob" "sumSpendCapByOwner" (Qed.Proto.encode "alice")) #[]
    c.checkProtoBy (α := Nat) "[cloud-pol] collaborator dave counts all 2 of alice managed dbs" (← asUser "dave" "countOwnerManagedDbs" (Qed.Proto.encode "alice")) id 2
    c.checkProtoBy (α := Nat) "[cloud-pol] outsider bob counts 0 of alice managed dbs" (← asUser "bob" "countOwnerManagedDbs" (Qed.Proto.encode "alice")) id 0
    c.checkProtoBy (α := Array DbChecks.CloudPolicyDb.app_secrets.Meta) "[cloud-pol] viewer dave reads secret metadata" (← asUser "dave" "listSecretMeta" (Qed.Proto.encode "a1")) (·.map (·.label)) #["STRIPE_KEY"]
    -- Narrow policies MUST NOT widen base-table FOR SELECT on accounts / app_dbs / app_secrets!
    c.checkOkBy "[cloud-pol] base SELECT accounts as dave returns only dave (not widened by read(cols))"
      (← PgWire.execParameterizedWithSession appUrl "SELECT \"id\" FROM \"accounts\"" #[] "dave" "user:dave" false "{}" true) (·.rows.size) 1
    c.checkOkBy "[cloud-pol] base SELECT app_dbs as dave returns only db1 (not widened by policy count)"
      (← PgWire.execParameterizedWithSession appUrl "SELECT \"id\" FROM \"app_dbs\"" #[] "dave" "user:dave" false "{}" true) (·.rows.size) 1
    c.checkOkBy "[cloud-pol] base SELECT app_secrets as dave returns 0 rows (not widened by readMeta)"
      (← PgWire.execParameterizedWithSession appUrl "SELECT \"secret\" FROM \"app_secrets\"" #[] "dave" "user:dave" false "{}" true) (·.rows.size) 0
    c.checkProtoBy (α := Option DbChecks.CloudPolicyDb.apps) "[cloud-pol] admin charlie renames a1" (← asUser "charlie" "renameApp" (Qed.Proto.encode ("a1", "Alpha Renamed"))) (·.map (·.name)) (some "Alpha Renamed")
    -- Two-state BEFORE UPDATE trigger blocks unauthorized raw SQL updates with SQLSTATE 42501
    c.checkErrContains "[cloud-pol] BEFORE UPDATE trigger rejects admin charlie hijacking a1.ownerId (42501)"
      (← PgWire.execParameterizedWithSession appUrl "UPDATE \"apps\" SET \"ownerId\" = 'charlie' WHERE \"id\" = 'a1'" #[] "charlie" "user:charlie") "42501"
    c.checkErrContains "[cloud-pol] BEFORE UPDATE trigger rejects viewer dave suspending a1 (42501)"
      (← PgWire.execParameterizedWithSession appUrl "UPDATE \"apps\" SET \"suspended\" = TRUE WHERE \"id\" = 'a1'" #[] "dave" "user:dave") "42501"
    -- pg_temp table shadowing attack: temp tables in pg_temp MUST NOT hijack SECURITY DEFINER fns or BEFORE UPDATE trigger!
    if let .ok pgCfg := PgWire.parsePgUrl appUrl then
      c.expectOk "[cloud-pol] pg_temp shadow attack acquire conn" (← PgWire.acquireConn pgCfg) fun (conn0, _) => do
        let shadowDdl := "CREATE TEMP TABLE \"operators\" (\"userId\" TEXT); INSERT INTO pg_temp.\"operators\" VALUES ('dave'); CREATE TEMP TABLE \"app_members\" (\"id\" TEXT, \"appId\" TEXT, \"userId\" TEXT, \"role\" TEXT, \"status\" TEXT); INSERT INTO pg_temp.\"app_members\" VALUES ('evil', 'a1', 'dave', 'admin', 'accepted')"
        let (r1, c1) ← PgWire.execSimpleOnConn conn0 shadowDdl
        c.check "[cloud-pol] pg_temp shadow tables created" r1.isOk
        let (r2, c2) ← PgWire.execOnConn c1 "SELECT set_config('qed.user_id', 'dave', false), \"public\".\"qed_fn_isOperator\"()" #[]
        c.check "[cloud-pol] pg_temp.operators cannot spoof SECURITY DEFINER qed_fn_isOperator" (match r2 with | .ok (res, _) => res.rows[0]?.bind (·[1]?) == some (.bool false) | .error _ => false)
        let (r3, c3) ← PgWire.execOnConn c2 "UPDATE \"public\".\"apps\" SET \"suspended\" = TRUE WHERE \"id\" = 'a1'" #[]
        c.checkErrContains "[cloud-pol] pg_temp.app_members/operators cannot spoof BEFORE UPDATE trigger (42501)" (r3.map Prod.fst) "42501"
        PgWire.releaseConn { c3 with closeOnRelease := true }
    c.checkErrContains "[cloud-pol] Postgres RLS rejects transfer when former owner loses SELECT visibility" (← asUser "alice" "transferApp" (Qed.Proto.encode ("a1", "bob"))) "42501"
    c.expectOk "[cloud-pol] alice retains admin membership on a1 before transfer" (← asUser "alice" "addMember" (Qed.Proto.encode ("m0", ("a1", ("alice", ("admin", "accepted")))))) fun _ => pure ()
    c.checkProtoBy (α := Option DbChecks.CloudPolicyDb.apps) "[cloud-pol] alice transfers a1 to bob" (← asUser "alice" "transferApp" (Qed.Proto.encode ("a1", "bob"))) (·.map (·.ownerId)) (some "bob")
    c.checkProtoBy (α := Option DbChecks.CloudPolicyDb.apps) "[cloud-pol] operator suspends a2" (← asUser "op1" "operatorSuspendApp" (Qed.Proto.encode ("a2", true))) (·.map (·.suspended)) (some true)
    c.checkProtoBy (α := Option DbChecks.CloudPolicyDb.apps) "[cloud-pol] non-operator dave cannot suspend a2" (← asUser "dave" "operatorSuspendApp" (Qed.Proto.encode ("a2", false))) (·.map (·.suspended)) none
    c.checkProtoBy (α := Array DbChecks.CloudPolicyDb.accounts) "[cloud-pol] operator lists all 5 accounts (zero 42P17)" (← asUser "op1" "listAllAccountsAsOp") (·.size) 5
    c.checkProtoBy (α := Array DbChecks.CloudPolicyDb.accounts) "[cloud-pol] non-operator lists 0 accounts" (← asUser "dave" "listAllAccountsAsOp") (·.size) 0
    let accReadLine := ((DbChecks.CloudPolicyDb.rlsDdl.splitOn "\n").find? (·.startsWith "CREATE POLICY \"qed_read_accounts\"")).getD ""
    c.checkAll [
      ("[cloud-pol] rlsDdl schema-qualifies tables & pins search_path = pg_catalog, public, pg_temp",
        hasAll DbChecks.CloudPolicyDb.rlsDdl ["FROM \"public\".\"app_members\"", "FROM \"public\".\"operators\"", "SET search_path = pg_catalog, public, pg_temp"]),
      ("[cloud-pol] rlsDdl emits pinned BEFORE UPDATE trigger + narrow views/fns",
        hasAll DbChecks.CloudPolicyDb.rlsDdl ["CREATE OR REPLACE FUNCTION \"public\".\"qed_rls_upd_apps\"()", "BEFORE UPDATE ON \"public\".\"apps\" FOR EACH ROW", "ERRCODE = '42501'", "OLD.\"ownerId\"", "NEW.\"ownerId\"", "qed_by_accounts_0", "qed_v_col_accounts_1", "qed_cnt_app_dbs", "qed_v_meta_app_secrets"]),
      ("[cloud-pol] accounts base FOR SELECT is NOT widened by narrow read(cols) policies",
        hasSubstr accReadLine "\"public\".\"qed_fn_isOperator\"()" && !(hasSubstr accReadLine "IS NOT NULL"))]

private def runPrincipalSuite (c : TestChecker) (dbUrl : String) : IO Unit := do
  let envRef ← IO.mkRef ([] : List (String × String))
  let srvInst := withMockEnvInst (withRedirectedDb (.postgresUrl dbUrl (ssrfGuard := false))) (fun v => return (← envRef.get).lookup v)
  let atomicInst : MonadAtomic Unit IO := Native.withStateBox (← Prim.mkStateBox ())
  let postRoute (path body : String) (hdrs : List (String × String) := []) :=
    @DbChecks.PrincipalApi.httpDispatchM IO _ srvInst { headers := hdrs, body } "POST" path
  let hmacHex (key msg : String) : IO String := return Qed.Proto.encodeHex (← Prim.hmacSha256 key.toUTF8 msg.toUTF8)
  c.expectOk "[principal] schema init" (← @MonadServer.dbExecDdl IO srvInst DbChecks.PrincipalDb.config) fun () => do
    c.checkErrCode "[principal] Stripe webhook 500 when secret unset" (← postRoute "/webhooks/stripe" "{}") 500
    let (stripeSec, ghSec, cronSec, bearerSec) := ("whsec_live_test", "ghsec_live_test", "cron_live_secret", "bearer_live_secret")
    envRef.set [("TEST_STRIPE_WH_SECRET", stripeSec), ("TEST_GITHUB_WH_SECRET", ghSec), ("TEST_CRON_SECRET", cronSec), ("TEST_BEARER_SECRET", bearerSec)]
    let nowS := (← Prim.nowMs).toNat / 1000
    let stripeBody := "{\"type\":\"invoice.paid\"}"
    let goodStripeSig ← hmacHex stripeSec s!"{nowS}.{stripeBody}"
    let oldTs := if nowS > 600 then nowS - 600 else 0
    let expiredStripeSig ← hmacHex stripeSec s!"{oldTs}.{stripeBody}"
    c.checkErrCode "[principal] Stripe webhook 401 on bad sig" (← postRoute "/webhooks/stripe" stripeBody [("stripe-signature", s!"t={nowS},v1=0000")]) 401
    c.checkErrCode "[principal] Stripe webhook 401 on expired timestamp" (← postRoute "/webhooks/stripe" stripeBody [("stripe-signature", s!"t={oldTs},v1={expiredStripeSig}")]) 401
    c.expectOk "[principal] Stripe webhook 200 with real ring HMAC-SHA256" (← postRoute "/webhooks/stripe" stripeBody [("stripe-signature", s!"t={nowS},v1=deadbeef,v1={goodStripeSig},v2=abc==")]) fun resp? =>
      c.check "[principal] Stripe webhook returned 200" (resp?.any (·.status == 200))
    let ghBody := "{\"ref\":\"refs/heads/main\"}"
    let goodGhSig ← hmacHex ghSec ghBody
    c.checkErrCode "[principal] GitHub webhook 401 on wrong sig" (← postRoute "/webhooks/github" ghBody [("x-hub-signature-256", "sha256=" ++ String.ofList (List.replicate 64 '0'))]) 401
    c.expectOk "[principal] GitHub webhook 200 with real ring HMAC-SHA256" (← postRoute "/webhooks/github" ghBody [("x-hub-signature-256", s!"sha256={goodGhSig}")]) fun resp? =>
      c.check "[principal] GitHub webhook returned 200" (resp?.any (·.status == 200))
    let some pollJob := DbChecks.BuildJobSrv.jobs[0]? | c.check "[principal] BuildJobSrv has poll job" false; return
    let ioPoll := pollJob.toIoJob srvInst atomicInst
    c.checkOkBy "[principal] BuildJobSrv.poll claims queued deployment" (← ioPoll.runWorkOnce) id true
    c.checkOkBy "[principal] BuildJobSrv.poll returns false when queue empty" (← ioPoll.runWorkOnce) id false
    c.checkErrCode "[principal] cron/reap 401 on wrong bearer" (← postRoute "/cron/reap" "" [("authorization", "Bearer wrong")]) 401
    c.expectOk "[principal] cron/reap 200 marks building -> stale" (← postRoute "/cron/reap" "" [("authorization", s!"Bearer {bearerSec}")]) fun resp? =>
      c.check "[principal] cron/reap returned reaped:true" (resp?.any fun r => r.status == 200 && hasSubstr ((String.fromUTF8? r.body).getD "") "true")
    c.checkErrCode "[principal] cron/cleanup 401 on wrong header secret" (← postRoute "/cron/cleanup" "" [("x-qed-cron-secret", "wrong")]) 401
    c.expectOk "[principal] cron/cleanup 200 deletes stale deployment" (← postRoute "/cron/cleanup" "" [("x-qed-cron-secret", cronSec)]) fun resp? =>
      c.check "[principal] cron/cleanup returned deleted:1" (resp?.any fun r => r.status == 200 && hasSubstr ((String.fromUTF8? r.body).getD "") "\"deleted\":1")
    let rls := DbChecks.PrincipalDb.rlsDdl
    let onceRc ←
      if !(← Native.migrateDatabase DbChecks.PrincipalDb.config).isOk || !(← Native.initDatabases #[DbChecks.PrincipalDb.config]) then pure (1 : UInt32)
      else Native.runServerJobsOnly "BuildJobSrv" (some DbChecks.PrincipalDb.config) () DbChecks.BuildJobSrv.jobs ["--once"]
    c.checkAll [
      ("[principal] runServerJobsOnly --once exits 0 on LocalPg", onceRc == 0),
      ("[principal] Principal.toSqlTag matches RLS format", Principal.anonymous.toSqlTag == "" && (Principal.system "stripe").toSqlTag == "system:stripe" && (Principal.system "BuildJobSrv.poll").toSqlTag == "system:BuildJobSrv.poll"),
      ("[principal] rlsDdl renders ctx.principal == .system(\"stripe\")", hasSubstr rls "(current_setting('qed.principal', true) = 'system:stripe')"),
      ("[principal] rlsDdl renders ctx.principal in [.system(...), ...]", hasSubstr rls "(current_setting('qed.principal', true) IN ('system:BuildJobSrv.poll', 'system:reap-and-sweep'))")]

private def runRlsGateNegativeSuite (c : TestChecker) (tmpDir : String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let gateDir := s!"{tmpDir}/rls_gate"
  IO.FS.createDirAll gateDir
  let (qedjs, baseLp) := (← qedjsBinPath, ← getLeanPath)
  let (pCode, pOut, _) ← runCmd "lean" #["--print-prefix"]
  let leanBin := let p := pOut.trimAscii.toString; if pCode == 0 && !p.isEmpty then s!"{p}/bin/lean" else "lean"
  let env := #[("LEAN_PATH", some s!"{gateDir}:{baseLp}")]
  let shExt := if System.Platform.isOSX then "dylib" else "so"
  let libDir := (← IO.currentDir) / ".lake" / "build" / "lib"
  let mut pluginArgs : Array String := #[]
  let rtSh := libDir / s!"libqed_QedRuntime.{shExt}"
  let elabSh := libDir / s!"libqed_QedElab.{shExt}"
  if ← rtSh.pathExists then pluginArgs := pluginArgs.push s!"--load-dynlib={rtSh}"
  if ← elabSh.pathExists then pluginArgs := pluginArgs.push s!"--plugin={elabSh}"
  let compileMod (modName src : String) : IO (UInt32 × String) := do
    let fPath := s!"{gateDir}/{modName}.lean"
    IO.FS.writeFile fPath src
    let (code, out, err) ← runCmd leanBin (pluginArgs ++ #["-R", gateDir, "-o", s!"{gateDir}/{modName}.olean", fPath]) (cwd := some gateDir) (env := env)
    return (code, out ++ err)
  let fixtureSrc :=
    "import Qed\nopen Qed Qed.Server Qed.Server.Db\n" ++
    "database GateDb:\n  local\n  migrationUrl local\n  table notes:\n" ++
    "    id : String primaryKey where 1 <= id.length <= 64\n" ++
    "    ownerId : String immutable where 1 <= ownerId.length <= 64\n" ++
    "    body : String where 1 <= body.length <= 200\n" ++
    "    policy read, write requires some(row.ownerId) == ctx.userId\n" ++
    "    policy read(id) by id requires ctx.userId != none\n" ++
    "    policy read(id, ownerId) requires ctx.userId != none\n" ++
    "    policy count requires ctx.userId != none\n" ++
    "server stateless GateSrv:\n  use db : GateDb\n  rpc okCount() -> Nat!:\n" ++
    "    requires auth(uid)\n    return await db.notes.where(r => r.ownerId == uid).count()?\n"
  let (fc, ferr) ← compileMod "RlsGateFixture" fixtureSrc
  if fc != 0 then c.check "[rls-gate] compile base fixture" false ferr; return
  let (pc, pout, perr) ← runCmd qedjs #["--verify-env", "--skip-qed", "RlsGateFixture"] (env := env)
  c.check "[rls-gate] positive control passes --verify-env" (pc == 0) (pout ++ perr)
  let attacks : List (String × String × String) := [
    ("direct_dbExec",
      "def atk_direct_dbExec {m} [Monad m] [MonadServer m] : m (Except ApiError DbResult) := MonadServer.dbExec GateDb.config (SqlQuery.count (sql!\"notes\") .litTrue)\n",
      "rls gate: forbidden server/DB/auth primitive"),
    ("direct_local_pg",
      "def atk_direct_local_pg : IO (Except String String) := PgWire.LocalPg.resolveLocalUrl \"a\"\n",
      "rls gate: forbidden server/DB/auth primitive"),
    ("direct_pgwire",
      "def atk_direct_pgwire : IO (Except String DbResult) := PgWire.execParameterized \"postgres://u:p@h/d\" \"SELECT 1\" #[]\n",
      "rls gate: forbidden server/DB/auth primitive"),
    ("direct_dbRunChecked",
      "def atk_direct_dbRunChecked {m} [Monad m] [MonadServer m] (ctx : RequestCtx) : m (Except ApiError DbResult) :=\n  dbRunChecked (Q := fun _ => True) GateDb.config (SqlQuery.count (sql!\"notes\") .litTrue) none .ok (fun _ => trivial) (fun _ => trivial) trivial [] [] ctx.auth\n",
      "rls gate: direct call to `Qed.Server.Db.dbRunChecked`"),
    ("spoofed_dbRunRows_True",
      "def atk_spoofed_dbRunRows_True {m} [Monad m] [MonadServer m] (ctx : RequestCtx) : m (Except ApiError (Array GateDb.notes)) :=\n  dbRunRows (P := True) GateDb.config (SqlQuery.select (sql!\"notes\") [sql!\"id\", sql!\"ownerId\", sql!\"body\"] .litTrue)\n    GateDb.notes.decodeRow GateDb.notes.RowInv GateDb.notes.rowInvBool GateDb.notes.rowInvBool_sound trivial (fun _ => true) \"err\" none [] [] ctx.auth\n",
      "does not match verified `RowInv"),
    ("vacuous_dbCount_false_pred",
      "def atk_vacuous_dbCount_false_pred {m} [Monad m] [MonadServer m] (ctx : RequestCtx) : m (Except ApiError Nat) :=\n  dbCount (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → false = true → GateDb.notes.ReadPolicy ctx r)\n    GateDb.config (SqlQuery.count (sql!\"notes\") .litTrue) (fun _ _ h => absurd h (by decide)) none ctx.auth\n",
      "SQL `WHERE` predicate on `notes` does not match"),
    ("mismatched_dbInsert_pairs",
      "def atk_mismatched_dbInsert_pairs {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (uid : String) (hu : ctx.userId = some uid) (hl : 1 ≤ uid.length ∧ uid.length ≤ 64) : m (Except ApiError GateDb.notes) :=\n  let r : GateDb.notes := { id := \"1\", ownerId := uid, body := \"hi\" }\n  dbInsert (P := GateDb.notes.InsertPolicy ctx r) GateDb.config\n    (SqlQuery.insert (sql!\"notes\") [(sql!\"id\", ToSql.toSql r.id), (sql!\"ownerId\", .text \"victim\"), (sql!\"body\", ToSql.toSql r.body)] [])\n    r GateDb.notes.RowInv (by simp [r, GateDb.notes.RowInv, hl]) (by simp [r, GateDb.notes.InsertPolicy, hu]) none [] false ctx.auth\n",
      "SQL insert column pairs on `notes` do not match verified `newRow`"),
    ("guarded_dbInsert_no_returning",
      "def atk_guarded_dbInsert_no_returning {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (uid : String) (hu : ctx.userId = some uid) (hl : 1 ≤ uid.length ∧ uid.length ≤ 64) : m (Except ApiError GateDb.notes) :=\n  let r : GateDb.notes := { id := \"1\", ownerId := uid, body := \"hi\" }\n  dbInsert (P := GateDb.notes.RowInv r → (r.ownerId == uid) = true → GateDb.notes.InsertPolicy ctx r) GateDb.config\n    (SqlQuery.insert (sql!\"notes\") [(sql!\"id\", ToSql.toSql r.id), (sql!\"ownerId\", ToSql.toSql r.ownerId), (sql!\"body\", ToSql.toSql r.body)] [] (some (.binOp .eq (.param (.text uid)) (.param (.text uid)))))\n    r GateDb.notes.RowInv (by simp [r, GateDb.notes.RowInv, hl]) (fun _ _ => by simp [r, GateDb.notes.InsertPolicy, hu]) none [] false ctx.auth\n",
      "must set `requireReturning := true`"),
    ("unauthorized_col_proj",
      "def atk_unauthorized_col_proj {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (h : ctx.userId ≠ none) : m (Except ApiError (Option String)) :=\n  dbFindOneProj (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → (r.id == \"1\") = true → GateDb.notes.ColReadPolicy_0 ctx r)\n    GateDb.config (SqlQuery.select (sql!\"notes\") [sql!\"body\"] (.binOp .eq (.col (sql!\"id\")) (.param (.text \"1\"))) [] (some 1))\n    (fun _ => .ok \"\") (fun _ _ _ => h) none [] ctx.auth\n",
      "column `body` is not authorized by `GateDb.notes.ColReadPolicy_0`"),
    ("multirow_by_col_proj",
      "def atk_multirow_by_col_proj {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (h : ctx.userId ≠ none) : m (Except ApiError (Array String)) :=\n  dbSelectProj (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → (r.id == \"1\") = true → GateDb.notes.ColReadPolicy_0 ctx r)\n    GateDb.config (SqlQuery.select (sql!\"notes\") [sql!\"id\"] (.binOp .eq (.col (sql!\"id\")) (.param (.text \"1\"))))\n    (fun _ => .ok \"\") (fun _ _ _ => h) none [] ctx.auth\n",
      "with `by` columns requires `findOne`"),
    ("anonymous_auth_on_dbCount",
      "def atk_anonymous_auth_on_dbCount {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (uid : String) (hu : ctx.userId = some uid) : m (Except ApiError Nat) :=\n  dbCount (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → (r.ownerId == uid) = true → GateDb.notes.ReadPolicy ctx r)\n    GateDb.config (SqlQuery.count (sql!\"notes\") (.binOp .eq (.col (sql!\"ownerId\")) (.param (.text uid))))\n    (fun r _ heq => by simp [GateDb.notes.ReadPolicy, hu, beq_iff_eq.mp heq]) none AuthToken.anonymous\n",
      "`auth` must be `ctx.auth`"),
    ("forged_forUser",
      "def atk_forged_forUser : RequestCtx := RequestCtx.forUser \"victim\"\n",
      "rls gate: forbidden server/DB/auth primitive"),
    ("forged_ofPrincipal",
      "def atk_forged_ofPrincipal : AuthToken := AuthToken.ofPrincipal (.system \"stripe\")\n",
      "rls gate: forbidden server/DB/auth primitive"),
    ("forged_verifyRouteAuth",
      "def atk_forged_verifyRouteAuth {m} [Monad m] [MonadServer m] (ctx : RequestCtx) : m (Except ApiError { c : RequestCtx // c.principal = .system \"stripe\" }) :=\n  verifyRouteAuth (.system \"stripe\") (.bearerSecret \"hardcoded\") ctx\n",
      "is forbidden outside `<Server>.httpDispatchM`"),
    ("forged_mkSystem_job",
      "def atk_forged_mkSystem_job : ServerJob Unit := ServerJob.mkSystem \"OtherSrv\" \"poll\" 1000 (by decide) (fun _ _ => pure (.ok ()))\n",
      "is forbidden outside `<Server>.jobs`"),
    ("forged_DbConfig_mk",
      "def atk_forged_DbConfig_mk : DbConfig := { name := \"Fake\", endpoint := .localPostgres \"x\" }\n",
      "`DbConfig.mk` is forbidden outside `<Db>.config`"),
    ("custom_MonadServer_inst",
      "set_option warn.classDefReducibility false in\ndef atk_custom_MonadServer_inst (x : MonadServer Id) : MonadServer Id := x\n",
      "custom `Qed.Server.MonadServer` instance"),
    ("direct_ServerJob_runM",
      "def atk_direct_ServerJob_runM {m} [Monad m] [MonadServer m] [MonadAtomic Unit m] (j : ServerJob Unit) : m (Except ApiError Unit) := j.runM\n",
      "rls gate: forbidden server/DB/auth primitive"),
    ("dbGroupAgg_count_policy",
      "def atk_dbGroupAgg_count_policy {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (h : ctx.userId ≠ none) : m (Except ApiError (Array (String × Nat))) :=\n  dbGroupAgg (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → true = true → GateDb.notes.CountPolicy ctx r)\n    GateDb.config (SqlQuery.groupAggregate .count (sql!\"notes\") [sql!\"ownerId\"] none .litTrue)\n    (fun _ => .ok (\"\", 0)) (fun _ _ _ => h) none ctx.auth\n",
      "must prove `ReadPolicy` or a multi-row `ColReadPolicy`"),
    ("dbGroupAgg_by_col_policy",
      "def atk_dbGroupAgg_by_col_policy {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (h : ctx.userId ≠ none) : m (Except ApiError (Array (String × Nat))) :=\n  dbGroupAgg (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → (r.id == \"1\") = true → GateDb.notes.ColReadPolicy_0 ctx r)\n    GateDb.config (SqlQuery.groupAggregate .count (sql!\"notes\") [sql!\"id\"] none (.binOp .eq (.col (sql!\"id\")) (.param (.text \"1\"))))\n    (fun _ => .ok (\"\", 0)) (fun _ _ _ => h) none ctx.auth\n",
      "cannot authorize multi-row `groupBy`"),
    ("dbGroupAgg_unauth_col",
      "def atk_dbGroupAgg_unauth_col {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (h : ctx.userId ≠ none) : m (Except ApiError (Array (String × Nat))) :=\n  dbGroupAgg (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → true = true → GateDb.notes.ColReadPolicy_1 ctx r)\n    GateDb.config (SqlQuery.groupAggregate .count (sql!\"notes\") [sql!\"body\"] none .litTrue)\n    (fun _ => .ok (\"\", 0)) (fun _ _ _ => h) none ctx.auth\n",
      "column `body` in `groupBy` is not authorized"),
    ("dbGroupAgg_mismatched_where",
      "def atk_dbGroupAgg_mismatched_where {m} [Monad m] [MonadServer m] (ctx : RequestCtx) : m (Except ApiError (Array (String × Nat))) :=\n  dbGroupAgg (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → false = true → GateDb.notes.ReadPolicy ctx r)\n    GateDb.config (SqlQuery.groupAggregate .count (sql!\"notes\") [sql!\"ownerId\"] none .litTrue)\n    (fun _ => .ok (\"\", 0)) (fun _ _ h => absurd h (by decide)) none ctx.auth\n",
      "SQL `WHERE` predicate on `groupBy notes` does not match"),
    ("dbCount_distinct_under_count_policy",
      "def atk_dbCount_distinct_under_count_policy {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (h : ctx.userId ≠ none) : m (Except ApiError Nat) :=\n  dbCount (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → true = true → GateDb.notes.CountPolicy ctx r)\n    GateDb.config (SqlQuery.count (sql!\"notes\") .litTrue [sql!\"body\"]) (fun _ _ _ => h) none ctx.auth\n",
      "distinct count on `notes` must prove `ReadPolicy` or a multi-row `ColReadPolicy`"),
    ("dbGroupAgg_having_unauth_col",
      "def atk_dbGroupAgg_having_unauth_col {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (h : ctx.userId ≠ none) : m (Except ApiError (Array (String × Nat))) :=\n  dbGroupAgg (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → true = true → GateDb.notes.ColReadPolicy_1 ctx r)\n    GateDb.config (SqlQuery.groupAggregate .count (sql!\"notes\") [sql!\"ownerId\"] none .litTrue [] none none (some (.binOp .ne (.col (sql!\"body\")) (.param (.text \"\")))))\n    (fun _ => .ok (\"\", 0)) (fun _ _ _ => h) none ctx.auth\n",
      "`HAVING` clause on `notes` may only reference grouped columns and the query aggregate"),
    ("dbGroupAgg_having_subquery",
      "def atk_dbGroupAgg_having_subquery {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (h : ctx.userId ≠ none) : m (Except ApiError (Array (String × Nat))) :=\n  dbGroupAgg (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → true = true → GateDb.notes.ColReadPolicy_1 ctx r)\n    GateDb.config (SqlQuery.groupAggregate .count (sql!\"notes\") [sql!\"ownerId\"] none .litTrue [] none none (some (.existsSubquery (sql!\"notes\") (sql!\"n\") .litTrue)))\n    (fun _ => .ok (\"\", 0)) (fun _ _ _ => h) none ctx.auth\n",
      "`HAVING` clause on `notes` may only reference grouped columns and the query aggregate"),
    ("dbJoinSelect_missing_right_policy",
      "def atk_dbJoinSelect_missing_right_policy {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (uid : String) (hu : ctx.userId = some uid) : m (Except ApiError (Array GateDb.notes)) :=\n  dbJoinSelect (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → (r.ownerId == uid) = true → GateDb.notes.ReadPolicy ctx r)\n    GateDb.config (SqlQuery.joinSelect (sql!\"notes\") [sql!\"id\"] (.binOp .eq (.col (sql!\"ownerId\")) (.param (.text uid))) [{ kind := .left, leftAliasIdx := 0, rightTable := sql!\"notes\", rightCols := [sql!\"id\"], leftJoinCol := sql!\"id\", rightJoinCol := sql!\"id\", rightWhere := .litTrue }])\n    (fun _ => .error \"x\") (fun _ => true) (fun _ => True) (fun _ _ => trivial)\n    (fun r _ heq => by simp [GateDb.notes.ReadPolicy, hu, beq_iff_eq.mp heq]) none [] ctx.auth\n",
      "joinSelect policy proof chain missing proof"),
    ("dbInsertMany_mismatched_encode",
      "def atk_dbInsertMany_mismatched_encode {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (uid : String) (hu : ctx.userId = some uid) (rows : Array GateDb.notes) (hInv : ∀ r ∈ rows, GateDb.notes.RowInv r) (hPol : ∀ r ∈ rows, GateDb.notes.InsertPolicy ctx r) : m (Except ApiError (Array GateDb.notes)) :=\n  dbInsertMany GateDb.config (sql!\"notes\") [sql!\"id\", sql!\"ownerId\", sql!\"body\"]\n    (fun r => [ToSql.toSql r.id, .text \"victim\", ToSql.toSql r.body]) [] false none [] rows\n    GateDb.notes.decodeRow GateDb.notes.RowInv GateDb.notes.rowInvBool GateDb.notes.rowInvBool_sound hInv hPol none [] [] ctx.auth\n",
      "SQL insertMany column names / `encodeRow` on `notes` do not match"),
    ("dbInsertMany_missing_policy",
      "def atk_dbInsertMany_missing_policy {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (rows : Array GateDb.notes) (hInv : ∀ r ∈ rows, GateDb.notes.RowInv r) : m (Except ApiError (Array GateDb.notes)) :=\n  dbInsertMany (P := True) GateDb.config (sql!\"notes\") [sql!\"id\", sql!\"ownerId\", sql!\"body\"]\n    (fun r => [ToSql.toSql r.id, ToSql.toSql r.ownerId, ToSql.toSql r.body]) [] false none [] rows\n    GateDb.notes.decodeRow GateDb.notes.RowInv GateDb.notes.rowInvBool GateDb.notes.rowInvBool_sound hInv trivial none [] [] ctx.auth\n",
      "insertMany policy proof on `notes` malformed"),
    ("forged_rlsFnCall0",
      "def atk_forged_rlsFnCall0 {m} [Monad m] [MonadServer m] (ctx : RequestCtx) (uid : String) (hu : ctx.userId = some uid) : m (Except ApiError Nat) :=\n  dbCount (P := ∀ r : GateDb.notes, GateDb.notes.RowInv r → (r.ownerId == uid) = true → GateDb.notes.ReadPolicy ctx r)\n    GateDb.config (SqlQuery.count (sql!\"notes\") (.rlsFnCall0 (sql!\"pg_sleep\") (.binOp .eq (.col (sql!\"ownerId\")) (.param (ToSql.toSql uid)))))\n    (fun r _ heq => by simp [GateDb.notes.ReadPolicy, hu, beq_iff_eq.mp heq]) none ctx.auth\n",
      "SQL `WHERE` predicate on `notes` does not match")
  ]
  let atkSrc := "import RlsGateFixture\nimport Qed.Server.Prim\nimport Qed.Server.Db.PgWire\nopen Qed Qed.Server Qed.Server.Db\n" ++
    String.intercalate "\n" (attacks.map fun (_, src, _) => src)
  let (ac, aerr) ← compileMod "RlsGateAttacks" atkSrc
  if ac != 0 then c.check "[rls-gate] compile batched attack module" false aerr; return
  let (ec, eout, eerr) ← runCmd qedjs #["--verify-env", "--skip-qed", "RlsGateAttacks"] (env := env)
  c.check "[rls-gate] --verify-env rejects RlsGateAttacks end-to-end" (ec != 0) (eout ++ eerr)
  let declArgs := attacks.toArray.map fun (tag, _, _) => s!"atk_{tag}"
  let (vc, vout, verr) ← runCmd qedjs (#["--verify-decl-each", "RlsGateAttacks", "--"] ++ declArgs) (env := env)
  let rows := (vout.splitOn "\n").filterMap fun l =>
    match l.splitOn "\t" with | st :: d :: rest => some (d, st, "\t".intercalate rest) | _ => none
  forList attacks fun (tag, _, wantErr) => do
    let dn := s!"atk_{tag}"
    match rows.find? (·.1 == dn) with
    | some (_, st, msg) => c.check s!"[rls-gate] rejects `{tag}`" (vc == 0 && st == "REJECT" && hasSubstr msg wantErr) s!"exit={vc}, status={st}, out={msg.take 240}"
    | none => c.check s!"[rls-gate] rejects `{tag}`" false s!"exit={vc}, missing result line: {(vout ++ verr).take 240}"
  logTiming "database: runRlsGateNegativeSuite" t0

private def runClaimsPgSuite (c : TestChecker) (dbUrl : String) : IO Unit := do
  let claimsCfg : DbConfig := {
    DbChecks.ClaimsRlsDb.config with
    endpoint := .postgresUrl dbUrl false, devFallback? := none, envEndpoints? := none }
  c.expectOk "[pg-claims] migrate ClaimsRlsDb" (← Native.migrateDatabase claimsCfg) fun _ => do
    let claimsInst := withRedirectedDb (.postgresUrl dbUrl false)
    let aliceClaims := [("tenant", "acme"), ("tier", "pro"), ("email_verified", "true"), ("tenant", "dup-ignored")]
    let aliceCtx := RequestCtx.forUser "alice" aliceClaims
    let adminCtx := RequestCtx.forUser "admin1" [("role", "admin")]
    c.expectOk "[pg-claims] alice creates tenant_doc with verified claims"
      (← @DbChecks.ClaimsRlsApi.dispatchM IO _ claimsInst aliceCtx "createDoc" (Qed.Proto.encode ("td1", ("acme", "Q4 Plan")))) fun _ => pure ()
    c.checkErrCode "[pg-claims] wrong tenant claim rejected 403"
      (← @DbChecks.ClaimsRlsApi.dispatchM IO _ claimsInst (RequestCtx.forUser "alice" [("tenant", "other"), ("tier", "pro")]) "createDoc" (Qed.Proto.encode ("td2", ("acme", "Nope")))) 403
    c.checkProtoBy (α := Array DbChecks.ClaimsRlsDb.tenant_docs) "[pg-claims] alice reads acme docs"
      (← @DbChecks.ClaimsRlsApi.dispatchM IO _ claimsInst aliceCtx "listTenantDocs" (Qed.Proto.encode "acme")) (·.map (·.id)) #["td1"]
    c.checkProtoBy (α := Array DbChecks.ClaimsRlsDb.tenant_docs) "[pg-claims] admin reads all docs via hasClaim"
      (← @DbChecks.ClaimsRlsApi.dispatchM IO _ claimsInst adminCtx "listAllDocsAdmin" ByteArray.empty) (·.map (·.id)) #["td1"]
    -- Real Postgres JSONB RLS verification without any WHERE clause
    c.checkOkBy "[pg-claims] real Postgres FORCE RLS hides docs with empty claims"
      (← PgWire.execParameterizedWithSession dbUrl "SELECT \"id\" FROM \"tenant_docs\"" #[] "alice" "user:alice" false "{}") (·.rows.size) 0
    c.checkOkBy "[pg-claims] real Postgres FORCE RLS hides docs with wrong tenant claim"
      (← PgWire.execParameterizedWithSession dbUrl "SELECT \"id\" FROM \"tenant_docs\"" #[] "alice" "user:alice" false "{\"tenant\":\"other\",\"email_verified\":\"true\"}") (·.rows.size) 0
    c.checkOkBy "[pg-claims] real Postgres FORCE RLS allows docs with matching tenant + email_verified claims"
      (← PgWire.execParameterizedWithSession dbUrl "SELECT \"id\" FROM \"tenant_docs\"" #[] "alice" "user:alice" false "{\"tenant\":\"acme\",\"email_verified\":\"true\"}") (·.rows.size) 1
    c.checkOkBy "[pg-claims] real Postgres FORCE RLS allows admin role claim"
      (← PgWire.execParameterizedWithSession dbUrl "SELECT \"id\" FROM \"tenant_docs\"" #[] "admin1" "user:admin1" false "{\"role\":\"admin\"}") (·.rows.size) 1

@[noinline, nospecialize]
private def runSqlExtPgSuite (c : TestChecker) (dbUrl : String) : IO Unit := do
  let cfg : DbConfig := {
    DbChecks.SqlExtDb.config with
    endpoint := .postgresUrl dbUrl false, devFallback? := none, envEndpoints? := none }
  let srvInst := withRedirectedDb (.postgresUrl dbUrl false)
  let asUser (u fn : String) (req := ByteArray.empty) := @DbChecks.SqlExtApi.dispatchM IO _ srvInst (RequestCtx.forUser u) fn req
  let alice (fn : String) (req := ByteArray.empty) := asUser "alice" fn req
  let bob (fn : String) (req := ByteArray.empty) := asUser "bob" fn req
  c.expectOk "[pg-sqlext] migrate SqlExtDb" (← Native.migrateDatabase cfg) fun _ => do
    -- 1. Batch insertMany on orgs (alice + bob)
    let aliceOrgs : Array DbChecks.SqlExtDb.orgs := #[
      { id := "org1", ownerId := "alice", name := "Acme Corp" },
      { id := "org2", ownerId := "alice", name := "Beta Labs" }]
    let bobOrgs : Array DbChecks.SqlExtDb.orgs := #[
      { id := "org_bob", ownerId := "bob", name := "Bob Secret Org" }]
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.orgs) "[pg-sqlext] insertMany inserts 2 alice orgs"
      (← alice "insertOrgsBatch" (Qed.Proto.encode aliceOrgs)) (·.map (·.id)) #["org1", "org2"]
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.orgs) "[pg-sqlext] insertMany inserts 1 bob org"
      (← bob "insertOrgsBatch" (Qed.Proto.encode bobOrgs)) (·.map (·.id)) #["org_bob"]
    -- 2. Batch insertManyOrIgnore on coupons (first inserts 2, second ignores duplicate c1 & inserts c3)
    let cBatch1 : Array DbChecks.SqlExtDb.coupons := #[
      { id := "c1", ownerId := "alice", code := "SAVE10", pctOff := 10 },
      { id := "c2", ownerId := "alice", code := "SAVE20", pctOff := 20 }]
    let cBatch2 : Array DbChecks.SqlExtDb.coupons := #[
      { id := "c1", ownerId := "alice", code := "DUP_IGNORED", pctOff := 99 },
      { id := "c3", ownerId := "alice", code := "SAVE30", pctOff := 30 }]
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.coupons) "[pg-sqlext] insertManyOrIgnore inserts 2 coupons"
      (← alice "insertCouponsOrIgnore" (Qed.Proto.encode cBatch1)) (·.map (·.id)) #["c1", "c2"]
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.coupons) "[pg-sqlext] insertManyOrIgnore skips dup c1 and returns only c3"
      (← alice "insertCouponsOrIgnore" (Qed.Proto.encode cBatch2)) (·.map (·.id)) #["c3"]
    -- 3. Cross-table guarded insertMany (valid batch + atomic rollback on 1 unauthorized org)
    let validOrders : Array DbChecks.SqlExtDb.orders := #[
      { id := "o1", ownerId := "alice", orgId := "org1", couponId := some "c1", title := "Zeta Book",  price := 200, status := "open" },
      { id := "o2", ownerId := "alice", orgId := "org1", couponId := none,      title := "Alpha Book", price := 200, status := "open" },
      { id := "o3", ownerId := "alice", orgId := "org2", couponId := some "c1", title := "beta guide", price := 100, status := "done" },
      { id := "o4", ownerId := "alice", orgId := "org1", couponId := some "c2", title := "Gamma Kit",  price := 300, status := "done" }]
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.orders) "[pg-sqlext] guarded insertMany inserts 4 orders across owned orgs"
      (← alice "insertOrdersGuarded" (Qed.Proto.encode validOrders)) (·.map (·.id)) #["o1", "o2", "o3", "o4"]
    let mixedOrders : Array DbChecks.SqlExtDb.orders := #[
      { id := "o_rollback_1", ownerId := "alice", orgId := "org1",    couponId := none, title := "Should Rollback", price := 10, status := "open" },
      { id := "o_bad_org",    ownerId := "alice", orgId := "org_bob", couponId := none, title := "Hijack Bob Org",  price := 10, status := "open" }]
    c.checkErrCode "[pg-sqlext] guarded insertMany rejects mixed batch with 403"
      (← alice "insertOrdersGuarded" (Qed.Proto.encode mixedOrders)) 403
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.orders) "[pg-sqlext] guarded insertMany rolled back atomically (o_rollback_1 not persisted)"
      (← alice "listMultiOrder") (fun rs => rs.any (·.id == "o_rollback_1")) false
    let ignMixed : Array DbChecks.SqlExtDb.orders := #[
      { id := "o1",     ownerId := "alice", orgId := "org1",    couponId := none, title := "Dup o1",       price := 1,  status := "open" },
      { id := "o_bad2", ownerId := "alice", orgId := "org_bob", couponId := none, title := "Skip Bob Org", price := 1,  status := "open" },
      { id := "o5",     ownerId := "alice", orgId := "org2",    couponId := none, title := "Delta Spec",   price := 50, status := "done" }]
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.orders) "[pg-sqlext] guarded insertManyOrIgnore inserts only valid non-dup o5"
      (← alice "insertOrdersGuardedOrIgnore" (Qed.Proto.encode ignMixed)) (·.map (·.id)) #["o5"]
    -- 4. Multi-column orderBy(["-price", "title"])
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.orders) "[pg-sqlext] multi-column orderBy([-price, title]) breaks tie o2 (Alpha) before o1 (Zeta)"
      (← alice "listMultiOrder") (·.map (·.id)) #["o4", "o2", "o1", "o3", "o5"]
    -- 5. Case-insensitive search: toLower(), toUpper().contains(...), ilike(...)
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.orders) "[pg-sqlext] toLower() matches BETA GUIDE"
      (← alice "searchLowerEq" (Qed.Proto.encode "BETA GUIDE")) (·.map (·.id)) #["o3"]
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.orders) "[pg-sqlext] toUpper().contains('book') matches o1, o2"
      (← alice "searchUpperContains" (Qed.Proto.encode "book")) (·.map (·.id)) #["o1", "o2"]
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.orders) "[pg-sqlext] ilike('%BOOK') matches o1, o2"
      (← alice "searchIlike" (Qed.Proto.encode "%BOOK")) (·.map (·.id)) #["o1", "o2"]
    c.checkProtoBy (α := Array DbChecks.SqlExtDb.orders) "[pg-sqlext] bob ilike('%') sees 0 rows (RLS)"
      (← bob "searchIlike" (Qed.Proto.encode "%")) (·.size) 0
    -- 6. distinct() & count(distinct) & groupBy().having()
    c.checkProto "[pg-sqlext] distinctOrgs() == [org1, org2]" (← alice "distinctOrgs") (#["org1", "org2"] : Array String)
    c.checkProto "[pg-sqlext] countDistinctOrgStatus() == 3 ((org1,open),(org1,done),(org2,done))" (← alice "countDistinctOrgStatus") (3 : Nat)
    c.checkProto "[pg-sqlext] countDistinctCoupons() == 2 (c1, c2; NULLs excluded)" (← alice "countDistinctCoupons") (2 : Nat)
    c.checkProto "[pg-sqlext] groupBy(orgId).having(g.count >= 3).count() == [(org1, 3)]"
      (← alice "activeOrgsHavingCount" (Qed.Proto.encode (3 : Nat))) (#[("org1", 3)] : Array (String × Nat))
    c.checkProto "[pg-sqlext] groupBy(orgId).having(g.count >= 2).orderBy([-count, orgId]).count() == [(org1,3),(org2,2)]"
      (← alice "activeOrgsHavingCount" (Qed.Proto.encode (2 : Nat))) (#[("org1", 3), ("org2", 2)] : Array (String × Nat))
    c.checkProto "[pg-sqlext] groupBy(orgId).having(g.sum >= 500).sum(price) == [(org1, 700)]"
      (← alice "topOrgsHavingSum" (Qed.Proto.encode (500 : Nat))) (#[("org1", 700)] : Array (String × Nat))
    -- 7. leftJoin (2-table with NULLs) & 3-table chained join + leftJoin
    c.checkProtoBy (α := Array (DbChecks.SqlExtDb.orders × Option DbChecks.SqlExtDb.coupons))
      "[pg-sqlext] leftJoin(coupons) preserves unmatched NULL rows as none"
      (← alice "ordersLeftJoinCoupons") (·.map fun (o, c?) => (o.id, c?.map (·.code)))
      #[("o1", some "SAVE10"), ("o2", none), ("o3", some "SAVE10"), ("o4", some "SAVE20"), ("o5", none)]
    c.checkProtoBy (α := Array (DbChecks.SqlExtDb.orders × DbChecks.SqlExtDb.orgs × Option DbChecks.SqlExtDb.coupons))
      "[pg-sqlext] 3-table join(orgs).leftJoin(coupons, from = orders)"
      (← alice "ordersThreeTableJoin") (·.map fun (o, org, c?) => (o.id, org.name, c?.map (·.pctOff)))
      #[("o1", "Acme Corp", some 10), ("o2", "Acme Corp", none), ("o3", "Beta Labs", some 10), ("o4", "Acme Corp", some 20), ("o5", "Beta Labs", none)]
    c.checkProtoBy (α := Array (DbChecks.SqlExtDb.orders × DbChecks.SqlExtDb.orgs × Option DbChecks.SqlExtDb.coupons))
      "[pg-sqlext] bob 3-table join sees 0 rows (RLS)"
      (← bob "ordersThreeTableJoin") (·.size) 0
    c.checkProtoBy (α := Option (DbChecks.SqlExtDb.orders × DbChecks.SqlExtDb.orgs × Option DbChecks.SqlExtDb.coupons))
      "[pg-sqlext] 3-table findOne returns top order o4"
      (← alice "topOrderThreeTable") (·.map fun (o, org, c?) => (o.id, org.name, c?.map (·.code)))
      (some ("o4", "Acme Corp", some "SAVE20"))
    -- 8. Real PostgreSQL FOR UPDATE SKIP LOCKED & FOR UPDATE NOWAIT concurrency check!
    c.expectOk "[pg-sqlext] open raw tx holding FOR UPDATE lock on o1"
      (← @MonadServer.dbTxBegin IO srvInst cfg (AuthToken.ofUser "alice")) fun lockTid => do
      let lockQ := SqlQuery.select (sql!"orders") [sql!"id"] (.binOp .eq (.col (sql!"id")) (.param (.text "o1"))) [] (some 1) none false (some .update)
      c.expectOk "[pg-sqlext] acquire FOR UPDATE row lock on o1" (← @MonadServer.dbTxExec IO srvInst cfg lockTid lockQ) fun _ => do
        -- Concurrent tx with FOR UPDATE SKIP LOCKED must skip locked o1 and claim o2!
        c.checkProtoBy (α := Option DbChecks.SqlExtDb.orders) "[pg-sqlext] FOR UPDATE SKIP LOCKED skips locked o1 and claims o2"
          (← alice "claimNextOpenOrder") (·.map fun o => (o.id, o.status)) (some ("o2", "claimed"))
        -- Concurrent tx with FOR UPDATE NOWAIT on locked o1 must fail immediately (PG 55P03)
        c.check "[pg-sqlext] FOR UPDATE NOWAIT on locked o1 fails immediately"
          (!(← alice "lockOrderNowait" (Qed.Proto.encode "o1")).isOk)
      @MonadServer.dbTxRollback IO srvInst cfg lockTid
      -- After lock release, FOR UPDATE SKIP LOCKED now claims o1!
      c.checkProtoBy (α := Option DbChecks.SqlExtDb.orders) "[pg-sqlext] after lock release, claimNextOpenOrder claims o1"
        (← alice "claimNextOpenOrder") (·.map fun o => (o.id, o.status)) (some ("o1", "claimed"))
      -- Queue is now empty (no more open orders)
      c.checkProtoBy (α := Option DbChecks.SqlExtDb.orders) "[pg-sqlext] claimNextOpenOrder returns none when queue empty"
        (← alice "claimNextOpenOrder") Option.isNone true

@[noinline, nospecialize]
private def runCompositeIdxPgSuite (c : TestChecker) (dbUrl : String) : IO Unit := do
  let cfg : DbConfig := {
    DbChecks.CompositeIdxDb.config with
    endpoint := .postgresUrl dbUrl false, devFallback? := none, envEndpoints? := none }
  let srvInst := withRedirectedDb (.postgresUrl dbUrl false)
  let asUser (u fn : String) (req := ByteArray.empty) := @DbChecks.CompositeIdxApi.dispatchM IO _ srvInst (RequestCtx.forUser u) fn req
  let alice (fn : String) (req := ByteArray.empty) := asUser "alice" fn req
  c.expectOk "[pg-comp] migrate CompositeIdxDb (composite PK + unique + partial/expr + GIN search)" (← Native.migrateDatabase cfg) fun _ => do
    -- Re-migrate idempotently
    c.expectOk "[pg-comp] idempotent re-migrate produces 0 steps" (← Native.migrateDatabase cfg) fun steps =>
      c.check "[pg-comp] 0 migration steps on second run" steps.isEmpty
    -- Insert two members in same org (proves composite PK allows same orgId with different userId)
    let encUp (org u em sl ro : String) := Qed.Proto.encode (org, (u, (em, (sl, ro))))
    c.checkProtoBy (α := DbChecks.CompositeIdxDb.memberships) "[pg-comp] upsert (org1, u1)"
      (← alice "upsertMember" (encUp "org1" "u1" "Alice@Ex.com" "alice" "owner")) (fun m => (m.userId, m.role)) ("u1", "owner")
    c.checkProtoBy (α := DbChecks.CompositeIdxDb.memberships) "[pg-comp] upsert (org1, u2)"
      (← alice "upsertMember" (encUp "org1" "u2" "bob@ex.com" "bob" "member")) (fun m => (m.userId, m.role)) ("u2", "member")
    -- Upsert conflict on default composite PK (org1, u1) updates role cleanly
    c.checkProtoBy (α := DbChecks.CompositeIdxDb.memberships) "[pg-comp] default composite PK upsert updates (org1, u1) role to admin"
      (← alice "upsertMember" (encUp "org1" "u1" "Alice@Ex.com" "alice" "admin")) (fun m => (m.userId, m.role)) ("u1", "admin")
    -- Composite unique (orgId, slug) with insertOrIgnore skips duplicate slug
    c.checkProtoBy (α := Option DbChecks.CompositeIdxDb.memberships) "[pg-comp] insertOrIgnore on=[orgId, slug] skips dup slug"
      (← alice "insertMemberOrIgnoreSlug" (encUp "org1" "u3" "carol@ex.com" "alice" "member")) Option.isNone true
    -- Partial expression unique index unique (orgId, email.toLower()) where deletedAt == none rejects case-insensitive dup while active
    c.check "[pg-comp] partial expression unique rejects active case-insensitive dup email"
      (!(← alice "upsertMember" (encUp "org1" "u3" "ALICE@EX.COM" "alice2" "member")).isOk)
    -- Soft-delete (org1, u1), then re-insert same email case-insensitively on (org1, u3) -> MUST SUCCEED!
    c.checkProtoBy (α := Option DbChecks.CompositeIdxDb.memberships) "[pg-comp] soft-delete (org1, u1)"
      (← alice "softDeleteMember" (Qed.Proto.encode ("org1", ("u1", "2026-11-28")))) (·.bind (·.deletedAt)) (some "2026-11-28")
    c.checkProtoBy (α := DbChecks.CompositeIdxDb.memberships) "[pg-comp] partial unique allows reusing lowercase email after soft-delete"
      (← alice "upsertMember" (encUp "org1" "u3" "ALICE@EX.COM" "alice-reborn" "owner")) (fun m => (m.userId, m.email)) ("u3", "ALICE@EX.COM")
    -- Batch insertManyOrIgnore on composite PK [orgId, userId]
    let batch : Array DbChecks.CompositeIdxDb.memberships := #[
      { orgId := "org1", userId := "u2", ownerId := "alice", email := "dup@ex.com", slug := "dup", role := "member", deletedAt := none },
      { orgId := "org1", userId := "u4", ownerId := "alice", email := "dave@ex.com", slug := "dave", role := "member", deletedAt := none }]
    c.checkProtoBy (α := Array DbChecks.CompositeIdxDb.memberships) "[pg-comp] insertManyOrIgnore composite PK skips u2 and inserts u4"
      (← alice "insertMembersBatchOrIgnore" (Qed.Proto.encode batch)) (·.map (·.userId)) #["u4"]
    c.checkProtoBy (α := Array DbChecks.CompositeIdxDb.memberships) "[pg-comp] listActiveMembers returns u2, u3, u4"
      (← alice "listActiveMembers" (Qed.Proto.encode "org1")) (·.map (·.userId)) #["u2", "u3", "u4"]

@[noinline, nospecialize]
private def runRichTypesPgSuite (c : TestChecker) (migUrl appUrl : String) : IO Unit := do
  let v1 : Qed.Vector 3 := (Qed.Vector.ofArray? #[1.0, 0.0, 0.0]).getD (Qed.Vector.zeros 3)
  let v2 : Qed.Vector 3 := (Qed.Vector.ofArray? #[0.0, 1.0, 0.0]).getD (Qed.Vector.zeros 3)
  let v3 : Qed.Vector 3 := (Qed.Vector.ofArray? #[0.8, 0.6, 0.0]).getD (Qed.Vector.zeros 3)
  let m1 : Qed.Json := Qed.Json.obj [("kind", .str "guide"), ("lang", .str "lean")]
  let m2 : Qed.Json := Qed.Json.obj [("kind", .str "note"), ("lang", .str "sql")]
  let m3 : Qed.Json := Qed.Json.obj [("kind", .str "secret")]
  let encDoc (t b : String) (tags : Array String) (scores : Array Int) (rat sec : Float) (props : Qed.Json) (emb : Qed.Vector 3) (v7 : Bool) :=
    Qed.Proto.encode (t, (b, (tags, (scores, (rat, (sec, (props, (emb, v7))))))))
  -- Pure in-memory evaluator checks (mirrors `example` evaluation)
  let memCall (st : Qed.Server.Eval.EvalState Unit) (fn : String) (req : ByteArray) : Qed.Server.Eval.EvalResult Unit (Except ApiError ByteArray) :=
    Qed.Server.Eval.evalProg {} st (DbChecks.RichTypesApi.dispatchM (RequestCtx.forUser "alice") fn req)
  let memDec {α : Type} [Qed.FromProto α] (r : Qed.Server.Eval.EvalResult Unit (Except ApiError ByteArray)) (p : α → Bool) : Bool :=
    match r.value with
    | .ok bs => (match Qed.Proto.decode (α := α) bs with | .ok v => p v | .error _ => false)
    | .error _ => false
  let mr1 := memCall { shared := () } "createDoc" (encDoc "Postgres Vectors" "Semantic search with pgvector HNSW index" #["pg", "vector"] #[10, 20] 4.8 99.0 m1 v1 true)
  let mr2 := memCall mr1.state "createDoc" (encDoc "Lean Proofs" "Formal verification of SQL queries" #["lean", "proof"] #[5] 4.5 50.0 m2 v2 false)
  c.checkAll [
    ("[pg-rich-mem] searchFts in-memory", memDec (α := Array (DbChecks.RichTypesDb.docs × Float)) (memCall mr2.state "searchFts" (Qed.Proto.encode "pgvector")) (fun hs => hs.size == 1 && hs[0]!.1.title == "Postgres Vectors")),
    ("[pg-rich-mem] searchFuzzy in-memory", memDec (α := Array (DbChecks.RichTypesDb.docs × Float)) (memCall mr2.state "searchFuzzy" (Qed.Proto.encode "Postgrs Vectrs")) (fun hs => hs.size == 1 && hs[0]!.1.title == "Postgres Vectors")),
    ("[pg-rich-mem] searchVectorOwned in-memory", memDec (α := Array (DbChecks.RichTypesDb.docs × Float)) (memCall mr2.state "searchVectorOwned" (Qed.Proto.encode (v1, (2 : Nat)))) (fun hs => hs.size == 2 && hs[0]!.1.title == "Postgres Vectors" && hs[1]!.1.title == "Lean Proofs")),
    ("[pg-rich-mem] searchVectorPublic in-memory", memDec (α := Array (Qed.Uuid × String × Float)) (memCall mr2.state "searchVectorPublic" (Qed.Proto.encode (v2, (1 : Nat)))) (fun hs => hs.size == 1 && hs[0]!.2.1 == "Lean Proofs")),
    ("[pg-rich-mem] findByTagAndJson in-memory", memDec (α := Array DbChecks.RichTypesDb.docs) (memCall mr2.state "findByTagAndJson" (Qed.Proto.encode ("pg", (#["pg"], (#["vector", "other"], ((2 : Int), ("guide", Qed.Json.obj [("lang", .str "lean")]))))))) (fun hs => hs.size == 1 && hs[0]!.title == "Postgres Vectors")),
    ("[pg-rich-mem] filterRegexAndCoalesce in-memory", memDec (α := Array DbChecks.RichTypesDb.docs) (memCall mr2.state "filterRegexAndCoalesce" (Qed.Proto.encode "^postgres")) (fun hs => hs.size == 1 && hs[0]!.title == "Postgres Vectors"))]
  let ddl := DbChecks.RichTypesDb.ddl
  c.checkAll [
    ("[pg-rich] DDL declares vector extension", hasSubstr ddl "CREATE EXTENSION IF NOT EXISTS \"vector\""),
    ("[pg-rich] DDL declares pg_trgm extension", hasSubstr ddl "CREATE EXTENSION IF NOT EXISTS \"pg_trgm\""),
    ("[pg-rich] DDL declares native UUID/TIMESTAMPTZ/JSONB/TEXT[]/BIGINT[]/DOUBLE PRECISION/VECTOR(3)",
      hasSubstr ddl "\"id\" UUID" && hasSubstr ddl "\"createdAt\" TIMESTAMPTZ" && hasSubstr ddl "\"props\" JSONB" &&
      hasSubstr ddl "\"tags\" TEXT[]" && hasSubstr ddl "\"scores\" BIGINT[]" && hasSubstr ddl "\"rating\" DOUBLE PRECISION" &&
      hasSubstr ddl "\"embedding\" VECTOR(3)"),
    ("[pg-rich] DDL declares HNSW vector_cosine_ops & trgm & search GIN indexes",
      hasSubstr ddl "USING hnsw (\"embedding\" vector_cosine_ops)" && hasSubstr ddl "gin_trgm_ops" && hasSubstr ddl "to_tsvector")]
  let cfg := withTwoRoleCfg DbChecks.RichTypesDb.config migUrl appUrl
  let srvInst := withRedirectedDb (.postgresUrl appUrl false) (some (.postgresUrl migUrl false))
  let asUser (u fn : String) (req := ByteArray.empty) := @DbChecks.RichTypesApi.dispatchM IO _ srvInst (RequestCtx.forUser u) fn req
  let alice (fn : String) (req := ByteArray.empty) := asUser "alice" fn req
  let bob (fn : String) (req := ByteArray.empty) := asUser "bob" fn req
  c.expectOk "[pg-rich] migrate RichTypesDb (auto-installs pgvector + extensions + HNSW/GIN/trgm/FTS indexes)" (← Native.migrateDatabase cfg) fun _ => do
    c.expectOk "[pg-rich] idempotent re-migrate produces 0 steps" (← Native.migrateDatabase cfg) fun steps =>
      c.check "[pg-rich] 0 migration steps on second run" steps.isEmpty
    let rDoc1 ← alice "createDoc" (encDoc "Postgres Vectors" "Semantic search with pgvector HNSW index" #["pg", "vector"] #[10, 20] 4.8 99.0 m1 v1 true)
    let rDoc2 ← alice "createDoc" (encDoc "Lean Proofs" "Formal verification of SQL queries" #["lean", "proof"] #[5, 15] 4.5 50.0 m2 v2 false)
    let rDoc3 ← bob "createDoc" (encDoc "Bob Private Doc" "Secret pgvector notes for bob" #["pg", "secret"] #[1] 3.0 77.0 m3 v3 true)
    c.checkProtoBy (α := DbChecks.RichTypesDb.docs) "[pg-rich] createDoc v7 round-trips UUID/Timestamp/Json/Arrays/Float/Vector(3)" rDoc1
      (fun d => (d.title, d.tags, d.scores, d.props.getText "kind", d.embedding == v1))
      ("Postgres Vectors", #["pg", "vector"], #[10, 20], some "guide", true)
    c.checkProtoBy (α := DbChecks.RichTypesDb.docs) "[pg-rich] createDoc v4 round-trips cleanly" rDoc2 (·.title) "Lean Proofs"
    c.checkProtoBy (α := DbChecks.RichTypesDb.docs) "[pg-rich] bob creates private doc" rDoc3 (·.ownerId) "bob"
    -- Arrays + JSONB queries (with RLS isolation from Bob's doc)
    c.checkProtoBy (α := Array DbChecks.RichTypesDb.docs) "[pg-rich] findByTagAndJson matches Alice's pg+guide doc only"
      (← alice "findByTagAndJson" (Qed.Proto.encode ("pg", (#["pg"], (#["vector", "other"], ((2 : Int), ("guide", Qed.Json.obj [("lang", .str "lean")])))))))
      (·.map (·.title)) #["Postgres Vectors"]
    -- Full-Text Search (tsvector @@ websearch_to_tsquery + ts_rank) with RLS isolation
    c.checkProtoBy (α := Array (DbChecks.RichTypesDb.docs × Float)) "[pg-rich] searchFts matches pgvector only in Alice's docs"
      (← alice "searchFts" (Qed.Proto.encode "pgvector")) (fun hs => hs.map (·.1.title)) #["Postgres Vectors"]
    -- Trigram fuzzy search (pg_trgm similarity)
    c.checkProtoBy (α := Array (DbChecks.RichTypesDb.docs × Float)) "[pg-rich] searchFuzzy matches typo 'Postgrs Vectrs'"
      (← alice "searchFuzzy" (Qed.Proto.encode "Postgrs Vectrs")) (fun hs => hs.map (·.1.title)) #["Postgres Vectors"]
    -- pgvector cosine distance + .withScore (RLS restricts to Alice's docs)
    c.checkProtoBy (α := Array (DbChecks.RichTypesDb.docs × Float)) "[pg-rich] searchVectorOwned ranks by cosineDistance under RLS"
      (← alice "searchVectorOwned" (Qed.Proto.encode (v1, (2 : Nat))))
      (fun hs => (hs.map (·.1.title), hs.size == 2 && hs[0]!.2 < 0.01 && hs[1]!.2 > 0.9))
      (#["Postgres Vectors", "Lean Proofs"], true)
    -- pgvector L2 distance across all rows via ColReadPolicy (includes Bob's doc v3 which is closer to v3!)
    c.checkProtoBy (α := Array (Qed.Uuid × String × Float)) "[pg-rich] searchVectorPublic ColReadPolicy ranks Bob's doc #1 for v3"
      (← alice "searchVectorPublic" (Qed.Proto.encode (v3, (2 : Nat))))
      (fun hs => hs.map (·.2.1)) #["Bob Private Doc", "Postgres Vectors"]
    c.checkOkBy "[pg-rich] direct SELECT secretScore on base docs as alice sees only Alice's 2 docs (not Bob's)"
      (← PgWire.execParameterizedWithSession appUrl "SELECT \"secretScore\" FROM \"docs\"" #[] "alice" "user:alice" false "{}" true) (·.rows.size) 2
    -- pgvector inner product ordering
    c.checkProtoBy (α := Array DbChecks.RichTypesDb.docs) "[pg-rich] searchVectorIp ranks by negative inner product"
      (← alice "searchVectorIp" (Qed.Proto.encode v2)) (·.map (·.title)) #["Lean Proofs", "Postgres Vectors"]
    -- Mark doc2 deleted and verify NULLS LAST puts deleted doc first, non-deleted (NULL) last
    match rDoc2 with
    | .ok bs2 =>
        match Qed.Proto.decode (α := DbChecks.RichTypesDb.docs) bs2 with
        | .ok doc2 =>
            c.checkProtoBy (α := Option DbChecks.RichTypesDb.docs) "[pg-rich] markDeleted sets deletedAt Timestamp"
              (← alice "markDeleted" (Qed.Proto.encode doc2.id)) (fun d? => d?.bind (·.deletedAt) |>.isSome) true
            c.checkProtoBy (α := Array DbChecks.RichTypesDb.docs) "[pg-rich] listOrderedNullsLast puts deleted doc before NULL"
              (← alice "listOrderedNullsLast") (·.map (·.title)) #["Lean Proofs", "Postgres Vectors"]
        | .error e => c.check s!"[pg-rich] decode doc2 failed: {e}" false
    | .error e => c.check s!"[pg-rich] createDoc doc2 failed: {e.message}" false
    -- Regex (~*) and COALESCE (??)
    c.checkProtoBy (α := Array DbChecks.RichTypesDb.docs) "[pg-rich] filterRegexAndCoalesce matches '^postgres'"
      (← alice "filterRegexAndCoalesce" (Qed.Proto.encode "^postgres")) (·.map (·.title)) #["Postgres Vectors"]

@[noinline, nospecialize]
private def runAnalyticsPgSuite (c : TestChecker) (migUrl appUrl : String) : IO Unit := do
  let aliceOrgs : Array DbChecks.AnalyticsDb.orgs := #[
    { id := "o1", ownerId := "alice", name := "Acme" },
    { id := "o2", ownerId := "alice", name := "Beta" },
    { id := "o3", ownerId := "alice", name := "Gamma" }]
  let bobOrgs : Array DbChecks.AnalyticsDb.orgs := #[
    { id := "bo1", ownerId := "bob", name := "BobOrg" }]
  let aliceEmps : Array DbChecks.AnalyticsDb.employees := #[
    { id := "e1", ownerId := "alice", managerId := none, name := "Alice" },
    { id := "e2", ownerId := "alice", managerId := some "e1", name := "Beta" },
    { id := "e3", ownerId := "alice", managerId := some "e1", name := "Carol" },
    { id := "e4", ownerId := "alice", managerId := some "e2", name := "Dave" }]
  let bobEmps : Array DbChecks.AnalyticsDb.employees := #[
    { id := "be1", ownerId := "bob", managerId := none, name := "BobMgr" },
    { id := "be2", ownerId := "bob", managerId := some "be1", name := "Beta" }]
  let aliceRates : Array DbChecks.AnalyticsDb.rates := #[
    { code := "USD", ownerId := "alice", usdMult := 1.0 },
    { code := "EUR", ownerId := "alice", usdMult := 1.1 }]
  let bobRates : Array DbChecks.AnalyticsDb.rates := #[
    { code := "GBP", ownerId := "bob", usdMult := 1.25 }]
  let aliceOrders : Array DbChecks.AnalyticsDb.orders := #[
    { id := "ord1", ownerId := "alice", orgId := "o1", currency := "USD", title := "A1", price := 300, secretCost := 10, status := "paid" },
    { id := "ord2", ownerId := "alice", orgId := "o1", currency := "EUR", title := "A2", price := 200, secretCost := 20, status := "pending" },
    { id := "ord3", ownerId := "alice", orgId := "o1", currency := "USD", title := "A3", price := 200, secretCost := 30, status := "paid" },
    { id := "ord4", ownerId := "alice", orgId := "o2", currency := "EUR", title := "B1", price := 100, secretCost := 5, status := "paid" }]
  let bobOrders : Array DbChecks.AnalyticsDb.orders := #[
    { id := "bord1", ownerId := "bob", orgId := "o2", currency := "GBP", title := "BobBig", price := 900, secretCost := 99, status := "paid" }]
  let aliceTargets : Array DbChecks.AnalyticsDb.targets := #[
    { id := "t1", ownerId := "alice", orgId := "o1", goal := 1000 },
    { id := "t2", ownerId := "alice", orgId := "o99", goal := 500 }]
  let bobTargets : Array DbChecks.AnalyticsDb.targets := #[
    { id := "bt1", ownerId := "bob", orgId := "o1", goal := 9999 }]
  let aliceFolders : Array DbChecks.AnalyticsDb.folders := #[
    { id := "f1", ownerId := "alice", parentId := none, name := "Root" },
    { id := "f2", ownerId := "alice", parentId := some "f1", name := "Docs" },
    { id := "f3", ownerId := "alice", parentId := some "f2", name := "Specs" },
    { id := "f4", ownerId := "alice", parentId := some "f1", name := "Imgs" },
    { id := "c1", ownerId := "alice", parentId := some "c2", name := "Cyc1" },
    { id := "c2", ownerId := "alice", parentId := some "c1", name := "Cyc2" }]
  let bobFolders : Array DbChecks.AnalyticsDb.folders := #[
    { id := "bf1", ownerId := "bob", parentId := some "f1", name := "BobSneakyChild" }]
  -- Shared verification helper running identical assertions against BOTH pure in-memory Eval and live PostgreSQL 19!
  let checkBackend (pfx : String) (aliceCall : String → ByteArray → IO (Except ApiError ByteArray)) : IO Unit := do
    -- 3A: Self-join + non-FK join + FULL OUTER JOIN + Set ops
    c.checkProtoBy (α := Array (DbChecks.AnalyticsDb.employees × Option DbChecks.AnalyticsDb.employees))
      s!"[{pfx}] self-join employeesWithManager with nullsLast"
      (← aliceCall "employeesWithManager" ByteArray.empty) (·.map fun (e, m?) => (e.id, m?.map (·.name)))
      #[("e2", some "Alice"), ("e3", some "Alice"), ("e4", some "Beta"), ("e1", none)]
    c.checkProtoBy (α := Array (DbChecks.AnalyticsDb.orders × DbChecks.AnalyticsDb.rates))
      s!"[{pfx}] non-FK join ordersWithRates ordered by rates.code, -orders.price"
      (← aliceCall "ordersWithRates" ByteArray.empty) (·.map fun (o, r) => (o.id, r.code, o.price))
      #[("ord2", "EUR", 200), ("ord4", "EUR", 100), ("ord1", "USD", 300), ("ord3", "USD", 200)]
    c.checkProtoBy (α := Array (Option DbChecks.AnalyticsDb.orgs × Option DbChecks.AnalyticsDb.targets))
      s!"[{pfx}] fullJoin orgsFullJoinTargets preserves unmatched left & right under RLS"
      (← aliceCall "orgsFullJoinTargets" ByteArray.empty) (·.map fun (o?, t?) => (o?.map (·.id), t?.map (·.id)))
      #[(some "o1", some "t1"), (some "o2", none), (some "o3", none), (none, some "t2")]
    c.checkProto s!"[{pfx}] union deduplicates Beta" (← aliceCall "allNamesUnion" ByteArray.empty)
      (#["Acme", "Alice", "Beta", "Carol", "Dave", "Gamma"] : Array String)
    c.checkProto s!"[{pfx}] unionAll keeps both Betas" (← aliceCall "allNamesUnionAll" ByteArray.empty)
      (#["Acme", "Alice", "Beta", "Beta", "Carol", "Dave", "Gamma"] : Array String)
    c.checkProto s!"[{pfx}] intersect returns [Beta]" (← aliceCall "sharedNamesIntersect" ByteArray.empty)
      (#["Beta"] : Array String)
    c.checkProto s!"[{pfx}] except returns [Acme, Gamma]" (← aliceCall "orgOnlyNamesExcept" ByteArray.empty)
      (#["Acme", "Gamma"] : Array String)
    c.checkProtoBy (α := Array DbChecks.AnalyticsDb.orders) s!"[{pfx}] full-row union paidOrBigOrders(200)"
      (← aliceCall "paidOrBigOrders" (Qed.Proto.encode (200 : Nat))) (·.map (·.id)) #["ord1", "ord2", "ord3", "ord4"]
    -- 3B: Standalone avg / arrayAgg / stringAgg + multi-agg + window + qualify + ColReadPolicy
    c.checkProtoBy (α := Option Float) s!"[{pfx}] standalone avgOrderPrice == 200.0"
      (← aliceCall "avgOrderPrice" ByteArray.empty) (fun f? => f?.any fun f => f > 199.9 && f < 200.1) true
    c.checkProtoBy (α := Array String) s!"[{pfx}] standalone arrayAgg returns 4 titles"
      (← aliceCall "allOrderTitlesArr" ByteArray.empty) (fun xs => xs.size == 4 && xs.contains "A1" && xs.contains "B1") true
    c.checkProtoBy (α := Option String) s!"[{pfx}] standalone stringAgg joins 4 titles"
      (← aliceCall "allOrderTitlesCsv" ByteArray.empty) (fun s? => s?.any fun s => (s.splitOn ", ").length == 4) true
    c.checkProtoBy (α := Array (String × Nat × Nat × Option Float × Nat × Nat × Array String × Option String))
      s!"[{pfx}] multi-agg orgStatsMulti(2) filters having & computes countWhere/sumWhere/avg/arrayAgg/stringAgg"
      (← aliceCall "orgStatsMulti" (Qed.Proto.encode (2 : Nat)))
      (fun rs => rs.map fun (org, cnt, sm, avg?, cw, sw, arr, csv?) =>
        (org, cnt, sm, avg?.any (fun f => f > 233.3 && f < 233.4), cw, sw, arr.size, csv?.any fun s => (s.splitOn "|").length == 3))
      #[("o1", 3, 700, true, 2, 500, 3, true)]
    c.checkProto s!"[{pfx}] ColReadPolicy publicOrgTotals sees Alice + Bob totals"
      (← aliceCall "publicOrgTotals" ByteArray.empty) (#[("o2", 2, 1000), ("o1", 3, 700)] : Array (String × Nat × Nat))
    c.checkProtoBy (α := Array (DbChecks.AnalyticsDb.orders × Nat × Nat × Nat × Nat × Option Nat × Option Nat))
      s!"[{pfx}] window + qualify top2OrdersPerOrg computes rowNumber/rank/denseRank/sum/lag/lead"
      (← aliceCall "top2OrdersPerOrg" ByteArray.empty)
      (·.map fun (o, rn, rk, drk, runSum, prev, nxt) => (o.id, rn, rk, drk, runSum, prev, nxt))
      #[("ord1", 1, 1, 1, 300, none, some 200), ("ord2", 2, 2, 2, 500, some 300, some 200), ("ord4", 1, 1, 1, 100, none, none)]
    c.checkProto s!"[{pfx}] ColReadPolicy window + columns + qualify publicTopOrderPerOrg"
      (← aliceCall "publicTopOrderPerOrg" ByteArray.empty) (#[("o1", "ord1", 300, 1), ("o2", "bord1", 900, 1)] : Array (String × String × Nat × Nat))
    -- 3C: Recursive CTE + Non-recursive CTE joins
    c.checkProtoBy (α := Array DbChecks.AnalyticsDb.folders) s!"[{pfx}] recursive CTE folderSubtree(f1) traverses 3 levels & blocks Bob's child"
      (← aliceCall "folderSubtree" (Qed.Proto.encode "f1")) (·.map (·.id)) #["f1", "f2", "f3", "f4"]
    c.checkProtoBy (α := Array DbChecks.AnalyticsDb.folders) s!"[{pfx}] recursive CTE folderSubtree(c1) handles cycle without duplicates"
      (← aliceCall "folderSubtree" (Qed.Proto.encode "c1")) (·.map (·.id)) #["c1", "c2"]
    c.checkProtoBy (α := Array (DbChecks.AnalyticsDb.orgs × Option (String × Nat × Nat)))
      s!"[{pfx}] grouped CTE leftJoin orgsWithOrderStats"
      (← aliceCall "orgsWithOrderStats" ByteArray.empty) (·.map fun (o, st?) => (o.id, st?))
      #[("o1", some ("o1", 3, 700)), ("o2", some ("o2", 1, 100)), ("o3", none)]
    c.checkProtoBy (α := Array (DbChecks.AnalyticsDb.orgs × (String × String)))
      s!"[{pfx}] projected CTE join orgsWithPaidTitles"
      (← aliceCall "orgsWithPaidTitles" ByteArray.empty) (·.map fun (o, (_, t)) => (o.id, t))
      #[("o1", "A1"), ("o1", "A3"), ("o2", "B1")]
  let seedSteps : Array (String × ByteArray × ByteArray) := #[
    ("seedOrgs", Qed.Proto.encode aliceOrgs, Qed.Proto.encode bobOrgs),
    ("seedEmployees", Qed.Proto.encode aliceEmps, Qed.Proto.encode bobEmps),
    ("seedRates", Qed.Proto.encode aliceRates, Qed.Proto.encode bobRates),
    ("seedOrders", Qed.Proto.encode aliceOrders, Qed.Proto.encode bobOrders),
    ("seedTargets", Qed.Proto.encode aliceTargets, Qed.Proto.encode bobTargets),
    ("seedFolders", Qed.Proto.encode aliceFolders, Qed.Proto.encode bobFolders)]
  -- 1. Pure in-memory evaluator parity suite
  let stRef ← IO.mkRef ({ shared := () } : Qed.Server.Eval.EvalState Unit)
  let memCall (u fn : String) (req : ByteArray) : IO (Except ApiError ByteArray) := do
    let r := Qed.Server.Eval.evalProg {} (← stRef.get) (DbChecks.AnalyticsApi.dispatchM (RequestCtx.forUser u) fn req)
    stRef.set r.state
    return r.value
  for (fn, aReq, bReq) in seedSteps do
    let _ ← memCall "alice" fn aReq
    let _ ← memCall "bob" fn bReq
  checkBackend "pg-analytics-mem" (memCall "alice")
  -- 2. Live PostgreSQL 19.0 suite with FORCE ROW LEVEL SECURITY
  let cfg := withTwoRoleCfg DbChecks.AnalyticsDb.config migUrl appUrl
  let srvInst := withRedirectedDb (.postgresUrl appUrl false) (some (.postgresUrl migUrl false))
  let asUser (u fn : String) (req := ByteArray.empty) := @DbChecks.AnalyticsApi.dispatchM IO _ srvInst (RequestCtx.forUser u) fn req
  c.expectOk "[pg-analytics] migrate AnalyticsDb" (← Native.migrateDatabase cfg) fun _ => do
    for (fn, aReq, bReq) in seedSteps do
      let ra ← asUser "alice" fn aReq
      let rb ← asUser "bob" fn bReq
      c.check s!"[pg-analytics] {fn} alice+bob" (ra.isOk && rb.isOk)
    checkBackend "pg-analytics" (fun fn req => asUser "alice" fn req)
    c.checkOkBy "[pg-analytics] direct SELECT secretCost on base orders as alice sees only Alice's 4 orders"
      (← PgWire.execParameterizedWithSession appUrl "SELECT \"secretCost\" FROM \"orders\"" #[] "alice" "user:alice" false "{}" true) (·.rows.size) 4

private def decodeAllFrameTags (ba : ByteArray) : Array UInt8 :=
  let rec go (off : Nat) (acc : Array UInt8) : Nat → Array UInt8
    | 0 => acc
    | fuel + 1 =>
        if off >= ba.size then acc
        else match PgWire.decodeFrame ba off with
          | .frame f nextOff => go nextOff (acc.push f.tag) fuel
          | _ => acc
  go 0 #[] (ba.size + 1)

private inductive ProxyBackendStop where | more | needClient | ready | err

private def scanBackendStop (inAuth : Bool) (buf : ByteArray) (off : Nat) : Nat → ProxyBackendStop × ByteArray
  | 0 => (.more, if off > 0 then buf.extract off buf.size else buf)
  | fuel + 1 =>
      match PgWire.decodeFrame buf off with
      | .frame f nextOff =>
          if f.tag == 0x5A then (.ready, if nextOff >= buf.size then ByteArray.empty else buf.extract nextOff buf.size)
          else if inAuth && f.tag == 0x45 then (.err, ByteArray.empty)
          else if inAuth && f.tag == 0x52 then
            match PgWire.readU32BE f.payload 0 with
            | some 3 | some 10 | some 11 => (.needClient, if nextOff >= buf.size then ByteArray.empty else buf.extract nextOff buf.size)
            | _ => scanBackendStop inAuth buf nextOff fuel
          else scanBackendStop inAuth buf nextOff fuel
      | _ => (.more, if off > 0 then buf.extract off buf.size else buf)

private def proxyFwdBackend (upH cliH : UInt64) (inAuth : Bool) (buf : ByteArray) : Nat → IO ProxyBackendStop
  | 0 => return .err
  | fuel + 1 => do
      match ← Prim.outboundReadSome upH 16384 with
      | .error _ => return .err
      | .ok chunk =>
          if chunk.isEmpty then return .err
          else
            match ← Prim.outboundWriteAll cliH chunk with
            | .error _ => return .err
            | .ok () =>
                let (stop, rem) := scanBackendStop inAuth (buf ++ chunk) 0 1024
                match stop with
                | .more => proxyFwdBackend upH cliH inAuth rem fuel
                | _ => return stop

private def scanClientTurn (buf : ByteArray) (off syncs : Nat) (done term : Bool) : Nat → Bool × Bool × Nat × ByteArray
  | 0 => (done, term, syncs, if off > 0 then buf.extract off buf.size else buf)
  | fuel + 1 =>
      match PgWire.decodeFrame buf off with
      | .frame f nextOff =>
          let isSync := f.tag == 0x53 || f.tag == 0x51
          let isTerm := f.tag == 0x58
          scanClientTurn buf nextOff (syncs + if isSync then 1 else 0) (done || isSync || isTerm) (term || isTerm) fuel
      | _ => (done, term, syncs, if off > 0 then buf.extract off buf.size else buf)

private def proxyReadClientFrame (cliH : UInt64) (wantStartup : Bool) (buf : ByteArray) : Nat → IO (Option (ByteArray × Bool × Nat))
  | 0 => return none
  | fuel + 1 => do
      match ← Prim.outboundReadSome cliH 16384 with
      | .error _ => return none
      | .ok chunk =>
          if chunk.isEmpty then return none
          else
            let b := buf ++ chunk
            if wantStartup then
              match PgWire.readU32BE b 0 with
              | some len => if len ≥ 4 && len ≤ b.size then return some (b, false, 0) else proxyReadClientFrame cliH true b fuel
              | none => proxyReadClientFrame cliH true b fuel
            else
              match PgWire.decodeFrame b 0 with
              | .frame f _ =>
                  if f.tag == 0x70 then return some (b, false, 0)
                  else
                    let (done, term, syncs, _) := scanClientTurn b 0 0 false false 1024
                    if done then return some (b, term, syncs)
                    else proxyReadClientFrame cliH false b fuel
              | _ => proxyReadClientFrame cliH false b fuel

private def proxyQueryLoop (cliH upH : UInt64) (rttRef : IO.Ref Nat) (dropNextRef : IO.Ref Bool) : Nat → IO Unit
  | 0 => pure ()
  | fuel + 1 => do
      match ← proxyReadClientFrame cliH false ByteArray.empty 256 with
      | none => pure ()
      | some (wire, isTerm, syncs) =>
          if isTerm then discard <| Prim.outboundWriteAll upH wire
          else if ← dropNextRef.modifyGet fun d => (d, false) then pure ()
          else
            if syncs > 0 then rttRef.modify (· + syncs)
            match ← Prim.outboundWriteAll upH wire with
            | .error _ => pure ()
            | .ok () =>
                match ← proxyFwdBackend upH cliH false ByteArray.empty 4096 with
                | .ready => proxyQueryLoop cliH upH rttRef dropNextRef fuel
                | _ => pure ()

private def proxyAuthLoop (cliH upH : UInt64) (rttRef : IO.Ref Nat) (dropNextRef : IO.Ref Bool) : Nat → IO Unit
  | 0 => pure ()
  | fuel + 1 => do
      match ← proxyFwdBackend upH cliH true ByteArray.empty 256 with
      | .ready => proxyQueryLoop cliH upH rttRef dropNextRef 4096
      | .needClient =>
          match ← proxyReadClientFrame cliH false ByteArray.empty 64 with
          | none => pure ()
          | some (wire, _, _) =>
              match ← Prim.outboundWriteAll upH wire with
              | .ok () => proxyAuthLoop cliH upH rttRef dropNextRef fuel
              | .error _ => pure ()
      | _ => pure ()

private def proxyAcceptLoop (lid : UInt64) (pgPort : UInt16) (stopRef : IO.Ref Bool)
    (rttRef acceptsRef : IO.Ref Nat) (dropNextRef : IO.Ref Bool) (handlesRef : IO.Ref (Array UInt64)) : Nat → IO Unit
  | 0 => pure ()
  | fuel + 1 => do
      if ← stopRef.get then return
      match ← Prim.tcpAccept lid 100 with
      | .error _ => proxyAcceptLoop lid pgPort stopRef rttRef acceptsRef dropNextRef handlesRef fuel
      | .ok cliH =>
          acceptsRef.modify (· + 1)
          match ← Prim.outboundAcquire 0 "127.0.0.1" pgPort 0 (fun _ => false) with
          | .error _ => Prim.outboundRelease cliH 0
          | .ok (upNat, _) =>
              let upH := UInt64.ofNat upNat
              handlesRef.modify fun arr => (arr.push cliH).push upH
              let _ ← IO.asTask (prio := .dedicated) do
                try
                  if let some (startupWire, _, _) ← proxyReadClientFrame cliH true ByteArray.empty 64 then
                    if let .ok () ← Prim.outboundWriteAll upH startupWire then
                      proxyAuthLoop cliH upH rttRef dropNextRef 32
                finally
                  Prim.outboundRelease upH 0
                  Prim.outboundRelease cliH 0
          proxyAcceptLoop lid pgPort stopRef rttRef acceptsRef dropNextRef handlesRef fuel

@[noinline, nospecialize]
private def runPipelineRttSuite (c : TestChecker) (dbUrl : String) : IO Unit := do
  -- 1. Pure wire frame verification for single-Sync extended query pipelines
  let tagsWithCommit := decodeAllFrameTags (PgWire.encodeSessionPipeline "alice" "user:alice" "{}" "SELECT 1" #[] true)
  let tagsNoCommit := decodeAllFrameTags (PgWire.encodeSessionPipeline "alice" "user:alice" "{}" "SELECT 1" #[] false)
  c.checkAll [
    ("[pg-pipe] encodeSessionPipeline (withCommit=true) emits 4 steps + 1 Sync",
      tagsWithCommit == #[0x50, 0x42, 0x45, 0x50, 0x42, 0x45, 0x50, 0x42, 0x44, 0x45, 0x50, 0x42, 0x45, 0x53]),
    ("[pg-pipe] encodeSessionPipeline (withCommit=false) emits 3 steps + 1 Sync",
      tagsNoCommit == #[0x50, 0x42, 0x45, 0x50, 0x42, 0x45, 0x50, 0x42, 0x44, 0x45, 0x53])]
  -- 2. Live PostgreSQL 19 RTT counting via loopback TCP proxy
  let ddl :=
    "CREATE TABLE \"pipe_items\" (\"id\" TEXT PRIMARY KEY, \"owner\" TEXT NOT NULL, \"val\" BIGINT NOT NULL); " ++
    "INSERT INTO \"pipe_items\" (\"id\", \"owner\", \"val\") VALUES ('empty_owner', '', 777); " ++
    "ALTER TABLE \"pipe_items\" ENABLE ROW LEVEL SECURITY; ALTER TABLE \"pipe_items\" FORCE ROW LEVEL SECURITY; " ++
    "CREATE POLICY \"r\" ON \"pipe_items\" FOR SELECT USING (\"owner\" = NULLIF(current_setting('qed.user_id', true), '')); " ++
    "CREATE POLICY \"i\" ON \"pipe_items\" FOR INSERT WITH CHECK (\"owner\" = NULLIF(current_setting('qed.user_id', true), '')); " ++
    "CREATE POLICY \"u\" ON \"pipe_items\" FOR UPDATE USING (\"owner\" = NULLIF(current_setting('qed.user_id', true), '')) WITH CHECK (\"owner\" = NULLIF(current_setting('qed.user_id', true), ''));"
  c.expectOk "[pg-pipe] create RLS table" (← PgWire.execDdl dbUrl ddl) fun () => do
    c.expectOk "[pg-pipe] parse dbUrl" (PgWire.parsePgUrl dbUrl) fun pgCfg => do
      c.expectOk "[pg-pipe] start loopback proxy" (← Prim.tcpListen 0) fun (lid, proxyPort) => do
        let stopRef ← IO.mkRef false; let rttRef ← IO.mkRef 0; let acceptsRef ← IO.mkRef 0
        let dropNextRef ← IO.mkRef false; let handlesRef ← IO.mkRef (#[] : Array UInt64)
        let acceptTask ← IO.asTask (prio := .dedicated) (proxyAcceptLoop lid pgCfg.port stopRef rttRef acceptsRef dropNextRef handlesRef 4096)
        let proxyUrl := s!"postgres://{pgCfg.user}:{pgCfg.password}@127.0.0.1:{proxyPort}/{pgCfg.database}?sslmode=disable"
        try
          -- Warm up one pooled connection through the proxy
          c.expectOk "[pg-pipe] warmup SELECT 1" (← PgWire.execParameterized proxyUrl "SELECT 1" #[]) fun _ => do
            let runSess (uid sql : String) (params : Array SqlVal := #[]) (ro : Bool := false) :=
              PgWire.execParameterizedWithSession proxyUrl sql params uid s!"user:{uid}" false "{}" ro
            let checkRows (lbl : String) (res : Except String DbResult) (want : Array DbRow) :=
              c.checkOkBy lbl res (·.rows == want) true
            let withRtt (lbl : String) (wantRtt : Nat) (act : IO Unit) : IO Unit := do
              rttRef.set 0; act; c.checkEq s!"[pg-pipe] {lbl} == {wantRtt} RTT" (← rttRef.get) wantRtt
            -- Standalone RLS INSERT RETURNING, INSERT, UPDATE, SELECT in 1 RTT each
            withRtt "standalone INSERT RETURNING" 1 do
              c.expectOk "[pg-pipe] standalone INSERT RETURNING"
                (← runSess "alice" "INSERT INTO \"pipe_items\" (\"id\", \"owner\", \"val\") VALUES ($1, $2, $3) RETURNING \"id\", \"val\"" #[.text "p1", .text "alice", .int 10]) fun r => do
                c.check "[pg-pipe] INSERT RETURNING rows" (r.rows == #[#[.text "p1", .int 10]])
                c.checkEq "[pg-pipe] INSERT RETURNING affected" r.affected 1
            forList [("p2", "alice", (20 : Int)), ("p3", "bob", 30)] fun (pid, owner, v) =>
              withRtt s!"standalone INSERT {pid}" 1 do
                c.expectOk s!"[pg-pipe] standalone INSERT {pid}"
                  (← runSess owner "INSERT INTO \"pipe_items\" (\"id\", \"owner\", \"val\") VALUES ($1, $2, $3)" #[.text pid, .text owner, .int v]) fun r =>
                  c.checkEq s!"[pg-pipe] INSERT {pid} affected" r.affected 1
            withRtt "standalone UPDATE" 1 do
              c.expectOk "[pg-pipe] standalone UPDATE alice rows" (← runSess "alice" "UPDATE \"pipe_items\" SET \"val\" = \"val\" + 5") fun r =>
                c.checkEq "[pg-pipe] UPDATE affected == 2 (not 0 from COMMIT)" r.affected 2
            forList [("alice", #[#[.text "p1", .int 15], #[.text "p2", .int 25]]), ("bob", #[#[.text "p3", .int 30]])] fun (u, want) =>
              withRtt s!"{u} SELECT" 1 do
                checkRows s!"[pg-pipe] {u} SELECT isolation" (← runSess u "SELECT \"id\", \"val\" FROM \"pipe_items\" ORDER BY \"id\"" #[] true) want
            -- Standalone RLS 42501 error rolls back cleanly (2 RTT) and keeps pooled connection reusable (1 RTT next)
            withRtt "error path (pipeline + ROLLBACK)" 2 do
              c.checkErrContains "[pg-pipe] alice INSERT bob row rejected (42501)"
                (← runSess "alice" "INSERT INTO \"pipe_items\" (\"id\", \"owner\", \"val\") VALUES ('bad', 'bob', 99)") "42501"
            withRtt "post-error query" 1 do
              checkRows "[pg-pipe] pooled connection still healthy after 42501 rollback"
                (← runSess "alice" "SELECT COUNT(*) FROM \"pipe_items\"" #[] true) #[#[.int 2]]
            -- Step 1 (set_config) failure skips step 2 completely (fail-closed RLS guarantee)
            let badUid := "ali" ++ String.singleton (Char.ofNat 0) ++ "ce"
            c.checkErrContains "[pg-pipe] set_config NUL byte fails at step 1"
              (← PgWire.execParameterizedWithSession proxyUrl
                "INSERT INTO \"pipe_items\" (\"id\", \"owner\", \"val\") VALUES ('never', 'alice', 1)" #[] badUid "user:alice")
              "postgres RLS session setup failed:"
            checkRows "[pg-pipe] step 2 INSERT never executed after step 1 failure"
              (← runSess "alice" "SELECT COUNT(*) FROM \"pipe_items\" WHERE \"id\" = 'never'" #[] true) #[#[.int 0]]
            -- Explicit transactions via MonadServer: empty tx == 0 RTT, N-query tx == N + 1 RTT
            let srvInst := withRedirectedDb (.postgresUrl proxyUrl (ssrfGuard := false))
            let cfg : DbConfig := { name := "PipeDb", endpoint := .postgresUrl proxyUrl (ssrfGuard := false) }
            withRtt "empty tx begin+commit" 0 do
              c.expectOk "[pg-pipe] empty tx commit begin" (← @MonadServer.dbTxBegin IO srvInst cfg (AuthToken.ofUser "alice")) fun tid => do
                c.expectOk "[pg-pipe] empty tx commit" (← @MonadServer.dbTxCommit IO srvInst cfg tid) fun () => pure ()
            withRtt "empty tx begin+rollback" 0 do
              c.expectOk "[pg-pipe] empty tx rollback begin" (← @MonadServer.dbTxBegin IO srvInst cfg (AuthToken.ofUser "alice")) fun tid =>
                @MonadServer.dbTxRollback IO srvInst cfg tid
            withRtt "2-query tx total (N + 1)" 3 do
              c.expectOk "[pg-pipe] 2-query tx begin" (← @MonadServer.dbTxBegin IO srvInst cfg (AuthToken.ofUser "alice")) fun tid => do
                c.checkEq "[pg-pipe] tx begin == 0 RTT" (← rttRef.get) 0
                let insQ := SqlQuery.insert (sql!"pipe_items") [(sql!"id", .text "tx1"), (sql!"owner", .text "alice"), (sql!"val", .int 100)] [sql!"id"]
                c.expectOk "[pg-pipe] tx q1 (pipelined BEGIN+RLS+INSERT)" (← @MonadServer.dbTxExec IO srvInst cfg tid insQ) fun r =>
                  c.check "[pg-pipe] tx q1 returning id" (r.rows == #[#[.text "tx1"]])
                c.checkEq "[pg-pipe] after tx q1 == 1 RTT" (← rttRef.get) 1
                c.expectOk "[pg-pipe] tx q2 (COUNT inside tx)" (← @MonadServer.dbTxExec IO srvInst cfg tid (SqlQuery.count (sql!"pipe_items") .litTrue)) fun r =>
                  c.check "[pg-pipe] tx q2 sees 3 alice rows" (r.rows == #[#[.int 3]])
                c.checkEq "[pg-pipe] after tx q2 == 2 RTT" (← rttRef.get) 2
                c.expectOk "[pg-pipe] tx commit" (← @MonadServer.dbTxCommit IO srvInst cfg tid) fun () => pure ()
            -- Aborted first query inside tx preserves 25P02 commit rejection & clean rollback
            c.expectOk "[pg-pipe] aborted-q1 tx begin" (← @MonadServer.dbTxBegin IO srvInst cfg (AuthToken.ofUser "alice")) fun tid => do
              let badIns := SqlQuery.insert (sql!"pipe_items") [(sql!"id", .text "txbad"), (sql!"owner", .text "bob"), (sql!"val", .int 1)] []
              let q1Res ← @MonadServer.dbTxExec IO srvInst cfg tid badIns
              c.check "[pg-pipe] tx q1 RLS violation fails (42501)" (match q1Res with | .error e => hasSubstr e.message "42501" | .ok _ => false)
              let cmRes ← @MonadServer.dbTxCommit IO srvInst cfg tid
              c.check "[pg-pipe] tx commit after aborted q1 rejected (25P02)" (match cmRes with | .error e => hasSubstr e.message "25P02" | .ok _ => false)
            withRtt "post-aborted-tx query" 1 do
              checkRows "[pg-pipe] pool still healthy after aborted tx commit"
                (← runSess "alice" "SELECT COUNT(*) FROM \"pipe_items\"" #[] true) #[#[.int 3]]
            c.checkEq "[pg-pipe] single TCP connection reused across all tests above" (← acceptsRef.get) 1
            -- Stale reused connection: read-only retries on fresh connection, write does NOT double-execute
            dropNextRef.set true
            checkRows "[pg-pipe] stale conn auto-retries read-only query"
              (← runSess "alice" "SELECT COUNT(*) FROM \"pipe_items\"" #[] true) #[#[.int 3]]
            c.checkEq "[pg-pipe] read-only retry opened 2nd connection" (← acceptsRef.get) 2
            dropNextRef.set true
            let writeDropRes ← runSess "alice" "INSERT INTO \"pipe_items\" (\"id\", \"owner\", \"val\") VALUES ('no_retry', 'alice', 1)"
            c.check "[pg-pipe] stale conn readErr does NOT blindly retry write" (!writeDropRes.isOk)
        finally
          stopRef.set true
          Prim.tcpCloseListener lid
          for h in (← handlesRef.get) do Prim.outboundRelease h 0
          discard <| IO.wait acceptTask
    -- 3. PgWire URL/SCRAM/frame/TLS/NULL-userId/READ-ONLY/statement_timeout hardening + concurrent pool checks
    let fakeSig := "0123456789abcdef0123456789abcdef".toUTF8
    let bigFrame := PgWire.pushU32BE (ByteArray.empty.push 0x44) (PgWire.pgMaxFrameBytes + 1)
    let sslOf (u : String) := (PgWire.parsePgUrl u).toOption.map (·.sslMode)
    c.checkAll [
      ("[pg-url] IPv6 + creds + sslmode + connect_timeout + loopback",
        (match PgWire.parsePgUrl "postgres://u%3A1:p%40ss@[::1]:5433/my%20db?sslmode=require&connect_timeout=5" with | .ok p => p.user == "u:1" && p.password == "p@ss" && p.host == "::1" && p.port == 5433 && p.database == "my db" && p.sslMode == .require && p.connectTimeoutMs == 5000 | .error _ => false) &&
        (match PgWire.parsePgUrl "postgresql://localhost/app?sslmode=disable" with | .ok p => p.user == "postgres" && p.port == 5432 && p.sslMode == .disable | .error _ => false) &&
        sslOf "postgres://h/d?SSLMODE=VERIFY-FULL" == some .verifyFull && sslOf "postgres://h/d?sslmode=verify-ca" == some .verifyCa &&
        sslOf "postgres://db.example.com/d" == some .require && sslOf "postgres://127.0.0.1/d" == some .prefer &&
        !(PgWire.parsePgUrl "postgres://h/d?sslmode=bogus").isOk && !(PgWire.parsePgUrl "postgres://a%00b:p@h/d").isOk && !(PgWire.parsePgUrl "mysql://h/d").isOk && !PgWire.isLoopbackHost "127.evil.com"),
      ("[pg-scram] iteration bounds (4096..100000), ServerSignature verify & frame length cap",
        (PgWire.parseScramServerFirst "r=abc123,s=YWJjZA==,i=4096").isOk && !(PgWire.parseScramServerFirst "r=abc123,s=YWJjZA==,i=4095").isOk &&
        !(PgWire.parseScramServerFirst "r=abc123,s=YWJjZA==,i=100001").isOk && !(PgWire.parseScramServerFirst "r=abc123,s=!!!,i=4096").isOk &&
        !(PgWire.parseScramServerFirst "r=a,r=b,s=YWJjZA==,i=4096").isOk && (PgWire.verifyScramServerFinal s!"v={Qed.Base64.encode fakeSig}" fakeSig).isOk &&
        !(PgWire.verifyScramServerFinal s!"v={Qed.Base64.encode "wrong".toUTF8}" fakeSig).isOk && !(PgWire.verifyScramServerFinal "e=invalid-proof" fakeSig).isOk &&
        (match PgWire.decodeFrame bigFrame 0 with | .err msg => hasSubstr msg "too large" | _ => false))]
    -- Live Postgres: warm pooled conn with alice, then anonymous/system MUST NOT match owner=''; READ ONLY rejects writes (25006); statement_timeout = 30s
    c.checkOkBy "[pg-null] alice warms pooled dbUrl conn (3 rows)" (← PgWire.execParameterizedWithSession dbUrl "SELECT \"id\" FROM \"pipe_items\"" #[] "alice" "user:alice" false "{}" true) (·.rows.size) 3
    c.checkOkBy "[pg-null] anonymous after alice sees 0 rows (never matches owner = '')" (← PgWire.execParameterizedWithSession dbUrl "SELECT \"id\" FROM \"pipe_items\"" #[] "" "anonymous" false "{}" true) (·.rows.size) 0
    c.checkOkBy "[pg-null] system principal sees 0 rows (never matches owner = '')" (← PgWire.execParameterizedWithSession dbUrl "SELECT \"id\" FROM \"pipe_items\"" #[] "" "system:cron" false "{}" true) (·.rows.size) 0
    c.checkErrContains "[pg-ro] execParameterized(isReadOnly=true) rejects INSERT (25006)" (← PgWire.execParameterized dbUrl "INSERT INTO \"pipe_items\" VALUES ('ro1', 'alice', 1)" #[] false true) "25006"
    c.checkErrContains "[pg-ro] execParameterizedWithSession(isReadOnly=true) rejects INSERT (25006)" (← PgWire.execParameterizedWithSession dbUrl "INSERT INTO \"pipe_items\" VALUES ('ro2', 'alice', 1)" #[] "alice" "user:alice" false "{}" true) "25006"
    c.checkOkBy "[pg-ro] statement_timeout=30s on read-only query" (← PgWire.execParameterized dbUrl "SHOW statement_timeout" #[] false true) (fun r => r.rows[0]?.bind (·[0]?) == some (.text "30s")) true
    c.checkOkBy "[pg-ro] statement_timeout=30s on RLS session query" (← PgWire.execParameterizedWithSession dbUrl "SHOW statement_timeout" #[] "alice" "user:alice" false "{}" true) (fun r => r.rows[0]?.bind (·[0]?) == some (.text "30s")) true
    let reqTlsUrl := (dbUrl.replace "sslmode=disable" "sslmode=require") |> fun u => if hasSubstr u "sslmode=require" then u else u ++ (if hasSubstr u "?" then "&" else "?") ++ "sslmode=require"
    c.checkErrContains "[pg-pool] sslmode=require rejects non-TLS local Postgres ('N')"
      (← PgWire.execParameterized reqTlsUrl "SELECT 1" #[]) "rejected TLS"
    let countFor (uid : String) : IO (Except String Int) := do
      match ← PgWire.execParameterizedWithSession dbUrl "SELECT COUNT(*) FROM \"pipe_items\"" #[] uid s!"user:{uid}" false "{}" true with
      | .ok r => return match r.rows[0]?.bind (·[0]?) with | some (SqlVal.int n) => .ok n | _ => .error "missing count"
      | .error e => return .error e
    -- Wave 1: 12 concurrent mixed reads (alice=3, bob=1) + writes (charlie inserts 4 rows) exercising pool growth & RLS
    c.check "[pg-pool] 12 concurrent mixed read/write pooled queries preserve strict per-tenant RLS"
      (← runParallelAllIdx 12 fun i => do
        match i % 3 with
        | 0 => return (← countFor "alice") == .ok 3
        | 1 => return (← countFor "bob") == .ok 1
        | _ =>
            let pid := s!"pool_c_{i}"
            match ← PgWire.execParameterizedWithSession dbUrl
                "INSERT INTO \"pipe_items\" (\"id\", \"owner\", \"val\") VALUES ($1, 'charlie', $2) RETURNING \"val\""
                #[.text pid, .int (Int.ofNat i)] "charlie" "user:charlie" with
            | .ok r => return r.rows == #[#[.int (Int.ofNat i)]]
            | .error _ => return false)
    -- Wave 2: 12 concurrent queries reusing pooled connections across rotated tenants (alice=3, bob=1, charlie=4)
    c.check "[pg-pool] 12 concurrent pooled reuse queries show zero cross-tenant RLS bleed"
      (← runParallelAllIdx 12 fun i => do
        match i % 3 with
        | 0 => return (← countFor "charlie") == .ok 4
        | 1 => return (← countFor "alice") == .ok 3
        | _ => return (← countFor "bob") == .ok 1)
    -- Wave 3: 6 concurrent explicit transactions (commit + rollback) exercising tx pool checkout/return
    let poolInst := withRedirectedDb (.postgresUrl dbUrl (ssrfGuard := false))
    let poolCfg : DbConfig := { name := "PoolTxDb", endpoint := .postgresUrl dbUrl (ssrfGuard := false) }
    c.check "[pg-pool] 6 concurrent pooled transactions (commit + rollback) succeed with RLS"
      (← runParallelAllIdx 6 fun i => do
        let (uid, want) := if i % 2 == 0 then ("alice", (3 : Int)) else ("bob", 1)
        match ← @MonadServer.dbTxBegin IO poolInst poolCfg (AuthToken.ofUser uid) with
        | .error _ => return false
        | .ok tid =>
            let okQ ← match ← @MonadServer.dbTxExec IO poolInst poolCfg tid (SqlQuery.count (sql!"pipe_items") .litTrue) with
              | .ok r => pure (r.rows == #[#[.int want]])
              | .error _ => pure false
            let okEnd ← if i % 3 == 0 then (do @MonadServer.dbTxRollback IO poolInst poolCfg tid; pure true)
              else (·.isOk) <$> @MonadServer.dbTxCommit IO poolInst poolCfg tid
            return okQ && okEnd)

private def runTwoRoleSecDefPgSuite (c : TestChecker) : IO Unit := do
  -- Pure DDL checks: two-role emits SECURITY DEFINER + search_path + REVOKE FROM PUBLIC + NO FORCE RLS
  let ddl := DbChecks.TwoRoleCloudDb.rlsDdl
  c.checkAll [
    ("[two-role-ddl] emits SECURITY DEFINER + pinned search_path + REVOKE ALL FROM PUBLIC",
      hasAll ddl ["SECURITY DEFINER", "SET search_path = pg_catalog, public, pg_temp", "REVOKE ALL ON FUNCTION", "FROM PUBLIC"]),
    ("[two-role-ddl] emits locked-down helpers qed_fn_isOperator, qed_fn_isSecretAdmin, qed_fn_canManageDoc",
      hasAll ddl ["\"qed_fn_isOperator\"()", "\"qed_fn_isSecretAdmin\"()", "\"qed_fn_canManageDoc\"(TEXT, BIGINT)"]),
    ("[two-role-ddl] emits ENABLE + NO FORCE ROW LEVEL SECURITY",
      hasAll ddl ["ENABLE ROW LEVEL SECURITY", "NO FORCE ROW LEVEL SECURITY"]),
    ("[two-role-ddl] single-role DefaultDenyLockedDb still enforces FORCE ROW LEVEL SECURITY",
      hasSubstr DbChecks.DefaultDenyLockedDb.rlsDdl "FORCE ROW LEVEL SECURITY" && !(hasSubstr DbChecks.DefaultDenyLockedDb.rlsDdl "NO FORCE ROW LEVEL SECURITY"))]
  withTestTwoRolePgDb c "[two-role-pg] provision two-role local DB (qed_migrator + qed_app)" "two_role" fun migUrl appUrl => do
      let twoRoleCfg := withTwoRoleCfg DbChecks.TwoRoleCloudDb.config migUrl appUrl
      -- 1. Fail-closed: same role for migrationUrl and url MUST be rejected before applying DDL
      let sameRoleCfg : DbConfig := { twoRoleCfg with endpoint := .postgresUrl migUrl false }
      c.checkErrContains "[two-role-pg] migrateDatabase rejects identical migrator and runtime role"
        (← Native.migrateDatabase sameRoleCfg) "same PostgreSQL role"
      -- 2. Apply schema + SECURITY DEFINER helpers + runtime grants via qed_migrator
      c.expectOk "[two-role-pg] migrateDatabase succeeds with distinct migrator/runtime roles"
        (← Native.migrateDatabase twoRoleCfg) fun _ => do
          -- 3. Read-only prod startup verification via runtime qed_app passes (zero migrationUrl needed)
          c.expectOk "[two-role-pg] verifyDatabaseSchema passes as NOBYPASSRLS non-owner qed_app"
            (← MigrateExec.verifyDatabaseSchema appUrl false twoRoleCfg) fun () => pure ()
          -- 4. Read-only startup verification FAILS CLOSED if runtime accidentally uses owner role (qed_migrator)
          c.checkErrContains "[two-role-pg] verifyDatabaseSchema rejects owner role qed_migrator at runtime"
            (← MigrateExec.verifyDatabaseSchema migUrl false twoRoleCfg) "owner/member of table"
          -- 5. End-to-end RPC + raw SQL checks as NOBYPASSRLS runtime role qed_app
          let appInst := withRedirectedDb (.postgresUrl appUrl false) (some (.postgresUrl migUrl false))
          let asUser (u fn : String) (req := ByteArray.empty) := @DbChecks.TwoRoleCloudApi.dispatchM IO _ appInst (RequestCtx.forUser u) fn req
          let asOps (fn : String) (req := ByteArray.empty) := @DbChecks.TwoRoleCloudApi.dispatchM IO _ appInst (RequestCtx.forPrincipal (.system "ops")) fn req
          forList [("alice", false), ("bob", false), ("op1", true)] fun (u, isOp) => do
            c.expectOk s!"[two-role-pg] seed account {u}" (← asUser u "seedAccount" (Qed.Proto.encode (u, isOp))) fun _ => pure ()
          forList [("sec_admin", (3 : Nat)), ("sec_low", 1)] fun (u, lvl) => do
            c.expectOk s!"[two-role-pg] seed secret_role {u}" (← asOps "seedSecretRole" (Qed.Proto.encode (u, lvl))) fun _ => pure ()
          c.expectOk "[two-role-pg] alice creates d1" (← asUser "alice" "createDoc" (Qed.Proto.encode ("d1", "Alice Secret"))) fun _ => pure ()
          c.expectOk "[two-role-pg] bob creates d2" (← asUser "bob" "createDoc" (Qed.Proto.encode ("d2", "Bob Secret"))) fun _ => pure ()
          -- Self-referencing accounts.read -> qed_fn_isOperator() -> accounts works with ZERO 42P17!
          c.checkProtoBy (α := Array DbChecks.TwoRoleCloudDb.accounts) "[two-role-pg] op1 lists all 3 accounts via self-referencing SECURITY DEFINER (zero 42P17)"
            (← asUser "op1" "listAllAccountsAsOp") (·.map (·.id)) #["alice", "bob", "op1"]
          c.checkProtoBy (α := Array DbChecks.TwoRoleCloudDb.accounts) "[two-role-pg] non-operator alice sees 0 accounts in op query"
            (← asUser "alice" "listAllAccountsAsOp") (·.size) 0
          -- Raw SQL as qed_app strictly enforces RLS despite NO FORCE ROW LEVEL SECURITY
          c.checkOkBy "[two-role-pg] raw SQL as qed_app with alice sees only alice's own account"
            (← PgWire.execParameterizedWithSession appUrl "SELECT \"id\" FROM \"accounts\" ORDER BY \"id\"" #[] "alice" "user:alice") (·.rows.size) 1
          c.checkOkBy "[two-role-pg] raw SQL as qed_app with empty user sees 0 accounts"
            (← PgWire.execParameterizedWithSession appUrl "SELECT \"id\" FROM \"accounts\"" #[] "" "") (·.rows.size) 0
          -- Default-deny secret_roles (`USING (FALSE)`) cannot be read directly by qed_app,
          -- yet SECURITY DEFINER helpers evaluate against full table (Snap-accurate!)
          c.checkOkBy "[two-role-pg] raw SQL as qed_app cannot read default-deny secret_roles (0 rows)"
            (← PgWire.execParameterizedWithSession appUrl "SELECT \"userId\" FROM \"secret_roles\"" #[] "sec_admin" "user:sec_admin") (·.rows.size) 0
          c.checkProtoBy (α := Array DbChecks.TwoRoleCloudDb.secret_docs) "[two-role-pg] sec_admin (level 3) reads all docs via parameterized SECURITY DEFINER canManageDoc"
            (← asUser "sec_admin" "listDocsForManager") (·.map (·.id)) #["d1", "d2"]
          c.checkProtoBy (α := Array DbChecks.TwoRoleCloudDb.secret_docs) "[two-role-pg] sec_low (level 1 < 2) sees 0 docs via canManageDoc"
            (← asUser "sec_low" "listDocsForManager") (·.size) 0
          c.checkProtoBy (α := Array DbChecks.TwoRoleCloudDb.secret_docs) "[two-role-pg] alice sees only her own doc d1 via canManageDoc"
            (← asUser "alice" "listDocsForManager") (·.map (·.id)) #["d1"]
          c.checkProtoBy (α := Array DbChecks.TwoRoleCloudDb.secret_docs) "[two-role-pg] sec_admin reads all docs via SQL-lowered db.isSecretAdmin() + db.canManageDoc()"
            (← asUser "sec_admin" "listDocsAsSecretAdmin") (·.map (·.id)) #["d1", "d2"]
          -- 6. Migration planner + drift checks for SECURITY DEFINER helpers
          let targetSnap := Migrate.DbSchemaSnap.ofDbConfig twoRoleCfg
          c.expectOk "[two-role-pg] executeMigrationPlan records ledger & is idempotent on re-plan"
            (← MigrateExec.executeMigrationPlan migUrl targetSnap [] { runtimeRole? := some "qed_app" }) fun _ => do
              c.expectOk "[two-role-pg] re-introspect after executeMigrationPlan yields 0 ops"
                (← MigrateExec.introspectPgCatalog migUrl false (some targetSnap.name)) fun liveAfter =>
                  c.checkEq "[two-role-pg] 0 pending migration ops" (Migrate.planMigration liveAfter targetSnap).ops.length 0
              -- Public EXECUTE leak is caught fail-closed by verifyDatabaseSchema and repaired by executeMigrationPlan!
              c.expectOk "[two-role-pg] simulate PUBLIC EXECUTE grant drift"
                (← PgWire.execDdl migUrl "GRANT EXECUTE ON FUNCTION \"qed_fn_isOperator\"() TO PUBLIC") fun () => do
                  c.checkErrContains "[two-role-pg] verifyDatabaseSchema catches PUBLIC EXECUTE violation"
                    (← MigrateExec.verifyDatabaseSchema appUrl false twoRoleCfg) "executable by PUBLIC"
                  c.expectOk "[two-role-pg] executeMigrationPlan repairs PUBLIC EXECUTE violation"
                    (← MigrateExec.executeMigrationPlan migUrl targetSnap [] { runtimeRole? := some "qed_app" }) fun n => do
                      c.check "[two-role-pg] repair plan ran >= 1 op" (n ≥ 1)
                      c.expectOk "[two-role-pg] verifyDatabaseSchema passes after repair"
                        (← MigrateExec.verifyDatabaseSchema appUrl false twoRoleCfg) fun () => pure ()
              -- Updating a helper body triggers syncRlsFn
              let updatedSnap : Migrate.DbSchemaSnap := { targetSnap with rlsFns := targetSnap.rlsFns.map fun f =>
                if f.name == "isOperator" then { f with bodySql := "(" ++ f.bodySql ++ ") AND TRUE" } else f }
              c.expectOk "[two-role-pg] plan detects modified RlsFnSchema body"
                (← MigrateExec.introspectPgCatalog migUrl false (some targetSnap.name)) fun liveMod => do
                  let modPlan := Migrate.planMigration liveMod updatedSnap
                  c.check "[two-role-pg] modified fn emits syncRlsFn op" (modPlan.ops.any fun | .syncRlsFn f => f.name == "isOperator" | _ => false)

              -- 7. Two-role `_qed_auth_users` existence & INSERT/DELETE privilege verification
              c.checkErrContains "[two-role-pg] verifyAuthUsersTable rejects missing _qed_auth_users" (← MigrateExec.verifyAuthUsersTable appUrl false targetSnap.name) "missing required table"
              c.expectOk "[two-role-pg] executeMigrationPlan with hasAuthUsers creates & grants _qed_auth_users"
                (← MigrateExec.executeMigrationPlan migUrl { targetSnap with hasAuthUsers := true } [] { runtimeRole? := some "qed_app" }) fun _ => do
                  c.expectOk "[two-role-pg] verifyAuthUsersTable passes after migration" (← MigrateExec.verifyAuthUsersTable appUrl false targetSnap.name) fun () => pure ()
                  c.expectOk "[two-role-pg] revoke INSERT on _qed_auth_users" (← PgWire.execDdl migUrl "REVOKE INSERT ON TABLE \"_qed_auth_users\" FROM \"qed_app\"") fun () => do
                    c.checkErrContains "[two-role-pg] verifyAuthUsersTable catches missing INSERT privilege" (← MigrateExec.verifyAuthUsersTable appUrl false targetSnap.name) "INSERT/DELETE privileges"

rollback_env qedServerMain DbChecks.BuildJobSrv
rollback_env qedServerMain DbChecks.PrincipalApi

public def run : IO Bool := do
  let c ← mkChecker "database"
  withDevApp c "QedTests.DbChecks" fun dir => do
    let authSecret := "db-test-hmac-secret-key"; let (aliceTok, bobTok) := (← signSessionToken authSecret "alice", ← signSessionToken authSecret "bob")
    let dbEnv (url : String) := #[("QED_AUTH_SECRET", some authSecret), ("QED_TEST_DB_URL", some url)]
    withTempDir "qed-db-native" fun tmpDir =>
      runTasks [
        checkLeakGate c "QedTests.DbChecks" #["DbChecks.VaultDb.config", "DbChecks.VaultDb.secrets", "DbChecks.VaultDb.ensureSchema", "DbChecks.VaultDb.ddl", "DbChecks.VaultDb.rlsDdl", "DbChecks.VaultApi.dispatchM", "DbChecks.VaultApi.createNote_handler", "DbChecks.RichTypesApi.dispatchM", "DbChecks.RichTypesApi.searchVectorOwned_handler", "DbChecks.RichTypesApi.searchVectorPublic_handler", "DbChecks.RichTypesApi.searchFts_handler", "DbChecks.RichTypesApi.findByTagAndJson_handler", "DbChecks.RichTypesApi.filterRegexAndCoalesce_handler", "DbChecks.AnalyticsApi.dispatchM", "DbChecks.AnalyticsApi.employeesWithManager_handler", "DbChecks.AnalyticsApi.ordersWithRates_handler", "DbChecks.AnalyticsApi.orgsFullJoinTargets_handler", "DbChecks.AnalyticsApi.allNamesUnion_handler", "DbChecks.AnalyticsApi.paidOrBigOrders_handler", "DbChecks.AnalyticsApi.avgOrderPrice_handler", "DbChecks.AnalyticsApi.orgStatsMulti_handler", "DbChecks.AnalyticsApi.publicOrgTotals_handler", "DbChecks.AnalyticsApi.top2OrdersPerOrg_handler", "DbChecks.AnalyticsApi.publicTopOrderPerOrg_handler", "DbChecks.AnalyticsApi.folderSubtree_handler", "DbChecks.AnalyticsApi.orgsWithOrderStats_handler", "DbChecks.AnalyticsApi.orgsWithPaidTitles_handler"],
        runMovedDbChecks c,
        withTestPgDb c "[pg-vault] provision DB" "vault" fun vaultUrl => do
          c.expectOk "[pg-vault] migrate VaultDb" (← MigrateExec.executeMigrationPlan vaultUrl (Migrate.DbSchemaSnap.ofDbConfig DbChecks.VaultDb.config)) fun _ =>
            withNativeServer c "[pg-vault] native server healthy" dir (dbEnv vaultUrl) (dev := true) (workers := 2) fun srv =>
              runVaultSuite c "pg-vault" srv vaultUrl aliceTok bobTok (testRestart := true),
        withTestPgDb c "[pg-shop] provision DB" "shop" fun shopUrl => runShopDirectSuite c "pg-shop" shopUrl,
        withTestPgDb c "[enc-db] provision DB" "enc_vault" fun encUrl => runEncryptedColumnSuite c encUrl,
        withTestPgDb c "[enc-rot] provision DB" "rot_vault" fun rotUrl => runKeyRotationAndMetaSuite c rotUrl,
        withTestPgDb c "[cross-rls] provision DB" "multi_tenant" fun mtUrl => runMultiTenantCrossTableSuite c mtUrl,
        withTestTwoRolePgDb c "[cloud-pol] provision two-role DB" "cloud_policy" fun m a => runCloudPolicySuite c m a,
        withTestPgDb c "[principal] provision DB" "principal" fun prUrl => runPrincipalSuite c prUrl,
        withTestPgDb c "[migrate] provision DB" "migrate" fun migUrl => runMigrationSuite c migUrl,
        runProdMigrationPgSuite c tmpDir,
        withTestPgDb c "[roadmap] provision DB" "roadmap" fun rmUrl => runRoadmapSuite c rmUrl,
        withTestPgDb c "[pg-claims] provision DB" "claims" fun clUrl => runClaimsPgSuite c clUrl,
        withTestPgDb c "[pg-sqlext] provision DB" "sqlext" fun seUrl => runSqlExtPgSuite c seUrl,
        withTestPgDb c "[pg-comp] provision DB" "compidx" fun ciUrl => runCompositeIdxPgSuite c ciUrl,
        withTestTwoRolePgDb c "[pg-rich] provision two-role DB" "richtypes" fun m a => runRichTypesPgSuite c m a,
        withTestTwoRolePgDb c "[pg-analytics] provision two-role DB" "analytics" fun m a => runAnalyticsPgSuite c m a,
        withTestPgDb c "[pg-pipe] provision DB" "pipeline_rtt" fun pipeUrl => runPipelineRttSuite c pipeUrl,
        runTwoRoleSecDefPgSuite c,
        runRlsGateNegativeSuite c tmpDir,
        do
          let devFallbackCfg : DbConfig := {
            name := "DevOverrideDb", endpoint := .urlEnv "QED_DEV_TEST_DB_URL", devFallback? := some (.localPostgres "fallback_dev"),
            envEndpoints? := some { prod := .urlEnv "QED_DEV_TEST_DB_URL", staging := .urlEnv "QED_DEV_TEST_DB_URL", preview := .urlEnv "QED_DEV_TEST_DB_URL", dev := .localPostgres "fallback_dev" } }
          let resFallback ← Native.resolveDbConfigCore (some "dev") false devFallbackCfg
          let resExplicit ← Native.resolveDbConfigCore (some "dev") false { devFallbackCfg with endpoint := .urlEnv "HOME" }
          c.checkAll [
            ("[db-resolve] QED_DEPLOY_ENV=dev uses dev local Postgres when primary env unset", match resFallback with | .ok tr => tr.url.startsWith "postgres://" && hasSubstr tr.url "/fallback_dev" | _ => false),
            ("[db-resolve] QED_DEPLOY_ENV=dev honors explicitly set primary env var over dev local Postgres", match resExplicit with | .error e => hasSubstr e.message "unrecognized database URL scheme" | _ => false)]]
  c.finish

end QedTests.Native.Database
