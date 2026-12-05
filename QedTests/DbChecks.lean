module
prelude
public import Qed
public import QedTests.DbChecksCore
public import QedTests.DbChecksPolicies
import QedTests.CheckHelper

@[expose] public section
open Qed

namespace DbChecks

fullstack VaultApp:
  server VaultApi
  client VaultClient
  title "Vault"

/-! ## Phase A.2: Verifiable SQL Extensions (Multi-Column OrderBy, Case-Insensitive Search,
    Distinct & Having, ForUpdate, LeftJoin & Multi-Table Joins, Batch InsertMany) -/

database SqlExtDb:
  local
  table orgs:
    id      : String primary_key immutable where 1 <= id.length <= 64
    ownerId : String immutable where 1 <= ownerId.length <= 64
    name    : String where 1 <= name.length <= 120
    policy read, write requires some(row.ownerId) == ctx.userId

  table coupons:
    id      : String primary_key immutable where 1 <= id.length <= 64
    ownerId : String immutable where 1 <= ownerId.length <= 64
    code    : String where 1 <= code.length <= 64
    pctOff  : Nat where pctOff <= 100
    policy read, write requires some(row.ownerId) == ctx.userId

  table orders:
    id       : String primary_key immutable where 1 <= id.length <= 64
    ownerId  : String immutable where 1 <= ownerId.length <= 64
    orgId    : String references orgs(id)
    couponId : String? references coupons(id)
    title    : String where 1 <= title.length <= 120
    price    : Nat
    status   : String where status in ["open", "claimed", "done"]
    policy read requires some(row.ownerId) == ctx.userId
    policy insert requires some(row.ownerId) == ctx.userId and (any o in orgs: o.id == row.orgId and some(o.ownerId) == ctx.userId)
    policy update requires some(row.ownerId) == ctx.userId
    policy delete requires some(row.ownerId) == ctx.userId

server stateless SqlExtApi:
  use db : SqlExtDb

  rpc insertOrgsBatch(rows: SqlExtDb.orgs[]) -> SqlExtDb.orgs[]!:
    requires auth(uid), all r in rows: 1 <= r.id.length <= 64 and 1 <= r.ownerId.length <= 64 and 1 <= r.name.length <= 120 and r.ownerId == uid
    return await db.orgs.insertMany(rows)?

  rpc insertCouponsOrIgnore(rows: SqlExtDb.coupons[]) -> SqlExtDb.coupons[]!:
    requires auth(uid), all r in rows: 1 <= r.id.length <= 64 and 1 <= r.ownerId.length <= 64 and 1 <= r.code.length <= 64 and r.pctOff <= 100 and r.ownerId == uid
    return await db.coupons.insertManyOrIgnore(rows, on = "id")?

  rpc insertOrdersGuarded(rows: SqlExtDb.orders[]) -> SqlExtDb.orders[]!:
    requires auth(uid), all r in rows: 1 <= r.id.length <= 64 and 1 <= r.ownerId.length <= 64 and 1 <= r.title.length <= 120 and r.status in ["open", "claimed", "done"] and r.ownerId == uid
    return await db.orders.where(r => any o in orgs: o.id == r.orgId and o.ownerId == uid).insertMany(rows)?

  rpc insertOrdersGuardedOrIgnore(rows: SqlExtDb.orders[]) -> SqlExtDb.orders[]!:
    requires auth(uid), all r in rows: 1 <= r.id.length <= 64 and 1 <= r.ownerId.length <= 64 and 1 <= r.title.length <= 120 and r.status in ["open", "claimed", "done"] and r.ownerId == uid
    return await db.orders.where(r => any o in orgs: o.id == r.orgId and o.ownerId == uid).insertManyOrIgnore(rows, on = "id")?

  read_only rpc listMultiOrder() -> SqlExtDb.orders[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).orderBy(["-price", "title"]).select()?

  read_only rpc searchLowerEq(q: String) -> SqlExtDb.orders[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid and r.title.toLower() == q.toLower()).orderBy("id").select()?

  read_only rpc searchUpperContains(q: String) -> SqlExtDb.orders[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid and r.title.toUpper().contains(q.toUpper())).orderBy("id").select()?

  read_only rpc searchIlike(pat: String) -> SqlExtDb.orders[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid and r.title.ilike(pat)).orderBy("id").select()?

  read_only rpc distinctOrgs() -> String[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).columns("orgId").distinct().orderBy("orgId").select()?

  read_only rpc countDistinctOrgStatus() -> Nat!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).columns(["orgId", "status"]).distinct().count()?

  read_only rpc countDistinctCoupons() -> Nat!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).columns("couponId").distinct().count()?

  read_only rpc activeOrgsHavingCount(minN: Nat) -> (String, Nat)[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).groupBy("orgId").having(g => g.count >= minN).orderBy(["-count", "orgId"]).count()?

  read_only rpc topOrgsHavingSum(minSum: Nat) -> (String, Nat)[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).groupBy("orgId").having(g => g.sum >= minSum and g.orgId != "").orderBy(["-sum", "orgId"]).sum("price")?

  read_only rpc ordersLeftJoinCoupons() -> (SqlExtDb.orders, SqlExtDb.coupons?)[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).leftJoin(coupons, c => c.ownerId == uid).orderBy("id").select()?

  read_only rpc ordersThreeTableJoin() -> (SqlExtDb.orders, SqlExtDb.orgs, SqlExtDb.coupons?)[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).join(orgs, o => o.ownerId == uid).leftJoin(coupons, c => c.ownerId == uid, from = "orders").orderBy("id").select()?

  read_only rpc topOrderThreeTable() -> (SqlExtDb.orders, SqlExtDb.orgs, SqlExtDb.coupons?)?!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).join(orgs, o => o.ownerId == uid).leftJoin(coupons, c => c.ownerId == uid, from = "orders").orderBy(["-price", "id"]).findOne()?

  rpc claimNextOpenOrder() -> SqlExtDb.orders?!:
    requires auth(uid)
    db.transaction:
      let next? = await db.orders.where(r => r.ownerId == uid and r.status == "open").orderBy("id").forUpdate(skipLocked = true).findOne()?
      if let some(ord) = next?:
        return await db.orders.where(r => r.ownerId == uid and r.id == ord.id).updateOne({ status = "claimed" })?
      return none

  rpc lockOrderNowait(orderId: String) -> SqlExtDb.orders?!:
    requires auth(uid)
    db.transaction:
      return await db.orders.where(r => r.ownerId == uid and r.id == orderId).forUpdate(nowait = true).findOne()?

  example sqlExtInMemEval:
    with user = "alice"
    with db db.orgs = [{ id = "org1", ownerId = "alice", name = "Acme" }, { id = "org2", ownerId = "alice", name = "Beta" }]
    with db db.coupons = [{ id = "c1", ownerId = "alice", code = "SAVE10", pctOff = 10 }]
    with db db.orders = [
      { id = "o1", ownerId = "alice", orgId = "org1", couponId = some("c1"), title = "Alpha Book", price = 200, status = "open" },
      { id = "o2", ownerId = "alice", orgId = "org1", couponId = none, title = "Zeta Book", price = 200, status = "open" },
      { id = "o3", ownerId = "alice", orgId = "org2", couponId = none, title = "beta guide", price = 100, status = "done" }
    ]
    call listMultiOrder()
    expect ok([
      { id = "o1", ownerId = "alice", orgId = "org1", couponId = some("c1"), title = "Alpha Book", price = 200, status = "open" },
      { id = "o2", ownerId = "alice", orgId = "org1", couponId = none, title = "Zeta Book", price = 200, status = "open" },
      { id = "o3", ownerId = "alice", orgId = "org2", couponId = none, title = "beta guide", price = 100, status = "done" }
    ])
    call searchIlike("%BETA%")
    expect ok([{ id = "o3", ownerId = "alice", orgId = "org2", couponId = none, title = "beta guide", price = 100, status = "done" }])
    call distinctOrgs()
    expect ok(["org1", "org2"])
    call countDistinctOrgStatus()
    expect ok(2)
    call countDistinctCoupons()
    expect ok(1)
    call activeOrgsHavingCount(2)
    expect ok([("org1", 2)])
    call topOrgsHavingSum(300)
    expect ok([("org1", 400)])
    call claimNextOpenOrder()
    expect ok(some({ id = "o1", ownerId = "alice", orgId = "org1", couponId = some("c1"), title = "Alpha Book", price = 200, status = "claimed" }))

-- Phase A.2 compile-time negative tests
bad_db_auth "can only be used inside a `db.transaction:` block" SqlExtDb badForUpdateOutsideTx() -> SqlExtDb.orders?! :
  return await db.orders.where(r => r.ownerId == uid).forUpdate().findOne()?
bad_db_auth "cannot be combined with `.distinct()`" SqlExtDb badDistinctForUpdate() -> SqlExtDb.orders[]! :
  db.transaction:
    return await db.orders.where(r => r.ownerId == uid).distinct().forUpdate().select()?
bad_db_auth "requires `.columns(...)` to specify the distinct column(s)" SqlExtDb badDistinctCountNoCols() -> Nat! :
  return await db.orders.where(r => r.ownerId == uid).distinct().count()?
bad_db_auth "omitted policies default to deny" DefaultDenyDb badDistinctCountUnderCountPolicy() -> Nat! :
  return await db.narrow.where(r => r.ownerId == uid).columns("ownerId").distinct().count()?
bad_db_auth "cannot reference `g.price`" SqlExtDb badHavingUngroupedCol() -> (String, Nat)[]! :
  return await db.orders.where(r => r.ownerId == uid).groupBy("orgId").having(g => g.price >= 10).count()?
bad_db_auth "read policy `SqlExtDb.coupons.read` (joined table)" SqlExtDb badLeftJoinUnauthRight() -> (SqlExtDb.orders, SqlExtDb.coupons?)[]! :
  return await db.orders.where(r => r.ownerId == uid).leftJoin(coupons).select()?
bad_db_auth "table constraint `SqlExtDb.orgs.RowInv` failed" SqlExtDb badInsertManyUnprovedInv(rows: SqlExtDb.orgs[]) -> SqlExtDb.orgs[]! :
  return await db.orgs.insertMany(rows)?
bad_db_auth "insert policy `SqlExtDb.orgs.insert` failed" SqlExtDb badInsertManyUnprovedPolicy(rows: SqlExtDb.orgs[]) -> SqlExtDb.orgs[]! || all r in rows: 1 <= r.id.length <= 64 and 1 <= r.ownerId.length <= 64 and 1 <= r.name.length <= 120 :
  return await db.orgs.insertMany(rows)?

/-! ## Phase 1: Composite Primary Keys & Rich Indexes (Unique, Partial, Expression, Search) -/

database CompositeIdxDb:
  url secret("QED_TEST_DB_URL")

  table memberships:
    orgId     : String immutable where 1 <= orgId.length <= 64
    userId    : String immutable where 1 <= userId.length <= 64
    ownerId   : String immutable
    email     : String where 1 <= email.length <= 120
    slug      : String where 1 <= slug.length <= 64
    role      : String where role in ["owner", "admin", "member"]
    deletedAt : String?

    primary_key (orgId, userId)
    unique (orgId, slug)
    unique (orgId, email.toLower()) where deletedAt == none
    index (orgId, role) where deletedAt == none
    index (email.toLower())

    policy read, write requires some(row.ownerId) == ctx.userId

  table articles:
    id      : String primary_key immutable where 1 <= id.length <= 64
    ownerId : String immutable where 1 <= ownerId.length <= 64
    title   : String where 1 <= title.length <= 200
    body    : String where 1 <= body.length <= 4000

    index (title, body) search
    index (title) search(simple)

    policy read, write requires some(row.ownerId) == ctx.userId

-- Heavy multi-step composite-key `cbv` stress test (~53k Expr objs in `example_compositeKeyInMemEval`).
set_option linter.qedProofSize false in
server stateless CompositeIdxApi:
  use db : CompositeIdxDb

  rpc upsertMember(orgId: String, userId: String, email: String, slug: String, role: String) -> CompositeIdxDb.memberships!:
    requires auth(uid), 1 <= orgId.length <= 64, 1 <= userId.length <= 64, 1 <= email.length <= 120, 1 <= slug.length <= 64, role in ["owner", "admin", "member"]
    return await db.memberships.where(r => r.ownerId == uid).upsert(
      orgId = orgId, userId = userId, ownerId = uid, email = email, slug = slug, role = role, deletedAt = none)?

  rpc insertMemberOrIgnoreSlug(orgId: String, userId: String, email: String, slug: String, role: String) -> CompositeIdxDb.memberships?!:
    requires auth(uid), 1 <= orgId.length <= 64, 1 <= userId.length <= 64, 1 <= email.length <= 120, 1 <= slug.length <= 64, role in ["owner", "admin", "member"]
    return await db.memberships.insertOrIgnore(
      on = ["orgId", "slug"], orgId = orgId, userId = userId, ownerId = uid, email = email, slug = slug, role = role, deletedAt = none)?

  rpc insertMembersBatchOrIgnore(rows: CompositeIdxDb.memberships[]) -> CompositeIdxDb.memberships[]!:
    requires auth(uid), all r in rows: 1 <= r.orgId.length <= 64 and 1 <= r.userId.length <= 64 and 1 <= r.ownerId.length <= 64 and 1 <= r.email.length <= 120 and 1 <= r.slug.length <= 64 and r.role in ["owner", "admin", "member"] and r.ownerId == uid
    return await db.memberships.insertManyOrIgnore(rows, on = ["orgId", "userId"])?

  rpc softDeleteMember(orgId: String, userId: String, ts: String) -> CompositeIdxDb.memberships?!:
    requires auth(uid)
    return await db.memberships.where(r => r.ownerId == uid and r.orgId == orgId and r.userId == userId).updateOne({ deletedAt = some(ts) })?

  read_only rpc listActiveMembers(orgId: String) -> CompositeIdxDb.memberships[]!:
    requires auth(uid)
    return await db.memberships.where(r => r.ownerId == uid and r.orgId == orgId and r.deletedAt == none).orderBy("userId").select()?

  example compositeKeyInMemEval:
    with user = "alice"
    call upsertMember("org1", "u1", "alice@ex.com", "alice", "owner")
    expect ok({ orgId = "org1", userId = "u1", ownerId = "alice", email = "alice@ex.com", slug = "alice", role = "owner", deletedAt = none })
    call upsertMember("org1", "u2", "bob@ex.com", "bob", "member")
    expect ok({ orgId = "org1", userId = "u2", ownerId = "alice", email = "bob@ex.com", slug = "bob", role = "member", deletedAt = none })
    call upsertMember("org1", "u1", "alice@ex.com", "alice", "admin")
    expect ok({ orgId = "org1", userId = "u1", ownerId = "alice", email = "alice@ex.com", slug = "alice", role = "admin", deletedAt = none })
    call insertMemberOrIgnoreSlug("org1", "u3", "carol@ex.com", "alice", "member")
    expect ok(none)
    call listActiveMembers("org1")
    expect ok([
      { orgId = "org1", userId = "u1", ownerId = "alice", email = "alice@ex.com", slug = "alice", role = "admin", deletedAt = none },
      { orgId = "org1", userId = "u2", ownerId = "alice", email = "bob@ex.com", slug = "bob", role = "member", deletedAt = none }
    ])

bad_db_auth "must match `primary_key` or a `unique` constraint" CompositeIdxDb badPartialPkUpsert() -> CompositeIdxDb.memberships! :
  return await db.memberships.where(r => r.ownerId == uid).upsert(on = "orgId", orgId = "o1", userId = "u1", ownerId = uid, email = "a@b.c", slug = "a", role = "owner", deletedAt = none)?

bad_db_tbl "cannot combine column-level `primary_key` with table-level `primary_key (...)`" BadCompositePkMix t : a : String primary_key || b : String || primary_key (a, b)
bad_db_tbl "nullable column `t.b` cannot be part of `primary_key (...)`" BadNullablePk t : a : String || b : String? || primary_key (a, b)
bad_db_tbl "cannot index encrypted column `t.secretEmail`" BadEncExprIdx t : id : String primary_key || secretEmail : encrypted(String, key = secret("K")) || index (secretEmail.toLower())
bad_db_tbl "`search` index column `t.n` must be a text (`String`) column" BadSearchIdxNonText t : id : String primary_key || n : Nat || index (n) search

/-! ## Phase 2: Native PostgreSQL Types (`Timestamp`, `Uuid`, `Float`, `Json`, `T[]`, `Vector(N)`), FTS, Trigrams & `.withScore` -/

database RichTypesDb:
  url secret("QED_TEST_DB_URL")
  migration_url local

  table docs:
    id          : Uuid primary_key immutable
    ownerId     : String immutable where 1 <= ownerId.length <= 64
    title       : String where 1 <= title.length <= 200
    body        : String where 1 <= body.length <= 4000
    tags        : String[]
    scores      : Int[]
    rating      : Float
    secretScore : Float
    props       : Json
    embedding   : Vector(3)
    createdAt   : Timestamp
    deletedAt   : Timestamp?

    index (props) gin
    index (tags) gin
    index (title, body) search
    index (title) trgm
    index (embedding) hnsw(cosine)

    policy read requires some(row.ownerId) == ctx.userId
    policy read(id, title, rating, embedding) requires ctx.userId != none
    policy write requires some(row.ownerId) == ctx.userId

server stateless RichTypesApi:
  use db : RichTypesDb

  rpc createDoc(title: String, body: String, tags: String[], scores: Int[], rating: Float, secretScore: Float, props: Json, embedding: Vector(3), useV7: Bool) -> RichTypesDb.docs!:
    requires auth(uid), 1 <= uid.length <= 64, 1 <= title.length <= 200, 1 <= body.length <= 4000
    let docId = Uuid.v7() if useV7 else Uuid.v4()
    let now = Timestamp.now()
    return await db.docs.insert(
      id = docId, ownerId = uid, title = title, body = body, tags = tags, scores = scores,
      rating = rating, secretScore = secretScore, props = props, embedding = embedding,
      createdAt = now, deletedAt = none)?

  rpc markDeleted(docId: Uuid) -> RichTypesDb.docs?!:
    requires auth(uid)
    let now = Timestamp.now()
    return await db.docs.where(r => r.ownerId == uid and r.id == docId).updateOne({ deletedAt = some(now) })?

  read_only rpc findByTagAndJson(tag: String, reqTags: String[], anyTags: String[], minTagCount: Int, kind: String, subProps: Json) -> RichTypesDb.docs[]!:
    requires auth(uid)
    return await db.docs
      .where(r => r.ownerId == uid and tag in r.tags and r.tags.containsAll(reqTags) and r.tags.overlaps(anyTags) and r.tags.size >= minTagCount and r.props.getText("kind") == some(kind) and r.props.hasKey("kind") and r.props.contains(subProps))
      .orderBy("title")
      .select()?

  read_only rpc searchFts(q: String) -> (RichTypesDb.docs, Float)[]!:
    requires auth(uid)
    return await db.docs
      .where(r => r.ownerId == uid and r.search(["title", "body"], q))
      .orderBy(r => -r.searchRank(["title", "body"], q))
      .withScore(r => r.searchRank(["title", "body"], q))
      .select()?

  read_only rpc searchFuzzy(q: String) -> (RichTypesDb.docs, Float)[]!:
    requires auth(uid)
    return await db.docs
      .where(r => r.ownerId == uid and r.title.similar(q) > 0.2)
      .orderBy(r => -r.title.similar(q))
      .withScore(r => r.title.similar(q))
      .select()?

  read_only rpc searchVectorOwned(qVec: Vector(3), topK: Nat) -> (RichTypesDb.docs, Float)[]!:
    requires auth(uid)
    return await db.docs
      .where(r => r.ownerId == uid)
      .orderBy(r => r.embedding.cosineDistance(qVec))
      .withScore(r => r.embedding.cosineDistance(qVec))
      .limit(topK)
      .select()?

  read_only rpc searchVectorPublic(qVec: Vector(3), topK: Nat) -> (Uuid, String, Float)[]!:
    requires auth
    return await db.docs
      .columns(["id", "title"])
      .orderBy(r => r.embedding.l2Distance(qVec))
      .withScore(r => r.embedding.l2Distance(qVec))
      .limit(topK)
      .select()?

  read_only rpc searchVectorIp(qVec: Vector(3)) -> RichTypesDb.docs[]!:
    requires auth(uid)
    return await db.docs
      .where(r => r.ownerId == uid)
      .orderBy(r => r.embedding.innerProduct(qVec))
      .select()?

  read_only rpc listOrderedNullsLast() -> RichTypesDb.docs[]!:
    requires auth(uid)
    return await db.docs
      .where(r => r.ownerId == uid)
      .orderBy(["deletedAt nulls_last", "title"])
      .select()?

  read_only rpc filterRegexAndCoalesce(pat: String) -> RichTypesDb.docs[]!:
    requires auth(uid)
    return await db.docs
      .where(r => r.ownerId == uid and r.title.imatches(pat) and (r.props.getText("alias") ?? r.title) != "")
      .orderBy("title")
      .select()?

-- Phase 2 compile-time negative tests
bad_db_tbl "`hnsw` index column `t.title` must be a `Vector(N)` column" BadHnswNonVec t : id : String primary_key || title : String || index (title) hnsw(cosine)
bad_db_tbl "`trgm` index column `t.n` must be a text (`String`) column" BadTrgmNonText t : id : String primary_key || n : Nat || index (n) trgm
bad_db_auth "Application type mismatch" RichTypesDb badVectorDimMismatch(q: Vector(2)) -> RichTypesDb.docs[]! :
  return await db.docs.where(r => r.ownerId == uid).orderBy(r => r.embedding.cosineDistance(q)).select()?
bad_db_auth "read policy `RichTypesDb.docs.read` failed" RichTypesDb badColPolOrderByLeak() -> (Uuid, String)[]! :
  return await db.docs.columns(["id", "title"]).orderBy(r => r.secretScore).select()?
bad_db_auth "read policy `RichTypesDb.docs.read` failed" RichTypesDb badColPolScoreLeak() -> (Uuid, String, Float)[]! :
  return await db.docs.columns(["id", "title"]).withScore(r => r.secretScore).select()?

/-! ## Phase 3: Analytics, Non-FK/Self/Full Joins, Set Ops, Multi-Agg, Windows, Recursive & Non-Recursive CTEs -/

database AnalyticsDb:
  url secret("QED_TEST_DB_URL")
  migration_url local

  table orgs:
    id      : String primary_key immutable where 1 <= id.length <= 64
    ownerId : String immutable where 1 <= ownerId.length <= 64
    name    : String where 1 <= name.length <= 120
    policy read, write requires some(row.ownerId) == ctx.userId

  table employees:
    id        : String primary_key immutable where 1 <= id.length <= 64
    ownerId   : String immutable where 1 <= ownerId.length <= 64
    managerId : String?
    name      : String where 1 <= name.length <= 120
    policy read, write requires some(row.ownerId) == ctx.userId

  table rates:
    code    : String primary_key immutable where 1 <= code.length <= 16
    ownerId : String immutable where 1 <= ownerId.length <= 64
    usdMult : Float
    policy read, write requires some(row.ownerId) == ctx.userId

  table orders:
    id         : String primary_key immutable where 1 <= id.length <= 64
    ownerId    : String immutable where 1 <= ownerId.length <= 64
    orgId      : String where 1 <= orgId.length <= 64
    currency   : String where 1 <= currency.length <= 16
    title      : String where 1 <= title.length <= 120
    price      : Nat
    secretCost : Nat
    status     : String where status in ["paid", "pending", "refunded"]
    policy read requires some(row.ownerId) == ctx.userId
    policy read(id, orgId, title, price, status) requires ctx.userId != none
    policy write requires some(row.ownerId) == ctx.userId

  table targets:
    id      : String primary_key immutable where 1 <= id.length <= 64
    ownerId : String immutable where 1 <= ownerId.length <= 64
    orgId   : String where 1 <= orgId.length <= 64
    goal    : Nat
    policy read, write requires some(row.ownerId) == ctx.userId

  table folders:
    id       : String primary_key immutable where 1 <= id.length <= 64
    ownerId  : String immutable where 1 <= ownerId.length <= 64
    parentId : String?
    name     : String where 1 <= name.length <= 120
    policy read, write requires some(row.ownerId) == ctx.userId

server stateless AnalyticsApi:
  use db : AnalyticsDb

  rpc seedOrgs(rows: AnalyticsDb.orgs[]) -> AnalyticsDb.orgs[]!:
    requires auth(uid), all r in rows: 1 <= r.id.length <= 64 and 1 <= r.ownerId.length <= 64 and 1 <= r.name.length <= 120 and r.ownerId == uid
    return await db.orgs.insertMany(rows)?

  rpc seedEmployees(rows: AnalyticsDb.employees[]) -> AnalyticsDb.employees[]!:
    requires auth(uid), all r in rows: 1 <= r.id.length <= 64 and 1 <= r.ownerId.length <= 64 and 1 <= r.name.length <= 120 and r.ownerId == uid
    return await db.employees.insertMany(rows)?

  rpc seedRates(rows: AnalyticsDb.rates[]) -> AnalyticsDb.rates[]!:
    requires auth(uid), all r in rows: 1 <= r.code.length <= 16 and 1 <= r.ownerId.length <= 64 and r.ownerId == uid
    return await db.rates.insertMany(rows)?

  rpc seedOrders(rows: AnalyticsDb.orders[]) -> AnalyticsDb.orders[]!:
    requires auth(uid), all r in rows: 1 <= r.id.length <= 64 and 1 <= r.ownerId.length <= 64 and 1 <= r.orgId.length <= 64 and 1 <= r.currency.length <= 16 and 1 <= r.title.length <= 120 and r.status in ["paid", "pending", "refunded"] and r.ownerId == uid
    return await db.orders.insertMany(rows)?

  rpc seedTargets(rows: AnalyticsDb.targets[]) -> AnalyticsDb.targets[]!:
    requires auth(uid), all r in rows: 1 <= r.id.length <= 64 and 1 <= r.ownerId.length <= 64 and 1 <= r.orgId.length <= 64 and r.ownerId == uid
    return await db.targets.insertMany(rows)?

  rpc seedFolders(rows: AnalyticsDb.folders[]) -> AnalyticsDb.folders[]!:
    requires auth(uid), all r in rows: 1 <= r.id.length <= 64 and 1 <= r.ownerId.length <= 64 and 1 <= r.name.length <= 120 and r.ownerId == uid
    return await db.folders.insertMany(rows)?

  -- 3A: Self-join + explicit aliases + non-FK `on` + joined `orderBy` with `nulls_last`
  read_only rpc employeesWithManager() -> (AnalyticsDb.employees, AnalyticsDb.employees?)[]!:
    requires auth(uid)
    return await db.employees.as("emp").where(r => r.ownerId == uid)
      .leftJoin(employees, as = "mgr", p => p.ownerId == uid, on = (e, m) => e.managerId == some(m.id))
      .orderBy(["mgr.name nulls_last", "emp.name"])
      .select()?

  -- 3A: Non-FK inner join + joined `orderBy`
  read_only rpc ordersWithRates() -> (AnalyticsDb.orders, AnalyticsDb.rates)[]!:
    requires auth(uid)
    return await db.orders.where(o => o.ownerId == uid)
      .join(rates, r => r.ownerId == uid, on = (o, r) => o.currency == r.code)
      .orderBy(["rates.code", "-orders.price"])
      .select()?

  -- 3A: FULL OUTER JOIN under RLS (preserves unmatched left AND unmatched right rows)
  read_only rpc orgsFullJoinTargets() -> (AnalyticsDb.orgs?, AnalyticsDb.targets?)[]!:
    requires auth(uid)
    return await db.orgs.where(o => o.ownerId == uid)
      .fullJoin(targets, t => t.ownerId == uid, on = (o, t) => o.id == t.orgId)
      .orderBy(["orgs.id nulls_last", "targets.id nulls_last"])
      .select()?

  -- 3A: Set operations (union, unionAll, intersect, except, full-row union)
  read_only rpc allNamesUnion() -> String[]!:
    requires auth(uid)
    return await db.orgs.where(o => o.ownerId == uid).columns("name")
      .union(db.employees.where(e => e.ownerId == uid).columns("name"))
      .orderBy("name")
      .select()?

  read_only rpc allNamesUnionAll() -> String[]!:
    requires auth(uid)
    return await db.orgs.where(o => o.ownerId == uid).columns("name")
      .unionAll(db.employees.where(e => e.ownerId == uid).columns("name"))
      .orderBy("name")
      .select()?

  read_only rpc sharedNamesIntersect() -> String[]!:
    requires auth(uid)
    return await db.orgs.where(o => o.ownerId == uid).columns("name")
      .intersect(db.employees.where(e => e.ownerId == uid).columns("name"))
      .orderBy("name")
      .select()?

  read_only rpc orgOnlyNamesExcept() -> String[]!:
    requires auth(uid)
    return await db.orgs.where(o => o.ownerId == uid).columns("name")
      .except(db.employees.where(e => e.ownerId == uid).columns("name"))
      .orderBy("name")
      .select()?

  read_only rpc paidOrBigOrders(minPrice: Nat) -> AnalyticsDb.orders[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid and r.status == "paid")
      .union(db.orders.where(r => r.ownerId == uid and r.price >= minPrice))
      .orderBy("id")
      .select()?

  -- 3B: Standalone avg / arrayAgg / stringAgg
  read_only rpc avgOrderPrice() -> Float?!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).avg("price")?

  read_only rpc allOrderTitlesArr() -> String[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).arrayAgg("title")?

  read_only rpc allOrderTitlesCsv() -> String?!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid).stringAgg("title", ", ")?

  -- 3B: Multi-aggregate groupBy + conditional aggregates + having + lambda orderBy
  read_only rpc orgStatsMulti(minCount: Nat) -> (String, Nat, Nat, Float?, Nat, Nat, String[], String?)[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid)
      .groupBy("orgId")
      .having(g => g.count() >= minCount and g.sum("price") > 0)
      .orderBy(g => (-g.sum("price"), g.orgId))
      .aggregate(g => (
        g.count(),
        g.sum("price"),
        g.avg("price"),
        g.countWhere(r => r.status == "paid"),
        g.sumWhere("price", r => r.status == "paid"),
        g.arrayAgg("title"),
        g.stringAgg("title", "|")
      ))?

  -- 3B: Multi-aggregate under ColReadPolicy (cross-owner safe projection)
  read_only rpc publicOrgTotals() -> (String, Nat, Nat)[]!:
    requires auth
    return await db.orders
      .groupBy("orgId")
      .orderBy(g => (-g.sum("price"), g.orgId))
      .aggregate(g => (g.count(), g.sum("price")))?

  -- 3B: Window functions + .qualify(...) on full rows
  read_only rpc top2OrdersPerOrg() -> (AnalyticsDb.orders, Nat, Nat, Nat, Nat, Nat?, Nat?)[]!:
    requires auth(uid)
    return await db.orders.where(r => r.ownerId == uid)
      .window(w => (
        w.rowNumber(partitionBy = "orgId", orderBy = ["-price", "id"]),
        w.rank(partitionBy = "orgId", orderBy = "-price"),
        w.denseRank(partitionBy = "orgId", orderBy = "-price"),
        w.sum("price", partitionBy = "orgId", orderBy = "id"),
        w.lag("price", offset = 1, partitionBy = "orgId", orderBy = "id"),
        w.lead("price", partitionBy = "orgId", orderBy = "id")
      ))
      .qualify((r, rn, rk, drk, runSum, prev, nxt) => rn <= 2)
      .orderBy(["orgId", "-price", "id"])
      .select()?

  -- 3B: Window functions + .columns(...) under ColReadPolicy
  read_only rpc publicTopOrderPerOrg() -> (String, String, Nat, Nat)[]!:
    requires auth
    return await db.orders
      .columns(["orgId", "id", "price"])
      .window(w => w.rowNumber(partitionBy = "orgId", orderBy = ["-price", "id"]))
      .qualify((r, rn) => rn == 1)
      .orderBy("orgId")
      .select()?

  -- 3C: Verified Recursive CTE (tree + cycle safety + RLS step proof)
  read_only rpc folderSubtree(rootId: String) -> AnalyticsDb.folders[]!:
    requires auth(uid)
    return await db.folders.where(r => r.ownerId == uid and r.id == rootId)
      .recurse(on = (cur, next) => next.parentId == some(cur.id), where = next => next.ownerId == uid, maxDepth = 16)
      .orderBy("id")
      .select()?

  -- 3C: Non-recursive grouped CTE leftJoin
  read_only rpc orgsWithOrderStats() -> (AnalyticsDb.orgs, (String, Nat, Nat)?)[]!:
    requires auth(uid)
    return await db.orgs.where(o => o.ownerId == uid)
      .leftJoin(
        db.orders.where(r => r.ownerId == uid).groupBy("orgId").aggregate(g => (g.count(), g.sum("price"))),
        as = "stats",
        on = (o, s) => o.id == s.orgId
      )
      .orderBy("id")
      .select()?

  -- 3C: Non-recursive filtered/projected CTE inner join
  read_only rpc orgsWithPaidTitles() -> (AnalyticsDb.orgs, (String, String))[]!:
    requires auth(uid)
    return await db.orgs.where(o => o.ownerId == uid)
      .join(
        db.orders.where(r => r.ownerId == uid and r.status == "paid").columns(["orgId", "title"]),
        as = "paid",
        on = (o, p) => o.id == p.orgId
      )
      .orderBy(["orgs.id", "paid.title"])
      .select()?

-- Phase 3 compile-time negative tests
bad_db_auth "recursive read policy `AnalyticsDb.folders.read` failed" AnalyticsDb badRecurseUnauthStep(rootId: String) -> AnalyticsDb.folders[]! :
  return await db.folders.where(r => r.ownerId == uid and r.id == rootId).recurse(on = (cur, next) => next.parentId == some(cur.id)).select()?
bad_db_auth "read policy `AnalyticsDb.employees.read` failed" AnalyticsDb badUnionUnauthArm() -> String[]! :
  return await db.orgs.where(o => o.ownerId == uid).columns("name").union(db.employees.columns("name")).select()?
bad_db_auth "read policy `AnalyticsDb.orders.read` failed" AnalyticsDb badCteUnauthSubquery() -> (AnalyticsDb.orgs, (String, Nat)?)[]! :
  return await db.orgs.where(o => o.ownerId == uid).leftJoin(db.orders.groupBy("orgId").aggregate(g => g.sum("secretCost")), as = "s", on = (o, s) => o.id == s.orgId).select()?
bad_db_auth "read policy `AnalyticsDb.orders.read` failed" AnalyticsDb badWindowColPolLeak() -> (String, Nat)[]! :
  return await db.orders.columns("id").window(w => w.sum("secretCost", partitionBy = "orgId")).select()?
bad_db_auth "must also be listed in `.columns(...)`" AnalyticsDb badQualifyColLeak() -> (String, Nat)[]! :
  return await db.orders.columns("id").window(w => w.rowNumber(partitionBy = "orgId")).qualify((r, rn) => r.secretCost > 0).select()?
bad_db_auth "read policy `AnalyticsDb.orders.read` failed" AnalyticsDb badMultiAggHavingLeak() -> (String, Nat)[]! :
  return await db.orders.groupBy("orgId").having(g => g.sum("secretCost") > 0).aggregate(g => g.count())?

/-! ## Transaction Isolation Guardrails (`db.transaction:` / `tx: db.Tx`) -/

external TxGuardExt:
  base "https://tx-guard.example.com"
  post "/charge/{id}" charge(id: String) -> String

service TxGuardSvc:
  use db : ShopDb
  read_only fn localStamp(x: String) -> (String, Nat):
    return (Crypto.sha256Hex(x), Time.nowMs())
  fn insertAuthorInTx(tx: db.Tx, aid: String, aname: String) -> ShopDb.authors!:
    requires auth, 1 <= aid.length <= 64, 1 <= aname.length <= 120
    return await tx.authors.insert(id = aid, name = aname)?
  fn chargeExternal(id: String) -> String!:
    return await TxGuardExt.charge(id)?
  fn queryOutsideTx(aid: String) -> ShopDb.authors?!:
    return await db.authors.where(r => r.id == aid).findOne()?

server TxSafetyApi:
  use db : ShopDb
  use svc : TxGuardSvc
  state txCount : Nat = 0
  invariant txCountNonNeg: txCount >= 0
  channel updates() -> String:
    on_join: pass

  rpc createCleanTx(aid: String, aname: String) -> (String, String)!:
    requires auth, 1 <= aid.length <= 64, 1 <= aname.length <= 120
    let (dig, _now) = svc.localStamp(aname)
    db.transaction as tx:
      let _u = Uuid.v7()
      let _ts = Timestamp.now()
      let _ = svc.localStamp(aname)
      let _a = await svc.insertAuthorInTx(tx, aid, aname)?
      atomic: txCount += 1
    updates.emit(f"created:{aid}")
    setCookie("last_author", aid)
    return (aid, dig)

  example cleanTxCommitsWithLocalOps:
    with user = "alice"
    with now = 1700000000000
    call createCleanTx("a1", "Ada")
    expect ok
    expect state.txCount == 1
    expect cookies.size == 1

  rpc createAndBumpAfterTx(aid: String, aname: String) -> Nat!:
    requires auth, 1 <= aid.length <= 64, 1 <= aname.length <= 120
    db.transaction as tx:
      let _a = await svc.insertAuthorInTx(tx, aid, aname)?
    txCount += 1
    return txCount

  rpc readStateInTx(aid: String, aname: String) -> Nat!:
    requires auth, 1 <= aid.length <= 64, 1 <= aname.length <= 120
    db.transaction as tx:
      let snap = txCount
      let _a = await svc.insertAuthorInTx(tx, aid, aname)?
      return snap

  example autoBumpAfterTxCommits:
    with user = "alice"
    call createAndBumpAfterTx("a2", "Grace")
    expect ok(1)
    expect state.txCount == 1

  example autoReadStateInTxWorks:
    with user = "alice"
    with state = { txCount = 7 }
    call readStateInTx("a3", "Alan")
    expect ok(7)

expect_err "cannot implicitly mutate server state `txCount` inside `db.transaction:` in `badTxMut`:\n  in-memory server `state` commits immediately and will NOT roll back if `db.transaction:` rolls back or fails to commit." in
server BadTxBareStateMut:
  use db : ShopDb
  state txCount : Nat = 0
  rpc badTxMut(aid: String, aname: String) -> Unit!:
    requires auth, 1 <= aid.length <= 64, 1 <= aname.length <= 120
    db.transaction:
      let _a = await db.authors.insert(id = aid, name = aname)?
      txCount += 1
      return ()

expect_err "cannot implicitly access server state across `db.transaction:` in `badTxSplit`:\n  • state `txCount` is accessed inside `db.transaction:`\n  • state `txCount` is also accessed after it" in
server BadTxStateSplitAcrossTx:
  use db : ShopDb
  state txCount : Nat = 0
  rpc badTxSplit(aid: String, aname: String) -> Nat!:
    requires auth, 1 <= aid.length <= 64, 1 <= aname.length <= 120
    db.transaction:
      let _snap = txCount
      let _a = await db.authors.insert(id = aid, name = aname)?
    txCount += 1
    return txCount

bad_srv "cannot call external HTTP service `TxGuardExt.charge` inside `db.transaction:`" BadTxExtHttp :
  use db : ShopDb || rpc f(id: String) -> String!: db.transaction: return await TxGuardExt.charge(id)?

bad_srv "cannot perform outbound HTTP call `Qed.Server.Webhook.postJson` inside `db.transaction:`" BadTxWebhook :
  use db : ShopDb || rpc f(u: WebhookUrl) -> Json!: db.transaction: return await Qed.Server.Webhook.postJson(u, Json.null)?

bad_srv "cannot perform outbound HTTP call `Http.getOidcString` inside `db.transaction:`" BadTxOidcHttp :
  use db : ShopDb || rpc f(u: WebhookUrl) -> String!: db.transaction: return await Http.getOidcString(u)?

bad_srv "cannot sleep (`Time.sleep`) inside `db.transaction:`" BadTxSleep :
  use db : ShopDb || rpc f() -> Unit!: db.transaction: await Time.sleep(10ms); return ()

bad_srv "cannot spawn subprocess `Proc.execOk` inside `db.transaction:`" BadTxProc :
  use db : ShopDb || rpc f() -> String!: db.transaction: return await Proc.execOk("echo", ["hi"])?

bad_srv "cannot spawn subprocess `Proc.spawn` inside `db.transaction:`" BadTxProcSpawn :
  use db : ShopDb || rpc f() -> ProcHandle!: db.transaction: return await Proc.spawn("echo", ["hi"])?

bad_srv "cannot perform filesystem I/O `Fs.readText` inside `db.transaction:`" BadTxFsRead :
  use db : ShopDb || rpc f(p: String) -> String!: db.transaction: return await Fs.readText(p)?

bad_srv "cannot perform filesystem I/O `Fs.writeText` inside `db.transaction:`" BadTxFsWrite :
  use db : ShopDb || rpc f(p: String) -> Unit!: db.transaction: return await Fs.writeText(p, "x")?

bad_srv "cannot query database `db2` inside `db.transaction:`" BadTxCrossDb :
  use db : ShopDb || use db2 : RoadmapDb || rpc f() -> RoadmapDb.orgs[]!: db.transaction: return await db2.orgs.select()?

bad_srv "cannot open external PostgreSQL handle `Db.postgres` inside `db.transaction:`" BadTxDynPgConnect :
  use db : ShopDb || rpc f(u: String) -> String[]!: db.transaction: let pg = Db.postgres(u); return await pg.listSchemas()?

bad_srv "cannot `await` non-transactional operation `pg.listSchemas()` inside `db.transaction:`" BadTxDynPgAwait :
  use db : ShopDb || rpc f(u: String) -> String[]!: let pg = Db.postgres(u); db.transaction: return await pg.listSchemas()?

bad_srv "cannot call `emit` inside `db.transaction:`" BadTxEmit :
  use db : ShopDb || channel ev() -> String: on_join: pass || rpc f() -> Unit!: db.transaction: ev.emit("x"); return ()

bad_srv "cannot call `emit` inside `db.transaction:`" BadTxEmitInAtomic :
  use db : ShopDb || state n : Nat = 0 || channel ev() -> String: on_join: pass || rpc f() -> Unit!: db.transaction: atomic: n += 1; ev.emit("x"); return ()

bad_srv "cannot call `send(...)` inside `db.transaction:`" BadTxSseSend :
  use db : ShopDb || stream "/tx-sse": db.transaction: send("hi")

bad_srv "cannot call `setCookie` inside `db.transaction:`" BadTxSetCookie :
  use db : ShopDb || rpc f() -> Unit!: db.transaction: setCookie("sid", "1"); return ()

bad_srv "cannot call `clearCookie` inside `db.transaction:`" BadTxClearCookie :
  use db : ShopDb || rpc f() -> Unit!: db.transaction: clearCookie("sid"); return ()

bad_srv "cannot call service method `TxGuardSvc.chargeExternal` inside `db.transaction:` because it calls external HTTP service `TxGuardExt.charge`" BadTxTransitiveSvcExt :
  use db : ShopDb || use svc : TxGuardSvc || rpc f(id: String) -> String!: db.transaction: return await svc.chargeExternal(id)?

bad_srv "cannot call service method `TxGuardSvc.queryOutsideTx` inside `db.transaction:` because it queries database `db` outside the transaction" BadTxTransitiveSvcOtherDb :
  use db : ShopDb || use svc : TxGuardSvc || rpc f(aid: String) -> ShopDb.authors?!: db.transaction: return await svc.queryOutsideTx(aid)?

bad_srv "cannot call helper `doCharge` inside `db.transaction:` because it calls external HTTP service `TxGuardExt.charge`" BadTxTransitiveHelperExt :
  use db : ShopDb || fn doCharge(id: String) -> String!: return await TxGuardExt.charge(id)? || rpc f(id: String) -> String!: db.transaction: return await doCharge(id)?

bad_srv "cannot call `markCookie` inside `db.transaction:` because it modifies cookies" BadTxTransitiveHelperCookie :
  use db : ShopDb || fn markCookie() -> Unit!: setCookie("a", "b") || rpc f() -> Unit!: db.transaction: markCookie()?; return ()

bad_srv "cannot call external HTTP service `TxGuardExt.charge` inside transactional `fn badTxParamExt`" BadTxParamExt :
  use db : ShopDb || fn badTxParamExt(tx: db.Tx, id: String) -> String!: return await TxGuardExt.charge(id)? || rpc f() -> Unit!: return ()

bad_srv "cannot query database `db` directly inside transactional `fn badTxParamBareDb`; run queries through transaction parameter `tx` instead" BadTxParamBareDb :
  use db : ShopDb || fn badTxParamBareDb(tx: db.Tx, aid: String) -> ShopDb.authors?!: return await db.authors.where(r => r.id == aid).findOne()? || rpc f() -> Unit!: return ()

bad_srv "nested database transactions are not supported (already inside transactional `fn badTxParamNested`)" BadTxParamNested :
  use db : ShopDb || fn badTxParamNested(tx: db.Tx) -> Unit!: db.transaction: return () || rpc f() -> Unit!: return ()

/-! ## Issue #23 Item 2: Opt-In Two-Role `migration_url` + `SECURITY DEFINER` Mode -/

database TwoRoleCloudDb:
  url secret("QED_TWO_ROLE_APP_URL")
  migration_url secret("QED_TWO_ROLE_MIG_URL")
  dev local

  fn isOperator() -> Bool:
    any a in accounts: some(a.id) == ctx.userId and a.isOp

  fn isSecretAdmin() -> Bool:
    any r in secret_roles: some(r.userId) == ctx.userId

  fn canManageDoc(docOwner: String, minLevel: Nat) -> Bool:
    some(docOwner) == ctx.userId or
    (any r in secret_roles: some(r.userId) == ctx.userId and r.level >= minLevel)

  table accounts:
    id   : String primary_key immutable where 1 <= id.length <= 64
    isOp : Bool
    -- Self-referencing RLS via SECURITY DEFINER `isOperator()` (zero 42P17 in two-role mode!)
    policy read requires some(row.id) == ctx.userId or isOperator()
    policy insert, update, delete requires some(row.id) == ctx.userId or isOperator()

  table secret_roles:
    userId : String primary_key immutable where 1 <= userId.length <= 64
    level  : Nat
    -- Default-deny `policy read` (`USING (FALSE)`): runtime role cannot read `secret_roles` directly,
    -- yet `SECURITY DEFINER` helpers evaluate against the full table (matching Lean `Snap` semantics)!
    policy insert, delete requires ctx.principal == .system("ops")

  table secret_docs:
    id      : String primary_key immutable where 1 <= id.length <= 64
    ownerId : String immutable where 1 <= ownerId.length <= 64
    title   : String where 1 <= title.length <= 120
    policy read requires canManageDoc(row.ownerId, 2)
    policy insert, update, delete requires some(row.ownerId) == ctx.userId or isSecretAdmin()

server stateless TwoRoleCloudApi:
  use db : TwoRoleCloudDb

  rpc seedAccount(id: String, isOp: Bool) -> TwoRoleCloudDb.accounts!:
    requires auth, 1 <= id.length <= 64
    return await db.accounts
      .where(r => some(r.id) == ctx.userId or db.isOperator())
      .insert(id = id, isOp = isOp)?

  rpc seedSecretRole(userId: String, level: Nat) -> TwoRoleCloudDb.secret_roles!:
    requires ctx.principal == .system("ops"), 1 <= userId.length <= 64
    return await db.secret_roles.insert(userId = userId, level = level)?

  rpc createDoc(id: String, title: String) -> TwoRoleCloudDb.secret_docs!:
    requires auth(uid), 1 <= id.length <= 64, 1 <= uid.length <= 64, 1 <= title.length <= 120
    return await db.secret_docs.insert(id = id, ownerId = uid, title = title)?

  read_only rpc listAllAccountsAsOp() -> TwoRoleCloudDb.accounts[]!:
    requires auth
    return await db.accounts.where(r => db.isOperator()).orderBy("id").select()?

  read_only rpc listDocsForManager() -> TwoRoleCloudDb.secret_docs[]!:
    requires auth
    return await db.secret_docs.where(r => db.canManageDoc(r.ownerId, 2)).orderBy("id").select()?

  read_only rpc listDocsAsSecretAdmin() -> TwoRoleCloudDb.secret_docs[]!:
    requires auth
    return await db.secret_docs.where(r => db.canManageDoc(r.ownerId, 2) and db.isSecretAdmin()).orderBy("id").select()?

  example twoRoleEvalSelfRefAndSnap:
    with user = "op1"
    with db db.accounts = [{ id = "alice", isOp = false }, { id = "op1", isOp = true }]
    with db db.secret_roles = [{ userId = "op1", level = 3 }]
    with db db.secret_docs = [{ id = "d1", ownerId = "alice", title = "Secret Plan" }]
    call listAllAccountsAsOp()
    expect ok([{ id = "alice", isOp = false }, { id = "op1", isOp = true }])
    call listDocsForManager()
    expect ok([{ id = "d1", ownerId = "alice", title = "Secret Plan" }])

-- Inline self-cycle (NOT wrapped in `database fn`) is STILL rejected even in two-role mode
bad_db_def "Wrap the cross-table `any ... in ...:` check inside a `database` `fn` helper" BadTwoRoleInlineCycleDb :
  migration_url local ||
  table accounts:
    id : String primary_key where 1 <= id.length <= 64
    isOp : Bool
    policy read requires some(row.id) == ctx.userId or (any a in accounts: some(a.id) == ctx.userId and a.isOp)

-- Unrenderable `database fn` in two-role mode fails closed at compile time
bad_db_def "cannot compile `database` `fn badOp` to PostgreSQL `SECURITY DEFINER` SQL" BadTwoRoleUnrenderableFnDb :
  migration_url local ||
  fn badOp(x: String) -> Bool:
    (any a in accounts: a.id == x) and customOpaqueCheck(x) ||
  table accounts:
    id : String primary_key where 1 <= id.length <= 64
    policy read requires badOp(row.id)

-- Single-role DBs declaring narrow `policy read(...)`, `policy count`, or `policy read_meta` fail closed requiring two-role `migration_url`
bad_db_def "requires two-role `migration_url`" BadSingleRoleNarrowColDb :
  table items:
    id : String primary_key where 1 <= id.length <= 64
    ownerId : String where 1 <= ownerId.length <= 64
    secret : String where 1 <= secret.length <= 64
    policy read requires some(row.ownerId) == ctx.userId
    policy read(id) requires ctx.userId != none

bad_db_def "requires two-role `migration_url`" BadSingleRoleNarrowCountDb :
  table items:
    id : String primary_key where 1 <= id.length <= 64
    ownerId : String where 1 <= ownerId.length <= 64
    policy read requires some(row.ownerId) == ctx.userId
    policy count requires ctx.userId != none

bad_db_def "requires two-role `migration_url`" BadSingleRoleNarrowMetaDb :
  table items:
    id : String primary_key where 1 <= id.length <= 64
    ownerId : String where 1 <= ownerId.length <= 64
    sec : encrypted(String, key = env("SM_KEY", "sm-dev-key-material-32bytes!")) where 1 <= sec.length <= 64
    policy read requires some(row.ownerId) == ctx.userId
    policy read_meta requires ctx.userId != none

-- Parameterized `field` types in `database` columns and `database` `fn`
field DbBoundedStr(maxLen: Nat) : String where s => 1 <= s.length <= maxLen
field DbBoundedNat(maxVal: Nat) : Nat    where n => n <= maxVal

database ParamFieldDb:
  local "param_field_test"
  fn titleMatches(t: DbBoundedStr 64, lim: DbBoundedNat 100) -> Bool:
    t.val.length <= lim.val
  table notes:
    id     : DbBoundedStr 32 primary_key immutable
    title  : DbBoundedStr 64 unique where title.val.length >= 2
    score  : DbBoundedNat 100
    optTag : (DbBoundedStr 16)?
    scores : (DbBoundedNat 100)[]
    policy read, write requires titleMatches(row.title, row.score)

example :
    ParamFieldDb.notes.schema.columns.map (fun c => (c.name.raw, c.colType)) =
      [("id", .text), ("title", .text), ("score", .int), ("optTag", .text), ("scores", .array .int)] := rfl

-- Regression: DB row structs with Float + Json columns retain BEq
def richDocsBeqCheck (a b : RichTypesDb.docs) : Bool := a == b

end DbChecks

end
