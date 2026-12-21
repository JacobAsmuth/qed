module
prelude
public import Qed
public import Qed.Server.Http
import QedTests.CheckHelper

@[expose] public section
open Qed

namespace ServerChecks
external PingApi:
  base "https://api.example.com"
  get "/ping" ping() -> String
schema CheckedItem:
  label : String where 1 <= label.length <= 32
  stock : Nat    where stock <= 100
bad_srv "cannot implicitly access server state across `await PingApi.ping(...)` in `bump`:\n  • state `count` is accessed before `await PingApi.ping(...)`\n  • state `count` is also accessed after it" BadToctouRead : state count : Nat = 0 || rpc bump() -> Nat!: let c = count; await PingApi.ping()?; count = c + 1; return count
bad_srv "cannot implicitly mutate server state `count` before `await PingApi.ping(...)` in `bump`:\n  state changes must commit before `await PingApi.ping(...)` runs and will NOT roll back if it fails." BadOutsideAtomicMut : state count : Nat = 0 || rpc bump() -> Nat!: count += 1; await PingApi.ping()?; return 1
bad_srv "redundant `atomic` block: `bump` has no `await` calls" BadRedundantAtomic : state count : Nat = 0 || rpc bump() -> Nat: atomic: count += 1; return count
bad_srv "cannot use `await` inside an `atomic` block" BadAwaitInAtomic : state count : Nat = 0 ||
  rpc bump() -> Nat!:
    await PingApi.ping()?
    atomic: await PingApi.ping()?; count += 1
    return 1
bad_srv "unhandled fallible `await` expression" BadUnhandledError : rpc callIt() -> String: let res = await PingApi.ping(); return "ok"
bad_srv "Array index `idx` could be out of bounds for `items`:\n  • must satisfy:  idx < items.size" BadArrayBounds : state items : Nat[] = [10, 20] || rpc readAt(idx: Nat) -> Nat: return items[idx]
bad_srv "Schema field rule `1 <= \"\".length and \"\".length <= 32` failed for `\"\"`." BadFieldRefinement : rpc makeEmpty() -> CheckedItem: return CheckedItem(label="", stock=5)
bad_srv "Server invariant `maxStock` failed in `overflow`:\n  • must satisfy:  stock + 50 <= 100" BadSingleStateInv : state stock : Nat = 10 || invariant maxStock: stock <= 100 || rpc overflow() -> Nat: stock += 50; return stock
bad_srv "Server invariant `ordersMonotonic` failed in `resetOrders`:\n  • must satisfy:  0 >= orders" BadTwoStateInv : state orders : Nat = 5 || invariant ordersMonotonic: orders >= old(orders) || rpc resetOrders() -> Nat: orders = 0; return orders
bad_srv "Server invariant `authItems` failed in `unauthenticatedPush`:\n  • must satisfy:  items.push x = items or ctx.userId != none" BadMutatingAuthInv : state items : Nat[] = [1] || invariant authItems: mutating items requires ctx.userId != none || rpc unauthenticatedPush(x: Nat) -> Nat: items.push(x); return items.size
bad_srv "Server postcondition `ensures result > 10` failed in `compute`:\n  • must satisfy:  5 > 10" BadServerEnsures :
  rpc compute(x: Nat) -> Nat:
    ensures result > 10
    return 5
server CheckedSrv:
  rpc buy(qty: Nat) -> Nat!:
    requires ctx.userId != none, 1 <= qty <= 50
    ensures result == qty, 1 <= result <= 50
    if qty == 49: return fail(.soldOut)
    elif qty == 50: return fail(.limitReached)
    return qty
server OtherSrv:
  rpc ping() -> Nat: return 1
bad_comp_sess "RPC `CheckedSrv.buy` precondition `1 <= qty <= 50` could not be proved here:\n  • must satisfy:  1 <= 0 and 0 <= 50" BadClientRequiresParam : if user.isSome: let _ = await CheckedSrv.buy(0) catch: case _: return
bad_comp "RPC `CheckedSrv.buy` requires an authenticated session (`ctx.userId != none`), but `BadClientRequiresAuth` has no `session` field." BadClientRequiresAuth : action go: let _ = await CheckedSrv.buy(1) catch: case _: return || view: <span>ok</span>
bad_comp_sess "`await CheckedSrv.buy(...)` has unhandled domain error(s): .limitReached" BadClientNonExhaustiveCatch :
  if user.isSome:
    let _ = await CheckedSrv.buy(1) catch:
      case .soldOut:   return
      case .failed(_): return
component CallsOther:
  state v : Resource Nat
  action go: v = await OtherSrv.ping()
  view: <span>ok</span>
bad_fs "`fullstack BadFs` mounts `server CheckedSrv`, but client `CallsOther` calls RPC `OtherSrv.ping` on unmounted server `OtherSrv`" BadFs CheckedSrv CallsOther
component InvariantSatisfiesRequires:
  session user
  state qty    : Nat = 5
  state bought : Nat = 0
  invariant qtyInBounds: 1 <= qty <= 50
  invariant boughtValid: bought == 0 or 1 <= bought <= 50
  action setQty(q: Nat): if 1 <= q <= 50: qty = q
  action purchase:
    if not user.isSome: return
    let got = await CheckedSrv.buy(qty) catch:
      case .soldOut:      return
      case .limitReached: return
      case .failed(_):    return
    bought = got
  view: <span>{bought}</span>
server QuerySrv:
  state hits : Nat = 0
  rpc bump() -> Nat: hits += 1; return hits
  rpc quote(qty: Nat) -> Nat:
    requires ctx.userId != none, 1 <= qty <= 50
    ensures result == qty, 1 <= result <= 50
    return qty
bad_comp_query "reactive `query count` cannot call mutating server RPC `QuerySrv.bump`" BadMutatingQuery count = QuerySrv.bump()
bad_comp_query "RPC `QuerySrv.quote` precondition `1 <= qty <= 50` could not be proved here:\n  • must satisfy:  1 <= 0 and 0 <= 50" BadQueryRequiresParam q = QuerySrv.quote(0) if user.isSome
bad_comp_query "RPC `QuerySrv.quote` requires an authenticated session (`user != none`)" BadQueryRequiresAuth q = QuerySrv.quote(5)
component VerifiedQueryFlow:
  session user
  state qty : Nat = 5
  invariant qtyInBounds: 1 <= qty <= 50
  query quote = QuerySrv.quote(qty) if user.isSome
  invariant quoteValid: quote.all(v => 1 <= v <= 50)
  query echoed = QuerySrv.quote(v) if let .ok(v) = quote.state, user.isSome
  invariant echoedValid: echoed.all(v => 1 <= v <= 50)
  action setQty(q: Nat): if 1 <= q <= 50: qty = q
  view: <div><Await of={quote} as={v}><span>{f"{v}"}</span></Await><Await of={echoed} as={e}><span>{f"{e}"}</span></Await></div>
bad_ext "`external BadAuthWs` declares client-usable `ws` channels and cannot attach server `auth` secrets" BadAuthWs : base "wss://ws.example.com" || auth bearer(secret("WS_SECRET")) || ws "/stream" feed() -> String
bad_srv "Channel `ensures` postcondition failed at `emit`:\n  • must satisfy:  99 <= 50" BadEmitSrv :
  channel bounded() -> Nat:
    ensures event <= 50
    onJoin: pass
  || rpc pushBad() -> Unit: bounded.emit(99); return ()
server WsCheckSrv:
  channel gauge(room: Nat) -> Nat:
    requires ctx.userId != none, room <= 10
    ensures event <= 50
    onJoin: pass
    onSend(v: Nat):
      requires v <= 50
      gauge.emit(room, v)
    onLeave: pass
bad_comp_sub "RPC `WsCheckSrv.gauge` requires an authenticated session (`user != none`)" BadSubNoAuth g = WsCheckSrv.gauge(1)
bad_comp_sub "RPC `WsCheckSrv.gauge` precondition `room <= 10` could not be proved here:\n  • must satisfy:  99 <= 10" BadSubBadParam g = WsCheckSrv.gauge(99) if user.isSome
bad_comp_sub "RPC `WsCheckSrv.gauge.send` precondition `v <= 50` could not be proved here:\n  • must satisfy:  77 <= 50" BadSendParam g = WsCheckSrv.gauge(1) if user.isSome || go : g.send(77)
component SubOtherWs:
  session user
  subscribe g = WsCheckSrv.gauge(1) if user.isSome:
    onMessage(_): pass
  view: <span>ok</span>
bad_fs "`fullstack BadWsFs` mounts `server CheckedSrv`, but client `SubOtherWs` subscribes to WebSocket channel `WsCheckSrv.gauge` on unmounted server `WsCheckSrv`" BadWsFs CheckedSrv SubOtherWs
component VerifiedWsEnsures:
  session user
  state lastVal : Nat = 0
  invariant lastBounded: lastVal <= 50
  subscribe g = WsCheckSrv.gauge(1) if user.isSome:
    onMessage(v): lastVal = v
  action sendOk(n: Nat): if n <= 50: g.send(n)
  view: <span>{lastVal}</span>
bad_srv "Server invariant `hitsBounded` failed in `POST /bad`:\n  • must satisfy:  hits + 5 <= 10" BadHttpRouteInv : state hits : Nat = 0 || invariant hitsBounded: hits <= 10 || post "/bad": hits += 5; return text("oops")
bad_srv "`send(...)` is only available inside `stream \"/...\":` routes" BadSendOutsideStream : get "/bad-send": send("nope"); return text("ok")
component SimpleHeadPage:
  head:
    title       "Simple Page"
    description "Static head metadata"
    meta        "og:site_name", "Qed"
  view: <main><h1>Hello</h1></main>
example : (SimpleHeadPage.app.headFor SimpleHeadPage.init).title = some "Simple Page" ∧ SimpleHeadPage.app.ssrStatus SimpleHeadPage.init = 200 := by
  simp [SimpleHeadPage.app, SimpleHeadPage.headInfo]
bad_comp "`case` inside `head:` requires a `route` declaration on `component BadHeadCase`" BadHeadCase :
  head:
    case .home: title "Nope"
  || view: <main>ok</main>

-- Stateless `server` and per-viewer `channel ... project(...)` with `blindTo`
schema RawGameRoom:
  code           : String
  secretLocation : String
  secretPack     : String
  spyIds         : String[]
schema RedactedGameView:
  code           : String
  secretLocation : String?
  secretPack     : String?
  isSpy          : Bool
server stateless RedactedHub:
  channel room(code: String) -> RedactedGameView:
    requires ctx.userId != none
    ensures event.code == code
    project(raw: RawGameRoom):
      if ctx.userId.getD("") in raw.spyIds:
        ensures result.secretLocation == none, result.secretPack == none
        blindTo raw.{secretLocation, secretPack}
      let isSpy = ctx.userId.getD("") in raw.spyIds
      return { code = code, secretLocation = none if isSpy else some(raw.secretLocation), secretPack = none if isSpy else some(raw.secretPack), isSpy = isSpy }
    onJoin: pass
  rpc pushState(code: String, loc: String, pack: String, spies: String[]) -> Unit:
    requires ctx.userId != none
    room.emit(code, { code = code, secretLocation = loc, secretPack = pack, spyIds = spies })
check_decls [RedactedHub.is_stateless, RedactedHub.room_project_ensures, RedactedHub.room_project_blindTo, RedactedHub.room_project_channel_ensures]
example : RedactedHub.wsProject (Qed.Server.RequestCtx.forUser "alice") "other" ByteArray.empty ByteArray.empty = .passthrough := rfl
bad_srv "`server stateless BadStatelessSrv` forbids in-memory `state` field `count`" [stateless] BadStatelessSrv : state count : Nat = 0 || rpc getCount() -> Nat: return count
bad_srv "`blindTo raw.secretLocation` failed in `LeakyProjSrv.room_project`" [stateless] LeakyProjSrv :
  channel room(code: String) -> RedactedGameView:
    project(raw: RawGameRoom):
      if ctx.userId.getD("") in raw.spyIds:
        blindTo raw.secretLocation
      return { code = f"{code}:{raw.secretLocation}", secretLocation = none, secretPack = none, isSpy = true }

/-! ## Track 0, 1, 3 & 4: `rpc` vs `fn`, `before:`, `requires auth`, `newId`, `mintBearerToken`, `gcpMetadata`, 5xx redaction -/
enum ExtTab:
  overview
  deployLogs = "deploy-logs"
external GcpAdcExt:
  base "https://run.googleapis.com"
  auth gcpMetadata
  get "/v2/projects/:proj/locations/:tab" listLocs(proj: String, tab: ExtTab) -> String
schema EchoReq:
  msg : String
external GcpIdExt:
  base "https://my-svc.run.app"
  auth gcpMetadata("https://my-svc.run.app")
  get "/health" health() -> String
router GuardedRoute:
  home    = "/"
  project = "/projects/:slug"
server GuardedApi:
  state hits : Nat = 0
  state revoked : String[] = []
  invariant hitsNonNeg: hits >= 0
  before:
    if let some(authHdr) = ctx.header("authorization"):
      if authHdr in revoked:
        return fail(401, "token revoked")
  fn bump(n: Nat) -> Nat:
    atomic:
      hits += n
      return hits
  fn formatGreeting(who: String) -> String: return f"hi {who}"
  readOnly fn readHitsHelper() -> Nat!:
    atomic: return hits
  fn mintAndHash(uid: String) -> (String, String)!:
    let tok = Qed.Server.mintBearerToken(uid, 3600)?
    let digest = Qed.Server.hashBearerToken(tok)
    return (tok, digest)
  readOnly rpc readHits() -> Nat!: return readHitsHelper()?
  readOnly rpc billingUrl() -> Qed.Url: return url("https://billing.example.com/portal")
  rpc hello() -> String!:
    requires auth(uid)
    let n = bump(1)?
    let id = Qed.Server.newId("req_")?
    if id.val.length < 1: return fail(400, "unreachable")
    return f"{formatGreeting(uid)}:{n}"
  rpc whoNamed() -> String!:
    requires auth(callerId)
    return callerId
  rpc createToken() -> (String, String)!:
    requires auth(uid)
    return mintAndHash(uid)?
  rpc revokeHeader(hdr: String) -> Unit: revoked.push(hdr)
  get "/api/ping": return Qed.Server.HttpResponse.text("pong")
  get "/legacy": return redirect(GuardedRoute.project("demo"))
  post "/api/echo":
    let req = ctx.parseJson(EchoReq)?
    let tag = ctx.queryParam("tag").getD("none")
    return text(f"{tag}:{req.msg}")
  channel feed() -> String:
    onJoin: pass
    onSend(msg: String): feed.emit(msg)
check_decls [Qed.Server.ApiError.wireMessage_prod_5xx]
bad_srv "`readOnly rpc badMut` is not read-only: it mutates server state" BadReadOnlyMutSrv : state x : Nat = 0 || readOnly rpc badMut() -> Nat: x += 1; return x
bad_srv "`readOnly rpc badCookie` is not read-only: it sets or clears cookies" BadReadOnlyCookieSrv : readOnly rpc badCookie() -> Unit: setCookie("a", "b")

/-! ## Phase 3 Tests: Richer `external`, `service`, `Crypto`/`Time`/`Random`/`secret`, Default Params, Guard-`let`, `prove:` -/
schema StripeCheckoutReq:
  mode       : String
  successUrl : String
  quantity   : Nat
  coupon     : String?
external SecretManagerApi:
  base "https://secretmanager.googleapis.com"
  auth gcpMetadata
  ssrfGuard
  post "/v1/projects/{project}/secrets" createSecret(project: String, query("secretId") secretId: String, body: Json) -> Json ok [200, 201, 409]
  post "/v1/projects/{project}/secrets/{id}:addVersion" addVersion(project: String, id: String, body: Json) -> Json
  get "/v1/projects/{project}/secrets" listSecrets(project: String, query pageSize: Nat?, query filter: String?) -> Json
external StripeFormApi:
  base "https://api.stripe.com"
  auth bearer(secret("STRIPE_API_KEY"))
  post "/v1/checkout/sessions" createSession(header("Idempotency-Key") idemKey: String?, body: Form(StripeCheckoutReq)) -> Json
  get "/v1/customers" listCustomers(query("starting_after") after: String?, query limit: Nat?) -> Json
external GuardedLocalApi:
  base "http://127.0.0.1:1"
  get "/ping" ping() -> String
external UnguardedLocalApi:
  base "http://127.0.0.1:1"
  ssrfGuard false
  get "/ping" ping() -> String
bad_ext "`Form(T)` is only supported for HTTP request body parameters, not response types" BadFormRetApi : base "https://api.example.com" || get "/bad" bad() -> Form(StripeCheckoutReq)
bad_ext "HTTP status code `999` in `ok [...]` must be between 100 and 599" BadOkStatusApi : base "https://api.example.com" || get "/bad" bad() -> String ok [200, 999]

def doublePlus (n : Nat) : Nat := n + n + 1
theorem doublePlus_odd (n : Nat) : doublePlus n % 2 = 1 := by unfold doublePlus; omega
fn checkPureGuardAndProve(opt: (Nat, Nat)?, bonus: Nat = 1) -> Nat:
  ensures result % 2 == 1
    prove:
      dsimp only [checkPureGuardAndProve]
      cases opt with
      | none => simp [doublePlus_odd]
      | some p => simp [doublePlus_odd]
  let some((a, b)) = opt else return doublePlus(bonus)
  return doublePlus(a + b + bonus)
service Webhooks:
  let signingKey = secret("WEBHOOK_SECRET")
  let region = env("APP_REGION", "us-central1")
  fn parseSigHeader(hdr: String) -> (Nat, String)?:
    match Qed.Str.splitChar(hdr, ','):
      case [tsStr, sig]:
        let some(ts) = Qed.Str.parseNat?(tsStr) else return none
        return some((ts, sig))
      case _: return none
  readOnly fn verifyWithKey(key: Secret, payload: String, sigHeader: String, toleranceSec: Nat = 300) -> Bool:
    let some((ts, v1)) = parseSigHeader(sigHeader) else return false
    let now = Time.nowSec()
    if absDiff(now, ts) > toleranceSec: return false
    let expected = Crypto.hmacSha256Hex(key, f"{ts}.{payload}")
    return Crypto.constEq(v1, expected)
  readOnly fn verifyStripe(payload: String, sigHeader: String, toleranceSec: Nat = 300) -> Bool!:
    return verifyWithKey(signingKey, payload, sigHeader, toleranceSec)
  readOnly fn issueNonce(seed: Nat) -> Nat!:
    ensures result % 2 == 1
      prove: exact doublePlus_odd seed
    let _tok = Random.hex(16)
    let _uid = Random.uuid()
    let _b64 = Base64.encodeString(region)
    return doublePlus(seed)
service BillingSvc:
  use hooks : Webhooks
  readOnly fn checkEvent(payload: String, sig: String) -> Bool!: return hooks.verifyStripe(payload, sig)?
  fn syncSecret(project: String, id: String, raw: String) -> Json!:
    let _ = await SecretManagerApi.createSecret(project, id, Json.obj([].toList))?
    let payload = Json.obj([("payload", Json.obj([("data", Json.str(Base64.encodeString(raw)))].toList))].toList)
    return await SecretManagerApi.addVersion(project, id, payload)?
  fn openCheckout(req: StripeCheckoutReq, idem: String? = none) -> Json!: return await StripeFormApi.createSession(idem, req)?
server stateless ServiceHost:
  use billing : BillingSvc
  use hooks : Webhooks
  readOnly rpc verifyWebhook(payload: String, sig: String) -> Bool!: return billing.checkEvent(payload, sig)?
  readOnly rpc getOddToken(n: Nat) -> Nat!:
    ensures result % 2 == 1
      prove: exact doublePlus_odd n
    let _ = hooks.issueNonce(n)?
    return doublePlus(n)
  rpc createCheckout(req: StripeCheckoutReq) -> String!:
    let res = await billing.openCheckout(req)?
    return res.render
  rpc rotateSecret(project: String, id: String, raw: String) -> String!:
    let res = await billing.syncSecret(project, id, raw)?
    return res.render

/-! ## Effect-Aware Contracts (`noHttp`, `noDecrypt`, `noCrypto`, `noDbWrite`, `ensuresFails`) & Service/Server `example` Blocks -/
external ItemSyncApi:
  base "https://items.example.com"
  post "/v1/sync/{id}" syncOne(id: String) -> String
database ExVaultDb:
  local "ex_vault_checks"
  table vault_items:
    id      : String primaryKey immutable where 1 <= id.length <= 64
    ownerId : String immutable where 1 <= ownerId.length <= 64
    label   : String where 1 <= label.length <= 120
    payload : encrypted(String, key = secret("VAULT_KEY"))
    policy read, write requires some(ownerId) == ctx.userId
service BatchSyncSvc:
  let region = env("SYNC_REGION", "us-west1")
  fn syncAll(ids: String[]) -> Nat!:
    if ids == []: noHttp
    noDbWrite
    noCrypto
    for id in ids:
      let _ = await ItemSyncApi.syncOne(id)?
    return ids.size
  fn rejectEmpty(name: String) -> String!:
    if name == "": ensuresFails 400
    noHttp, noCrypto, noDbWrite
    if name == "": return fail(400, "empty name")
    return f"{region}:{name}"
  example emptyNoHttp:
    call syncAll([])
    expect ok(0)
    expect httpCalls == 0
  example batchCallsUpstream:
    with http POST "https://items.example.com/v1/sync/a" => 200 "ok"
    with http POST "https://items.example.com/v1/sync/b" => 200 "ok"
    call syncAll(["a", "b"])
    expect ok(2)
    expect httpCalls == 2
    expect http[0].method == "POST"
    expect http[0].url == "https://items.example.com/v1/sync/a"
  example upstreamErrorPropagates:
    with http POST "https://items.example.com/v1/sync/bad" => error(502, "upstream down")
    call syncAll(["bad"])
    expect error(502)
    expect httpCalls == 1
  example customEnvRegion:
    with env "SYNC_REGION" = "eu-central1"
    call rejectEmpty("alpha")
    expect ok("eu-central1:alpha")
  example emptyNameFails: call rejectEmpty("") -> error(400)
  example emptyNameMsg: call rejectEmpty("") -> error("empty name")
server VaultExApi:
  use db : ExVaultDb
  use syncer : BatchSyncSvc
  state counter : Nat = 0
  invariant counterCap: counter <= 100
  readOnly rpc listMeta() -> ExVaultDb.vault_items.Meta[]!:
    requires auth(uid)
    noHttp, noDecrypt, noDbWrite
    return await db.vault_items.where(r => r.ownerId == uid).orderBy("id").selectMeta()?
  rpc saveItem(id: String, label: String, payload: String) -> ExVaultDb.vault_items!:
    requires auth(uid), 1 <= id.length <= 64, 1 <= label.length <= 120, 1 <= uid.length <= 64
    noHttp
    return await db.vault_items.insert(id = id, ownerId = uid, label = label, payload = payload)?
  rpc bumpAndStamp() -> Nat!:
    requires auth
    noHttp, noDbWrite
    let now = Time.nowMs()
    setCookie("last_seen", f"{now}")
    atomic:
      if counter < 100: counter += 1
      return counter
  get "/health":
    noHttp, noDbWrite, noCrypto
    return text("alive")
  post "/echo":
    requires auth
    noHttp, noDbWrite
    let hdr = if let some(h) = ctx.header("x-tag"): h else: "none"
    let ck = ctx.cookie("theme") ?? "default"
    return text(f"{hdr}:{ck}:{ctx.query}:{ctx.body}")
  example seedAndListMeta:
    with user = "alice"
    with db vault_items = [{ id = "v1", ownerId = "alice", label = "prod-db", payload = "sec1" }, { id = "v2", ownerId = "bob", label = "other", payload = "sec2" }]
    call listMeta()
    expect ok([{ id = "v1", ownerId = "alice", label = "prod-db" }])
    expect decryptCalls == 0
    expect httpCalls == 0
  example insertEncryptsAndPersists:
    with env "VAULT_KEY" = "test-vault-key"
    with user = "alice"
    call saveItem("v9", "api-key", "secret-val")
    expect ok
    expect encryptCalls == 1
    expect dbCount("vault_items") == 1
  example insertMissingKeyFails:
    with user = "alice"
    call saveItem("v9", "api-key", "secret-val")
    expect error(500)
  example unauthBlocked: call listMeta() -> error(401)
  example statefulBumpSetsCookie:
    with user = "alice"
    with role = "admin"
    with now = 1700000000000
    with state = { counter = 4 }
    call bumpAndStamp()
    expect ok(5)
    expect state.counter == 5
    expect cookies.size == 1
  example httpHealthRoute: get "/health" -> status == 200
  example httpEchoRoute:
    with user = some("alice")
    with header "x-tag" = "v1"
    with query = "q=1"
    with body = "hi"
    post "/echo"
    expect status == 200
    expect body == "v1:default:q=1:hi"
    with cookie "theme" = "dark"
    post "/echo"
    expect body == "v1:dark:q=1:hi"
    with cookie "theme" = "light"
    post "/echo"
    expect body == "v1:light:q=1:hi"
bad_svc "Server invariant `noHttp` failed in `sneaky`" BadNoHttpSvc :
  fn sneaky(id: String) -> String!:
    noHttp
    return await ItemSyncApi.syncOne(id)?
bad_db "Server invariant `noDecrypt` failed in `readSecret`" ExVaultDb :
  readOnly rpc readSecret() -> ExVaultDb.vault_items[]!:
    requires auth(uid)
    noDecrypt
    return await db.vault_items.where(r => r.ownerId == uid).select()?
bad_db "Server invariant `noDbWrite` failed in `sneakyInsert`" ExVaultDb :
  rpc sneakyInsert(id: String, label: String, payload: String) -> ExVaultDb.vault_items!:
    requires auth(uid), 1 <= id.length <= 64, 1 <= label.length <= 120, 1 <= uid.length <= 64
    noDbWrite
    return await db.vault_items.insert(id = id, ownerId = uid, label = label, payload = payload)?
bad_svc "Server postcondition `ensures ensuresFails 400` failed in `actuallySucceeds`" BadEnsuresFailsSvc :
  fn actuallySucceeds(n: Nat) -> Nat!:
    ensuresFails 400
    return n + 1
bad_svc "proved that the proposition" BadSrvExampleSvc : fn inc(n: Nat) -> Nat!: return n + 1 ||
  example wrongResult:
    call inc(1)
    expect ok(99)
bad_srv "requires the preceding `call` to be an `rpc` with typed domain `fail(.tag)` errors" BadSrvErrTagOnNonDomain :
  rpc ping() -> Nat!: return 1 ||
  example wrongTag: call ping() -> error(.nope)

/-! ## Multi-Origin External, Async Loops/Retry, and Verified `every` Jobs -/
enum CloudRegion:
  usEast = "us-east1"
  euWest = "europe-west1"
enum PayloadEnum:
  one(v: Nat)
external CloudRunApi:
  base "https://{region}-run.googleapis.com" where region : CloudRegion
  get "/v2/services/{svcId}" getService(region: CloudRegion, svcId: String) -> String
external RegionalCdnApi:
  base "https://{tier}.{zone}.cdn.example.com" where tier in ["edge", "origin"], zone : CloudRegion
  get "/health" health(tier: String, zone: CloudRegion) -> String
example : ∀ r, Qed.Server.isValidBaseOrigin (CloudRunApi.resolveBaseOrigin r) = true := CloudRunApi.resolveBaseOrigin_valid
example : ∀ t z o, RegionalCdnApi.resolveBaseOrigin t z = .ok o → Qed.Server.isValidBaseOrigin o = true := RegionalCdnApi.resolveBaseOrigin_valid
service RetryLoopSvc:
  fn fetchWithRetry(region: CloudRegion, svcId: String) -> String!:
    let mut lastErr = "no attempts"
    for attempt in range(0, 6, 2):
      let res = await CloudRunApi.getService(region, svcId)
        catch err:
          lastErr = err.message
          continue
      return res
    return fail(503, lastErr)
  fn collectFiltered(xs: Nat[]) -> Nat!:
    noHttp
    let mut total = 0
    for x in xs:
      if x == 0: continue
      if x > 50: break
      total += x
    return total
  example retrySucceedsSecond:
    with http GET "https://us-east1-run.googleapis.com/v2/services/app1" => error(503, "busy")
    with http GET "https://us-east1-run.googleapis.com/v2/services/app1" => 200 "ready"
    call fetchWithRetry(.usEast, "app1")
    expect ok("ready")
  example retryExhaustsAll:
    with http GET "https://us-east1-run.googleapis.com/v2/services/app1" => error(503, "down")
    call fetchWithRetry(.usEast, "app1")
    expect error(503)
  example loopSkipsAndBreaks: call collectFiltered([0, 4, 6, 99, 10]) -> ok(10)
server WorkerLoopSrv:
  state processed : Nat = 0
  state pending   : Nat = 3
  every 5s drainOne -> Bool:
    noHttp, noDecrypt
    let mut didWork = false
    atomic:
      if pending > 0:
        pending -= 1
        processed += 1
        didWork = true
    return didWork
  every 30s heartbeat:
    noHttp, noDecrypt
    atomic: processed += 0
bad_ext "has no matching `where region : Enum` or `where region in [...]` allowlist" BadMissingBaseWhere : base "https://{region}-run.googleapis.com" || get "/ping" ping(region: String) -> String
bad_ext "must be a unit `enum`" BadPayloadEnumWhere : base "https://{p}.example.com" where p : PayloadEnum || get "/ping" ping(p: PayloadEnum) -> String
bad_ext "invalid expanded `base` origin" BadExpandedOrigin : base "https://{host}.example.com" where host in ["good", "bad@evil"] || get "/ping" ping(host: String) -> String
bad_ext "requires a matching parameter `region` on endpoint `ping`" BadMissingEndpointBaseParam : base "https://{region}-run.googleapis.com" where region : CloudRegion || get "/ping" ping() -> String
bad_srv "Server invariant `noHttp` failed in `badJob`" BadEveryNoHttpSrv :
  every 10s badJob -> Bool:
    noHttp
    let _ = await PingApi.ping()
      catch _err: return false
    return true
bad_srv "`every` job `badRet` return type must be `Bool`" BadEveryRetTypeSrv : every 10s badRet -> String: return "nope"
bad_srv "missing `return` on fallthrough path of `-> Bool` job `badFallthrough`" BadEveryFallthroughSrv : every 10s badFallthrough -> Bool: let _x = 1
bad_svc "`break` can only be used inside a `for` loop" BadAsyncBreakSvc : fn bad() -> Nat!: break; return 1

/-! ## Kernel Reduction, Webhook Effects & Ergonomics Regressions -/
/-- External JSON API used to verify `decodeRespJson` reduces in Lean's kernel. -/
external JsonEchoApi:
  base "https://api.json-echo.example.com"
  get "/item/{id}" getItem(id: String) -> Json
structure ErgoQueryPlan where
  orderBy? : Option String
  limit?   : Option Nat
deriving BEq, Repr
def testAlertWebhookUrl : Qed.Server.WebhookUrl := Qed.Server.WebhookUrl.make "https://hooks.example.com/alerts" (by decide +kernel)
def testRawWebhookUrl : Qed.Server.WebhookUrl := Qed.Server.WebhookUrl.make "https://hooks.example.com/raw" (by decide +kernel)
/-- Service exercising external `-> Json`, `Webhook`, trailing `?`, cons patterns, tuple `let`, multiline signatures, doc comments, and type inference. -/
service ErgoAndKernelSvc:
  /-- Fetch a JSON item from an external endpoint returning `-> Json`. -/
  fn fetchJsonName(id: String) -> String!:
    let j = await JsonEchoApi.getItem(id)?
    return j.strAtD("name", "empty")
  /-- Dispatch a JSON webhook alert and prove no DB write / decrypt / crypto effects. -/
  fn dispatchJsonAlert(url: WebhookUrl, msg: String) -> String!:
    noDbWrite, noDecrypt, noCrypto
    let payload = Json.object([("msg", .str(msg)), ("tags", Json.array([.str("alert")]))])
    let resp : Json = await Qed.Server.Webhook.postJson(url, payload)?
    return resp.strAtD("status", "sent")
  /-- Dispatch a raw bytes webhook alert and prove no DB write / decrypt / crypto effects. -/
  fn dispatchBytesAlert(url: WebhookUrl, raw: Bytes) -> Nat!:
    noDbWrite, noDecrypt, noCrypto
    let resp = await Qed.Server.Webhook.postBytes(url, "application/octet-stream", raw)?
    return resp.size
  /-- Trailing `?` ergonomics: `arr[0]?`, user `plan.orderBy?`, Json `.obj?`/`.str?`, local `x?`. -/
  fn inspectPlan(arr: String[], plan: ErgoQueryPlan, v: Json) -> String:
    let first? = arr[0]?
    let ord? = plan.orderBy?
    let hasObj = v.obj?.isSome
    let label = v.str? ?? (first? ?? "none")
    let suffix = if hasObj: "obj" else: ord? ?? "default"
    return label ++ ":" ++ suffix
  /-- Explicit `(arr[0])?` still unwraps an element of `Array (Option String)`. -/
  fn unwrapFirstOpt(arr: String?[]) -> String!:
    if arr.size == 0: return fail(400, "empty")
    let s = (arr[0])?
    return s
  /-- Cons pattern matching (`case x :: xs:`) and tuple destructuring (`let (a, b) = ...`). -/
  fn sumHeadPair(xs: List Nat, pair: (Nat, (Nat, Nat))) -> Nat:
    let (a, (b, _)) = pair
    match xs:
      case []: return a + b
      case h :: []: return h + a + b
      case h1 :: h2 :: _: return h1 + h2 + a + b
  /-- Multiline signature with multi-word return type and `let mut : List Json = []`. -/
  fn buildJsonList(
    xs: String[],
    tag: String
  ) -> Except Qed.Server.ApiError Json:
    let mut acc : List Json = []
    for x in xs: acc = List.cons(Json.obj([("tag", .str(tag)), ("v", .str(x))]), acc)
    return .ok(Json.arr(acc.reverse))
  /-- Doc-commented example testing `-> Json` external endpoint, `Webhook`, and dotted `.ok(...)`. -/
  example jsonEndpointAndDottedOk:
    with http GET "https://api.json-echo.example.com/item/42" => 200 "{\"name\":\"widget\"}"
    call fetchJsonName("42")
    expect result.map(s => s ++ "!") == .ok("widget!")
  example jsonEndpointEmptyBody:
    with http GET "https://api.json-echo.example.com/item/empty" => 200 "   "
    call fetchJsonName("empty")
    expect ok("empty")
  example webhookJsonAndBytes:
    with http POST "https://hooks.example.com/alerts" => 200 "{\"status\":\"accepted\"}"
    call dispatchJsonAlert(testAlertWebhookUrl, "hi")
    expect ok("accepted")
  example webhookBytesOk:
    with http POST "https://hooks.example.com/raw" => 200 "pong"
    call dispatchBytesAlert(testRawWebhookUrl, "ping".toUTF8)
    expect ok(4)
  example ergoHelpersWork:
    call inspectPlan(["alpha"], { orderBy? = some("id"), limit? = none }, Json.str("beta"))
    expect result == "beta:id"
  example explicitUnwrapArrElem:
    call unwrapFirstOpt([some("ok")])
    expect ok("ok")
  example consAndTupleWork:
    call sumHeadPair([10, 20, 30], (1, (2, 99)))
    expect result == 33
  example listMutAndJsonObjWork:
    call buildJsonList(["a", "b"], "k")
    expect result == .ok(Json.arr([Json.obj([("tag", .str("k")), ("v", .str("a"))]), Json.obj([("tag", .str("k")), ("v", .str("b"))])]))
bad_svc "Server invariant `noHttp` failed in `badWebhookNoHttp`" BadWebhookNoHttpSvc :
  fn badWebhookNoHttp(url: WebhookUrl) -> String!:
    noHttp
    let resp : Json = await Qed.Server.Webhook.postJson(url, Json.null)?
    return resp.render
/-- Stateful server verifying doc comments, multiline `rpc` signature, and tuple `let` across `atomic:`. -/
server ErgoStatefulSrv:
  /-- Running total state. -/
  state total : Nat = 0
  /-- Multiline `rpc` with tuple `let` inside `atomic:` exporting a destructured binding. -/
  rpc addAndSplit(
    pair: (Nat, Nat)
  ) -> Except String Nat:
    let _ = await PingApi.ping()
      catch _e: ""
    atomic:
      let (delta, bonus) = pair
      total += delta
    return .ok(bonus)

/-! ## Issue #22 Items 3 & 4: Unified Metadata `invariant`s, `Time.sleep`, OIDC `Http`, & `Proc`/`Fs` Effects -/

external MetaStatusExt:
  base "https://status.example.com"
  get "/health" status() -> String
  invariant noSecrets: secrets == []
  invariant originPinned: allowedBaseOrigins == ["https://status.example.com"]

database MetaPolicyDb:
  url secret("META_TEST_DB_URL")
  table entries:
    id      : String primaryKey where 1 <= id.length <= 32
    ownerId : String immutable   where 1 <= ownerId.length <= 32
    payload : encrypted(String, key = secret("META_TEST_ENC_KEY"))
    policy read, write requires some(row.ownerId) == ctx.userId
    invariant cols: metaColNames == ["id", "ownerId"]
    invariant hasRls: "read" in policies and "write" in policies
  invariant exactSecrets: secrets == ["META_TEST_DB_URL", "META_TEST_ENC_KEY"]
  invariant allRls: all t in tables: "read" in t.policies and "write" in t.policies

server stateless MetaGuardedApi:
  get "/api/health":
    return text("ok")
  get "/api/me":
    requires auth(uid)
    return text(uid)
  readOnly rpc health() -> String:
    noHttp, noDbWrite, noProc, noFs
    return "ok"
  readOnly rpc whoami() -> String:
    requires auth(uid)
    noHttp, noDbWrite, noProc, noFs
    return uid
  every 5s pollWorkerJob -> Bool:
    await Time.sleep(10ms)
    return true
  invariant noSecrets: secrets == []
  invariant allReadOnly: all r in rpcs: r.isReadOnly
  invariant rpcAuth: all r in rpcs: r.name == "health" or r.requiresAuth
  invariant apiAuth: all r in routes: not r.path.startsWith("/api/") or r.path == "/api/health" or r.requiresAuth

service EffectfulWorkerSvc:
  fn pollHealthWithBackoff(url: WebhookUrl) -> (UInt32, String, Nat)!:
    noProc, noFs, noDbWrite
    let t0 = Time.nowMs()
    await Time.sleep(250ms)
    let resp = await Http.getOidc(url)?
    let t1 = Time.nowMs()
    return (resp.status, (String.fromUTF8?(resp.body)).getD(""), t1 - t0)

  fn runBuildInTmp(cfgFile: String) -> String!:
    noHttp, noDbWrite
    let initCfg = await Fs.readText(cfgFile)?
    let dir = await Fs.mktempDir("build-")?
    let subDir = f"{dir}/out"
    let _ = await Fs.mkdirAll(subDir)?
    let outPath = f"{subDir}/qed.toml"
    let _ = await Fs.writeText(outPath, initCfg)?
    let existsBefore = await Fs.pathExists(outPath)
    let saved = await Fs.readText(outPath)?
    let out = await Proc.execOk("echo", [saved])?
    let _ = await Fs.removeAll(dir)?
    let existsAfter = await Fs.pathExists(outPath)
    return f"{existsBefore}:{existsAfter}:{out}"

  invariant noSecrets: secrets == []
  invariant allReadOnly: all f in fns: f.isReadOnly

  example backoffAndOidc:
    with now = 1000
    with http GET "https://my-app.a.run.app/health" => 200 "healthy"
    call pollHealthWithBackoff(Qed.Server.WebhookUrl.make("https://my-app.a.run.app/health"))
    expect ok((200, "healthy", 250))
    expect sleptMs == 250
    expect httpCalls == 1
    expect http[0].auth == .gcpMetadata(some("https://my-app.a.run.app"))
    expect http[0].ssrfGuard == true

  example procAndFsFlow:
    with file "/etc/build.toml" = "app=demo"
    with proc "echo" => 0 "ok-built"
    call runBuildInTmp("/etc/build.toml")
    expect ok("true:false:ok-built")
    expect procCalls == 1

invariant crossBlockMetaNoSecrets:
  MetaStatusExt.secrets == [] and MetaGuardedApi.secrets == [] and EffectfulWorkerSvc.secrets == []
invariant crossBlockTablePolicies:
  MetaPolicyDb.entries.metaColNames == ["id", "ownerId"] and "read" in MetaPolicyDb.entries.policies

check_decls [MetaStatusExt.noSecrets, MetaStatusExt.originPinned,
  MetaPolicyDb.entries.cols, MetaPolicyDb.entries.hasRls, MetaPolicyDb.exactSecrets, MetaPolicyDb.allRls,
  MetaGuardedApi.noSecrets, MetaGuardedApi.allReadOnly, MetaGuardedApi.rpcAuth, MetaGuardedApi.apiAuth,
  EffectfulWorkerSvc.noSecrets, EffectfulWorkerSvc.allReadOnly,
  crossBlockMetaNoSecrets, crossBlockTablePolicies]

bad_ext "Invariant `BadSecretExt.noSecrets` failed" BadSecretExt :
  base "https://secret.example.com" || auth bearer(secret("EXT_KEY")) || get "/ping" ping() -> String || invariant noSecrets: secrets == []

bad_db_def "Invariant `BadDbMetaInv.noSecs` failed" BadDbMetaInv :
  table t:
    id : String primaryKey where 1 <= id.length <= 16
  || invariant noSecs: all tbl in tables: "read" in tbl.policies

bad_db_tbl "Invariant `BadTblMetaInv.t.badCols` failed" BadTblMetaInv t :
  id : String primaryKey where 1 <= id.length <= 16 || invariant badCols: metaColNames == ["other"]

bad_srv "Invariant `BadRouteAuthInv.apiAuth` failed" [stateless] BadRouteAuthInv :
  get "/api/secret": return text("oops") ||
  invariant apiAuth: all r in routes: not r.path.startsWith("/api/") or r.requiresAuth

bad_svc "Server invariant `noHttp` failed in `badOidcNoHttp`" BadOidcNoHttpSvc :
  fn badOidcNoHttp(url: WebhookUrl) -> String!:
    noHttp
    return await Http.getOidcString(url)?

bad_svc "Server invariant `noProc` failed in `badNoProc`" BadNoProcSvc :
  fn badNoProc() -> String!:
    noProc
    return await Proc.execOk("echo", ["hi"])?

bad_svc "Server invariant `noProc` failed in `badNoProcSpawn`" BadNoProcSpawnSvc :
  fn badNoProcSpawn() -> ProcHandle!:
    noProc
    return await Proc.spawn("echo", ["hi"])?

server HeartbeatWorkerSrv:
  state heartbeats : Nat = 0
  state cancelFlag : Bool = false

  invariant boundedHeartbeats: heartbeats <= 100

  fn runWithLease(cmd: String, maxTicks: Nat) -> String!:
    let child = await Proc.spawn(cmd, ["build"])?
    for _ in range(0, maxTicks):
      let out? = await Proc.wait(child, 1s)?
      if let some(out) = out?:
        return f"exited:{out.stdout}"
      atomic:
        if heartbeats < 100:
          heartbeats += 1
        let cancelled = cancelFlag
      if cancelled:
        let killed = await Proc.kill(child)?
        return f"cancelled:{killed.exitCode}"
    let timed = await Proc.kill(child)?
    return f"timedOut:{timed.exitCode}"

  every 10s pollBuild -> Bool!:
    let res = await runWithLease("docker", 3)?
    return res.startsWith("exited:")

  example heartbeatExitsAfterTwoTicks:
    with proc "docker" after 2 => 0 "img-sha-1"
    call runWithLease("docker", 5)
    expect ok("exited:img-sha-1")
    expect procCalls == 1
    expect procKills == 0
    expect sleptMs == 2000
    expect state.heartbeats == 2

  example heartbeatCancelsAndKills:
    with state = { heartbeats = 0, cancelFlag = true }
    with proc "docker" after 5 => 0 "never"
    call runWithLease("docker", 5)
    expect ok("cancelled:137")
    expect procCalls == 1
    expect procKills == 1
    expect state.heartbeats == 1

  example heartbeatTimesOutAndKills:
    with proc "docker" after 10 => 0 "never"
    call runWithLease("docker", 2)
    expect ok("timedOut:137")
    expect procCalls == 1
    expect procKills == 1
    expect state.heartbeats == 2

  example jobRunsWithHeartbeat:
    with proc "docker" after 1 => 0 "job-ok"
    call pollBuild()
    expect ok(true)
    expect procCalls == 1
    expect procKills == 0
    expect state.heartbeats == 1

bad_svc "Server invariant `noFs` failed in `badNoFs`" BadNoFsSvc :
  fn badNoFs(p: String) -> String!:
    noFs
    return await Fs.readText(p)?

expect_err "Invariant `badTopLevelMeta` failed" in
  invariant badTopLevelMeta: MetaPolicyDb.secrets == []

/-! ## Server Expected Syntax: `for (k, v)`, `if let`/`elif let`, Tuple `.1`/`.2`, Compound Assigns -/

server ExpectedSyntaxSrv:
  state score : Nat = 2

  rpc foldPairsAndOps(pairs: (Nat, Nat)[], a: Nat?, b: Nat?) -> Nat!:
    let mut bonus : Nat = 1
    for (k, v) in pairs:
      bonus += k * v
    if let some(x) = a:
      score *= x
    elif let some(y) = b:
      score |= y
    elif bonus > 10:
      score <<= 1
    else:
      score ^= 1
    let pair = (score, bonus)
    return pair.1 + pair.2

  example runOpsBranchA:
    call foldPairsAndOps([(2, 3), (4, 5)], some(5), none)
    expect ok(37)

  example runOpsBranchB:
    call foldPairsAndOps([(1, 1)], none, some(4))
    expect ok(8)

  example runOpsBranchElif:
    call foldPairsAndOps([(3, 4)], none, none)
    expect ok(17)

/-! ## Pure Rust-Backed `Crypto.*` & Auto-Hoisted Local Effects -/

fn hashFingerprints(xs: String[]) -> String[]:
  return xs.map(s => Crypto.sha256Hex(s))

server PureCryptoAndLocalSrv:
  state lastDigest : String = ""
  use billing : BillingSvc

  rpc stampDigest(msg: String) -> String:
    lastDigest = Crypto.sha256Hex(msg)
    return lastDigest

  rpc stampWithLocalEffects(msg: String) -> (String, Nat)!:
    let now = Time.nowMs()
    let _u = Uuid.v7()
    let _r = Random.hex(8)
    let _c = Crypto.constEq(msg, msg)
    atomic:
      lastDigest = Crypto.hmacSha256Hex("Jefe", msg)
      return (lastDigest, now)

  rpc catchLocalBearerFail() -> String!:
    let tok = Qed.Server.mintBearerToken("", 60) catch _e: "fallback"
    return tok

  example pureSha256RfcVector:
    call stampDigest("abc")
    expect ok("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    expect state.lastDigest == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

  example pureHmacInAtomicAndLocalNow:
    with now = 1700000001234
    call stampWithLocalEffects("what do ya want for nothing?")
    expect ok(("5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843", 1700000001234))

  example catchLocalEffectFallback:
    call catchLocalBearerFail()
    expect ok("fallback")

-- Reject unnecessary `await` on pure functions, fast local primitives, and local helpers/services
bad_srv "unnecessary `await` on pure function `Crypto.sha256Hex`" BadAwaitSha : rpc f(s: String) -> String: return await Crypto.sha256Hex(s)
bad_srv "unnecessary `await` on pure function `Crypto.constEq`" BadAwaitConstEq : rpc f(a: String, b: String) -> Bool: return await Crypto.constEq(a, b)
bad_srv "unnecessary `await` on pure function `hashBearerToken`" BadAwaitHashTok : rpc f(t: String) -> String: return await Qed.Server.hashBearerToken(t)
bad_srv "unnecessary `await` on local operation `Time.nowMs`" BadAwaitNow : rpc f() -> Nat: return await Time.nowMs()
bad_srv "unnecessary `await` on local operation `Timestamp.now`" BadAwaitTs : rpc f() -> Timestamp: return await Timestamp.now()
bad_srv "unnecessary `await` on local operation `Uuid.v7`" BadAwaitUuid : rpc f() -> Uuid: return await Uuid.v7()
bad_srv "unnecessary `await` on local operation `Random.hex`" BadAwaitRng : rpc f() -> String: return await Random.hex(8)
bad_srv "unnecessary `await` on local operation `newId`" BadAwaitNewId : rpc f() -> String!: let id = await Qed.Server.newId("x")?; return id.val
bad_srv "unnecessary `await` on local service method `Webhooks.verifyStripe`" BadAwaitLocalSvc : use hooks : Webhooks || rpc f(p: String, s: String) -> Bool!: return await hooks.verifyStripe(p, s)?
bad_srv "unnecessary `await` on local helper `localNow`" BadAwaitLocalHelper : fn localNow() -> Nat!: return Time.nowMs() || rpc f() -> Nat!: return await localNow()?
bad_srv "`Time.nowMs` is a server effect and cannot be used inside an `atomic:` block" BadLocalInAtomic : state n : Nat = 0 || rpc f() -> Nat: let _ = Time.nowMs(); atomic: let t = Time.nowMs(); n = t; return n
bad_srv "`Uuid.v4` is a server effect and cannot be used inside a pure lambda" BadLocalInLambda : rpc f(xs: String[]) -> Uuid[]: return xs.map(_ => Uuid.v4())
bad_srv "unhandled fallible expression" BadUnhandledLocalFallible : rpc f(u: String) -> String: let _t = Qed.Server.mintBearerToken(u, 60); return "ok"
bad_srv "async service method `BillingSvc.openCheckout` requires `await`" BadMissingAwaitAsyncSvc : use billing : BillingSvc || rpc f(req: StripeCheckoutReq) -> Json!: return billing.openCheckout(req)?

/-! ## Codec Fast-Path Regression Tests (JSON, Base64/Base64Url, Proto) -/

def eqEx [BEq α] : Except String α → Except String α → Bool
  | .ok a, .ok b => a == b | .error e1, .error e2 => e1 == e2 | _, _ => false

def jsonValidCases : List (String × Json) :=
  [ ("null", .null), ("true", .bool true), ("false", .bool false),
    ("0", .num ⟨0, 0⟩), ("-0", .num ⟨0, 0⟩), ("-42", .num ⟨-42, 0⟩),
    ("123456789", .num ⟨123456789, 0⟩), ("0.005", .num ⟨5, -3⟩),
    ("1.2e-3", .num ⟨12, -4⟩), ("1E+2", .num ⟨1, 2⟩),
    ("\"plain\"", .str "plain"), ("\"café 🚀\"", .str "café 🚀"),
    ("\"a\\\"b\\\\c\\/d\\ne\\rf\\tg\"", .str "a\"b\\c/d\ne\rf\tg"),
    ("\"\\b\\f\\u0041\\u03b1\\u0008\"", .str (String.ofList [Char.ofNat 8, Char.ofNat 12, 'A', 'α', Char.ofNat 8])),
    ("\"café\\n🚀\"", .str "café\n🚀"),
    ("[]", .arr []), ("{}", .obj []),
    (" [ 1 , true , false , null , \"x\" ] ", .arr [.num ⟨1, 0⟩, .bool true, .bool false, .null, .str "x"]),
    ("{\"a\":[1,2],\"b\":{\"c\":null}}", .obj [("a", .arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩]), ("b", .obj [("c", .null)])]) ]

def jsonInvalidCases : List String :=
  [ "", "   ", "1 2", "true x", "[1,]", "{1:2}", "\"unterminated", "\"\\x\"",
    "\"\\u12\"", "\"\\u123z\"", "nul", "tru", "fals", "-", ".5", "{\"a\":1" ]

def jsonRenderCases : List Json :=
  [ .null, .bool true, .bool false, .num ⟨0, 0⟩, .num ⟨9, 0⟩, .num ⟨42, 0⟩,
    .num ⟨123456789, 0⟩, .num ⟨-987654321, 0⟩, .num ⟨12, -3⟩,
    .str "", .str "hello café 🚀",
    .str (String.ofList ['"', '\\', '\n', '\r', '\t', Char.ofNat 0, Char.ofNat 7, Char.ofNat 0x1f, 'z']),
    .arr [.num ⟨1, 0⟩, .str "a\"b", .obj [("k", .bool false)]] ]

def b64Cases : List (List UInt8 × String × String) :=
  [ ([], "", ""),
    ([0x66], "Zg==", "Zg"),
    ([0x66, 0x6f], "Zm8=", "Zm8"),
    ([0x66, 0x6f, 0x6f], "Zm9v", "Zm9v"),
    ([0x66, 0x6f, 0x6f, 0x62], "Zm9vYg==", "Zm9vYg"),
    ([0x66, 0x6f, 0x6f, 0x62, 0x61], "Zm9vYmE=", "Zm9vYmE"),
    ([0x66, 0x6f, 0x6f, 0x62, 0x61, 0x72], "Zm9vYmFy", "Zm9vYmFy"),
    ([0x00, 0xfb, 0xff, 0xfe, 0x80, 0x3f], "APv//oA/", "APv__oA_"),
    ([0xfb, 0xff], "+/8=", "-_8") ]

def b64BadStd : List String := ["A", "AAAAA", "AB==", "ABC=", "AB$C", "-_==", "éabc", "Zg=a"]
def b64BadUrl : List String := ["A", "AAAAA", "AB==", "ABC=", "AB$C", "++//", "éabc", "Zg=a"]

def protoHexCases : List (List UInt8 × String) :=
  [ ([], ""), ([0x00, 0x0f, 0x10, 0xab, 0xff], "000f10abff") ]

def protoBadHex : List String := ["a", "abc", "zz", "0g", "éa"]

def checkJsonCodecs : Bool :=
  jsonValidCases.all (fun (s, j) => eqEx (Json.parse s) (.ok j)) &&
  jsonInvalidCases.all (fun s => match Json.parse s with | .error _ => true | .ok _ => false) &&
  (match Json.parse "[[[1]]]" 2, Json.parse "[[1]]" 2 with | .error "maximum depth exceeded", .ok _ => true | _, _ => false) &&
  jsonRenderCases.all (fun j => eqEx (Json.parse j.render) (.ok j))

def checkBase64Codecs : Bool :=
  b64Cases.all (fun (bs, std, url) =>
    let ba := ByteArray.mk bs.toArray
    let eStd := Base64.encode ba; let eUrl := Base64.encodeUrl ba
    eStd == std && eUrl == url &&
    eqEx ((Base64.decode std).map (·.data.toList)) (.ok bs) &&
    eqEx ((Base64.decodeUrl url).map (·.data.toList)) (.ok bs) &&
    eqEx ((Base64.decodeUrl (url ++ (if Qed.Str.charLen url % 4 == 2 then "==" else if Qed.Str.charLen url % 4 == 3 then "=" else ""))).map (·.data.toList)) (.ok bs)) &&
  b64BadStd.all (fun s => match Base64.decode s with | .error _ => true | .ok _ => false) &&
  b64BadUrl.all (fun s => match Base64.decodeUrl s with | .error _ => true | .ok _ => false)

def checkProtoCodecs : Bool :=
  protoHexCases.all (fun (bs, hx) =>
    let ba := ByteArray.mk bs.toArray
    Proto.encodeHex ba == hx &&
    eqEx ((Proto.decodeHex hx).map (·.data.toList)) (.ok bs) &&
    eqEx ((Proto.decodeHex (Qed.Str.toUpper hx)).map (·.data.toList)) (.ok bs)) &&
  protoBadHex.all (fun s => match Proto.decodeHex s with | .error _ => true | .ok _ => false) &&
  (let arrs : List (Array Nat) := [#[], #[42], #[0, 1, 127, 128, 300, 100000]]
   arrs.all fun xs =>
     eqEx (Proto.decode (Proto.encode xs)) (.ok xs) &&
     eqEx (FromProto.fromProtoVal (ToProto.toProtoVal xs)) (.ok xs) &&
     eqEx (Proto.decode (Proto.encode xs.toList)) (.ok xs.toList)) &&
  (let nested : Array (Array Nat) := #[#[], #[1, 2], #[300]]
   eqEx (Proto.decode (Proto.encode nested)) (.ok nested) &&
   eqEx (FromProto.fromProtoVal (ToProto.toProtoVal nested)) (.ok nested)) &&
  (let strs : Array String := #["", "hello", "café"]
   eqEx (Proto.decode (Proto.encode strs)) (.ok strs) &&
   eqEx (FromProto.fromProtoVal (ToProto.toProtoVal strs)) (.ok strs)) &&
  (let withUnknown := Proto.encodeFieldsSpec [(99, .varint 7), (1, .varint 42), (98, .fixed64 123), (97, .bytes (ByteArray.mk #[1, 2])), (96, .fixed32 9), (1, .varint 99)]
   eqEx (Proto.decode (α := Array Nat) withUnknown) (.ok #[42, 99]))

check_decls [Qed.parse_eq_parseFast, Qed.Json.render_eq_renderFast,
  Qed.Base64.encode_eq_fast, Qed.Base64.encodeUrl_eq_fast, Qed.Base64.decode_eq_fast, Qed.Base64.decodeUrl_eq_fast,
  Qed.Proto.encodeHex_eq_fast, Qed.Proto.decodeHex_eq_fast, Qed.Proto.encodeFieldsSpec_eq_fast, Qed.Proto.decodeFieldsSpec_eq_fast]

service CodecFastChecksSvc:
  fn runJson() -> Bool: return checkJsonCodecs
  fn runBase64() -> Bool: return checkBase64Codecs
  fn runProto() -> Bool: return checkProtoCodecs
  example jsonFastCodecs:
    call runJson()
    expect result == true
  example base64FastCodecs:
    call runBase64()
    expect result == true
  example protoFastCodecs:
    call runProto()
    expect result == true

/-! ## Server Ergonomics & Explicitness Checks (`env`/`secret`, `state` inference, nested `let mut`, `catch: case`, `requires auth`) -/

external CompactExtApi:
  base "https://compact.example.com"
  auth header("X-Key",secret("COMPACT_API_KEY"))
  get "/item/{id}" getItem(id: String)->String

enum ParseScoreErr:
  empty
  overflow

schema SrvMutBox:
  a  : Nat = 0
  xs : Nat[] = []

fn parseScoreRes(s: String) -> Except ParseScoreErr Nat:
  if s == "": return .error(.empty)
  if s == "big": return .error(.overflow)
  return .ok(s.length)

server ErgoUnifiedSrv:
  let region = env("ERGO_REGION", "us-east1")
  let apiKey = secret("ERGO_SECRET_KEY")
  state count = 0
  state label = "init"
  state active = true
  invariant nonNeg: count >= 0
  rpc compactSig(x: Nat)->Nat: return x + 1
  rpc bumpInferred() -> (Nat, String, Bool):
    count += 1
    return (count, label, active)
  rpc envConfig() -> String:
    return region
  rpc nestedLocalMut() -> (Nat, Nat[]):
    let mut box = SrvMutBox(a = 1, xs = [10, 20])
    box.a += 4
    box.xs[0] = 99
    box.xs.push(30)
    return (box.a, box.xs)
  rpc catchEnumFallback(raw: String) -> Nat!:
    let n = parseScoreRes(raw) catch:
      case .empty: 0
      case .overflow: 100
    return n
  rpc catchApiArms(id: String) -> String!:
    let res = await CompactExtApi.getItem(id) catch:
      case Qed.Server.ApiError.mk(404, _):
        "missing"
      case Qed.Server.ApiError.mk(code, msg):
        return fail(code, f"upstream:{msg}")
    return res
  rpc authOnlyGuard() -> Bool!:
    requires auth
    return ctx.userId != none
  rpc authExplicitGuard() -> String!:
    requires auth(caller)
    return caller
  example inferredStateAndEnv:
    call bumpInferred()
    expect ok((1, "init", true))
    call envConfig()
    expect ok("us-east1")
  example nestedLocalMutWorks:
    call nestedLocalMut()
    expect ok((5, [99, 20, 30]))
  example catchEnumWorks:
    call catchEnumFallback("")
    expect ok(0)
    call catchEnumFallback("big")
    expect ok(100)
    call catchEnumFallback("hello")
    expect ok(5)
  example catchApiArmsWorks:
    with http GET "https://compact.example.com/item/a" => error(404, "not found")
    call catchApiArms("a")
    expect ok("missing")
    with http GET "https://compact.example.com/item/b" => error(502, "down")
    call catchApiArms("b")
    expect error(502)
  example bareAndExplicitAuthWork:
    call authOnlyGuard()
    expect error(401)
    with user = "alice"
    call authOnlyGuard()
    expect ok(true)
    call authExplicitGuard()
    expect ok("alice")
    with user = none
    call authOnlyGuard()
    expect error(401)

example : ErgoUnifiedSrv.secrets == #["ERGO_SECRET_KEY", "COMPACT_API_KEY"] := by decide

bad_srv "`secret(\"K\")` in `server BadSecretFallback` takes strictly one argument; fallback defaults are forbidden on secrets" BadSecretFallback :
  let k = secret("K", "hardcoded") || rpc ping() -> Bool: return true
bad_srv "`env(\"K\", ...)` in `server BadEnvNoDefault` requires a default value as its second argument" BadEnvNoDefault :
  let k = env("K") || rpc ping() -> Bool: return true
bad_db_raw "`secret(\"DB_URL\")` in database takes strictly one argument" BadDbSecretFallback :
  url secret("DB_URL", "postgres://localhost/x") || table t: id : Nat primaryKey
expect_err "`env(\"ISS\", ...)` in `auth` requires a default value as its second argument" in
auth BadAuthEnvNoDefault:
  issuer env("ISS")
bad_srv "`state broken` needs a type (`: Type`), an initial value (`= value`), or both" BadUntypedNoInitState :
  state broken || rpc ping() -> Bool: return true
bad_srv "`uid` is not in scope: bare `requires auth` only enforces authentication without binding a variable; write `requires auth(uid)` to bind `uid`" BadBareAuthUidBody :
  rpc me() -> String!:
    requires auth
    return uid
bad_srv "`uid` is not in scope: bare `requires auth` only enforces authentication without binding a variable; write `requires auth(uid)` to bind `uid`" BadBareAuthUidReq :
  rpc me() -> String!:
    requires auth, 1 <= uid.length <= 64
    return "ok"

server stateless DurationApiSrv:
  let stripeSec = secret("DUR_STRIPE_SECRET")
  post "/webhooks/stripe":
    requires system("stripe", stripe = stripeSec, tolerance = 5m)
    return text("ok")
  rpc issueCookie() -> Bool:
    let ttl = 2h
    setCookie("sid", "tok", maxAge = ttl)
    return true
  stream "/events":
    send("ping", retry = 5s)
  every 1d dailyCleanup:
    await Time.sleep(25ms)
  example cookieMaxAgeWorks:
    call issueCookie()
    expect ok(true)
    expect cookies.size == 1 and cookies[0].maxAge? == some(7200)

bad_srv "`setCookie` `maxAge` requires whole seconds (got `500ms`)" BadCookieSubSec :
  rpc f() -> Unit: setCookie("sid", "v", maxAge = 500ms)
expect_err "`tolerance` in `requires system(\"stripe\", ...)` requires whole seconds (got `500ms`)" in
server BadTolSubSec:
  let s = secret("S")
  post "/w":
    requires system("stripe", stripe = s, tolerance = 500ms)
    return text("ok")

external ProtoRichApi:
  base "https://proto.example.com"
  post "/batch"  submit(items: Proto(String[])) -> Proto(String[])
  get  "/latest/:id" latest(id: String) -> Proto(Duration?)
  post "/raw"    upload(blob: Proto(Bytes)) -> Proto(Timestamp)
  invariant httpsOrigins: all o in origins: o.startsWith("https://")

expect_err "cannot mutate server `state` field inside a synchronous `for` loop; accumulate into a `let mut` local and assign to the state field after the loop" in
server BadSyncForStateMut:
  state total : Nat = 0
  rpc addAll(xs: Nat[]) -> Nat:
    for x in xs:
      total += x
    return total

expect_err "cannot mutate server `state` field inside a `for` loop inside `atomic:`; accumulate into a `let mut` local and assign to the state field after the loop" in
server BadAtomicForStateMut:
  state total : Nat = 0
  rpc addAll(xs: Nat[]) -> Nat!:
    await Time.sleep(1ms)?
    atomic:
      for x in xs:
        total += x
      return total

/-! ## Hybrid Automatic Atomicity (Inferred Single-Region & Actionable Multi-Region Errors) -/

server AutoAtomicSrv:
  state stock   : Nat   = 10
  state orders  : Nat   = 0
  state entries : Nat[] = [3, 4]
  state lastTs  : Nat   = 0

  invariant stockBounded: stock <= 100
  invariant ordersMono: orders >= old(orders)

  channel feed() -> String:
    onJoin: pass

  fn bumpOrders() -> Nat:
    orders += 1
    return orders

  -- Post-await check-and-mutate without `atomic:` (proves invariant + ensures + rollback)
  rpc placeOrder(qty: Nat) -> Nat!:
    requires 1 <= qty <= 50
    ensures result <= 100
    await PingApi.ping()?
    if stock < qty: return fail(.outOfStock)
    stock -= qty
    orders += 1
    return stock

  -- Pre-await read-only snapshot without `atomic:`
  rpc snapshotAndPing() -> Nat!:
    ensures result <= 100
    let cur = stock
    let _ = await PingApi.ping()?
    return cur

  -- Local effects before state + infallible setCookie after state (no `atomic:`)
  rpc stampAndTag(tag: String) -> (Nat, Nat)!:
    let now = Time.nowMs()
    let _u = Uuid.v7()
    lastTs = now
    orders += 1
    let n = orders
    setCookie("last_tag", f"{tag}:{n}")
    return (n, now)

  -- Pure guard-and-return branch before `await` + post-await mutation (1 lock per path)
  rpc fastOrRefresh(useCache: Bool) -> Nat!:
    ensures result <= 100
    if useCache:
      return stock
    let _ = await PingApi.ping()?
    if stock < 100: stock += 1
    return stock

  -- Mutually exclusive terminating `if`/`else` with `await` on one side and state on both
  rpc branchChoice(remote: Bool) -> Nat!:
    ensures result <= 100
    if remote:
      let _ = await PingApi.ping()?
      if stock > 0: stock -= 1
      return stock
    else:
      return stock

  -- Terminating `catch` reading state + post-await continuation updating state
  rpc pingOrFallback() -> Nat!:
    ensures result <= 100
    let _ = await PingApi.ping()
      catch _e:
        return stock
    orders += 1
    return stock

  -- Pre-await pure `for` loop accumulating into outer `let mut` exported out of inferred atomic
  rpc sumBeforePing() -> Nat!:
    let mut acc : Nat = 0
    for n in entries:
      acc += n
    let _ = await PingApi.ping()?
    return acc

  -- Explicit `atomic:` propagating an outer `let mut` mutation (regression for `drainOne`)
  rpc drainFlag() -> Bool!:
    let _ = await PingApi.ping()?
    let mut didWork = false
    atomic:
      if stock > 0:
        stock -= 1
        orders += 1
        didWork = true
    return didWork

  -- Local effect + buffered `emit` + rollback on `fail` without `atomic:`
  rpc emitOrRollback(shouldFail: Bool) -> Nat!:
    let now = Time.nowMs()
    feed.emit(f"ts:{now}")
    if shouldFail: return fail(.aborted)
    lastTs = now
    orders += 1
    return orders

  -- Local `let` shadowing a state field after reading it before `await`
  rpc shadowState() -> Nat!:
    let stock = stock + 5
    let _ = await PingApi.ping()?
    return stock

  example autoOrderCommits:
    with http GET "https://api.example.com/ping" => 200 "ok"
    call placeOrder(4)
    expect ok(6)
    expect state.stock == 6 and state.orders == 1

  example autoOrderOutOfStock:
    with http GET "https://api.example.com/ping" => 200 "ok"
    call placeOrder(20)
    expect error(.outOfStock)
    expect state.stock == 10 and state.orders == 0

  example autoSnapshotReadOnly:
    with http GET "https://api.example.com/ping" => 200 "ok"
    call snapshotAndPing()
    expect ok(10)
    expect state.stock == 10

  example autoLocalAndCookie:
    with now = 1700
    call stampAndTag("v1")
    expect ok((1, 1700))
    expect state.lastTs == 1700 and state.orders == 1
    expect cookies.size == 1

  example autoGuardBranchCacheHitSkipsHttp:
    call fastOrRefresh(true)
    expect ok(10)
    expect httpCalls == 0

  example autoGuardBranchMissRefreshes:
    with http GET "https://api.example.com/ping" => 200 "ok"
    call fastOrRefresh(false)
    expect ok(11)
    expect state.stock == 11 and httpCalls == 1

  example autoCatchTerminatingFallback:
    with http GET "https://api.example.com/ping" => error(503, "down")
    call pingOrFallback()
    expect ok(10)
    expect state.orders == 0

  example autoForMutExport:
    with http GET "https://api.example.com/ping" => 200 "ok"
    call sumBeforePing()
    expect ok(7)

  example explicitAtomicMutExportWorks:
    with http GET "https://api.example.com/ping" => 200 "ok"
    call drainFlag()
    expect ok(true)
    expect state.stock == 9 and state.orders == 1

  example autoEmitRollbackDropsStateAndEmit:
    with now = 1700000000123
    call emitOrRollback(true)
    expect error(.aborted)
    expect state.orders == 0 and state.lastTs == 0

  example autoShadowStateCompilesAndRuns:
    with http GET "https://api.example.com/ping" => 200 "ok"
    call shadowState()
    expect ok(15)
    expect state.stock == 10

-- Negative tests covering every hybrid auto-atomic diagnostic and hint
bad_srv "cannot implicitly access server state both before and after `Time.nowMs(...)` in `splitLocal`:\n  • state `lastTs` is accessed before `Time.nowMs(...)`\n  • state `lastTs` is also accessed after it" BadStateAcrossLocalEffect :
  state lastTs : Nat = 0 || rpc splitLocal() -> Nat: let prev = lastTs; let now = Time.nowMs(); lastTs = now; return prev

expect_err "cannot implicitly combine server state `hits` with stateful helper `bump(...)` in `mix`:\n  `bump(...)` runs in its own atomic step" in
server BadStateWithStatefulHelper:
  state hits : Nat = 0
  fn bump() -> Nat:
    hits += 1
    return hits
  rpc mix() -> Nat!:
    let n = bump()?
    hits += 1
    return n + hits

bad_srv "cannot implicitly mutate server state `count` before `newId(...)` in `earlyMut`:\n  state changes must commit before `newId(...)` runs and will NOT roll back if it fails." BadMutBeforeFallibleLocal :
  state count : Nat = 0 || rpc earlyMut() -> String!: count += 1; let id = Qed.Server.newId("x")?; return id.val

expect_err "cannot implicitly access server state `hits` inside a `for` loop containing `await PingApi.ping(...)` in `loopState`" in
server BadStateInAwaitFor:
  state hits : Nat = 0
  rpc loopState() -> Nat!:
    for _ in range(0, 3):
      let _ = await PingApi.ping()?
      hits += 1
    return 0

expect_err "cannot implicitly read server state `items` in a `for` loop iterable whose body contains `await PingApi.ping(...)` in `iterState`" in
server BadStateInForIterAwait:
  state items : Nat[] = [1, 2]
  rpc iterState() -> Nat!:
    for x in items:
      let _ = await PingApi.ping()?
    return 0

expect_err "cannot implicitly read server state `stock` in an `if` condition when a branch contains `await PingApi.ping(...)` in `condAwait`" in
server BadStateInIfCondAwait:
  state stock : Nat = 10
  rpc condAwait() -> Nat!:
    if stock > 0:
      stock -= 1
      return stock
    else:
      let _ = await PingApi.ping()?
      return 0

expect_err "cannot implicitly split server state accesses across an `if` block containing `await PingApi.ping(...)` in `splitAfter`:\n  • state `hits` is accessed inside the `if` branch\n  • state `hits` is also accessed after the `if` block" in
server BadSplitAcrossEffectIfAfter:
  state hits : Nat = 0
  rpc splitAfter(flag: Bool) -> Nat!:
    if flag:
      let _ = await PingApi.ping()?
      hits += 1
    hits += 2
    return hits

expect_err "cannot implicitly split server state accesses across an `if` block containing `await PingApi.ping(...)` in `splitBefore`:\n  • state `hits` is accessed before the `if` block\n  • state `hits` is also accessed inside the `if` branch" in
server BadSplitAcrossEffectIfBefore:
  state hits : Nat = 0
  rpc splitBefore(flag: Bool) -> Nat!:
    let snap = hits
    if flag:
      let _ = await PingApi.ping()?
      return snap
    else:
      hits += 1
      return hits

expect_err "cannot implicitly split server state accesses across an `if` block containing `await PingApi.ping(...)` in `splitCondAwait`" in
server BadSplitAcrossCondAwaitIf:
  state hits : Nat = 0
  rpc splitCondAwait() -> Nat!:
    if (await PingApi.ping()?) == "ok":
      hits += 1
    return hits

bad_srv "cannot mix server state mutation `lastTs` and `Time.nowMs(...)` in the same statement in `mixMut`" BadSameStmtMutEff :
  state lastTs : Nat = 0 || rpc mixMut() -> Nat: lastTs = Time.nowMs(); return lastTs

bad_srv "cannot mix server state `hits` and `setCookie(...)` in the same statement in `mixRead`" BadSameStmtReadEff :
  state hits : Nat = 0 || rpc mixRead() -> Unit: setCookie("hits", f"{hits}")

expect_err "cannot access server state `b` outside an `atomic:` block in `mixExplicit`:\n  `mixExplicit` already uses explicit `atomic:` blocks" in
server BadBareOutsideExplicitAtomic:
  state a : Nat = 0
  state b : Nat = 0
  rpc mixExplicit() -> Nat!:
    let _ = await PingApi.ping()?
    atomic: a += 1
    b += 1
    return b

expect_err "cannot access server state `hits` outside an `atomic:` block in `mixNested`" in
server BadBareOutsideExplicitAtomicNested:
  state hits : Nat = 0
  rpc mixNested(flag: Bool) -> Nat!:
    let _ = await PingApi.ping()?
    if flag:
      atomic: hits += 1
      return hits
    return 0

expect_err "cannot implicitly read server state `cached` in a `catch` fallback expression in `catchState`" in
server BadStateInCatchFallback:
  state cached : String = "fallback"
  rpc catchState() -> String!:
    let res = await PingApi.ping()
      catch _e: cached
    return res

expect_err "cannot mutate server `state` field inside a `for` loop; accumulate into a `let mut` local and assign to the state field after the loop" in
server BadInferredForStateMut:
  state total : Nat = 0
  rpc addAll(xs: Nat[]) -> Nat!:
    await Time.sleep(1ms)?
    for x in xs:
      total += x
    return total

server RouteCsrfMetaSrv:
  let hookSec = env("HOOK_SEC", "")
  get "/health": return text("ok")
  post "/mutate": return text("ok")
  post "/hook":
    requires system("hook", secret = hookSec, header = "x-hook")
    return text("ok")
  invariant csrfAudit: all r in routes: not (r.acceptsCookieSession and r.method != "GET") or r.csrfProtected
example : RouteCsrfMetaSrv.routes = #[
    { method := "GET", path := "/health", requiresAuth := false, acceptsCookieSession := true, csrfProtected := false },
    { method := "POST", path := "/mutate", requiresAuth := false, acceptsCookieSession := true, csrfProtected := true },
    { method := "POST", path := "/hook", requiresAuth := true, acceptsCookieSession := false, csrfProtected := false }] := rfl
bad_srv "`__Host-` cookies must not specify a `domain` attribute" BadHostCookieDomain : rpc f() -> Unit: setCookie("__Host-sid", "v", domain = "example.com")
bad_srv "`__Host-` cookies must use `path = \"/\"`" BadHostCookiePath : rpc f() -> Unit: setCookie("__Host-sid", "v", path = "/app")
bad_srv "`__Host-` cookies must set `secure = true`" BadHostCookieInsecure : rpc f() -> Unit: setCookie("__Host-sid", "v", secure = false)
bad_srv "invalid cookie `domain` \"localhost\": must be a valid multi-label domain" BadCookieDomainLocal : rpc f() -> Unit: setCookie("sid", "v", domain = "localhost")
bad_srv "`with header \"cookie\"` in `example badCk` does not populate `ctx.cookie(...)`; use `with cookie \"name\" = \"value\"` instead" BadWithHeaderCookie : rpc ping() -> Nat: return 1 ||
  example badCk:
    with header "cookie" = "theme=dark"
    call ping()
    expect ok(1)
bad_srv "`with header \"Cookie\"` in `example badCk` does not populate `ctx.cookie(...)`; use `with cookie \"name\" = \"value\"` instead" BadWithHeaderCookieCap : rpc ping() -> Nat: return 1 ||
  example badCk:
    with header "Cookie" = "theme=dark"
    call ping()
    expect ok(1)
bad_srv "`with cookie` in `example badCk` requires a non-empty cookie name" BadWithCookieEmpty : rpc ping() -> Nat: return 1 ||
  example badCk:
    with cookie "" = "v"
    call ping()
    expect ok(1)
server StaticOnlySrv:
  static "web/dist"
  rpc ping() -> Nat: return 1
bad_fs "`fullstack BadFsWithStatic` cannot mount `server StaticOnlySrv` because it declares `static`" BadFsWithStatic StaticOnlySrv SimpleHeadPage

enum SrvKv:
  kv(k: String, v: Nat)

server BareCatchAndForSrv:
  fn parseDefault(s: String) -> Nat:
    let n = Str.parseNat?(s) catch _: 7
    return n
  rpc pingOrRecover() -> String:
    await PingApi.ping() catch _e: return "recovered"
    return "ok"
  rpc pingSwallow() -> String:
    await PingApi.ping() catch _: ()
    return "continued"
  rpc sumEntries(entries: SrvKv[], bonus: String) -> Nat:
    let mut total = parseDefault(bonus)
    for .kv(_, v) in entries:
      total += v
    return total
  example bareCatchAndForWork:
    with http GET "https://api.example.com/ping" => error(503, "down")
    call pingOrRecover()
    expect ok("recovered")
    with http GET "https://api.example.com/ping" => error(503, "down")
    call pingSwallow()
    expect ok("continued")
    call sumEntries([.kv("a", 5), .kv("b", 12)], "bad")
    expect ok(24)
    call sumEntries([.kv("a", 5)], "3")
    expect ok(8)

bad_srv "the `catch` block must either `return` on all paths or end with a fallback value expression" BadSrvBareCatchNoRet :
  rpc go() -> String:
    await PingApi.ping() catch e:
      let _ = e
    return "done"

end ServerChecks

end
