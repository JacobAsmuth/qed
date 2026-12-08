module
prelude
public import Qed
import QedTests.CheckHelper

@[expose] public section
open Qed

namespace AuthChecks
/-- Documented OIDC auth configuration with inline metadata invariants. -/
auth CloudAuth:
  issuer    env("QED_AUTH_ISSUER", "http://127.0.0.1:8001")
  audience  env("QED_AUTH_AUDIENCE", "qed-cloud-test")
  clientId  env("QED_AUTH_CLIENT_ID", "qed-cloud-test")
  providers [email, google, github]
  origin:
    preview "https://preview.auth.test"
  session   ttl 2h
  claims:
    email    : String = ""
    role     : String = "member"
    orgId    : String?
    verified : Bool   = false
  invariant shortSession: sessionTtl <= 24h
  invariant hasGoogle: "google" in providers
  invariant notManaged: not isManaged
external BillingApi:
  base "https://billing.example.com"
  get "/status" status() -> Bool
database AuthNotesDb:
  url secret("AUTH_NOTES_DB_URL")
  dev local "test_auth_notes"
  table notes:
    id      : Nat    primaryKey
    ownerId : String immutable where 1 <= ownerId.length <= 64
    body    : String           where 1 <= body.length <= 500
    policy read, write requires some(row.ownerId) == ctx.userId
  table profiles:
    id     : String primaryKey where 1 <= id.length <= 128
    email  : String             where email.length <= 254
    logins : Nat
    policy read, write requires some(row.id) == ctx.userId
server AuthApi:
  use auth : CloudAuth
  use db   : AuthNotesDb
  origins:
    preview ["https://app.allowed.test", "https://admin.allowed.test"]
  rateLimit:
    50/ms burst 100
    200/s burst 400
    1000/m
    5000/15m
    10000/h
    100000/d
  state adminCalls : Nat = 0
  invariant nonNegCalls: adminCalls >= 0
  invariant adminOnly: mutating adminCalls requires ctx.userId != none and ctx.hasClaim("role", "admin")
  onCreateAccount(user): if 1 <= user.id.length <= 128 and user.email.length <= 254: await db.profiles.insert(id = user.id, email = user.email, logins = 0)?
  onSignIn(user): if user.email.length <= 254: await db.profiles.where(r => r.id == user.id).updateOne(r => { email = user.email, logins = r.logins + 1 })?
  rpc whoami() -> CloudAuth.User!:
    requires ctx.userId != none
    if let some(u) = CloudAuth.fromCtx(ctx): return u
    return fail(.unauthorized)
  rpc getProfile() -> AuthNotesDb.profiles?!:
    requires ctx.userId != none
    if let some(uid) = ctx.userId: return await db.profiles.where(r => r.id == uid).findOne()?
    return none
  rpc doubleLogins() -> AuthNotesDb.profiles?!:
    requires ctx.userId != none
    if let some(uid) = ctx.userId: return await db.profiles.where(r => r.id == uid).updateOne({ logins *= 2, })?
    return none
  rpc adminAction() -> Nat!:
    requires ctx.userId != none, ctx.hasClaim("role", "admin")
    adminCalls += 1
    return adminCalls
  rpc pingBilling() -> Bool!: return await BillingApi.status()?
  rpc whoamiUser() -> String!:
    requires auth(user)
    return f"{user.id}:{user.role}"
  rpc approveInteractive() -> String!:
    requires auth(user), ctx.isSession, user.emailVerified
    return user.id
  let sysOidcIssuer = env("QED_SYS_OIDC_ISSUER", "http://127.0.0.1:8001")
  let sysOidcAud    = env("QED_SYS_OIDC_AUD", "sys-cron-aud")
  let sysOidcEmail  = env("QED_SYS_OIDC_EMAIL", "admin@qed.dev")
  post "/internal/oidc-cron":
    requires system("cron", oidc = sysOidcIssuer, audience = sysOidcAud, email = sysOidcEmail)
    return json({ ok = true, principal = "cron", isAuth = ctx.isAuthenticated })
  post "/internal/oidc-serverless":
    requires system("ci", oidc = sysOidcIssuer, audience = sysOidcAud, sub = "usr_admin", header = "x-serverless-authorization")
    return json({ ok = true, principal = "ci" })
/-- Documented app router. -/
router AuthRoute:
  home      = "/"
  dashboard = "/dashboard"
  project   = "/projects/:slug"
component AuthShell:
  session user
  state status = "ready"
  view: <main><h1>Auth Test</h1><a href={CloudAuth.loginUrl("/dashboard")}>Sign in</a><a href={CloudAuth.loginUrl(AuthRoute.dashboard)}>Sign in typed</a><a href={CloudAuth.logoutUrl("/")}>Sign out</a><a href={CloudAuth.logoutUrl(AuthRoute.home)}>Sign out typed</a><p>{status}</p></main>
/-- Documented fullstack application wiring. -/
fullstack AuthApp:
  server AuthApi
  client AuthShell
  title "Auth Test App"
check_decls [CloudAuth.shortSession, CloudAuth.hasGoogle, CloudAuth.notManaged,
  Qed.Auth.validateJwtClaims_rejects_multi_aud_missing_azp, Qed.Auth.validateJwtClaims_rejects_wrong_azp,
  Qed.Auth.validateJwtClaims_rejects_multi_aud_wrong_azp,
  Qed.Auth.validateJwtClaims_rejects_missing_iat, Qed.Auth.validateJwtClaims_rejects_future_iat,
  Qed.Auth.validateJwtClaims_rejects_stale_iat, Qed.Auth.validateJwtClaims_rejects_nbf,
  Qed.Auth.validateJwtClaims_rejects_wrong_nonce, Qed.Server.SetCookie.effective_host_invariants,
  Qed.Server.SetCookie.effectiveSecure_secure_prefix, Qed.Server.SetCookie.clear_invariants,
  Qed.Server.SetCookie.clear_host_invariants, Qed.Server.AuthToken.rlsSessionTriple_nonUser_none,
  Qed.Server.Webhook.splitHttpsOriginAndPath_query_fragment,
  Qed.Cloud.isValidCorsOrigin_rejects_wildcard, Qed.Cloud.isValidCorsOrigin_prod_rejects_http_localhost,
  Qed.Cloud.isValidRelProjectPath_rejects_traversal, Qed.Cloud.resolveCorsOrigins_dev_stripped_even_with_devFlag,
  Qed.Cloud.resolveCorsOrigins_nondev_ignores_dev_env, Qed.Cloud.isValidCsp_rejects_unsafe_eval_and_wildcards,
  Qed.Cloud.resolveAuthOrigin_dev_stripped, Qed.Cloud.resolveAuthOrigin_nondev_ignores_dev_env,
  Qed.Cloud.isValidRateLimits_rejects_dup_window_and_zero]
expect_err "Invariant `BadAuthInv.tooShort` failed" in
  auth BadAuthInv:
    managed [google]
    session ttl 1h
    invariant tooShort: sessionTtl <= 1m
expect_err "requires whole seconds (got `500ms`)" in
  auth BadAuthSubSec:
    managed [google]
    session ttl 500ms
example : Qed.LawfulJson CloudAuth.User × Qed.LawfulProto CloudAuth.User := (inferInstance, inferInstance)
example : Qed.Auth.parseJwtAlg "none" = none ∧ Qed.Auth.parseJwtAlg "HS256" = none ∧ Qed.Auth.isSafeReturnTo "//evil.com" = false ∧ Qed.Auth.isSafeReturnTo "javascript:alert(1)" = false ∧
    (CloudAuth.loginUrl "//evil.com").raw = (CloudAuth.loginUrl "/").raw ∧ (CloudAuth.logoutUrl "//evil.com").raw = (CloudAuth.logoutUrl "/").raw ∧ (CloudAuth.loginUrl).raw = (CloudAuth.loginUrl "/").raw :=
  ⟨Qed.Auth.parseJwtAlg_rejects_none, Qed.Auth.parseJwtAlg_rejects_hs256, Qed.Auth.isSafeReturnTo_rejects_protocol_relative, Qed.Auth.isSafeReturnTo_rejects_javascript, rfl, rfl, rfl⟩
bad_srv "`onSignIn` in `server MissingAuthServer` requires `use auth : <Auth>`" MissingAuthServer : onSignIn(user): pass
bad_srv "invalid `origins` origin `*` in `server BadWildcardOrigin`" BadWildcardOrigin : origins ["*"] || rpc ok() -> Nat: return 1
bad_srv "loopback/local origins are only allowed under `dev [...]` inside `origins:`" BadInlineDevOrigin : origins ["http://localhost:5173"] || rpc ok() -> Nat: return 1
bad_srv "invalid `prod` origin `https://localhost:5173` in `server BadProdLocalhost`" BadProdLocalhost :
  origins:
    prod ["https://localhost:5173"]
  || rpc ok() -> Nat: return 1
bad_srv "invalid `prod` origin `https://app.example.com/` in `server BadTrailingSlash`" BadTrailingSlash :
  origins:
    prod ["https://app.example.com/"]
  || rpc ok() -> Nat: return 1
bad_srv "invalid `dev` origin `http://evil.example.com` in `server BadDevHttp`" BadDevHttp :
  origins:
    dev ["http://evil.example.com"]
  || rpc ok() -> Nat: return 1
bad_srv "invalid `client` path `../escape.ts` in `server BadClientEscape`" BadClientEscape : client "../escape.ts" || rpc ok() -> Nat: return 1
bad_srv "invalid `client` path `web/api.js` in `server BadClientExt`" BadClientExt : client "web/api.js" || rpc ok() -> Nat: return 1
bad_srv "invalid `static` directory `/etc` in `server BadStaticAbs`" BadStaticAbs : static "/etc" || rpc ok() -> Nat: return 1
bad_srv "invalid `static` directory `web/dist/` in `server BadStaticSlash`" BadStaticSlash : static "web/dist/" || rpc ok() -> Nat: return 1
bad_svc "only `use`, `let ... = env(...)/secret(...)`, `fn`, `example`, and `invariant` declarations are allowed in stateless `service BadSvcOrigins`" BadSvcOrigins : origins ["https://app.example.com"] || fn ok() -> Nat: return 1
bad_srv "invalid `csp` policy in `server BadCspEval`" BadCspEval : csp "default-src 'self'; script-src 'unsafe-eval'" || rpc ok() -> Nat: return 1
bad_srv "invalid `csp` policy in `server BadCspStar`" BadCspStar : csp "script-src *" || rpc ok() -> Nat: return 1
bad_srv "invalid `csp` policy in `server BadCspHttp`" BadCspHttp : csp "default-src http://example.com" || rpc ok() -> Nat: return 1
bad_srv "invalid `rateLimit` (0/s burst 0) in `server BadRlZero`" BadRlZero :
  rateLimit:
    0/s
  || rpc ok() -> Nat: return 1
bad_srv "invalid `rateLimit` (10/s burst 0) in `server BadRlBurstZero`" BadRlBurstZero :
  rateLimit:
    10/s burst 0
  || rpc ok() -> Nat: return 1
bad_srv "invalid `rateLimit` (10/0s burst 10) in `server BadRlZeroWin`" BadRlZeroWin :
  rateLimit:
    10/0s
  || rpc ok() -> Nat: return 1
bad_srv "invalid `rateLimit` (10/31d burst 10) in `server BadRlHugeWin`" BadRlHugeWin :
  rateLimit:
    10/31d
  || rpc ok() -> Nat: return 1
bad_srv "unknown duration unit `bogus` in `rateLimit`" BadRlBadUnit :
  rateLimit:
    10/bogus
  || rpc ok() -> Nat: return 1
bad_srv "duplicate window `60s` in `rateLimit` of `server BadRlDupWin`" BadRlDupWin :
  rateLimit:
    10/m
    50/60s
  || rpc ok() -> Nat: return 1
bad_srv "too many `rateLimit` rules in `server BadRlTooMany`" BadRlTooMany :
  rateLimit:
    1/ms
    2/s
    3/2s
    4/5s
    5/10s
    6/m
    7/5m
    8/h
    9/d
  || rpc ok() -> Nat: return 1
bad_srv "duplicate `rateLimit` clause in `server BadRlDupClause`" BadRlDupClause :
  rateLimit:
    10/s
  ||
  rateLimit:
    100/m
  || rpc ok() -> Nat: return 1
bad_srv "invalid `proxyHops 9` in `server BadProxyHops`" BadProxyHops : proxyHops 9 || rpc ok() -> Nat: return 1
bad_srv "`loopback` origins in `server BadProdLoopback` are only allowed under `dev loopback`" BadProdLoopback :
  origins:
    prod loopback
  || rpc ok() -> Nat: return 1
bad_ext "invalid `dev base` origin `https://evil.example.com` in `external BadExtDevBase`" BadExtDevBase : base "https://api.example.com" || dev base "https://evil.example.com" || get "/x" x() -> String
expect_err "invalid `origin` origin `http://localhost:8000` in `auth BadAuthInlineDev`" in
  auth BadAuthInlineDev:
    managed [google]
    origin "http://localhost:8000"
expect_err "invalid `prod` origin `https://app.example.com/` in `auth BadAuthTrailing`" in
  auth BadAuthTrailing:
    managed [google]
    origin:
      prod "https://app.example.com/"
expect_err "`user` is not in scope: bare `requires auth` only enforces authentication without binding a variable; write `requires auth(user)` to bind `user`" in
server BadBareAuthUser:
  use auth : CloudAuth
  rpc me() -> String!:
    requires auth
    return user.id
end AuthChecks

end
