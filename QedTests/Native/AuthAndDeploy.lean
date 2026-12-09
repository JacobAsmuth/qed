module
prelude
public import Qed.Prelude
import Qed.Auth.Oidc
import Qed.Server.Native
import Qed.Deploy
import Cli.DevAuth
import QedTests.Native.Harness
import QedTests.AuthChecks
import QedTests.ServerChecks
open Qed.Auth Qed.Auth.Oidc Qed.Server QedTests.Native

namespace QedTests.Native.AuthAndDeploy

private def stripHostPrefix (url : String) : String :=
  match url.splitOn "://" with
  | [_, rest] => match rest.splitOn "/" with | _ :: segs => "/" ++ String.intercalate "/" segs | [] => "/"
  | _ => url

private def testCryptoAndJwtCore (c : TestChecker) : IO Unit := do
  c.expectOk "ecP256Keygen succeeds" (← Prim.ecP256Keygen) fun (pkcs8, pubX, pubY) => do
    c.check "ecP256Keygen produces 32B X/Y" (pubX.size == 32 && pubY.size == 32)
    let kp : Qed.Cli.DevAuth.DevAuthKeypair := { kid := "k1", pkcs8Der := pkcs8, xB64 := base64UrlEncode pubX, yB64 := base64UrlEncode pubY }
    let (jwk, nowSec) := (JwkKey.ecP256 "k1" pubX pubY, (← Prim.nowMs).toNat / 1000)
    c.expectOk "signDevIdToken succeeds" (← Qed.Cli.DevAuth.signDevIdToken kp "https://idp.test" "usr_42" "aud_app" "nonce_xyz" "alice@test.dev" "admin" "org_7" true 600) fun jwt => do
      let vcfg : OidcValidationCfg := { issuer := "https://idp.test", audience := "aud_app", clientId? := some "aud_app", expectedNonce? := some "nonce_xyz" }
      c.expectOk "ES256 JWK verify valid JWT" (← verifyJwtWithKeys vcfg #[jwk] jwt nowSec) fun vc => do
        let u := AuthChecks.CloudAuth.fromClaims vc.claims
        c.checkEq "ES256 extracted claims (sub, role, orgId, email, verified)" (u.id, u.role, u.orgId, u.email, u.verified) ("usr_42", "admin", some "org_7", "alice@test.dev", true)
      let signCustom (hdrJson claimsJson : Qed.Json) : IO String := do
        let si := s!"{base64UrlEncode (Qed.Json.render hdrJson).toUTF8}.{base64UrlEncode (Qed.Json.render claimsJson).toUTF8}"
        match ← Prim.ecP256Sign pkcs8 si.toUTF8 with | .ok sig => return s!"{si}.{base64UrlEncode sig}" | .error _ => return ""
      let stdHdr : Qed.Json := .obj [("alg", .str "ES256"), ("typ", .str "JWT"), ("kid", .str "k1")]
      let mkClaims (extra : List (String × Qed.Json)) (aud : Qed.Json := .str "aud_app") (iat? : Option Nat := some nowSec) : Qed.Json :=
        .obj ([("iss", .str "https://idp.test"), ("sub", .str "usr_42"), ("aud", aud), ("exp", Qed.toJson (nowSec + 600))] ++
          (iat?.elim [] fun t => [("iat", Qed.toJson t)]) ++ extra)
      let multiAud : Qed.Json := .arr [.str "aud_app", .str "other_app"]
      let multiOkTok ← signCustom stdHdr (mkClaims [("azp", .str "aud_app")] multiAud)
      let multiNoAzp ← signCustom stdHdr (mkClaims [] multiAud)
      let multiBadAzp ← signCustom stdHdr (mkClaims [("azp", .str "other_app")] multiAud)
      let singleBadAzp ← signCustom stdHdr (mkClaims [("azp", .str "other_app")])
      let noIatTok ← signCustom stdHdr (mkClaims [] (.str "aud_app") none)
      let futureIatTok ← signCustom stdHdr (mkClaims [] (.str "aud_app") (some (nowSec + 600)))
      let staleIatTok ← signCustom stdHdr (mkClaims [] (.str "aud_app") (some (if nowSec > 5000 then nowSec - 5000 else 0)))
      let futureNbfTok ← signCustom stdHdr (mkClaims [("nbf", Qed.toJson (nowSec + 600))])
      let critHdrTok ← signCustom (.obj [("alg", .str "ES256"), ("kid", .str "k1"), ("crit", .arr [.str "exp"])]) (mkClaims [])
      let vcfgNoNonce : OidcValidationCfg := { issuer := "https://idp.test", audience := "aud_app", clientId? := some "aud_app" }
      c.check "JWT multi-aud with matching azp accepted" (← verifyJwtWithKeys vcfgNoNonce #[jwk] multiOkTok nowSec).isOk
      let noneTok := s!"{base64UrlEncode "{\"alg\":\"none\",\"typ\":\"JWT\"}".toUTF8}.{base64UrlEncode "{\"iss\":\"https://idp.test\",\"sub\":\"admin\",\"aud\":\"aud_app\",\"exp\":9999999999}".toUTF8}.sig"
      forList [("wrong audience", { vcfg with audience := "other_app" }, jwt, nowSec), ("wrong issuer", { vcfg with issuer := "https://evil.test" }, jwt, nowSec),
          ("wrong nonce", { vcfg with expectedNonce? := some "wrong" }, jwt, nowSec), ("expired token", vcfg, jwt, nowSec + 10000),
          ("tampered signature", vcfg, jwt ++ "A", nowSec), ("alg:none", vcfg, noneTok, nowSec),
          ("padded base64url", vcfgNoNonce, multiOkTok ++ "=", nowSec),
          ("multi-aud missing azp", vcfgNoNonce, multiNoAzp, nowSec), ("multi-aud wrong azp", vcfgNoNonce, multiBadAzp, nowSec),
          ("single-aud wrong azp", vcfgNoNonce, singleBadAzp, nowSec), ("missing iat", vcfgNoNonce, noIatTok, nowSec),
          ("future iat", vcfgNoNonce, futureIatTok, nowSec), ("stale iat", vcfgNoNonce, staleIatTok, nowSec),
          ("future nbf", vcfgNoNonce, futureNbfTok, nowSec), ("crit header", vcfgNoNonce, critHdrTok, nowSec)] fun (lbl, cfg, tok, ts) => do
        c.check s!"JWT {lbl} rejected" (!(← verifyJwtWithKeys cfg #[jwk] tok ts).isOk)
      -- System M2M OIDC: GCP Cloud Scheduler shape (`azp` = SA unique id != `aud`), caching, key rotation, 503 outage, 500 non-HTTPS
      c.expectOk "ecP256Keygen rotated key succeeds" (← Prim.ecP256Keygen) fun (pkcs8_2, pubX2, pubY2) => do
        let signWith (sk : ByteArray) (hdrJson claimsJson : Qed.Json) : IO String := do
          let si := s!"{base64UrlEncode (Qed.Json.render hdrJson).toUTF8}.{base64UrlEncode (Qed.Json.render claimsJson).toUTF8}"
          match ← Prim.ecP256Sign sk si.toUTF8 with | .ok sig => return s!"{si}.{base64UrlEncode sig}" | .error _ => return ""
        let gcpTok ← signWith pkcs8 stdHdr (.obj [("iss", .str "https://accounts.google.com"), ("aud", .str "https://svc.a.run.app/cron"),
          ("azp", .str "112233445566778899"), ("sub", .str "112233445566778899"), ("email", .str "scheduler@proj.iam.gserviceaccount.com"),
          ("email_verified", .bool true), ("iat", Qed.toJson nowSec), ("exp", Qed.toJson (nowSec + 3600))])
        let gcpMultiBadAzp ← signWith pkcs8 stdHdr (.obj [("iss", .str "https://accounts.google.com"), ("aud", .arr [.str "https://svc.a.run.app/cron", .str "https://other.run.app"]),
          ("azp", .str "112233445566778899"), ("sub", .str "112233445566778899"), ("iat", Qed.toJson nowSec), ("exp", Qed.toJson (nowSec + 3600))])
        let rotTok ← signWith pkcs8_2 (.obj [("alg", .str "ES256"), ("typ", .str "JWT"), ("kid", .str "k2")]) (.obj [("iss", .str "https://accounts.google.com"),
          ("aud", .str "https://svc.a.run.app/cron"), ("sub", .str "sa_rot"), ("email", .str "scheduler@proj.iam.gserviceaccount.com"),
          ("email_verified", .bool true), ("iat", Qed.toJson nowSec), ("exp", Qed.toJson (nowSec + 3600))])
        let jwksFetches ← IO.mkRef (0 : Nat); let rotated ← IO.mkRef false
        let gcpDisc := "{\"issuer\":\"https://accounts.google.com\",\"jwks_uri\":\"https://accounts.google.com/jwks\"}"
        let jwk1 := s!"\{\"kty\":\"EC\",\"crv\":\"P-256\",\"alg\":\"ES256\",\"use\":\"sig\",\"kid\":\"k1\",\"x\":\"{kp.xB64}\",\"y\":\"{kp.yB64}\"}"
        let jwk2 := s!"\{\"kty\":\"EC\",\"crv\":\"P-256\",\"alg\":\"ES256\",\"use\":\"sig\",\"kid\":\"k2\",\"x\":\"{base64UrlEncode pubX2}\",\"y\":\"{base64UrlEncode pubY2}\"}"
        let mockGcp : HttpExecFn := fun _ url _ _ _ => do
          if url == "https://accounts.google.com/.well-known/openid-configuration" then return .ok (200, gcpDisc.toUTF8, #[])
          else if url == "https://accounts.google.com/jwks" then
            jwksFetches.modify (· + 1)
            let ks := if ← rotated.get then s!"[{jwk1},{jwk2}]" else s!"[{jwk1}]"
            return .ok (200, s!"\{\"keys\":{ks}}".toUTF8, #[])
          else return .error "unexpected URL"
        let sysCache ← mkSystemOidcCache
        c.expectOk "[sys-oidc-unit] GCP token with azp != aud accepted" (← verifySystemOidcJwt mockGcp (some sysCache) false "https://accounts.google.com" "https://svc.a.run.app/cron" gcpTok) fun cl =>
          c.checkEq "[sys-oidc-unit] extracted sub/email/verified" (cl.sub, cl.email?, cl.emailVerified) ("112233445566778899", some "scheduler@proj.iam.gserviceaccount.com", true)
        let r2 ← verifySystemOidcJwt mockGcp (some sysCache) false "https://accounts.google.com" "https://svc.a.run.app/cron" gcpTok
        let f2 ← jwksFetches.get
        c.check "[sys-oidc-unit] 2nd verification hits JWKS cache" (r2.isOk && f2 == 1)
        rotated.set true
        let r3 ← verifySystemOidcJwt mockGcp (some sysCache) false "https://accounts.google.com" "https://svc.a.run.app/cron" rotTok
        let f3 ← jwksFetches.get
        c.check "[sys-oidc-unit] unknown kid triggers JWKS refresh and verifies rotated key" (r3.isOk && f3 == 2)
        let errCode (r : Except ApiError OidcTokenClaims) : Nat := match r with | .error e => e.code | .ok _ => 200
        let failHttp : HttpExecFn := fun _ _ _ _ _ => pure (.error "connection refused")
        c.checkEq "[sys-oidc-unit] multi-aud wrong azp rejected 401" (errCode (← verifySystemOidcJwt mockGcp (some sysCache) false "https://accounts.google.com" "https://svc.a.run.app/cron" gcpMultiBadAzp)) 401
        c.checkEq "[sys-oidc-unit] alg:none rejected 401 without network" (errCode (← verifySystemOidcJwt failHttp none false "https://accounts.google.com" "https://svc.a.run.app/cron" noneTok)) 401
        c.checkEq "[sys-oidc-unit] upstream JWKS failure returns 503" (errCode (← verifySystemOidcJwt failHttp none false "https://accounts.google.com" "https://svc.a.run.app/cron" gcpTok)) 503
        c.checkEq "[sys-oidc-unit] http:// issuer fails closed 500 in prod" (errCode (← verifySystemOidcJwt mockGcp none false "http://127.0.0.1:8001" "https://svc.a.run.app/cron" gcpTok)) 500
    let badJwkAlg : Qed.Json := .obj [("kty", .str "EC"), ("crv", .str "P-256"), ("alg", .str "RS256"), ("x", .str kp.xB64), ("y", .str kp.yB64)]
    let badJwkOps : Qed.Json := .obj [("kty", .str "EC"), ("crv", .str "P-256"), ("key_ops", .arr [.str "sign"]), ("x", .str kp.xB64), ("y", .str kp.yB64)]
    let nulSubClaims : Qed.Json := .obj [("iss", .str "https://idp.test"), ("sub", .str "u\x00bad"), ("aud", .str "app"), ("exp", Qed.toJson (9999999999 : Nat)), ("iat", Qed.toJson (1700000000 : Nat))]
    c.checkAll [
      ("parseJwk rejects EC key with alg=RS256", (parseJwk badJwkAlg).isNone),
      ("parseJwk rejects key_ops without verify", (parseJwk badJwkOps).isNone),
      ("parseJwtClaims rejects NUL in sub", !(parseJwtClaims nulSubClaims).isOk)]
  let sample := "hello+/world=123\x00\xff".toUTF8; let enc := base64UrlEncode sample
  c.checkAll [
    ("base64url has no + / =", !enc.contains "+" && !enc.contains "/" && !enc.contains "="),
    ("base64url round-trip", base64UrlDecode enc == .ok sample),
    ("DeployManifest rejects bad version", !({ version := 2 } : Qed.Deploy.DeployManifest).validate.isOk),
    ("DeployManifest rejects unsafe auth callback", !(Qed.Deploy.validateAuthManifest { name := "Bad", issuerEnv := "QED_AUTH_ISSUER", audienceEnv := "QED_AUTH_AUDIENCE", callbackPath := "//evil.com/cb" }).isOk),
    ("RequestCtx.isAuthenticated rejects unverified Bearer token", !({ bearerToken := some "forged-invalid-token", headers := [("authorization", "Bearer forged-invalid-token")] } : Qed.Server.RequestCtx).isAuthenticated),
    ("RequestCtx.isAuthenticated accepts verified userId", (Qed.Server.RequestCtx.forUser "usr_alice").isAuthenticated),
    ("CloudAuth URLs, AuthRoute, sanitizeReturnTo, fromCtx, & parseJwtClaims email_verified",
      isSafeReturnTo "/dashboard?tab=1" && (AuthChecks.CloudAuth.logoutUrl "/bye").raw == "/_qed/auth/logout?returnTo=%2Fbye" &&
      (AuthChecks.CloudAuth.loginUrl AuthChecks.AuthRoute.dashboard).raw == (AuthChecks.CloudAuth.loginUrl "/dashboard").raw &&
      (AuthChecks.CloudAuth.loginUrl (AuthChecks.AuthRoute.project "demo")).raw == (AuthChecks.CloudAuth.loginUrl "/projects/demo").raw &&
      (AuthChecks.CloudAuth.logoutUrl AuthChecks.AuthRoute.home).raw == (AuthChecks.CloudAuth.logoutUrl "/").raw &&
      AuthChecks.AuthRoute.dashboard.toPath == "/dashboard" && (AuthChecks.AuthRoute.project "demo").toPath == "/projects/demo" &&
      (AuthChecks.AuthRoute.project "demo").toUrl.raw == "/projects/demo" && AuthChecks.AuthRoute.fromPath "/projects/demo?tab=1" == some (.project "demo") &&
      toString (AuthChecks.AuthRoute.project "demo") == "/projects/demo" && s!"https://qed.cloud{AuthChecks.AuthRoute.project "demo"}" == "https://qed.cloud/projects/demo" &&
      sanitizeReturnTo (some "//evil.com") == "/" && sanitizeReturnTo (some "/dashboard") == "/dashboard" &&
      AuthChecks.CloudAuth.fromCtx (Qed.Server.RequestCtx.forUser "u1" [("email", "a@b.c"), ("role", "admin"), ("orgId", "org_1"), ("email_verified", "true")]) == some { id := "u1", emailVerified := true, email := "a@b.c", role := "admin", orgId := some "org_1", verified := true } &&
      (match parseJwtClaims (.obj [("iss", .str "https://idp.test"), ("sub", .str "u1"), ("aud", .str "app"), ("exp", Qed.toJson (9999999999 : Nat)), ("email_verified", .str "true")]) with | .ok jc => !jc.emailVerified && jc.claim "email_verified" == some "false" | .error _ => false) &&
      (match parseJwtClaims (.obj [("iss", .str "https://idp.test"), ("sub", .str "u1"), ("aud", .str "app"), ("exp", Qed.toJson (9999999999 : Nat)), ("email_verified", .bool true)]) with | .ok jc => jc.emailVerified && jc.claim "email_verified" == some "true" | .error _ => false))]
  let (testSecret, txBody) := ("qed-test-session-secret-32-bytes", "tx1.1700000600.eyJzdGF0ZSI6IjEyMyJ9")
  let v2Tok ← signSessionCookieV2 testSecret { userId := "usr_alice", claims := [("role", "admin")] } 60
  let signHex (msg : String) : IO String := return Qed.Proto.encodeHex (← Prim.hmacSha256 testSecret.toUTF8 msg.toUTF8)
  let txDomTok := s!"{txBody}.{← signHex s!"qed-tx:{txBody}"}"
  forList [("raw-signed tx1.* cookie", s!"{txBody}.{← signHex txBody}", 1700000000), ("domain-separated tx1.* cookie", txDomTok, 1700000000),
      ("qed-tx: prefixed tx1.* replay", s!"qed-tx:{txDomTok}", 1700000000), ("NUL-separated qed-tx\\0 replay", s!"qed-tx\x00{txBody}.{← signHex s!"qed-tx\x00{txBody}"}", 1700000000), ("expired v2.* cookie", v2Tok, 9999999999)] fun (lbl, tok, now) => do
    c.checkEq s!"verifyUserTokenWithNow rejects {lbl}" (← Qed.Server.Native.verifyUserTokenWithNow [testSecret] tok now) none
  c.checkEq "verifySessionCookieV2 rejects expired v2.* cookie" (← verifySessionCookieV2 [testSecret] v2Tok 9999999999) none
  let (legacyTok, expV1Tok, nulV1Tok) := (← signLegacySessionToken testSecret "usr_legacy", ← signExpiringSessionToken testSecret "usr_v1" 1700003600, ← signExpiringSessionToken testSecret "usr\x00bad" 1700003600)
  forList [("always rejects legacy non-expiring token", legacyTok, none),
      ("accepts valid expiring v1 token", expV1Tok, some "usr_v1"),
      ("rejects NUL byte in v1 uid", nulV1Tok, none)] fun (lbl, tok, want) => do
    c.checkEq s!"verifyUserTokenWithNow {lbl}" (← Qed.Server.Native.verifyUserTokenWithNow [testSecret] tok 1700000000) want
  let badHostCk : SetCookie := { name := "__Host-sid", value := "v", path := "/admin", secure := false, domain? := some "app.example.com" }
  let clrDefault := SetCookie.clear "sid"
  let clrHost := SetCookie.clear "__Host-sid" "/admin" false
  let wildReq : Qed.Server.Http.ParsedReqHead := { keepAlive := true, headers := #[], method := "POST", target := "/x", isHttp11 := true, contentLen := 0, origin? := some "https://evil.test", hasCookie := true }
  c.checkAll [
    ("isOriginExplicitlyAllowed exact, CI, list, wildcard, reject",
      Native.isOriginExplicitlyAllowed "https://a.test, https://b.test" "https://a.test" &&
      Native.isOriginExplicitlyAllowed "https://a.test, https://b.test" "HTTPS://B.TEST" &&
      Native.isOriginExplicitlyAllowed "*" "https://any.test" &&
      !Qed.Server.Http.isOriginExplicitlyAllowed "*" "https://any.test" false &&
      !Native.isOriginExplicitlyAllowed "https://a.test" "https://evil.test" &&
      !Native.isOriginExplicitlyAllowed "" "https://a.test"),
    ("SetCookie __Host- / __Secure- / clear / domain hardening",
      !badHostCk.isValid && badHostCk.effectiveDomain?.isNone && badHostCk.effectivePath == "/" && badHostCk.effectiveSecure &&
      !badHostCk.render.contains "Domain=" && badHostCk.render.contains "; Path=/" && badHostCk.render.contains "; Secure" &&
      clrDefault.render.contains "; Max-Age=0" && clrDefault.render.contains "; Secure" &&
      clrHost.path == "/" && clrHost.secure && clrHost.domain?.isNone &&
      isValidCookieDomain "app.example.com" && isValidCookieDomain ".example.com" &&
      !isValidCookieDomain "localhost" && !isValidCookieDomain "127.0.0.1" && !isValidCookieDomain "bad..com"),
    ("isLoopbackHost & HTTPS Origin enforcement & wildcard+cookie block",
      !Net.isLoopbackHost "localhost.evil.com" && !Net.isLoopbackHost "127.0.0.1.evil.com" &&
      Net.isLoopbackHost "localhost:3000" && Net.isLoopbackHost "[::1]:8080" &&
      !Http.isOriginMatchingHost "http://app.example.com" "app.example.com" true &&
      Http.isOriginMatchingHost "https://app.example.com" "app.example.com" true &&
      Http.isOriginMatchingHost "http://127.0.0.1:8000" "127.0.0.1:8000" true &&
      !(Http.checkOriginAndFetchSite wildReq (some "*") false "RPC").isOk &&
      (Http.checkOriginAndFetchSite { wildReq with hasCookie := false } (some "*") false "RPC").isOk),
    ("applyCorsHeaders wildcard CORS adds CORP cross-origin + Vary: Origin",
      let hdrs := Http.applyCorsHeaders [("Cache-Control", "public")] [("Access-Control-Allow-Origin", "*")]
      let hdrs2 := Http.applyCorsHeaders [("Vary", "Accept-Encoding")] [("Access-Control-Allow-Origin", "*")]
      hdrs.any (fun (k, v) => k == "Cross-Origin-Resource-Policy" && v == "cross-origin") &&
      hdrs.any (fun (k, v) => k == "Vary" && v == "Origin") &&
      hdrs2.any (fun (k, v) => k == "Vary" && v == "Accept-Encoding, Origin")),
    ("splitHttpsOriginAndPath strips fragment and splits query",
      Qed.Server.Webhook.splitHttpsOriginAndPath "https://api.example.com?a=1#frag" == ("https://api.example.com", "/?a=1") &&
      Qed.Server.Webhook.splitHttpsOriginAndPath "https://api.example.com/v1#frag" == ("https://api.example.com", "/v1"))]

private def testOidcFlowAndDeployManifest (c : TestChecker) : IO Unit :=
  withDevApp c "QedTests.AuthChecks" fun outDir => do
    c.check "buildDevApp QedTests.AuthChecks succeeded" true
    let manifestPath := outDir ++ "/qed_deploy.json"; let existsM ← (System.FilePath.mk manifestPath).pathExists
    c.check "qed_deploy.json emitted on build" existsM
    if existsM then
      c.expectOk "qed_deploy.json valid JSON" (Qed.Json.parse (← IO.FS.readFile manifestPath)) fun j => do
        forList [("mode is fullstack", "mode", "fullstack"), ("csp matches defaultCsp", "csp", Qed.Server.defaultCsp),
            ("auth.name", "auth.name", "CloudAuth"), ("auth.callbackPath", "auth.callbackPath", "/_qed/auth/callback"),
            ("auth.origins.preview", "auth.origins.preview", "https://preview.auth.test")] fun (lbl, p, want) => c.checkJsonStr s!"manifest {lbl}" j p want
        forList [("auth.claims has 4 typed claims", "auth.claims", fun xs : List Qed.Json => xs.length == 4),
            ("auth.providers has 3 providers", "auth.providers", (·.length == 3)), ("egress contains BillingApi origin", "egress", (·.any (·.str? == some "https://billing.example.com"))),
            ("databases contains AuthNotesDb", "databases", (·.any (·.pathStr? "name" == some "AuthNotesDb"))), ("secrets contains AUTH_NOTES_DB_URL", "secrets", (·.any (·.str? == some "AUTH_NOTES_DB_URL"))),
            ("server.origins.preview contains app.allowed.test", "server.origins.preview", (·.any (·.str? == some "https://app.allowed.test")))] fun (lbl, p, pred) =>
          c.checkJsonArr s!"manifest {lbl}" j p pred
    runTasks [
      checkLeakGate c "QedTests.AuthChecks" #["AuthChecks.CloudAuth.config", "AuthChecks.CloudAuth.secrets"],
      (do
        let withDevAuth (k : UInt16 → IO Unit) : IO Unit := do
          match ← Qed.Cli.DevAuth.startDevAuthServer 0 with
          | .error e => c.check "dev-auth started cleanly in-process" false e
          | .ok (h, p) => try c.check "dev-auth started cleanly in-process" (p != 0); k p finally Prim.stopNative h
        withDevAuth fun devAuthPort => do
          c.checkHttp "dev-auth discovery" (← httpReq devAuthPort "GET" "/.well-known/openid-configuration") (contains := ["ES256", "S256"])
          c.checkHttp "dev-auth JWKS" (← httpReq devAuthPort "GET" "/jwks.json") (contains := ["\"P-256\""])
          let issuerUrl := s!"http://127.0.0.1:{devAuthPort}"
          let postTokenForm (pairs : List (String × String)) := httpReq devAuthPort "POST" "/token" #[("Content-Type", "application/x-www-form-urlencoded")] (encodeFormBody pairs).toUTF8
          withTestPgDb c "AuthApp test PostgreSQL database provisioned" "auth_notes" fun authDbUrl => do
            match ← Db.MigrateExec.executeMigrationPlan authDbUrl (Db.Migrate.DbSchemaSnap.ofDbConfig AuthChecks.AuthNotesDb.config [] true) with
            | .error e => c.check "AuthApp test DB migrated" false e; return
            | .ok _ => c.check "AuthApp test DB migrated" true
            withNativeServer c "AuthApp native server started cleanly" outDir #[("QED_AUTH_ISSUER", some issuerUrl), ("QED_AUTH_AUDIENCE", some "qed-cloud-test"),
                ("QED_AUTH_CLIENT_ID", some "qed-cloud-test"), ("QED_SYS_OIDC_ISSUER", some issuerUrl), ("QED_SYS_OIDC_AUD", some "sys-cron-aud"),
                ("QED_SYS_OIDC_EMAIL", some "admin@qed.dev"), ("AUTH_NOTES_DB_URL", some authDbUrl)] (dev := true) (workers := 0) fun appProc => do
              c.checkStatus "unauthenticated /_qed/auth/me returns 401" (← httpReq appProc.port "GET" "/_qed/auth/me") 401
              c.checkHttp "GET /_qed/auth/login open-redirect test" (← httpReq appProc.port "GET" "/_qed/auth/login?returnTo=//evil.com") (status? := some 302)
                (extra := fun r => let loc := (r.header? "location").getD ""; c.check "login redirects to dev-auth /authorize with PKCE S256" (loc.startsWith (issuerUrl ++ "/authorize") && loc.contains "code_challenge_method=S256"))
              let authRpc (fn : String) (tok? : Option String := none) (extraHdrs : Array (String × String) := #[]) := httpRpc appProc.port "AuthApi" fn (Qed.Proto.encode ()) tok? extraHdrs
              let aliceParams := "&auto=1&sub=usr_alice&role=admin&email=alice%40qed.dev&orgId=org_42"
              let doOidcLogin (tag returnTo queryExtra : String) (fullChecks : Bool := false) : IO String := do
                let .ok r1 ← httpReq appProc.port "GET" s!"/_qed/auth/login?returnTo={returnTo}" | c.check s!"{tag} login step 1" false; return ""
                if fullChecks then c.checkEq s!"{tag} login step 1 status 302" r1.status 302
                let txCookie? := r1.cookie? "qed_auth_tx"
                if fullChecks then
                  let txVal := match (txCookie?.getD "").splitOn "=" with | _ :: rest => String.intercalate "=" rest | [] => ""
                  c.checkAll [(s!"{tag} login sets HttpOnly qed_auth_tx cookie", txCookie?.isSome), ("qed_auth_tx uses tx1. envelope", txVal.startsWith "tx1.")]
                  c.checkStatusAll [
                    ("replaying tx1.* as qed_session to /_qed/auth/me returns 401", httpReq appProc.port "GET" "/_qed/auth/me" #[("Cookie", s!"qed_session={txVal}")], 401),
                    ("replaying tx1.* as Bearer to /_qed/auth/me returns 401", httpReq appProc.port "GET" "/_qed/auth/me" #[("Authorization", s!"Bearer {txVal}")], 401),
                    ("replaying tx1.* as qed_session to auth RPC returns 401", authRpc "whoami" none #[("Cookie", s!"qed_session={txVal}")], 401),
                    ("replaying tx1.* as Bearer to auth RPC returns 401", authRpc "whoami" (some txVal), 401),
                    ("replaying qed-tx: prefixed tx1.* to /_qed/auth/me returns 401", httpReq appProc.port "GET" "/_qed/auth/me" #[("Cookie", s!"qed_session=qed-tx:{txVal}")], 401),
                    ("replaying qed-tx: prefixed tx1.* as Bearer to auth RPC returns 401", authRpc "whoami" (some s!"qed-tx:{txVal}"), 401)]
                let .ok r2 ← httpReq devAuthPort "GET" (stripHostPrefix ((r1.header? "location").getD "") ++ queryExtra) | c.check s!"{tag} authorize step 2" false; return ""
                if fullChecks then c.checkEq "dev-auth /authorize auto redirects 302" r2.status 302
                let cbPath := stripHostPrefix ((r2.header? "location").getD "")
                if fullChecks then
                  c.check "authorize redirects back to /_qed/auth/callback" (cbPath.startsWith "/_qed/auth/callback?")
                  c.checkStatus "callback rejects mismatched state (403)" (← httpReq appProc.port "GET" (cbPath ++ "tampered") #[("Cookie", txCookie?.getD "")]) 403
                let .ok r3 ← httpReq appProc.port "GET" cbPath #[("Cookie", txCookie?.getD "")] | c.check s!"{tag} callback step 3" false; return ""
                c.checkEq s!"{tag} callback succeeds with 302" r3.status 302
                if fullChecks then c.checkEq s!"{tag} callback redirects to sanitized returnTo {returnTo}" (r3.header? "location") (some returnTo)
                let sessC? := r3.cookie? "qed_session"
                if fullChecks then c.check s!"{tag} callback sets signed v2 qed_session cookie" (sessC?.any (·.contains "v2."))
                return sessC?.getD ""
              let checkProfile (tag cookie : String) (k : AuthChecks.AuthNotesDb.profiles → IO Unit) : IO Unit := do
                c.checkHttp s!"getProfile after {tag}" (← authRpc "getProfile" none #[("Cookie", cookie)]) (extra := fun r =>
                  c.expectOk s!"decode getProfile after {tag}" (Qed.Proto.decode (α := Option AuthChecks.AuthNotesDb.profiles) r.body) fun
                    | some prof => k prof | none => c.check s!"profile exists after {tag}" false "got none")
              let sessionCookie ← doOidcLogin "OIDC" "/dashboard" aliceParams (fullChecks := true)
              if !sessionCookie.isEmpty then
                let sameOrig := s!"http://127.0.0.1:{appProc.port}"
                c.checkHttp "authenticated /_qed/auth/me" (← httpReq appProc.port "GET" "/_qed/auth/me" #[("Cookie", sessionCookie)])
                  (headers := [("cache-control", some "private, no-store"), ("vary", some "Cookie, Authorization")])
                  (contains := ["\"usr_alice\"", "\"admin\"", "\"org_42\""])
                c.checkStatus "admin RPC with OIDC v2 cookie returns 200" (← authRpc "adminAction" none #[("Cookie", sessionCookie)]) 200
                -- Runtime AuthChecks: requires auth(user), ctx.isSession, user.emailVerified
                c.checkStatusAll [
                  ("unauth whoamiUser rejected 401", authRpc "whoamiUser", 401),
                  ("unauth approveInteractive rejected 401", authRpc "approveInteractive", 401),
                  ("duplicate Origin on RPC rejected 400", authRpc "whoamiUser" none #[("Cookie", sessionCookie), ("Origin", sameOrig), ("Origin", sameOrig)], 400),
                  ("duplicate Sec-Fetch-Site on RPC rejected 400", authRpc "whoamiUser" none #[("Cookie", sessionCookie), ("Sec-Fetch-Site", "same-origin"), ("Sec-Fetch-Site", "same-origin")], 400),
                  ("duplicate Origin on POST logout rejected 400", httpReq appProc.port "POST" "/_qed/auth/logout" #[("Cookie", sessionCookie), ("Origin", sameOrig), ("Origin", sameOrig)], 400),
                  ("duplicate Sec-Fetch-Site on GET logout rejected 400", httpReq appProc.port "GET" "/_qed/auth/logout" #[("Cookie", sessionCookie), ("Sec-Fetch-Site", "same-origin"), ("Sec-Fetch-Site", "same-origin")], 400)]
                c.checkRpcProto "whoamiUser (requires auth(user)) with OIDC session" (← authRpc "whoamiUser" none #[("Cookie", sessionCookie)]) "usr_alice:admin"
                c.checkRpcProto "approveInteractive (ctx.isSession + emailVerified) with verified OIDC session" (← authRpc "approveInteractive" none #[("Cookie", sessionCookie)]) "usr_alice"
                checkProfile "1st sign-in" sessionCookie fun prof => c.checkEq "onCreateAccount(0)+onSignIn(+1) stored profile" (prof.id, prof.email, prof.logins) ("usr_alice", "alice@qed.dev", 1)
                let logoutRaw := (AuthChecks.CloudAuth.logoutUrl "/").raw
                c.checkHttp "GET logoutUrl(/) rejects Sec-Fetch-Site: cross-site (403)" (← httpReq appProc.port "GET" logoutRaw #[("Cookie", sessionCookie), ("Sec-Fetch-Site", "cross-site")])
                  (status? := some 403) (extra := fun r => c.check "cross-site GET logout does not clear qed_session" (r.cookie? "qed_session").isNone)
                forList [("same-origin", #[("Sec-Fetch-Site", "same-origin")]), ("none", #[("Sec-Fetch-Site", "none")]), ("direct", #[])] fun (lbl, extraHdrs) => do
                  c.checkHttp s!"GET logoutUrl(/) allows {lbl} (302)" (← httpReq appProc.port "GET" logoutRaw (#[("Cookie", sessionCookie)] ++ extraHdrs))
                    (status? := some 302) (headers := [("location", some "/")]) (extra := (·.checkCookieFlag c s!"{lbl} GET logout emits Max-Age=0 clear cookie" ["qed_session=", "Max-Age=0"]))
                c.checkHttp "POST /_qed/auth/logout" (← httpReq appProc.port "POST" "/_qed/auth/logout" #[("Cookie", sessionCookie), ("Origin", sameOrig)])
                  (extra := (·.checkCookieFlag c "logout emits Max-Age=0 clear cookie" ["qed_session=", "Max-Age=0"]))
                let sessCookie2 ← doOidcLogin "2nd OIDC" "/" aliceParams
                if !sessCookie2.isEmpty then
                  checkProfile "2nd sign-in" sessCookie2 fun prof2 => c.checkEq "2nd sign-in skips onCreateAccount and increments logins == 2" prof2.logins 2
                  c.checkRpcProtoBy (α := Option AuthChecks.AuthNotesDb.profiles) "doubleLogins doubles logins 2 -> 4"
                    (← authRpc "doubleLogins" none #[("Cookie", sessCookie2)]) (·.map (·.logins)) (some 4)
                let unverifiedCookie ← doOidcLogin "unverified OIDC" "/" "&auto=1&sub=usr_unver&role=member&email=unver%40qed.dev&verified=0"
                if !unverifiedCookie.isEmpty then
                  c.checkRpcProto "whoamiUser succeeds for unverified session" (← authRpc "whoamiUser" none #[("Cookie", unverifiedCookie)]) "usr_unver:member"
                  c.checkStatus "approveInteractive rejects unverified email session (403)" (← authRpc "approveInteractive" none #[("Cookie", unverifiedCookie)]) 403
              let mintDevTok (aud sub email : String) (verified : String := "1") (role : String := "member") : IO String := do
                match ← postTokenForm [("grant_type", "direct_dev_token"), ("audience", aud), ("sub", sub), ("role", role), ("email", email), ("verified", verified)] with
                | .ok r => return if r.status == 200 then ((Qed.Json.parse r.bodyStr).toOption.bind (·.strAt? "id_token")).getD "" else ""
                | .error _ => return ""
              forList [("usr_bob", "member", 403, true), ("usr_root", "admin", 200, false)] fun (sub, role, checkAdminWant, checkWhoami) => do
                let jwt ← mintDevTok "qed-cloud-test" sub s!"{sub}@qed.dev" "1" role
                if jwt.isEmpty then c.check s!"mint {role} ES256 JWT" false
                else
                  if checkWhoami then
                    c.checkStatus s!"{role} Bearer ES256 JWT passes whoami (200)" (← authRpc "whoami" (some jwt)) 200
                    c.checkRpcProto s!"{role} Bearer ES256 JWT passes whoamiUser" (← authRpc "whoamiUser" (some jwt)) s!"{sub}:{role}"
                    c.checkStatus s!"{role} Bearer ES256 JWT rejected by ctx.isSession approveInteractive (403)" (← authRpc "approveInteractive" (some jwt)) 403
                  c.checkStatus s!"{role} Bearer ES256 JWT adminAction ({checkAdminWant})" (← authRpc "adminAction" (some jwt)) checkAdminWant
              -- Live requires system(..., oidc = ...) routes coexisting with interactive user auth
              let sysGoodTok ← mintDevTok "sys-cron-aud" "usr_admin" "admin@qed.dev" "1"
              let sysUnverTok ← mintDevTok "sys-cron-aud" "usr_admin" "admin@qed.dev" "0"
              let sysWrongEmailTok ← mintDevTok "sys-cron-aud" "usr_other" "other@qed.dev" "1"
              let sysWrongAudTok ← mintDevTok "qed-cloud-test" "usr_admin" "admin@qed.dev" "1"
              c.checkStatusAll [
                ("[sys-oidc] missing Authorization rejected 401", httpReq appProc.port "POST" "/internal/oidc-cron", 401),
                ("[sys-oidc] wrong audience (user-auth JWT) rejected 401", httpReq appProc.port "POST" "/internal/oidc-cron" #[("Authorization", s!"Bearer {sysWrongAudTok}")], 401),
                ("[sys-oidc] unverified email rejected 401", httpReq appProc.port "POST" "/internal/oidc-cron" #[("Authorization", s!"Bearer {sysUnverTok}")], 401),
                ("[sys-oidc] wrong email rejected 401", httpReq appProc.port "POST" "/internal/oidc-cron" #[("Authorization", s!"Bearer {sysWrongEmailTok}")], 401),
                ("[sys-oidc] custom header rejects Authorization-only 401", httpReq appProc.port "POST" "/internal/oidc-serverless" #[("Authorization", s!"Bearer {sysGoodTok}")], 401),
                ("[sys-oidc] custom header rejects wrong sub 401", httpReq appProc.port "POST" "/internal/oidc-serverless" #[("X-Serverless-Authorization", s!"Bearer {sysWrongEmailTok}")], 401)]
              c.checkHttp "[sys-oidc] valid ES256 OIDC token accepted on /internal/oidc-cron (exempt from CSRF, strips cookie)"
                (← httpReq appProc.port "POST" "/internal/oidc-cron" #[("Authorization", s!"Bearer {sysGoodTok}"), ("Origin", "https://scheduler.google.com"), ("Sec-Fetch-Site", "cross-site"), ("Cookie", sessionCookie)])
                (bodyEq? := some "{\"ok\":true,\"principal\":\"cron\",\"isAuth\":false}")
              c.checkHttp "[sys-oidc] valid ES256 OIDC token accepted on X-Serverless-Authorization"
                (← httpReq appProc.port "POST" "/internal/oidc-serverless" #[("X-Serverless-Authorization", s!"Bearer {sysGoodTok}")])
                (bodyEq? := some "{\"ok\":true,\"principal\":\"ci\"}")
              let chal := base64UrlEncode (← Prim.sha256 "correct-verifier-123".toUTF8)
              c.expectOk "PKCE authorize setup" (← httpReq devAuthPort "GET" s!"/authorize?auto=1&client_id=qed-cloud-test&redirect_uri=http%3A%2F%2F127.0.0.1%3A9999%2Fcb&state=s1&nonce=n1&code_challenge={chal}") fun r => do
                let code := ((parseQueryParams (splitPathQuery ((r.header? "location").getD "")).2).lookup "code").getD ""
                c.checkStatus "PKCE S256 rejects wrong code_verifier (400)" (← postTokenForm [("grant_type", "authorization_code"), ("code", code), ("redirect_uri", "http://127.0.0.1:9999/cb"), ("client_id", "qed-cloud-test"), ("code_verifier", "WRONG-verifier")]) 400
            -- Prod-mode (dev := false) OIDC: fail-closed on http:// loopback issuer, __Host- cookie anti-fixation, HSTS, Secure logout, and full in-process HTTPS OIDC callback
            let prodSecret := "prod-oidc-test-secret-32-bytes-ok"
            let prodV2 ← signSessionCookieV2 prodSecret { userId := "usr_prod", claims := [("role", "admin"), ("email", "prod@qed.dev"), ("email_verified", "true")] } 3600
            withNativeServer c "AuthApp prod-mode native server started cleanly" outDir #[("QED_AUTH_ISSUER", some "https://idp.example.com"), ("QED_AUTH_AUDIENCE", some "qed-cloud-test"),
                ("QED_AUTH_CLIENT_ID", some "qed-cloud-test"), ("QED_AUTH_SECRET", some prodSecret), ("QED_SYS_OIDC_ISSUER", some issuerUrl), ("AUTH_NOTES_DB_URL", some authDbUrl)] (dev := false) (workers := 1) fun prodProc => do
              let hostSessCk := s!"__Host-qed_session={prodV2}"
              c.checkHttp "[prod-oidc] /_qed/auth/me accepts __Host-qed_session with HSTS + sec headers + no-store + Vary"
                (← httpReq prodProc.port "GET" "/_qed/auth/me" #[("Cookie", hostSessCk)])
                (headers := [("strict-transport-security", some Qed.Server.Http.defaultHsts), ("referrer-policy", some Qed.Server.Http.defaultReferrerPolicy),
                  ("permissions-policy", some Qed.Server.Http.defaultPermissionsPolicy), ("x-frame-options", some Qed.Server.Http.defaultXFrameOptions),
                  ("cache-control", some "private, no-store"), ("vary", some "Cookie, Authorization")])
                (contains := ["\"usr_prod\""])
              c.checkStatus "[prod-oidc] /_qed/auth/me rejects plain unprefixed qed_session (anti-fixation)"
                (← httpReq prodProc.port "GET" "/_qed/auth/me" #[("Cookie", s!"qed_session={prodV2}")]) 401
              c.checkStatus "[prod-oidc] /internal/oidc-cron fails closed 500 on http:// issuer in prod"
                (← httpReq prodProc.port "POST" "/internal/oidc-cron" #[("Authorization", "Bearer a.b.c")]) 500
              c.checkHttp "[prod-oidc] POST logout clears __Host-qed_session with Secure + Clear-Site-Data"
                (← httpReq prodProc.port "POST" "/_qed/auth/logout" #[("Cookie", hostSessCk), ("Origin", s!"http://127.0.0.1:{prodProc.port}")])
                (headers := [("clear-site-data", some "\"cookies\", \"storage\", \"cache\""), ("vary", some Qed.Server.Http.fetchMetadataVary)])
                (extra := (·.checkCookieFlag c "[prod-oidc] logout clear cookie has Secure" ["__Host-qed_session=", "Path=/", "Max-Age=0", "Secure"]))
            -- In-process prod-mode handleAuthRoute & fetchDiscovery checks (HTTPS issuer, __Host- cookies, discovery validation)
            c.expectOk "[prod-oidc-unit] ecP256Keygen" (← Prim.ecP256Keygen) fun (pkcs8, pubX, pubY) => do
              let kp : Qed.Cli.DevAuth.DevAuthKeypair := { kid := "pk1", pkcs8Der := pkcs8, xB64 := base64UrlEncode pubX, yB64 := base64UrlEncode pubY }
              let prep ← prepareAuthSecrets [prodSecret]
              let mkProdRt (iss : String) : IO OidcRuntime := return {
                cfg := { name := "ProdAuth", issuer := iss, audience := "prod-app", clientId := "prod-app", sessionSecrets := [prodSecret], preparedSecrets := prep, devMode := false },
                cache := ← Prim.mkStateBox ({} : OidcCacheState) }
              let rtBad1 ← mkProdRt "https://idp.example.com"
              let badDiscNoIss : HttpExecFn := fun _ _ _ _ _ => pure (.ok (200, "{\"jwks_uri\":\"https://idp.example.com/jwks\"}".toUTF8, #[]))
              c.check "[prod-oidc-unit] fetchDiscovery rejects missing issuer" (!(← fetchDiscovery badDiscNoIss rtBad1 true).isOk)
              let rtBad2 ← mkProdRt "https://idp.example.com"
              let badDiscHttp : HttpExecFn := fun _ _ _ _ _ => pure (.ok (200, "{\"issuer\":\"https://idp.example.com\",\"jwks_uri\":\"http://idp.example.com/jwks\"}".toUTF8, #[]))
              c.check "[prod-oidc-unit] fetchDiscovery rejects http:// endpoint in prod" (!(← fetchDiscovery badDiscHttp rtBad2 true).isOk)
              let rtProd ← mkProdRt "https://idp.example.com"
              let rtWithOrigin ← initOidcRuntime { AuthChecks.CloudAuth.config with issuerDefault? := some "https://idp.example.com" } [prodSecret] false (some "https://preview.auth.test")
              c.checkEq "[prod-oidc-unit] initOidcRuntime uses compiled publicOrigin? (not QED_PUBLIC_ORIGIN)" (rtWithOrigin.bind (·.cfg.publicOrigin?)) (some "https://preview.auth.test")
              let discJson := "{\"issuer\":\"https://idp.example.com\",\"authorization_endpoint\":\"https://idp.example.com/auth\",\"token_endpoint\":\"https://idp.example.com/token\",\"jwks_uri\":\"https://idp.example.com/jwks\"}"
              let jwksJson := s!"\{\"keys\":[\{\"kty\":\"EC\",\"crv\":\"P-256\",\"alg\":\"ES256\",\"use\":\"sig\",\"kid\":\"pk1\",\"x\":\"{kp.xB64}\",\"y\":\"{kp.yB64}\"}]}"
              let nonceRef ← IO.mkRef ""
              let mockHttps : HttpExecFn := fun _ url _ _ _ => do
                if url.endsWith "/.well-known/openid-configuration" then return .ok (200, discJson.toUTF8, #[])
                else if url.endsWith "/jwks" then return .ok (200, jwksJson.toUTF8, #[])
                else if url.endsWith "/token" then
                  match ← Qed.Cli.DevAuth.signDevIdToken kp "https://idp.example.com" "usr_https" "prod-app" (← nonceRef.get) "https@qed.dev" "admin" "org_1" true 600 with
                  | .ok idTok => return .ok (200, s!"\{\"id_token\":\"{idTok}\"}".toUTF8, #[])
                  | .error e => return .error e
                else return .ok (404, ByteArray.empty, #[])
              let loginReq : Qed.Server.Http.ParsedReqHead := { keepAlive := true, headers := #[("Host", "app.example.com")], host? := some "app.example.com", method := "GET", target := "/_qed/auth/login?returnTo=/app", pathOnly := "/_qed/auth/login", query := "returnTo=/app", isHttp11 := true, contentLen := 0 }
              match ← handleAuthRoute mockHttps rtProd loginReq "/_qed/auth/login" "returnTo=/app" [] none [] false with
              | none => c.check "[prod-oidc-unit] login route handled" false
              | some rawLogin =>
                  let loginTxt := utf8Str rawLogin
                  c.checkAll [
                    ("[prod-oidc-unit] login sets __Host-qed_auth_tx with Secure + Path=/ and no Domain",
                      loginTxt.contains "Set-Cookie: __Host-qed_auth_tx=" && loginTxt.contains "; Path=/" && loginTxt.contains "; Secure" && !loginTxt.contains "Domain="),
                    ("[prod-oidc-unit] login uses https:// redirect_uri for non-loopback host",
                      loginTxt.contains "redirect_uri=https%3A%2F%2Fapp.example.com%2F_qed%2Fauth%2Fcallback"),
                    ("[prod-oidc-unit] login emits HSTS + Cache-Control: private, no-store",
                      loginTxt.contains "Strict-Transport-Security: max-age=31536000; includeSubDomains" && loginTxt.contains "Cache-Control: private, no-store")]
                  -- Extract state, nonce, and tx cookie value to run callback
                  let txVal := match (loginTxt.splitOn "Set-Cookie: __Host-qed_auth_tx=") with | _ :: rest :: _ => (rest.splitOn ";").headD "" | _ => ""
                  let locLine := match (loginTxt.splitOn "Location: ") with | _ :: rest :: _ => (rest.splitOn "\r\n").headD "" | _ => ""
                  let qPs := parseQueryParams (splitPathQuery locLine).2
                  let (stVal, nVal) := ((qPs.lookup "state").getD "", (qPs.lookup "nonce").getD "")
                  nonceRef.set nVal
                  let cbQuery := s!"code=authcode1&state={stVal}"
                  let cbReq : Qed.Server.Http.ParsedReqHead := { keepAlive := true, headers := #[("Host", "app.example.com")], host? := some "app.example.com", method := "GET", target := s!"/_qed/auth/callback?{cbQuery}", pathOnly := "/_qed/auth/callback", query := cbQuery, isHttp11 := true, contentLen := 0, hasCookie := true }
                  match ← handleAuthRoute mockHttps rtProd cbReq "/_qed/auth/callback" cbQuery [("__Host-qed_auth_tx", txVal)] none [] false with
                  | none => c.check "[prod-oidc-unit] callback route handled" false
                  | some rawCb =>
                      let cbTxt := utf8Str rawCb
                      c.checkAll [
                        ("[prod-oidc-unit] callback redirects 302 to /app", cbTxt.startsWith "HTTP/1.1 302 " && cbTxt.contains "Location: /app\r\n"),
                        ("[prod-oidc-unit] callback sets __Host-qed_session with Secure + HttpOnly + Path=/ and no Domain",
                          cbTxt.contains "Set-Cookie: __Host-qed_session=v2." && cbTxt.contains "; Secure; HttpOnly; SameSite=Lax" && !cbTxt.contains "Domain="),
                        ("[prod-oidc-unit] callback clears __Host-qed_auth_tx with Secure",
                          cbTxt.contains "Set-Cookie: __Host-qed_auth_tx=; Path=/; Max-Age=0; Secure")]),
      (do
        -- Live expiring HMAC & compiled-in preview `origins:` server checks (parallel with OIDC flow)
        let (strictSec, nowS) := ("strict-exp-and-origin-secret-32b", (← Prim.nowMs).toNat / 1000)
        let (legacyTok, validV1, expiredV1) := (← signLegacySessionToken strictSec "usr_legacy", ← signExpiringSessionToken strictSec "usr_v1" (nowS + 3600), ← signExpiringSessionToken strictSec "usr_exp" 1)
        let mintInst := withMockEnvInst (inferInstance : MonadServer IO) fun v => pure (if v == "QED_AUTH_SECRET" then some strictSec else none)
        let validV3 := match ← @Qed.Server.mintBearerToken IO _ mintInst "usr_v3" 3600 "QED_AUTH_SECRET" with | .ok t => t | .error _ => ""
        withTestPgDb c "strict AuthApp test PostgreSQL database provisioned" "auth_strict" fun strictDbUrl => do
          match ← Db.MigrateExec.executeMigrationPlan strictDbUrl (Db.Migrate.DbSchemaSnap.ofDbConfig AuthChecks.AuthNotesDb.config [] true) with
          | .error e => c.check "strict AuthApp test DB migrated" false e; return
          | .ok _ => c.check "strict AuthApp test DB migrated" true
          withNativeServer c "strict AuthApp native server healthy" outDir
              #[("QED_DEPLOY_ENV", some "preview"), ("QED_AUTH_ISSUER", some "https://idp.example.com"),
                ("QED_AUTH_SECRET", some strictSec), ("QED_ALLOWED_ORIGINS", some "https://evil.test"),
                ("QED_PUBLIC_ORIGIN", some "https://evil.test"),
                ("AUTH_NOTES_DB_URL", some strictDbUrl)] (dev := false) (workers := 1) fun sProc => do
            let callWho (tok : String) (hdrs : Array (String × String) := #[]) := httpRpc sProc.port "AuthApi" "whoamiUser" (Qed.Proto.encode ()) (some tok) hdrs
            c.checkStatusAll [
              ("[strict-exp] legacy non-expiring HMAC token rejected 401", callWho legacyTok, 401),
              ("[strict-exp] expired v1 token rejected 401", callWho expiredV1, 401),
              ("[rpc-origins] allowlisted Origin + cross-site Sec-Fetch-Site accepted 200", callWho validV1 #[("Origin", "https://app.allowed.test"), ("Sec-Fetch-Site", "cross-site")], 200),
              ("[rpc-origins] allowlisted Origin case-insensitive accepted 200", callWho validV1 #[("Origin", "https://ADMIN.ALLOWED.TEST")], 200),
              ("[rpc-origins] unlisted Origin rejected 403", callWho validV1 #[("Origin", "https://evil.test")], 403),
              ("[rpc-origins] same-host Origin rejected 403 when not in explicit allowlist", callWho validV1 #[("Origin", s!"http://127.0.0.1:{sProc.port}")], 403),
              ("[rpc-origins] duplicate allowlisted Origin rejected 400", callWho validV1 #[("Origin", "https://app.allowed.test"), ("Origin", "https://app.allowed.test")], 400),
              ("[rpc-origins] duplicate Sec-Fetch-Site rejected 400", callWho validV1 #[("Sec-Fetch-Site", "same-origin"), ("Sec-Fetch-Site", "same-origin")], 400)]
            c.checkRpcProto "[strict-exp] expiring v1 token accepted" (← callWho validV1) "usr_v1:member"
            c.checkRpcProto "[strict-exp] expiring v3 token accepted" (← callWho validV3) "usr_v3:member"
            c.checkHttp "[cors-auth] GET /_qed/auth/me emits CORS + merged Vary headers"
              (← httpReq sProc.port "GET" "/_qed/auth/me" #[("Origin", "https://app.allowed.test"), ("Authorization", s!"Bearer {validV3}")])
              (headers := [("access-control-allow-origin", some "https://app.allowed.test"), ("access-control-allow-credentials", some "true")])
              (contains := ["\"authenticated\":true", "\"id\":\"usr_v3\""])
              (extra := fun r => c.check "[cors-auth] Vary merges Cookie, Authorization, and Origin" (((r.header? "vary").getD "").contains "Origin" && ((r.header? "vary").getD "").contains "Authorization"))
            let authTs := s!"{outDir}/auth_api_client.ts"
            let (acCode, acOut, acErr) ← emitTsClientForTest authTs "QedTests.AuthChecks" (some "AuthApi")
            let authTsExists ← (System.FilePath.mk authTs).pathExists
            c.check "[ts-auth] qedjs emits AuthApi TS client" (acCode == 0 && authTsExists) (acOut ++ acErr)
            if acCode == 0 then
              let driver := s!"{outDir}/ts_auth_driver.mjs"
              IO.FS.writeFile driver <|
                "import assert from 'node:assert/strict';\n" ++
                s!"import \{ createAuthApiClient } from '{authTs}';\n" ++
                "const [baseUrl, tok] = process.argv.slice(2);\n" ++
                "const hdrs = { Origin: 'https://app.allowed.test' };\n" ++
                "const authed = createAuthApiClient({ baseUrl, token: tok, headers: hdrs });\n" ++
                "const anon = createAuthApiClient({ baseUrl, headers: hdrs });\n" ++
                "assert.equal(await anon.auth.me(), null);\n" ++
                "const me = await authed.auth.me();\n" ++
                "assert.ok(me !== null && me.id === 'usr_v3');\n" ++
                "assert.equal(authed.auth.loginUrl('/dash'), `${baseUrl}/_qed/auth/login?returnTo=%2Fdash`);\n" ++
                "assert.equal(await authed.whoamiUser(), 'usr_v3:member');\n" ++
                "await authed.auth.logout();\n" ++
                "console.log('TS_AUTH_OK');\n"
              let (nc, no, ne) ← runCmd "node" #["--experimental-strip-types", driver, s!"http://127.0.0.1:{sProc.port}", validV3]
              c.check "[ts-auth] Node 22 executes generated AuthApi TS client (auth.me + logout + RPC)" (nc == 0 && no.contains "TS_AUTH_OK") (no ++ ne))]

private def testRoadmapRuntimeFeatures (c : TestChecker) : IO Unit := do
  let inst := Native.withStateBox (← Prim.mkStateBox ServerChecks.GuardedApi.initState)
  let authBox ← Prim.mkStateBox AuthChecks.AuthApi.initState
  let billingInst := withMockEnvInst (Native.mkNativeServerInst none none) (fun _ => pure none)
    (onHttp? := some fun req => return if req.pathAndQuery == "/status" then .ok { status := 200, body := "true".toUTF8 } else .ok { status := 404, body := ByteArray.empty })
  c.checkProto "[auth-rpc] AuthApi.pingBilling exercises BillingApi.status"
    (← @AuthChecks.AuthApi.dispatchM IO _ billingInst (Native.withStateBox authBox) {} "pingBilling" (Qed.Proto.encode ())) true
  let okCtx : RequestCtx := { RequestCtx.forUser "usr_alice" with headers := [("authorization", "Bearer good_tok")] }
  let revCtx : RequestCtx := { RequestCtx.forUser "usr_alice" with headers := [("authorization", "Bearer bad_tok")] }
  let rpc (ctx : RequestCtx) (fn : String) (body := ByteArray.empty) := @ServerChecks.GuardedApi.dispatchM IO _ _ inst ctx fn body
  let http (ctx : RequestCtx) (m path : String) := @ServerChecks.GuardedApi.httpDispatchM IO _ _ inst ctx m path
  let ws (ctx : RequestCtx) (op : UInt8) (body := ByteArray.empty) := @ServerChecks.GuardedApi.wsDispatchM IO _ _ inst ctx op "feed" ByteArray.empty body
  let _ ← rpc okCtx "revokeHeader" (Qed.Proto.encode "Bearer bad_tok")
  c.checkProto "[before] RPC hello returned greeting + helper bump" (← rpc okCtx "hello") "hi usr_alice:1"
  c.checkErrCode "[before] RPC rejects revoked bearer (401)" (← rpc revCtx "hello") 401 (some "token revoked")
  c.checkErrCode "[fn-private] private fn unreachable via dispatchM (404)" (← rpc okCtx "bump" (Qed.Proto.encode (1 : Nat))) 404
  forList [("[before] HTTP route allows good bearer", okCtx, "GET", "/api/ping", some (200, "pong")),
      ("[before] unmatched HTTP route bypasses before hook", revCtx, "GET", "/unmatched", none),
      ("[ctx-http] parseJson + queryParam succeeds", { okCtx with query := "?tag=hello+world", body := "{\"msg\":\"qed\"}" }, "POST", "/api/echo", some (200, "hello world:qed"))] fun (lbl, ctx, m, path, want) => do
    c.checkOkBy lbl (← http ctx m path) (·.map fun r => (r.status, utf8Str r.body)) want
  forList [("[before] HTTP route rejects revoked bearer (401)", revCtx, "GET", "/api/ping", 401),
      ("[ctx-http] parseJson rejects malformed JSON (400)", { okCtx with body := "{not json" }, "POST", "/api/echo", 400)] fun (lbl, ctx, m, path, code) => do
    c.checkErrCode lbl (← http ctx m path) code
  forList [("[before] WS join allows good bearer", okCtx, 1), ("[before] WS leave bypasses before hook", revCtx, 3)] fun (lbl, ctx, op) => do
    c.expectOk lbl (← ws ctx op) fun _ => c.check lbl true
  forList [("[before] WS join rejects revoked bearer (401)", 1, ByteArray.empty), ("[before] WS send rejects revoked bearer (401)", 2, Qed.Proto.encode "hi")] fun (lbl, op, body) => do
    c.checkErrCode lbl (← ws revCtx op body) 401
  let (h1, h2) := (Qed.Server.hashBearerToken "sample-token", Qed.Server.hashBearerToken "sample-token")
  c.check "[token] hash deterministic and 64 hex chars" (h1 == h2 && h1.length == 64)
  c.checkEq "[crypto] pure Rust sha256 matches RFC 6234 abc"
    (Qed.Crypto.sha256Hex "abc") "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  c.checkEq "[crypto] pure Rust hmacSha256 matches RFC 4231 tc2"
    (Qed.Crypto.hmacSha256Hex "Jefe" "what do ya want for nothing?") "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
  c.check "[crypto] pure Rust constEq matches equal and rejects different"
    (Qed.Crypto.constEq "secret-token" "secret-token" && !Qed.Crypto.constEq "secret-token" "secret-tokeN" && !Qed.Crypto.constEq "a" "ab")
  c.checkErrCode "[token] mintBearerToken rejects empty userId" (← Qed.Server.mintBearerToken (m := IO) "") 400
  c.checkErrCode "[token] mintBearerToken rejects missing secret env" (← Qed.Server.mintBearerToken (m := IO) "usr_1" 60 "QED_NONEXISTENT_TOKEN_SECRET_XYZ") 500
  let flavorOkRef ← IO.mkRef false
  let seenAuthRef ← IO.mkRef (#[] : Array (Option String × Option String))
  let startMeta := startMockHttpServer fun _ path hdrs _ => do
    if path == "/echo-auth" then
      seenAuthRef.modify (·.push (getHeader? hdrs "authorization", getHeader? hdrs "x-serverless-authorization"))
      return txtResp 200 "ok"
    if !hdrs.any fun (k, v) => k.toLower == "metadata-flavor" && v == "Google" then return txtResp 403 "missing Metadata-Flavor"
    flavorOkRef.set true
    if path.startsWith "/computeMetadata/v1/instance/service-accounts/default/identity" then return txtResp 200 "mock-oidc-id-jwt"
    else if path == "/computeMetadata/v1/instance/service-accounts/default/token" then return jsonStrResp 200 "{\"access_token\":\"mock-adc-access-tok\",\"expires_in\":1800}"
    else return txtResp 404 "not found"
  withMockServer c "[gcp-metadata] mock server started" startMeta (·.2) fun (port, _) => do
    let cache ← Prim.mkStateBox (#[] : Array Native.GcpTokenCacheEntry); let base := s!"http://127.0.0.1:{port}"
    c.checkOkBy "[gcp-metadata] OAuth2 token matches mock" (← Native.fetchGcpMetadataToken (some cache) none (some base)) id "mock-adc-access-tok"
    c.checkOkBy "[gcp-metadata] OIDC id token matches mock" (← Native.fetchGcpMetadataToken (some cache) (some "https://svc.run.app") (some base)) id "mock-oidc-id-jwt"
    c.check "[gcp-metadata] Metadata-Flavor: Google header sent" (← flavorOkRef.get)
    let callGcp (auth : AuthSpec) (hdrs : List (String × String)) :=
      Native.execNativeHttp (some cache) false { serviceName := "CloudRunSvc", baseOrigin := base, method := "GET", pathAndQuery := "/echo-auth", headers := hdrs, body := ByteArray.empty, auth, ssrfGuard := false } (metadataBaseUrl? := some base)
    c.check "[cloud-run-auth] OIDC identity token call ok" (← callGcp (.gcpMetadata (some "https://svc.run.app")) [("Authorization", "Bearer caller-jwt"), ("X-Serverless-Authorization", "Bearer spoofed")]).isOk
    c.check "[cloud-run-auth] OAuth2 token call ok" (← callGcp (.gcpMetadata none) [("Authorization", "Bearer spoofed")]).isOk
    c.checkEq "[cloud-run-auth] OIDC uses X-Serverless-Authorization (preserving caller Authorization) while OAuth2 uses Authorization"
      (← seenAuthRef.get) #[(some "Bearer caller-jwt", some "Bearer mock-oidc-id-jwt"), (some "Bearer mock-adc-access-tok", none)]
  let (skCode, staged, skErr) ← runCmd "python3" #["scripts/stage_sdk.py", "--print-lakefile"]
  c.check "[stage-sdk] scripts/stage_sdk.py --print-lakefile succeeds" (skCode == 0) skErr
  if skCode == 0 then
    c.checkAll [("[stage-sdk] uses input_file for libqed_server", staged.contains "name = \"libqed_server\"" && staged.contains "libqed_server.a"),
      ("[stage-sdk] declares precompiled QedElab lib", staged.contains "name = \"QedElab\"" && staged.contains "precompileModules = true"),
      ("[stage-sdk] preserves QedServer roots", staged.contains "name = \"QedServer\"" && staged.contains "\"Qed.Cloud.Executor\"")]
  let (code, _, err) ← runCmd (← qedjsBinPath) #["--verify-env", "QedTests.SyntaxChecksCore", "QedTests.SyntaxChecksVerify", "QedTests.SyntaxChecks"]
  c.check "[js-verify-env] QedTests.SyntaxChecks* (Qed.Str + Qed.Time + Track 2/5) passes qedjs --verify-env" (code == 0) err

public def run : IO Bool := do
  let c ← mkChecker "auth-and-deploy"
  runTasks [testCryptoAndJwtCore c, testOidcFlowAndDeployManifest c, testRoadmapRuntimeFeatures c]
  c.finish

end QedTests.Native.AuthAndDeploy
