module
prelude
public import Qed.Prelude
import Qed.Auth.Oidc
import Qed.Server.Native
import Qed.Deploy
import Cli.DevAuth
import Cli.Scaffold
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
      let vcfg : OidcValidationCfg := { issuer := "https://idp.test", audience := "aud_app", expectedNonce? := some "nonce_xyz" }
      c.expectOk "ES256 JWK verify valid JWT" (← verifyJwtWithKeys vcfg #[jwk] jwt nowSec) fun vc => do
        let u := AuthChecks.CloudAuth.fromClaims vc.claims
        c.checkEq "ES256 extracted claims (sub, role, orgId, email, verified)" (u.id, u.role, u.orgId, u.email, u.verified) ("usr_42", "admin", some "org_7", "alice@test.dev", true)
      let noneTok := s!"{base64UrlEncode "{\"alg\":\"none\",\"typ\":\"JWT\"}".toUTF8}.{base64UrlEncode "{\"iss\":\"https://idp.test\",\"sub\":\"admin\",\"aud\":\"aud_app\",\"exp\":9999999999}".toUTF8}.sig"
      forList [("wrong audience", { vcfg with audience := "other_app" }, jwt, nowSec), ("wrong issuer", { vcfg with issuer := "https://evil.test" }, jwt, nowSec),
          ("wrong nonce", { vcfg with expectedNonce? := some "wrong" }, jwt, nowSec), ("expired token", vcfg, jwt, nowSec + 10000),
          ("tampered signature", vcfg, jwt ++ "A", nowSec), ("alg:none", vcfg, noneTok, nowSec)] fun (lbl, cfg, tok, ts) => do
        c.check s!"JWT {lbl} rejected" (!(← verifyJwtWithKeys cfg #[jwk] tok ts).isOk)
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
  let (legacyTok, expV1Tok) := (← signSessionToken testSecret "usr_legacy", ← signExpiringSessionToken testSecret "usr_v1" 1700003600)
  forList [("accepts legacy when requireExpiring=false", legacyTok, false, some "usr_legacy"),
      ("rejects legacy when requireExpiring=true", legacyTok, true, none),
      ("accepts v1 when requireExpiring=true", expV1Tok, true, some "usr_v1")] fun (lbl, tok, reqExp, want) => do
    c.checkEq s!"verifyUserTokenWithNow {lbl}" (← Qed.Server.Native.verifyUserTokenWithNow [testSecret] tok 1700000000 (requireExpiring := reqExp)) want
  c.checkAll [
    ("isOriginExplicitlyAllowed exact, CI, list, wildcard, reject",
      Native.isOriginExplicitlyAllowed "https://a.test, https://b.test" "https://a.test" &&
      Native.isOriginExplicitlyAllowed "https://a.test, https://b.test" "HTTPS://B.TEST" &&
      Native.isOriginExplicitlyAllowed "*" "https://any.test" &&
      !Native.isOriginExplicitlyAllowed "https://a.test" "https://evil.test" &&
      !Native.isOriginExplicitlyAllowed "" "https://a.test")]

private def testOidcFlowAndDeployManifest (c : TestChecker) : IO Unit :=
  withDevApp c "QedTests.AuthChecks" fun outDir => do
    c.check "buildDevApp QedTests.AuthChecks succeeded" true
    let manifestPath := outDir ++ "/qed_deploy.json"; let existsM ← (System.FilePath.mk manifestPath).pathExists
    c.check "qed_deploy.json emitted on build" existsM
    if existsM then
      c.expectOk "qed_deploy.json valid JSON" (Qed.Json.parse (← IO.FS.readFile manifestPath)) fun j => do
        forList [("mode is fullstack", "mode", "fullstack"), ("csp matches defaultCsp", "csp", Qed.Server.defaultCsp),
            ("auth.name", "auth.name", "CloudAuth"), ("auth.callbackPath", "auth.callbackPath", "/_qed/auth/callback")] fun (lbl, p, want) => c.checkJsonStr s!"manifest {lbl}" j p want
        forList [("auth.claims has 4 typed claims", "auth.claims", fun xs : List Qed.Json => xs.length == 4),
            ("auth.providers has 3 providers", "auth.providers", (·.length == 3)), ("egress contains BillingApi origin", "egress", (·.any (·.str? == some "https://billing.example.com"))),
            ("databases contains AuthNotesDb", "databases", (·.any (·.pathStr? "name" == some "AuthNotesDb"))), ("secrets contains AUTH_NOTES_DB_URL", "secrets", (·.any (·.str? == some "AUTH_NOTES_DB_URL")))] fun (lbl, p, pred) =>
          c.checkJsonArr s!"manifest {lbl}" j p pred
    runTasks [
      checkLeakGate c "QedTests.AuthChecks" #["AuthChecks.CloudAuth.config", "AuthChecks.CloudAuth.secrets"],
      (do
        let devAuthPort ← Prim.freePort
        withNativeBin c "qed dev-auth started cleanly" (← qedBinPath) #["dev-auth", toString devAuthPort] devAuthPort #[] fun _ => do
          c.checkHttp "dev-auth discovery" (← httpReq devAuthPort "GET" "/.well-known/openid-configuration") (contains := ["ES256", "S256"])
          c.checkHttp "dev-auth JWKS" (← httpReq devAuthPort "GET" "/jwks.json") (contains := ["\"P-256\""])
          let issuerUrl := s!"http://127.0.0.1:{devAuthPort}"
          let postTokenForm (pairs : List (String × String)) := httpReq devAuthPort "POST" "/token" #[("Content-Type", "application/x-www-form-urlencoded")] (encodeFormBody pairs).toUTF8
          withTestPgDb c "AuthApp test PostgreSQL database provisioned" "auth_notes" fun authDbUrl =>
            withNativeServer c "AuthApp native server started cleanly" outDir #[("QED_AUTH_ISSUER", some issuerUrl), ("QED_AUTH_AUDIENCE", some "qed-cloud-test"),
                ("QED_AUTH_CLIENT_ID", some "qed-cloud-test"), ("AUTH_NOTES_DB_URL", some authDbUrl)] (dev := true) fun appProc => do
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
                c.checkHttp "authenticated /_qed/auth/me" (← httpReq appProc.port "GET" "/_qed/auth/me" #[("Cookie", sessionCookie)]) (contains := ["\"usr_alice\"", "\"admin\"", "\"org_42\""])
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
              forList [("usr_bob", "member", 403, true), ("usr_root", "admin", 200, false)] fun (sub, role, checkAdminWant, checkWhoami) => do
                let tok? := match ← postTokenForm [("grant_type", "direct_dev_token"), ("audience", "qed-cloud-test"), ("sub", sub), ("role", role), ("email", s!"{sub}@qed.dev")] with
                  | .ok r => if r.status == 200 then (Qed.Json.parse r.bodyStr).toOption.bind (·.strAt? "id_token") else none | .error _ => none
                match tok? with
                | none => c.check s!"mint {role} ES256 JWT" false
                | some jwt =>
                    if checkWhoami then
                      c.checkStatus s!"{role} Bearer ES256 JWT passes whoami (200)" (← authRpc "whoami" (some jwt)) 200
                      c.checkRpcProto s!"{role} Bearer ES256 JWT passes whoamiUser" (← authRpc "whoamiUser" (some jwt)) s!"{sub}:{role}"
                      c.checkStatus s!"{role} Bearer ES256 JWT rejected by ctx.isSession approveInteractive (403)" (← authRpc "approveInteractive" (some jwt)) 403
                    c.checkStatus s!"{role} Bearer ES256 JWT adminAction ({checkAdminWant})" (← authRpc "adminAction" (some jwt)) checkAdminWant
              let chal := base64UrlEncode (← Prim.sha256 "correct-verifier-123".toUTF8)
              c.expectOk "PKCE authorize setup" (← httpReq devAuthPort "GET" s!"/authorize?auto=1&client_id=qed-cloud-test&redirect_uri=http%3A%2F%2F127.0.0.1%3A9999%2Fcb&state=s1&nonce=n1&code_challenge={chal}") fun r => do
                let code := ((parseQueryParams (splitPathQuery ((r.header? "location").getD "")).2).lookup "code").getD ""
                c.checkStatus "PKCE S256 rejects wrong code_verifier (400)" (← postTokenForm [("grant_type", "authorization_code"), ("code", code), ("redirect_uri", "http://127.0.0.1:9999/cb"), ("client_id", "qed-cloud-test"), ("code_verifier", "WRONG-verifier")]) 400),
      (do
        -- Live QED_AUTH_REQUIRE_EXP=1 & QED_RPC_ALLOWED_ORIGINS server checks (parallel with OIDC flow)
        let (strictSec, nowS) := ("strict-exp-and-origin-secret", (← Prim.nowMs).toNat / 1000)
        let (legacyTok, validV1, expiredV1) := (← signSessionToken strictSec "usr_legacy", ← signExpiringSessionToken strictSec "usr_v1" (nowS + 3600), ← signExpiringSessionToken strictSec "usr_exp" 1)
        let mintInst := withMockEnvInst (inferInstance : MonadServer IO) fun v => pure (if v == "QED_AUTH_SECRET" then some strictSec else none)
        let validV3 := match ← @Qed.Server.mintBearerToken IO _ mintInst "usr_v3" 3600 "QED_AUTH_SECRET" with | .ok t => t | .error _ => ""
        withTestPgDb c "strict AuthApp test PostgreSQL database provisioned" "auth_strict" fun strictDbUrl =>
          withNativeServer c "strict AuthApp native server healthy" outDir
              #[("QED_WORKERS", some "1"), ("QED_AUTH_SECRET", some strictSec), ("QED_AUTH_REQUIRE_EXP", some "1"),
                ("QED_RPC_ALLOWED_ORIGINS", some "https://app.allowed.test, https://admin.allowed.test"), ("AUTH_NOTES_DB_URL", some strictDbUrl)] (dev := true) fun sProc => do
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
            c.checkRpcProto "[strict-exp] expiring v3 token accepted" (← callWho validV3) "usr_v3:member")]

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
  let startMeta := startMockHttpServer fun _ path hdrs _ => do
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
  c.expectOk "[stage-sdk] renderStagedLakefile succeeds" (Qed.Cli.renderStagedLakefile (← IO.FS.readFile "lakefile.toml")) fun staged =>
    c.checkAll [("[stage-sdk] uses input_file for libqed_server", staged.contains "name = \"libqed_server\"" && staged.contains "libqed_server.a"),
      ("[stage-sdk] declares precompiled QedElab lib", staged.contains "name = \"QedElab\"" && staged.contains "precompileModules = true"),
      ("[stage-sdk] preserves QedServer roots", staged.contains "name = \"QedServer\"" && staged.contains "\"Qed.Cloud.Executor\"")]
  let (code, _, err) ← runCmd (← qedjsBinPath) #["--verify-env", "QedTests.SyntaxChecks"]
  c.check "[js-verify-env] QedTests.SyntaxChecks (Qed.Str + Qed.Time + Track 2/5) passes qedjs --verify-env" (code == 0) err

public def run : IO Bool := do
  let c ← mkChecker "auth-and-deploy"
  runTasks [testCryptoAndJwtCore c, testOidcFlowAndDeployManifest c, testRoadmapRuntimeFeatures c]
  c.finish

end QedTests.Native.AuthAndDeploy
