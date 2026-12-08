module
prelude
public import Qed.Prelude
public import Std.Sync.Mutex
public import Qed.Ssr
public import Qed.Server.Core
public import Qed.Server.Net
public import Qed.Server.Http
public import Qed.Server.Prim
public import Qed.Server.Db.PgWire
public import Qed.Server.Db.MigrateExec
public import Qed.Auth.Oidc
import Qed.Server.Db.Runtime

public section

namespace Qed.Server.Native
open Qed.Server.Net Qed.Server.Http
open Qed.Auth.Oidc (nowSec loadNonEmptyEnv resolveEnvWithDefault)

/-! ## Unified CSRF & CSWSH Origin / Fetch-Metadata Re-Exports -/

abbrev isOriginMatchingHost := Http.isOriginMatchingHost
abbrev isOriginExplicitlyAllowed := Http.isOriginExplicitlyAllowed

/-! ## Total Outbound HTTP/1.1 Client -/

private def maxRespBodyBytes : Nat := 256 * 1024 * 1024
@[noinline] private def readLoop {α : Type} (handle : UInt64) (chunkSz : UInt32) (check : ByteArray → Nat → Except String (Option α))
    (onEof : ByteArray → Except String α) (buf : ByteArray) (fuel : Nat) (nextScan : ByteArray → Nat → Nat := fun _ s => s) (scanFrom : Nat := 0) : IO (Except String α) :=
  match fuel with
  | 0 => return .error "HTTP read limit exceeded"
  | fuel + 1 => do match check buf scanFrom with
      | .error e => return .error e | .ok (some v) => return .ok v
      | .ok none => match ← Prim.outboundReadSome handle chunkSz with
          | .error e => return .error e
          | .ok chunk => if chunk.isEmpty then return onEof buf else readLoop handle chunkSz check onEof (buf ++ chunk) fuel nextScan (nextScan buf scanFrom)
private def readAtLeast (h : UInt64) (buf : ByteArray) (target : Nat) : IO (Except String ByteArray) :=
  readLoop h 16384 (fun b _ => if b.size >= target then .ok (some b) else .ok none) (fun _ => .error "truncated HTTP response body") buf 65536
private def readCrlfLineAt (h : UInt64) (buf : ByteArray) (off : Nat) : IO (Except String (String × ByteArray × Nat)) :=
  readLoop h 4096 (fun b sf => if let some pos := findCrlf b sf then
      (String.fromUTF8? (b.extract off pos)).elim (.error "invalid UTF-8 in chunked framing") fun line => .ok (some (line, b, pos + 2))
      else if b.size - off > 4096 then .error "chunked header line too long" else .ok none) (fun _ => .error "unexpected EOF in chunked framing") buf 256 (fun b s => max s (b.size - 1)) off
private def drainChunkTrailers (h : UInt64) (rx : ByteArray) (off : Nat) : Nat → IO (Except String Bool)
  | 0 => return .error "too many chunked trailers"
  | fuel + 1 => do match ← readCrlfLineAt h rx off with
      | .error e => return .error e | .ok (line, rx1, off1) => if line.isEmpty then return .ok (off1 >= rx1.size) else drainChunkTrailers h rx1 off1 fuel
private def readChunkedBody (h : UInt64) (rx : ByteArray) (off : Nat) (out : ByteArray) : Nat → IO (Except String (ByteArray × Bool))
  | 0 => return .error "chunked response exceeded max chunks"
  | fuel + 1 => ExceptT.run do
      let (rx0, off0) := if off >= rx.size then (ByteArray.empty, 0) else if off >= 65536 then (rx.extract off rx.size, 0) else (rx, off)
      let (szLine, rx1, off1) ← liftE (readCrlfLineAt h rx0 off0)
      let some sz := parseHexSize szLine maxRespBodyBytes | throw "invalid chunk size"
      if sz == 0 then return (out, ← liftE (drainChunkTrailers h rx1 off1 256))
      if out.size + sz > maxRespBodyBytes then throw "chunked HTTP response body too large"
      let full ← liftE (readAtLeast h rx1 (off1 + sz + 2))
      if hsz : off1 + sz + 1 < full.size then
        if full[off1 + sz]'(by omega) != 13 || full[off1 + sz + 1] != 10 then throw "missing CRLF after chunk data"
        liftE (readChunkedBody h full (off1 + sz + 2) (full.copySlice off1 out out.size sz false) fuel)
      else throw "truncated chunk data"
@[noinline] private def execHttpAttempt (method : String) (u : ParsedUrl) (wireReq : ByteArray) (ssrfGuard : Bool) :
    Nat → IO (Except String (Nat × ByteArray × Array (String × String)))
  | 0 => return .error "HTTP call failed"
  | attemptsLeft + 1 => ExceptT.run do
      let (handleNat, reusedNat) ← liftE (Prim.outboundAcquire (if u.isTls then 1 else 0) u.host u.port (if ssrfGuard then 1 else 0) isBlockedIpBytes)
      let handle := UInt64.ofNat handleNat
      let readHead := do match ← Prim.outboundWriteAll handle wireReq with
        | .error e => pure (Except.error e)
        | .ok () => readLoop handle 8192 (fun b sf => if let some pos := findCrlfCrlf b sf then .ok (some (b, pos)) else if b.size > maxReqHdrBytes then .error "HTTP response headers too large" else .ok none) (fun _ => .error "unexpected EOF in HTTP response headers") ByteArray.empty 4096 (fun b _ => b.size - 3)
      match ← liftIO readHead with
      | .error e => liftIO (Prim.outboundRelease handle 0); if reusedNat != 0 && isIdempotentHttpMethod method && attemptsLeft > 0 then liftE (execHttpAttempt method u wireReq ssrfGuard attemptsLeft) else throw e
      | .ok (rxBuf, hdrEnd) =>
          let resp ← liftIO <| ExceptT.run do
            let head ← liftP (parseHttpResponseHead (rxBuf.extract 0 hdrEnd))
            let (initBody, baseReuse) := (rxBuf.extract (hdrEnd + 4) rxBuf.size, !head.connClose)
            let (b, reuse) ← if method == "HEAD" || head.status == 204 || head.status == 304 then pure (ByteArray.empty, baseReuse && initBody.isEmpty)
              else if head.isChunked then let (b, clean) ← liftE (readChunkedBody handle initBody 0 ByteArray.empty 65536); pure (b, baseReuse && clean)
              else if let some cl := head.contentLen then
                if cl > maxRespBodyBytes then throw "Content-Length too large"
                let full ← liftE (readAtLeast handle initBody cl); pure (if full.size == cl then full else full.extract 0 cl, baseReuse && full.size == cl)
              else pure (← liftE (readLoop handle 16384 (fun b _ => if b.size > maxRespBodyBytes then .error "HTTP response body too large" else .ok none) .ok initBody 65536), false)
            return (head.status, b, head.headers, reuse)
          match resp with
          | .error e => liftIO (Prim.outboundRelease handle 0); throw e
          | .ok (st, b, h, reuse) => liftIO (Prim.outboundRelease handle (if reuse then 1 else 0)); return (st, b, h)
def execHttpCall (method url : String) (headers : Array (String × String)) (body : ByteArray) (ssrfGuard : Bool) : IO (Except String (Nat × ByteArray × Array (String × String))) := ExceptT.run do
  let u ← liftP (parseHttpUrl url); liftE (execHttpAttempt method u (← liftP (formatOutboundRequest method u headers body)) ssrfGuard 2)
def mkBearerHeaders (token? : Option String := none) (contentType? : Option String := none) (extraHeaders : Array (String × String) := #[]) (authHeaderName : String := "Authorization") : Array (String × String) :=
  (token?.elim #[] fun t => #[(authHeaderName, s!"Bearer {sanitizeHeader t}")]) ++ (contentType?.elim #[] fun ct => #[("Content-Type", ct)]) ++ extraHeaders
def execHttpJson (method url : String) (token? : Option String := none) (body : ByteArray := ByteArray.empty) (contentType? : Option String := none)
    (extraHeaders : Array (String × String) := #[]) (ssrfGuard : Bool := true) (okStatus : Nat → Bool := fun st => 200 ≤ st && st < 300)
    (allowEmptyBody requireUtf8 : Bool := false) (fmtTransportErr : String → String := (s!"HTTP {method} {url}: {·}"))
    (fmtStatusErr : Nat → String → String := (s!"{method} {url} failed (HTTP {·}): {·}")) (fmtJsonErr : Nat → String → String := (s!"{method} {url} invalid JSON (HTTP {·}): {·}")) : IO (Except String (Nat × Json)) :=
  Qed.Auth.Oidc.execJsonHttpStatusWith execHttpCall method url { headers := mkBearerHeaders token? contentType? extraHeaders, body, ssrfGuard, okStatus, allowEmptyBody, requireUtf8, fmtTransportErr := fun _ => fmtTransportErr, fmtStatusErr := fun _ => fmtStatusErr, fmtJsonErr := fun _ => fmtJsonErr }

/-! ## GCP RS256 OAuth2 Token Exchange -/

structure GcpTokenCacheEntry where (clientEmail scope tokenUrl accessToken : String) (expiresAt : Nat)
private def gcpCacheInsert (entries : Array GcpTokenCacheEntry) (entry : GcpTokenCacheEntry) : Array GcpTokenCacheEntry :=
  let f := entries.filter fun e => !(e.clientEmail == entry.clientEmail && e.scope == entry.scope && e.tokenUrl == entry.tokenUrl)
  if f.size < 8 then f.push entry else
    let ev := (List.range f.size).foldl (init := 0) fun best i => if h1 : i < f.size then (if h2 : best < f.size then if f[i].expiresAt < f[best].expiresAt then i else best else i) else best
    if h : ev < f.size then f.set ev entry else f
private def parseGcpExpiresIn (j : Json) : Nat := match j.natAt? "expires_in" with | some n => if n > 0 then min n (86400 * 365) else 3600 | none => 3600
@[noinline] private def withGcpTokenCache (cache? : Option (Prim.StateBox (Array GcpTokenCacheEntry))) (useCache : Bool)
    (clientEmail scope tokenUrl : String) (fetch : Nat → IO (Except String (String × Nat))) : IO (Except String String) := do
  let now ← nowSec
  if useCache then if let some c := cache? then
    if let some hit ← Prim.atomicRead c (·.findSome? fun e => if e.expiresAt > now + 60 && e.clientEmail == clientEmail && e.scope == scope && e.tokenUrl == tokenUrl then some e.accessToken else none) then return .ok hit
  match ← fetch now with
  | .error e => return .error e
  | .ok (tok, expiresIn) =>
      if useCache then if let some c := cache? then
        let e : GcpTokenCacheEntry := { clientEmail, scope, tokenUrl, accessToken := tok, expiresAt := (← nowSec) + expiresIn }
        Prim.atomicModify c fun cur => (gcpCacheInsert cur e, ())
      return .ok tok
@[noinline] def fetchGcpBearerToken (cache? : Option (Prim.StateBox (Array GcpTokenCacheEntry)))
    (saJson scopeOrAudience : String) (isIdToken : Bool := false) (ssrfGuard : Bool := true) : IO (Except String String) := do
  let j ← match Json.parse saJson with | .ok j => pure j | .error e => return .error s!"invalid GCP service account JSON: {e}"
  let some clientEmail := j.strAt? "client_email" | return .error "GCP service account JSON missing `client_email`"
  let some privateKey := j.strAt? "private_key" | return .error "GCP service account JSON missing `private_key`"
  let tokenUri := (j.strAt? "token_uri").getD "https://oauth2.googleapis.com/token"
  if ssrfGuard then
    if !tokenUri.startsWith "https://" || tokenUri.contains '#' then return .error s!"GCP token_uri `{tokenUri}` must be a canonical https:// Google OAuth2 token endpoint"
    match parseHttpUrl tokenUri with
    | .error e => return .error e
    | .ok u =>
      let okEp := u.isTls && u.port == 443 && match u.host.toLower, u.pathAndQuery with
        | "oauth2.googleapis.com", "/token" | "www.googleapis.com", "/oauth2/v4/token" | "www.googleapis.com", "/oauth2/v3/token" | "accounts.google.com", "/o/oauth2/token" => true | _, _ => false
      if !okEp then return .error s!"GCP token_uri `{tokenUri}` is not an allowed Google OAuth2 token endpoint"
  withGcpTokenCache cache? (!isIdToken) clientEmail scopeOrAudience tokenUri fun now => ExceptT.run do
    let jwtHdr := Json.render (.obj [("alg", .str "RS256"), ("typ", .str "JWT")])
    let claims := Json.render (.obj [("iss", .str clientEmail), (if isIdToken then "target_audience" else "scope", .str scopeOrAudience),
      ("aud", .str tokenUri), ("iat", .num ⟨Int.ofNat now, 0⟩), ("exp", .num ⟨Int.ofNat (now + if isIdToken then 300 else 3600), 0⟩)])
    let signingInput := Qed.Base64.encodeUrl jwtHdr.toUTF8 ++ "." ++ Qed.Base64.encodeUrl claims.toUTF8
    let formBody := "grant_type=urn%3Aietf%3Aparams%3Aoauth%3Agrant-type%3Ajwt-bearer&assertion=" ++ signingInput ++ "." ++ Qed.Base64.encodeUrl (← liftE (Prim.rsaSha256Sign privateKey signingInput.toUTF8))
    let rj ← liftE (Qed.Auth.Oidc.execJsonHttp execHttpCall "POST" tokenUri #[("Content-Type", "application/x-www-form-urlencoded")] formBody.toUTF8 ssrfGuard (if isIdToken then "GCP OIDC" else "GCP OAuth2"))
    let respField := if isIdToken then "id_token" else "access_token"
    let some tok := rj.strAt? respField | throw s!"GCP token response missing `{respField}`"
    return (tok, parseGcpExpiresIn rj)

@[noinline] def fetchGcpMetadataToken (cache? : Option (Prim.StateBox (Array GcpTokenCacheEntry)))
    (audience? : Option String := none) (metadataBaseUrl? : Option String := none) : IO (Except String String) := do
  let base := stripTrailingSlashes (metadataBaseUrl?.getD "http://metadata.google.internal")
  let (url, cacheKey, isIdTok) := match audience? with
    | some aud => (s!"{base}/computeMetadata/v1/instance/service-accounts/default/identity?audience={Qed.encodeSeg aud}", s!"id:{aud}", true)
    | none => (s!"{base}/computeMetadata/v1/instance/service-accounts/default/token", "oauth2", false)
  withGcpTokenCache cache? true "_metadata" cacheKey url fun _ => ExceptT.run do
    let (st, body, _) ← liftE (execHttpCall "GET" url #[("Metadata-Flavor", "Google")] ByteArray.empty false)
    let txt := (String.fromUTF8? body).getD ""
    if st != 200 then throw s!"GCP metadata server returned HTTP {st}: {txt}"
    if isIdTok then let t := trimWs txt; if t.isEmpty then throw "GCP metadata server returned empty identity token" else return (t, 300)
    let j ← liftP ((Json.parse txt).mapError (s!"invalid GCP metadata token JSON: {·}"))
    let some tok := j.strAt? "access_token" | throw "GCP metadata token response missing `access_token`"
    return (tok, parseGcpExpiresIn j)

/-! ## Constant-Time HMAC Token Verification & Startup-Cached Server Config -/

def verifyUserTokenWithNowPrepared (keys : Array ByteArray) (token : String) (now : Nat) : IO (Option String) := do
  let n := token.utf8ByteSize
  if keys.isEmpty || n < 66 then return none
  let lastDot := n - 65
  if hDot : lastDot < n then
    if token.getUTF8Byte ⟨lastDot⟩ hDot != 46 then return none
    let some sigBytes := Qed.Auth.Oidc.decodeHexSigRange token (lastDot + 1) n | return none
    let d0 := (findByteInRange token 0 lastDot 46).getD lastDot
    let uidBounds? : Option (Nat × Nat) :=
      if d0 == 2 && d0 < lastDot && eqBytesAt token 0 "v3" then
        (findByteInRange token 3 lastDot 46).bind fun d1 => (findByteInRange token (d1 + 1) lastDot 46).bind fun d2 =>
          if d2 > d1 + 1 && lastDot > d2 + 1 && !hasByteInRange token (d2 + 1) lastDot 0 && Qed.Auth.Oidc.checkNotExpiredRange token 3 d1 now then some (d2 + 1, lastDot) else none
      else if d0 == 2 && d0 < lastDot && eqBytesAt token 0 "v1" then
        (findByteInRange token 3 lastDot 46).bind fun d1 =>
          if lastDot > d1 + 1 && !hasByteInRange token (d1 + 1) lastDot 0 && Qed.Auth.Oidc.checkNotExpiredRange token 3 d1 now then some (d1 + 1, lastDot) else none
      else none
    let some (uLo, uHi) := uidBounds? | return none
    if ← Qed.Auth.Oidc.anySecretVerifyBytes keys (token.toByteArray.extract 0 lastDot) sigBytes then return some (String.Pos.Raw.extract token ⟨uLo⟩ ⟨uHi⟩)
  return none

def verifyUserTokenWithNow (secrets : List String) (token : String) (now : Nat) : IO (Option String) :=
  verifyUserTokenWithNowPrepared (secrets.toArray.map String.toUTF8) token now

structure ServerConfig where
  (authSecrets : List String := []) (preparedSecrets : Qed.Auth.Oidc.PreparedAuthSecrets := {})
  (bindHost : String := "0.0.0.0")

def loadServerConfig (devMode : Bool) : IO ServerConfig := do
  let authSecrets := ([← Prim.getEnv "QED_AUTH_SECRET", ← Prim.getEnv "QED_AUTH_SECRET_PREV"].filterMap id).filter (!·.isEmpty)
  let preparedSecrets ← Qed.Auth.Oidc.prepareAuthSecrets authSecrets
  let bindHost := (← loadNonEmptyEnv "HOST").getD (if devMode then "127.0.0.1" else "0.0.0.0")
  return { authSecrets, preparedSecrets, bindHost }

@[inline] private def parseOneCookieSeg (raw : String) (lo hi : Nat) : Option (String × String) :=
  let (tLo, tHi) := trimWsRange raw lo hi
  if tLo >= tHi then none else some <| match findByteInRange raw tLo tHi 61 with
    | none => (String.Pos.Raw.extract raw ⟨tLo⟩ ⟨tHi⟩, "")
    | some eqPos => let ((kLo, kHi), (vLo, vHi)) := (trimWsRange raw tLo eqPos, trimWsRange raw (eqPos + 1) tHi)
                    (String.Pos.Raw.extract raw ⟨kLo⟩ ⟨kHi⟩, String.Pos.Raw.extract raw ⟨vLo⟩ ⟨vHi⟩)
private def parseCookiePairsLoop (raw : String) (pos : Nat) (acc : List (String × String)) : Nat → List (String × String)
  | 0 => acc.reverse
  | fuel + 1 =>
      let n := raw.utf8ByteSize
      if pos > n then acc.reverse else
        let (segEnd, nextPos) := match findByteInRange raw pos n 59 with | some c => (c, c + 1) | none => (n, n + 1)
        let acc' := match parseOneCookieSeg raw pos segEnd with | some p => p :: acc | none => acc
        parseCookiePairsLoop raw nextPos acc' fuel
private def collectHeaderCookiesGo (headers : Array (String × String)) (i : Nat) (acc : List (String × String)) : List (String × String) :=
  if h : i < headers.size then
    let (k, v) := headers[i]
    let acc' := if eqCI k "cookie" then
        let n := v.utf8ByteSize
        let ps := if (findByteInRange v 0 n 59).isNone then match parseOneCookieSeg v 0 n with | some p => [p] | none => []
          else parseCookiePairsLoop v 0 [] (n + 2)
        if acc.isEmpty then ps else acc ++ ps
      else acc
    collectHeaderCookiesGo headers (i + 1) acc'
  else acc
termination_by headers.size - i
private def collectHeaderCookies (headers : Array (String × String)) : List (String × String) := collectHeaderCookiesGo headers 0 []
private def hasExactlyTwoDots (s : String) : Bool :=
  match findByte s 0 46 with | none => false | some d1 => match findByte s (d1 + 1) 46 with | none => false | some d2 => (findByte s (d2 + 1) 46).isNone

/-! ## Native `MonadServer IO`, Database Transports & Transactions -/

private def mapApi {α : Type} (x : IO (Except String α)) : IO (Except ApiError α) := (·.mapError ApiError.internal) <$> x
private def resolveBaseOrigin (req : OutboundReq) (devExtOverrides : List (String × String) := []) : String × Bool :=
  if req.serviceName == "Webhook" then (stripTrailingSlashes req.baseOrigin, true)
  else match devExtOverrides.find? fun (svc, _) => eqCI svc req.serviceName with
    | some (_, t) => (stripTrailingSlashes t, false)
    | none => (stripTrailingSlashes req.baseOrigin, req.ssrfGuard)
private def requireSecretEnv (envVar : String) : IO (Except ApiError String) := do
  match ← Prim.getEnv envVar with
  | some tok => return if tok.isEmpty then .error (ApiError.internal s!"secret environment variable `{envVar}` is empty") else .ok tok
  | none => return .error (ApiError.internal s!"missing secret environment variable `{envVar}`")
@[noinline] private def resolveAuthHeaders (gcpCache? : Option (Prim.StateBox (Array GcpTokenCacheEntry))) (spec : AuthSpec) (ssrfGuard : Bool := true) (metadataBaseUrl? : Option String := none) : IO (Except ApiError (List (String × String))) :=
  let bearerWith (hdr : String) (r : Except ApiError String) := r.map fun tok => [(hdr, "Bearer " ++ sanitizeHeader tok)]
  match spec with
  | .none => pure (.ok [])
  | .bearerSecret envVar => bearerWith "Authorization" <$> requireSecretEnv envVar
  | .headerSecret hdrName envVar => (·.map fun tok => [(sanitizeHeader hdrName, sanitizeHeader tok)]) <$> requireSecretEnv envVar
  | .gcpServiceAccount envVar scope => do match ← requireSecretEnv envVar with
      | .error e => return .error e
      | .ok saJson => bearerWith "Authorization" <$> ((·.mapError fun e => ApiError.internal s!"GCP OAuth2 token exchange failed: {e}") <$> fetchGcpBearerToken gcpCache? saJson scope (ssrfGuard := ssrfGuard))
  | .gcpMetadata (some aud) => bearerWith "X-Serverless-Authorization" <$> ((·.mapError fun e => ApiError.internal s!"GCP metadata token fetch failed: {e}") <$> fetchGcpMetadataToken gcpCache? (some aud) metadataBaseUrl?)
  | .gcpMetadata none => bearerWith "Authorization" <$> ((·.mapError fun e => ApiError.internal s!"GCP metadata token fetch failed: {e}") <$> fetchGcpMetadataToken gcpCache? none metadataBaseUrl?)

structure ResolvedDbTransport where (url : String) (ssrfGuard : Bool := false) deriving Inhabited
@[noinline] private def reqEnvE (envVar label : String) (default? : Option String := none) : ExceptT String IO String := do
  match ← liftIO (resolveEnvWithDefault envVar default?) with | some v => return v | none => throw s!"missing {label} `{envVar}`"
@[noinline] private def resolveDbEndpoint (ep : Db.DbEndpoint) (useLocalMigrator : Bool := false) (twoRoleLocal : Bool := false) : IO (Except String ResolvedDbTransport) := ExceptT.run do
  match ep with
  | .urlEnv v => let t := trimWs (← reqEnvE v "database URL environment variable"); if t.startsWith "postgres://" || t.startsWith "postgresql://" then return { url := t } else throw s!"unrecognized database URL scheme: `{t}` (expected postgres:// or postgresql://)"
  | .postgresEnv v => return { url := ← reqEnvE v "PostgreSQL URL environment variable" }
  | .postgresUrl u g => return { url := trimWs u, ssrfGuard := g }
  | .localPostgres dbName =>
      let url ← liftE (if useLocalMigrator then Db.PgWire.LocalPg.resolveLocalMigratorUrl dbName else if twoRoleLocal then Db.PgWire.LocalPg.resolveLocalTwoRoleAppUrl dbName else Db.PgWire.LocalPg.resolveLocalUrl dbName)
      return { url }
  | .managedPostgres dbName _ => return { url := ← reqEnvE (Qed.Cloud.managedPostgresSecretVar dbName) "managed PostgreSQL secret" }

initialize appDbRegistry : Std.Mutex (Std.HashSet String) ← Std.Mutex.new {}
private def checkOrRegisterAppDb (isDynamicExternal : Bool) (tr : ResolvedDbTransport) : IO (Except ApiError ResolvedDbTransport) := do
  let k := match Db.PgWire.parsePgUrl tr.url with
    | .ok p => s!"pg:{if Db.PgWire.isLoopbackHost p.host then "127.0.0.1" else p.host.toLower}:{p.port}/{p.database}"
    | .error _ => s!"pgraw:{trimWs tr.url}"
  if isDynamicExternal then
    if ← appDbRegistry.atomically (return (← get).contains k) then return .error (ApiError.forbidden "dynamic read-only database handle cannot target an application-owned database")
  else appDbRegistry.atomically (modify (·.insert k))
  return .ok tr

private def resolveDbTransportWith (rawDeployEnv? : Option String) (onCloudRun : Bool)
    (name label : String) (primary : Db.DbEndpoint) (forEnv : Qed.Cloud.DeployEnv → Option Db.DbEndpoint)
    (devFallback? : Option Db.DbEndpoint) (useLocalMig twoRoleLocal : Bool)
    (post : ResolvedDbTransport → IO (Except ApiError ResolvedDbTransport)) : IO (Except ApiError ResolvedDbTransport) := do
  let run (ep : Db.DbEndpoint) (fmt : String → String) := do
    match ← resolveDbEndpoint ep useLocalMig twoRoleLocal with
    | .error e => return .error (ApiError.internal (fmt e))
    | .ok tr => post tr
  let pfx := s!"database `{name}`{label}"
  match rawDeployEnv? with
  | some rawEnv => match Qed.Cloud.DeployEnv.parse? (trimWs rawEnv).toLower with
      | none => return .error (ApiError.internal s!"invalid QED_DEPLOY_ENV `{rawEnv}` (expected dev, preview, staging, or prod)")
      | some env =>
          let some epEnv := forEnv env | return .error (ApiError.internal s!"{pfx} is missing an endpoint for env `{env}`")
          let envSet : IO Bool := match primary with | .urlEnv v | .postgresEnv v => (·.isSome) <$> loadNonEmptyEnv v | .managedPostgres n _ => (·.isSome) <$> loadNonEmptyEnv (Qed.Cloud.managedPostgresSecretVar n) | _ => pure false
          let ep ← if env == .dev && epEnv != primary then do if ← envSet then pure primary else pure epEnv else pure epEnv
          run ep (s!"{pfx} unavailable for env `{env}`: {·}")
  | none => match ← resolveDbEndpoint primary useLocalMig twoRoleLocal with
      | .ok tr => post tr
      | .error primaryErr =>
          if onCloudRun then return .error (ApiError.internal s!"{pfx} unavailable on Cloud Run (fail-closed, no dev fallback): {primaryErr}")
          match devFallback? with
          | some fb => if fb != primary then run fb (s!"{pfx} unavailable: {primaryErr} (fallback: {·})") else return .error (ApiError.internal s!"{pfx} unavailable: {primaryErr}")
          | none => return .error (ApiError.internal s!"{pfx} unavailable: {primaryErr}")

def resolveDbConfigCore (rawDeployEnv? : Option String) (onCloudRun : Bool) (cfg : Db.DbConfig) : IO (Except ApiError ResolvedDbTransport) :=
  resolveDbTransportWith rawDeployEnv? onCloudRun cfg.name "" cfg.endpoint (some ∘ cfg.endpointForEnv)
    cfg.devFallback? false cfg.usesTwoRoleRls (checkOrRegisterAppDb cfg.isDynamicExternal)

def resolveDbMigrationConfigCore (rawDeployEnv? : Option String) (onCloudRun : Bool) (cfg : Db.DbConfig) : IO (Except ApiError ResolvedDbTransport) := do
  if !cfg.usesTwoRoleRls then return ← resolveDbConfigCore rawDeployEnv? onCloudRun cfg
  let some primaryMig := cfg.migrationEndpoint?.orElse (fun _ => cfg.migrationEndpointForEnv .prod)
    | return .error (ApiError.internal s!"database `{cfg.name}` is missing a migration endpoint")
  resolveDbTransportWith rawDeployEnv? onCloudRun cfg.name " migration endpoint" primaryMig cfg.migrationEndpointForEnv
    (cfg.migrationEndpointForEnv .dev) true true (pure ∘ .ok)

private def loadDeployEnvFlags : IO (Option String × Bool) := do
  let r ← loadNonEmptyEnv "QED_DEPLOY_ENV"
  let onCr ← if r.isNone then
      if (← loadNonEmptyEnv "K_SERVICE").isSome then pure true
      else (·.isSome) <$> loadNonEmptyEnv "CLOUD_RUN_JOB"
    else pure false
  return (r, onCr)
abbrev DbCfgKey := Db.DbEndpoint × Option Db.DbEndpoint × Option (Qed.Cloud.EnvMap Db.DbEndpoint) × Bool
private def dbCfgKey (c : Db.DbConfig) : DbCfgKey := (c.endpoint, c.devFallback?, c.envEndpoints?, c.usesTwoRoleRls)
structure DbResolveCache where
  (rawDeployEnv? : Option String) (onCloudRun : Bool) (primary? : Option (String × DbCfgKey × ResolvedDbTransport))
  (byName : Prim.StateBox (Std.HashMap String (DbCfgKey × ResolvedDbTransport)))
private def mkDbResolveCache (primaryDb? : Option Db.DbConfig) : IO DbResolveCache := do
  let (rawDeployEnv?, onCloudRun) ← loadDeployEnvFlags
  let primary? ← primaryDb?.bindM fun cfg => do match ← resolveDbConfigCore rawDeployEnv? onCloudRun cfg with | .ok tr => pure (some (cfg.name, dbCfgKey cfg, tr)) | .error _ => pure none
  return { rawDeployEnv?, onCloudRun, primary?, byName := ← Prim.mkStateBox (∅ : Std.HashMap String (DbCfgKey × ResolvedDbTransport)) }
private def resolveDbConfig (cfg : Db.DbConfig) (cache? : Option DbResolveCache := none) : IO (Except ApiError ResolvedDbTransport) := do
  match (if cfg.isDynamicExternal then none else cache?) with
  | none => let (r, c) ← loadDeployEnvFlags; resolveDbConfigCore r c cfg
  | some cache =>
      if let some (pName, (pEp, pFb, pEnvs, pTwo), pTr) := cache.primary? then
        if cfg.name == pName && cfg.endpoint == pEp && cfg.devFallback? == pFb && cfg.envEndpoints? == pEnvs && cfg.usesTwoRoleRls == pTwo then return .ok pTr
      let key := dbCfgKey cfg
      if let some (hKey, hTr) ← Prim.atomicRead cache.byName (·[cfg.name]?) then if hKey == key then return .ok hTr
      match ← resolveDbConfigCore cache.rawDeployEnv? cache.onCloudRun cfg with
      | .ok tr => Prim.atomicModify cache.byName fun m => ((if m.size < 32 then m.insert cfg.name (key, tr) else m), ()); return .ok tr
      | .error e => return .error e
@[inline] private def withResolvedDb {α : Type} (cfg : Db.DbConfig) (cache? : Option DbResolveCache) (f : ResolvedDbTransport → IO (Except ApiError α)) : IO (Except ApiError α) := do
  match ← resolveDbConfig cfg cache? with | .error e => return .error e | .ok tr => f tr

private def allocHandle {α : Type} (box : Std.Mutex (UInt64 × Std.HashMap UInt64 α)) (v : α) : IO UInt64 :=
  box.atomically <| modifyGet fun (n, m) => (n, (n + 1, m.insert n v))
private def popHandle {α : Type} (box : Std.Mutex (UInt64 × Std.HashMap UInt64 α)) (id : UInt64) : IO (Option α) :=
  box.atomically <| modifyGet fun (n, m) => match m[id]? with | some e => (some e, (n, m.erase id)) | none => (none, (n, m))
private def putHandle {α : Type} (box : Std.Mutex (UInt64 × Std.HashMap UInt64 α)) (id : UInt64) (v : α) : IO Unit :=
  box.atomically <| modify fun (n, m) => (n, m.insert id v)

inductive PgTxEntry where | pending (dbCfg : Db.DbConfig) (conn : Db.PgWire.PgConn) (wasReused : Bool) (cfg : Db.PgWire.PgConnParams) (uid ptag claimsJson : String) | active (dbCfg : Db.DbConfig) (conn : Db.PgWire.PgConn)
initialize pgTxBox : Std.Mutex (UInt64 × Std.HashMap UInt64 PgTxEntry) ← Std.Mutex.new (1, {})
@[inline] private def withPgTx {α : Type} (txId : UInt64) (f : PgTxEntry → IO (Except ApiError α)) : IO (Except ApiError α) := do
  match ← popHandle pgTxBox txId with | some e => f e | none => return .error (ApiError.internal "unknown or closed PostgreSQL transaction")
private def execPgTagAndRelease (conn : Db.PgWire.PgConn) (cmd : String) : IO (Except String String) := do
  let (res, conn') ← Db.PgWire.execSimpleOnConnTag conn cmd
  match res with | .ok (tag, cFinal) => Db.PgWire.releaseConn cFinal; return .ok tag | .error e => Db.PgWire.releaseConn { conn' with healthy := false }; return .error e
private def finishPgTx (conn : Db.PgWire.PgConn) (cmd : String) : IO (Except ApiError Unit) := do
  if cmd == "COMMIT" && conn.txStatus == 0x45 then discard <| execPgTagAndRelease conn "ROLLBACK"; return .error (ApiError.internal "postgres COMMIT failed: transaction was already aborted (25P02)")
  match ← execPgTagAndRelease conn cmd with
  | .ok tag => return if cmd == "COMMIT" && !tag.isEmpty && tag != "COMMIT" then .error (ApiError.internal s!"postgres COMMIT was rolled back by server (tag `{tag}`, aborted transaction 25P02)") else .ok ()
  | .error e => return .error (ApiError.internal s!"postgres {cmd} failed: {e}")
private def finishPgTxEntry (entry : PgTxEntry) (cmd : String) : IO (Except ApiError Unit) :=
  match entry with | .pending _ conn _ _ _ _ _ => do Db.PgWire.releaseConn conn; return .ok () | .active _ conn => finishPgTx conn cmd
private def runPgBackfills (url : String) (ssrfGuard : Bool) (tables : List Db.TableSchema) (backfills : List Db.SqlQuery) : IO (Except ApiError Unit) := do
  if backfills.isEmpty then return .ok ()
  let tbls := (backfills.filterMap fun | .update tbl _ _ _ => some tbl | _ => none).eraseDups
  let execToggle (enable : Bool) : Db.MigrateExec.TxM Unit := do
    let ddl := "; ".intercalate <| tbls.flatMap fun t => (tables.find? (·.name == t)).elim [] fun ts =>
      Db.MigrateExec.toggleTableGuardsSql t.raw ts.hasAnyRls ts.rlsUpdateTrigger?.isSome enable
    if !ddl.isEmpty then Db.MigrateExec.txSimple ddl s!"backfill {if enable then "ENABLE" else "DISABLE"} RLS failed"
  mapApi <| Db.MigrateExec.withPgTxConn url ssrfGuard true do
    execToggle false
    backfills.forM fun q => let (sql, params) := q.compile; discard <| Db.MigrateExec.txQuery sql params "backfill failed"
    execToggle true
initialize trgmEnsuredUrls : Std.Mutex (Std.HashSet String) ← Std.Mutex.new {}
@[noinline] def migrateDatabase (cfg : Db.DbConfig) : IO (Except ApiError (List Db.MigrationStep)) := do
  if cfg.tables.isEmpty then return .ok []
  let (rawEnv?, onCr) ← loadDeployEnvFlags
  let twoRole := cfg.usesTwoRoleRls
  let (tr, runtimeRole?) ← if !twoRole then
      match ← resolveDbConfigCore rawEnv? onCr cfg with
      | .error e => return .error e | .ok tr => pure (tr, none)
    else
      let trMig ← match ← resolveDbMigrationConfigCore rawEnv? onCr cfg with | .error e => return .error e | .ok tr => pure tr
      let trApp ← match ← resolveDbConfigCore rawEnv? onCr cfg with | .error e => return .error e | .ok tr => pure tr
      match Db.PgWire.parsePgUrl trApp.url with
      | .error e => return .error (ApiError.internal s!"invalid runtime database URL for `{cfg.name}`: {e}")
      | .ok p =>
          if p.user.isEmpty then return .error (ApiError.internal s!"two-role database `{cfg.name}` runtime URL must specify a PostgreSQL user")
          pure (trMig, some p.user)
  ExceptT.run do
    if let some rRole := runtimeRole? then
      liftE (mapApi (Db.MigrateExec.verifyTwoRoleSeparation tr.url tr.ssrfGuard rRole))
    let execOptDdl (ddl : String) : ExceptT ApiError IO Unit := if ddl.isEmpty then pure () else liftE (mapApi (Db.PgWire.execDdl tr.url ddl tr.ssrfGuard))
    if !cfg.extensions.isEmpty then
      liftE (mapApi (Db.MigrateExec.ensureLocalPgvectorIfNeeded tr.url cfg.extensions))
      execOptDdl (Db.renderDatabaseExtensionsDdl cfg.extensions)
    let getCol (r : Db.DbRow) : Option String := match r[0]? with | some (Db.SqlVal.text s) => some s | _ => none
    let introspect (sql t : String) := liftE ((·.mapError fun e => ApiError.internal s!"postgres introspection failed: {e}") <$> Db.PgWire.execParameterized tr.url sql #[.text t] tr.ssrfGuard)
    let allSteps ← cfg.tables.foldlM (init := ([] : List Db.MigrationStep)) fun acc tbl => do
      let colRes ← introspect "SELECT column_name FROM information_schema.columns WHERE table_schema = current_schema() AND table_name = $1" tbl.name.raw
      if colRes.rows.isEmpty then return acc ++ Db.diffTableSchema [] [] tbl false
      let idxRes ← introspect "SELECT indexname FROM pg_indexes WHERE schemaname = current_schema() AND tablename = $1" tbl.name.raw
      return acc ++ Db.diffTableSchema (colRes.rows.toList.filterMap getCol) (idxRes.rows.toList.filterMap getCol) tbl true
    liftP ((Db.verifyMigrationSafe allSteps).mapError ApiError.internal); execOptDdl (Db.renderMigrationDdl allSteps)
    liftE (runPgBackfills tr.url tr.ssrfGuard cfg.tables cfg.backfills)
    execOptDdl (Db.renderDatabaseCheckDdl cfg.tables)
    execOptDdl (Db.renderDatabaseRlsDdl cfg.tables cfg.rlsFns (!twoRole))
    if let some rRole := runtimeRole? then
      liftE (mapApi (Db.MigrateExec.grantTwoRoleRuntimePrivileges tr.url tr.ssrfGuard rRole cfg.tables cfg.rlsFns (skipVerify := true)))
    return allSteps

private def runAead (op : ByteArray → ByteArray → ByteArray → IO (Except String ByteArray)) (keyEnv : String) (fallback? : Option String) (aad data : ByteArray) : IO (Except ApiError ByteArray) := do
  match ← resolveEnvWithDefault keyEnv (fallback?.bind fun s => if s.isEmpty then none else some s) with
  | some k => mapApi (op k.toUTF8 aad data) | none => return .error (ApiError.internal s!"missing required encryption key `{keyEnv}`")

@[noinline] def execNativeHttp (gcpCache? : Option (Prim.StateBox (Array GcpTokenCacheEntry))) (ssrfGuard : Bool) (req : OutboundReq)
    (metadataBaseUrl? : Option String := none) (devExtOverrides : List (String × String) := []) : IO (Except ApiError OutboundResp) := do
  let authHdrs ← match ← resolveAuthHeaders gcpCache? req.auth ssrfGuard metadataBaseUrl? with | .ok h => pure h | .error e => return .error e
  let cleanHdrs := (req.headers.map fun (k, v) => (sanitizeHeader k, sanitizeHeader v)).filter fun (k, _) => !authHdrs.any fun (ak, _) => eqCI k ak
  let allHdrs := (cleanHdrs ++ authHdrs).toArray
  let (baseOrigin, effSsrf) := resolveBaseOrigin req devExtOverrides
  match ← execHttpCall req.method (baseOrigin ++ req.pathAndQuery) allHdrs req.body effSsrf with
  | .error e =>
      let hint := if effSsrf && req.serviceName != "Webhook" && e.startsWith "SSRF blocked:" then s!" (add `ssrfGuard false` to `external {req.serviceName}` if this service intentionally targets a private/localhost address)" else ""
      return .error (ApiError.internal s!"external HTTP transport error ({req.serviceName}): {e}{hint}")
  | .ok (st, respBody, respHdrs) => return .ok { status := st.toUInt32, body := respBody, headers := respHdrs.toList }

@[noinline] private def execPgTxBegin (dbCfg : Db.DbConfig) (url : String) (ssrfGuard : Bool) (auth : AuthToken) : IO (Except ApiError UInt64) := mapApi <| ExceptT.run do
  let cfg := { ← liftP (Db.PgWire.parsePgUrl url) with ssrfGuard }
  let (conn, wasReused) ← liftE (Db.PgWire.acquireConn cfg)
  let (uid?, ptag, claimsJson) := auth.rlsSessionTriple
  let entry := PgTxEntry.pending dbCfg conn wasReused cfg (uid?.getD "") ptag claimsJson
  liftIO (allocHandle pgTxBox entry)

/-! ## Modular Runtime Capability Hooks (Enables Linker `--gc-sections` Pruning) -/

structure NativeOutboundHooks where execHttp : Option (Prim.StateBox (Array GcpTokenCacheEntry)) → Bool → List (String × String) → OutboundReq → IO (Except ApiError OutboundResp)
structure NativeDbHooks where
  (mkCache : Option Db.DbConfig → IO (Option DbResolveCache)) (dbExec : Option DbResolveCache → Db.DbConfig → Db.SqlQuery → AuthToken → IO (Except ApiError Db.DbResult))
  (dbExecDdl : Db.DbConfig → IO (Except ApiError Unit)) (dbTxBegin : Option DbResolveCache → Db.DbConfig → AuthToken → IO (Except ApiError UInt64))
  (dbTxExec : UInt64 → Db.SqlQuery → IO (Except ApiError Db.DbResult)) (dbTxCommit : UInt64 → IO (Except ApiError Unit)) (dbTxRollback : UInt64 → IO Unit)
  (ensureAuthUsers : Db.DbConfig → IO (Except ApiError Unit)) (claimAuthUser : Db.DbConfig → String → IO (Except ApiError Bool)) (releaseAuthUser : Db.DbConfig → String → IO Unit)
structure NativeOidcHooks where
  (initRuntime : Qed.Auth.OidcAuthSpec → List String → Bool → Option String → IO (Option Qed.Auth.Oidc.OidcRuntime))
  (verifyJwt : Qed.Auth.Oidc.OidcRuntime → String → IO (Option String × List (String × String) × AuthMethod))
  (mkSystemCache : IO Qed.Auth.Oidc.SystemOidcCache)
  (verifySystemJwt : Option Qed.Auth.Oidc.SystemOidcCache → Bool → String → String → String → IO (Except ApiError OidcTokenClaims))
  (handleRoute : Qed.Auth.Oidc.OidcRuntime → ParsedReqHead → String → String → List (String × String) → Option String → List (String × String) → Bool →
    Option (String → List (String × String) → IO (Except (Nat × String) (Array SetCookie))) → ByteArray → List (String × String) → IO (Option ByteArray))
structure NativeCapabilities where (db? : Option NativeDbHooks := none) (oidc? : Option NativeOidcHooks := none) (outbound? : Option NativeOutboundHooks := none)

def NativeOutboundHooks.live : NativeOutboundHooks := { execHttp := fun c g ovs r => execNativeHttp c g r none ovs }
def NativeOidcHooks.live : NativeOidcHooks := {
  initRuntime := fun s b d o => Qed.Auth.Oidc.initOidcRuntime s b d o
  verifyJwt := fun rt tok => do match ← Qed.Auth.Oidc.verifyOidcJwt execHttpCall rt tok with | .ok jc => return (some jc.sub, jc.flatClaims, .oidcJwt) | .error _ => return (none, [], .none)
  mkSystemCache := Qed.Auth.Oidc.mkSystemOidcCache
  verifySystemJwt := fun cache? dev iss aud tok => Qed.Auth.Oidc.verifySystemOidcJwt execHttpCall cache? dev iss aud tok
  handleRoute := fun rt req path query cookies user claims isHead onCb body corsHdrs => Qed.Auth.Oidc.handleAuthRoute execHttpCall rt req path query cookies user claims isHead onCb body corsHdrs }

structure NativeSrvEnv where
  (caps : NativeCapabilities := {}) (gcpCache? : Option (Prim.StateBox (Array GcpTokenCacheEntry)) := none) (dbCache? : Option DbResolveCache := none)
  (sysOidcCache? : Option Qed.Auth.Oidc.SystemOidcCache := none) (ssrfGuard : Bool := true) (devMode : Bool := false) (devExtOverrides : List (String × String) := [])

inductive NativeSinkMode where
  | none | cookies (ref : IO.Ref (Array SetCookie)) | sse (ref : IO.Ref (Array SseEvent)) | ws (ref : IO.Ref Bool)
  | split (cookieSink? : Option (IO.Ref (Array SetCookie))) (sseSink? : Option (IO.Ref (Array SseEvent)))

structure LiveProcEntry where
  child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }
  stdoutTask : Task (Except IO.Error String)
  stderrTask : Task (Except IO.Error String)

initialize liveProcBox : Std.Mutex (UInt64 × Std.HashMap UInt64 LiveProcEntry) ← Std.Mutex.new (1, {})
private def finishLiveProc (e : LiveProcEntry) (exitCode : UInt32) : IO ProcOutput := do
  let stdout ← match e.stdoutTask.get with | .ok s => pure s | .error _ => pure ""
  let stderr ← match e.stderrTask.get with | .ok s => pure s | .error _ => pure ""
  return { exitCode, stdout, stderr }
private def waitLiveProcLoop (e : LiveProcEntry) (deadlineMs stepMs : Nat) : Nat → IO (Option UInt32)
  | 0 => e.child.tryWait
  | fuel + 1 => do
      if let some code ← e.child.tryWait then return some code
      let now ← IO.monoMsNow
      if now >= deadlineMs then return none
      let waitNow := min stepMs (deadlineMs - now)
      IO.sleep waitNow.toUInt32
      waitLiveProcLoop e deadlineMs (min 50 (stepMs * 2)) fuel
@[noinline] private def execProcSpawn (cmd : String) (args : Array String) (cwd? : Option String) (envVars : List (String × Option String)) : IO (Except ApiError ProcHandle) := do
  let count ← liveProcBox.atomically (return (← get).2.size)
  if count >= 256 then return .error (ApiError.internal "too many active spawned subprocesses (limit 256)")
  try
    let child ← IO.Process.spawn { cmd, args, cwd := cwd?.map System.FilePath.mk, env := envVars.toArray, stdin := .null, stdout := .piped, stderr := .piped }
    let stdoutTask ← IO.asTask child.stdout.readToEnd .dedicated
    let stderrTask ← IO.asTask child.stderr.readToEnd .dedicated
    let pid ← allocHandle liveProcBox { child, stdoutTask, stderrTask }
    return .ok ⟨pid⟩
  catch e => return .error (ApiError.internal e.toString)
@[noinline] private def execProcWait (h : ProcHandle) (timeoutMs : Nat) : IO (Except ApiError (Option ProcOutput)) := do
  let some entry ← popHandle liveProcBox h.id | return .error (ApiError.internal "unknown or already finished process handle")
  try
    let code? ← if timeoutMs == 0 then entry.child.tryWait else do
      let deadline := (← IO.monoMsNow) + timeoutMs
      waitLiveProcLoop entry deadline 2 (timeoutMs / 2 + 4)
    match code? with
    | some code => return .ok (some (← finishLiveProc entry code))
    | none => putHandle liveProcBox h.id entry; return .ok none
  catch e =>
    putHandle liveProcBox h.id entry
    return .error (ApiError.internal e.toString)
@[noinline] private def execProcKill (h : ProcHandle) : IO (Except ApiError ProcOutput) := do
  let some entry ← popHandle liveProcBox h.id | return .error (ApiError.internal "unknown or already finished process handle")
  try
    let code ← match ← entry.child.tryWait with
      | some c => pure c
      | none => do (try entry.child.kill catch _ => pure ()); entry.child.wait
    return .ok (← finishLiveProc entry code)
  catch e => return .error (ApiError.internal e.toString)

@[inline] private def markBlocked : NativeSinkMode → IO Unit | .ws ref => ref.set true | _ => pure ()
@[inline] private def runBlk {α : Type} (sink : NativeSinkMode) (act : IO α) : IO α := do markBlocked sink; act
@[inline] private def runBlkIo {α : Type} (sink : NativeSinkMode) (act : IO α) : IO (Except ApiError α) := do
  markBlocked sink; try .ok <$> act catch e => return .error (ApiError.internal e.toString)
private def noDbErr : ApiError := ApiError.internal "database capability not enabled for this server"
@[inline] private def withNativeDb {α : Type} (env : NativeSrvEnv) (sink : NativeSinkMode) (f : NativeDbHooks → IO (Except ApiError α)) : IO (Except ApiError α) :=
  runBlk sink <| match env.caps.db? with | some h => f h | none => pure (.error noDbErr)

@[implicit_reducible] def mkNativeServerInstCore (env : NativeSrvEnv) (sink : NativeSinkMode) : MonadServer IO where
  exec
    | .httpCall req => runBlk sink <| match env.caps.outbound? with | some h => h.execHttp env.gcpCache? env.ssrfGuard env.devExtOverrides req | none => pure (.error (ApiError.internal "outbound HTTP capability not enabled for this server"))
    | .dbExec cfg q auth => withNativeDb env sink (·.dbExec env.dbCache? cfg q auth)
    | .dbExecDdl cfg => withNativeDb env sink (·.dbExecDdl cfg)
    | .dbTxBegin cfg auth => withNativeDb env sink (·.dbTxBegin env.dbCache? cfg auth)
    | .dbTxExec _ tid q => withNativeDb env sink (·.dbTxExec tid q)
    | .dbTxCommit _ tid => withNativeDb env sink (·.dbTxCommit tid)
    | .dbTxRollback _ tid => runBlk sink <| match env.caps.db? with | some h => h.dbTxRollback tid | none => pure ()
    | .setCookie c => match sink with | .cookies ref | .split (some ref) _ => ref.modify (·.push c) | _ => pure ()
    | .sendSse ev => match sink with | .sse ref | .split _ (some ref) => ref.modify (·.push ev) | _ => pure ()
    | .readEnv v => Prim.getEnv v | .nowMs => Prim.nowMs | .sleep ms => runBlk sink (IO.sleep ms.toUInt32)
    | .randomHex n => Prim.randomHex n | .randomBytes n => Prim.randomBytes n | .wsBroadcast t p => Prim.wsBroadcast t p
    | .aeadEncrypt kEnv fb aad pt => runAead Prim.aeadEncrypt kEnv fb aad pt | .aeadDecrypt kEnv fb aad ct => runAead Prim.aeadDecrypt kEnv fb aad ct
    | .procExec cmd args cwd? envVars => runBlkIo sink do
        let out ← IO.Process.output { cmd, args, cwd := cwd?.map System.FilePath.mk, env := envVars.toArray }
        return { exitCode := out.exitCode, stdout := out.stdout, stderr := out.stderr }
    | .procSpawn cmd args cwd? envVars => runBlk sink (execProcSpawn cmd args cwd? envVars)
    | .procWait h timeoutMs => runBlk sink (execProcWait h timeoutMs)
    | .procKill h => runBlk sink (execProcKill h)
    | .fsRead path => runBlkIo sink (IO.FS.readBinFile path) | .fsWrite path data => runBlkIo sink (IO.FS.writeBinFile path data)
    | .fsMkdirAll path => runBlkIo sink (IO.FS.createDirAll path) | .fsExists path => runBlk sink (System.FilePath.mk path).pathExists
    | .fsRemoveAll path => runBlkIo sink do let p : System.FilePath := path; if ← p.pathExists then if ← p.isDir then IO.FS.removeDirAll p else IO.FS.removeFile p
    | .fsMktempDir pfx => runBlkIo sink do
        let clean := String.ofList (pfx.toList.filter fun c => c.isAlphanum || c == '-' || c == '_')
        let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/{if clean.isEmpty then "qed-" else clean}{← Prim.randomHex 8}"
        IO.FS.createDirAll dir; return dir
    | .verifyOidcJwt iss aud tok => runBlk sink <| match env.caps.oidc? with
        | some h => h.verifySystemJwt env.sysOidcCache? env.devMode iss aud tok
        | none => pure (.error (ApiError.internal "OIDC capability not enabled for this server"))

def mkNativeSrvEnv (caps : NativeCapabilities) (primaryDb? : Option Db.DbConfig) (devMode : Bool)
    (devExtOverrides : List (String × String) := []) : IO NativeSrvEnv := do
  let gcpCache? ← if caps.outbound?.isSome then some <$> Prim.mkStateBox (#[] : Array GcpTokenCacheEntry) else pure none
  let dbCache? ← match caps.db? with | some db => db.mkCache primaryDb? | none => pure none
  let sysOidcCache? ← match caps.oidc? with | some h => some <$> h.mkSystemCache | none => pure none
  return { caps, gcpCache?, dbCache?, sysOidcCache?, ssrfGuard := !devMode, devMode, devExtOverrides := if devMode then devExtOverrides else [] }

@[inline] def applySseEvents (res : Except ApiError (Option HttpResponse)) (sseEvs : Array SseEvent) : Except ApiError (Option HttpResponse) :=
  match res with
  | .ok (some resp) => .ok (some (if !sseEvs.isEmpty && startsWithCI resp.contentType "text/event-stream" then { resp with body := SseEvent.formatStreamArray sseEvs } else resp))
  | other => other
@[inline, implicit_reducible] def mkPlainSrvInst (env : NativeSrvEnv) : MonadServer IO := mkNativeServerInstCore env .none
@[inline, implicit_reducible] def mkWsBlkSrvInst (env : NativeSrvEnv) (ref : IO.Ref Bool) : MonadServer IO := mkNativeServerInstCore env (.ws ref)
@[inline] def runPlain {α : Type} (act : IO α) : IO (α × Array SetCookie) := do return (← act, #[])
@[inline] def runCookie {α : Type} (env : NativeSrvEnv) (f : MonadServer IO → IO α) : IO (α × Array SetCookie) := do
  let r ← IO.mkRef (#[] : Array SetCookie); return (← f (mkNativeServerInstCore env (.cookies r)), ← r.get)
@[inline] def runSse (env : NativeSrvEnv) (f : MonadServer IO → IO (Except ApiError (Option HttpResponse))) : IO (Except ApiError (Option HttpResponse) × Array SetCookie) := do
  let r ← IO.mkRef (#[] : Array SseEvent); return (applySseEvents (← f (mkNativeServerInstCore env (.sse r))) (← r.get), #[])
@[inline] def runCookieSse (env : NativeSrvEnv) (f : MonadServer IO → IO (Except ApiError (Option HttpResponse))) : IO (Except ApiError (Option HttpResponse) × Array SetCookie) := do
  let cR ← IO.mkRef (#[] : Array SetCookie); let sR ← IO.mkRef (#[] : Array SseEvent)
  return (applySseEvents (← f (mkNativeServerInstCore env (.split (some cR) (some sR)))) (← sR.get), ← cR.get)
@[inline, implicit_reducible] def withStateBox {σ : Type} (box : Prim.StateBox σ) : MonadAtomic σ IO where
  runAtomic := Prim.atomicModify box; runAtomicRead := Prim.atomicRead box

/-! ## Startup Checks & Auth User Tracking -/

private def checkAllStartup {α β ε : Type} (xs : Array α) (run : α → IO (Except ε β)) (errMsg : α → ε → String) : IO Bool :=
  xs.foldlM (init := true) fun ok x => do match ← run x with | .ok _ => return ok | .error e => IO.eprintln (errMsg x e); return false
def verifyRequiredSecrets (secrets : Array String) : IO Bool :=
  checkAllStartup secrets requireSecretEnv fun name _ => s!"✗ missing required secret `{name}` (set `{name}` before starting the server)"
def initDatabases (dbs : Array Db.DbConfig) : IO Bool :=
  checkAllStartup dbs (fun cfg => withResolvedDb cfg none fun tr => Db.MigrateExec.verifyDatabaseSchema tr.url tr.ssrfGuard cfg)
    fun cfg e => s!"✗ database `{cfg.name}` schema check failed: {e.message}"

def NativeDbHooks.live : NativeDbHooks := {
  mkCache := fun p => some <$> mkDbResolveCache p
  dbExec := fun dbCache? cfg q auth => withResolvedDb cfg dbCache? fun tr => do
    if q.usesTrgm then if !(← trgmEnsuredUrls.atomically (return (← get).contains tr.url)) then
      match ← mapApi (Db.PgWire.execDdl tr.url "CREATE EXTENSION IF NOT EXISTS \"pg_trgm\";" tr.ssrfGuard) with | .ok () => trgmEnsuredUrls.atomically (modify (·.insert tr.url)) | .error e => return .error e
    let (sqlPg, pPg) := q.compileForConfig cfg
    if cfg.isDynamicExternal then mapApi (Db.PgWire.execParameterized tr.url sqlPg pPg tr.ssrfGuard (!q.isWrite))
    else let (uid?, ptag, claimsJson) := auth.rlsSessionTriple; mapApi (Db.PgWire.execParameterizedWithSession tr.url sqlPg pPg (uid?.getD "") ptag tr.ssrfGuard claimsJson (!q.isWrite))
  dbExecDdl := fun cfg => (·.map fun _ => ()) <$> migrateDatabase cfg
  dbTxBegin := fun dbCache? cfg auth => withResolvedDb cfg dbCache? fun tr => execPgTxBegin cfg tr.url tr.ssrfGuard auth
  dbTxExec := fun tid q => withPgTx tid fun entry => do
    match entry with
    | .pending dbCfg conn wasReused pgCfg uid ptag claimsJson =>
        let (s, p) := q.compileForConfig dbCfg
        match ← Db.PgWire.beginSessionExec pgCfg conn wasReused uid ptag claimsJson s p (!q.isWrite) with
        | .ok (dbRes, cNext) => putHandle pgTxBox tid (.active dbCfg cNext); return .ok dbRes
        | .error (e, cAborted?) =>
            if let some c := cAborted? then putHandle pgTxBox tid (.active dbCfg c)
            return .error (ApiError.internal e)
    | .active dbCfg conn =>
        let (s, p) := q.compileForConfig dbCfg
        let (res, conn') ← Db.PgWire.execOnConn conn s p
        match res with
        | .ok (dbRes, cNext) => putHandle pgTxBox tid (.active dbCfg cNext); return .ok dbRes
        | .error e => (if conn'.healthy then putHandle pgTxBox tid (.active dbCfg conn') else Db.PgWire.releaseConn conn'); return .error (ApiError.internal e)
  dbTxCommit := fun tid => withPgTx tid (finishPgTxEntry · "COMMIT")
  dbTxRollback := fun tid => do if let some entry ← popHandle pgTxBox tid then discard <| finishPgTxEntry entry "ROLLBACK"
  ensureAuthUsers := fun cfg => withResolvedDb cfg none fun tr => Db.MigrateExec.verifyAuthUsersTable tr.url tr.ssrfGuard cfg.name
  claimAuthUser := fun cfg sub => withResolvedDb cfg none fun tr => do
    (·.map (!·.rows.isEmpty)) <$> mapApi (Db.PgWire.execParameterized tr.url "INSERT INTO \"_qed_auth_users\" (\"sub\", \"created_at\") VALUES ($1, $2) ON CONFLICT (\"sub\") DO NOTHING RETURNING \"sub\"" #[.text sub, .int (Int.ofNat (← Prim.nowMs).toNat)] tr.ssrfGuard)
  releaseAuthUser := fun cfg sub => do if let .ok tr ← resolveDbConfig cfg then discard <| Db.PgWire.execParameterized tr.url "DELETE FROM \"_qed_auth_users\" WHERE \"sub\" = $1" #[.text sub] tr.ssrfGuard }

def NativeCapabilities.full : NativeCapabilities :=
  { db? := some NativeDbHooks.live, oidc? := some NativeOidcHooks.live, outbound? := some NativeOutboundHooks.live }

@[implicit_reducible] def mkNativeServerInst (gcpCache? : Option (Prim.StateBox (Array GcpTokenCacheEntry)))
    (cookieSink? : Option (IO.Ref (Array SetCookie)) := none) (sseSink? : Option (IO.Ref (Array SseEvent)) := none) : MonadServer IO :=
  mkNativeServerInstCore { caps := NativeCapabilities.full, gcpCache? } (.split cookieSink? sseSink?)
instance : MonadServer IO := mkNativeServerInstCore { caps := NativeCapabilities.full } .none

/-! ## Full-Stack Native Server Runner (HTTP/1.1 + Static + RFC 6455 WS + SSR) -/

abbrev WsDispatchFn := RequestCtx → UInt8 → String → ByteArray → ByteArray → IO (Except ApiError ByteArray)
abbrev WsDispatchOptBlkFn := Option (IO.Ref Bool) → WsDispatchFn
abbrev HttpDispatchFn := RequestCtx → String → String → IO (Except ApiError (Option HttpResponse) × Array SetCookie)
private abbrev WsProjectFn := RequestCtx → String → ByteArray → ByteArray → WsProjectOut
private abbrev WsSubs := Array (Nat × String × ByteArray)
private abbrev WireParts := ByteArray × ByteArray
private structure WsFragState where (active : Bool := false) (opcode : UInt8 := 0) (buf : ByteArray := ByteArray.empty)

private def logAndRedactApiErr (devMode : Bool) (scope : String) (e : ApiError) : IO String := do
  if e.httpStatus >= 500 then IO.eprintln s!"[qed 5xx] {scope}: {e.message}"
  return e.wireMessage devMode

private def logDevReq (devMode : Bool) (method path : String) (status t0 : Nat) : IO Unit := do
  if devMode then
    let ms := (← IO.monoMsNow) - t0
    IO.eprintln s!"  [dev] {method} {path} -> {status} ({ms}ms)"

@[noinline] private def handleMuxPayload (wsDispatchFn : WsDispatchFn) (wsProjectFn? : Option WsProjectFn) (devMode : Bool) (ctx : RequestCtx) (rawFrame : ByteArray) (subs : WsSubs) :
    IO (ByteArray × WsSubs × Array Prim.WsSubOp) := do
  let findSub (sid : UInt32) := subs.find? (·.1 == sid.toNat); let dropSub (sid : Nat) (arr : WsSubs) := arr.filter (·.1 != sid)
  let errWire (sid : UInt32) (msg : String) := encodeWsFrame 0x02 (WsMuxFrame.encode (.err sid msg))
  match WsMuxFrame.decode rawFrame with
  | .error errMsg => return ((readU32BE rawFrame 1).elim ByteArray.empty fun s => errWire (UInt32.ofNat s) errMsg, subs, #[])
  | .ok (.sub sid ch params) =>
      if ch.isEmpty || ch.utf8ByteSize > 256 then return (errWire sid "invalid channel name length", subs, #[])
      let oldSub? := findSub sid; let subsNoOld := if oldSub?.isSome then dropSub sid.toNat subs else subs
      if let some (_, oldCh, oldParams) := oldSub? then discard <| wsDispatchFn ctx 3 oldCh oldParams ByteArray.empty
      let remOps := if oldSub?.isSome then #[Prim.WsSubOp.removeSub sid.toNat] else #[]
      if subsNoOld.size >= 64 then return (errWire sid "too many subscriptions on connection", subsNoOld, remOps)
      match ← wsDispatchFn ctx 1 ch params ByteArray.empty with
      | .ok snap =>
          let proj : Nat := match wsProjectFn? with | none => 0 | some pf => if (pf {} ch ByteArray.empty (ByteArray.mk #[0xFF])).isSome then 1 else 0
          return (encodeWsFrame 0x02 (WsMuxFrame.encode (.joinOk sid snap)), subsNoOld.push (sid.toNat, ch, params), #[.addSub sid.toNat (ch ++ ":" ++ Proto.encodeHex params) ch params proj])
      | .error e => return (errWire sid (← logAndRedactApiErr devMode s!"WS join {ch}" e), subsNoOld, remOps)
  | .ok (.unsub sid) =>
      if let some (_, ch, params) := findSub sid then discard <| wsDispatchFn ctx 3 ch params ByteArray.empty; return (ByteArray.empty, dropSub sid.toNat subs, #[.removeSub sid.toNat])
      return (ByteArray.empty, subs, #[])
  | .ok (.send sid payload) =>
      if let some (_, ch, params) := findSub sid then discard <| wsDispatchFn ctx 2 ch params payload
      return (ByteArray.empty, subs, #[])
  | .ok _ => return (ByteArray.empty, subs, #[])

private def stepWsRxLoop (wsDispatchFn : WsDispatchFn) (wsProjectFn? : Option WsProjectFn) (devMode : Bool) (ctx : RequestCtx) (rx : ByteArray) (off : Nat) (frag : WsFragState)
    (subs : WsSubs) (outWire : ByteArray) (ops : Array Prim.WsSubOp) : IO (Prim.WsStepOut WsFragState) := do
  let mkOut (c : Nat) (w : ByteArray) (cl : Nat) (f := frag) (o := ops) : Prim.WsStepOut WsFragState := { consumed := c, outWire := w, closeFlag := cl, fragState := f, subOps := o }
  let catW (a b : ByteArray) := if a.isEmpty then b else if b.isEmpty then a else appendByteSlice a b
  let catO (a b : Array Prim.WsSubOp) := if a.isEmpty then b else if b.isEmpty then a else a ++ b
  match decodeWsFrame rx off with
  | .needMore => return mkOut off outWire 0
  | .protocolErr code => return mkOut rx.size (catW outWire (encodeWsCloseFrame code)) 1
  | .frame fin opcode payload consumed =>
      if _ : consumed = 0 then return mkOut off outWire 0 else
      let nextOff := off + consumed; let closeWith (code : UInt16) (f := frag) := pure (true, f, subs, catW outWire (encodeWsCloseFrame code), ops)
      let dispatchMsg (op : UInt8) (data : ByteArray) (f : WsFragState) := do
        let (w', s', o') ← if op == 0x02 then handleMuxPayload wsDispatchFn wsProjectFn? devMode ctx data subs else pure (ByteArray.empty, subs, #[])
        pure (false, f, s', catW outWire w', catO ops o')
      let (close, frag', subs', outWire', ops') ←
        if opcode == 0x08 then closeWith 1000
        else if opcode == 0x09 then pure (false, frag, subs, catW outWire (encodeWsFrame 0x0A payload), ops)
        else if opcode == 0x0A then pure (false, frag, subs, outWire, ops)
        else if opcode == 0x01 || opcode == 0x02 then
          if frag.active then closeWith 1002 else if fin then dispatchMsg opcode payload frag else pure (false, { active := true, opcode, buf := payload }, subs, outWire, ops)
        else if opcode == 0x00 then
          if !frag.active then closeWith 1002 else if frag.buf.size + payload.size > maxWsMsgBytes then closeWith 1009 {}
          else let combined := frag.buf ++ payload; if fin then dispatchMsg frag.opcode combined {} else pure (false, { frag with buf := combined }, subs, outWire, ops)
        else closeWith 1002
      if !close ∧ nextOff < rx.size then stepWsRxLoop wsDispatchFn wsProjectFn? devMode ctx rx nextOff frag' subs' outWire' ops'
      else return mkOut nextOff outWire' (if close then 1 else 0) frag' ops'
termination_by rx.size - off

private def resolveAuthPrincipal (cfg : ServerConfig) (devMode : Bool) (oidcHooks? : Option NativeOidcHooks) (oidcRt? : Option Qed.Auth.Oidc.OidcRuntime) (bearer? : Option String) (cookies : List (String × String)) :
    IO (Option String × List (String × String) × AuthMethod) := do
  let pSecs := match oidcRt? with | some rt => if !rt.cfg.preparedSecrets.isEmpty then rt.cfg.preparedSecrets else cfg.preparedSecrets | none => cfg.preparedSecrets
  if let some tok := bearer? then
    if let (some hooks, some rt) := (oidcHooks?, oidcRt?) then if hasExactlyTwoDots tok then return ← hooks.verifyJwt rt tok
    if tok.startsWith "v2." || tok.startsWith "tx1." || tok.startsWith "ot1." || pSecs.isEmpty then return (none, [], .none)
    match ← verifyUserTokenWithNowPrepared pSecs.rawKeys tok (← nowSec) with
    | some uid => return (some uid, [], .bearer) | none => return (none, [], .none)
  let sessTok? := if devMode then (cookies.lookup "__Host-qed_session").orElse fun _ => cookies.lookup "qed_session" else cookies.lookup "__Host-qed_session"
  if let some tok := sessTok? then if tok.startsWith "v2." then
    match ← Qed.Auth.Oidc.verifySessionCookieV2Prepared pSecs tok (← nowSec) with
    | some p => return (some p.userId, p.claims, .session) | none => return (none, [], .none)
  return (none, [], .none)
private def buildRequestCtxReq (cfg : ServerConfig) (devMode : Bool) (req : ParsedReqHead) (clientIp : String)
    (body : ByteArray := ByteArray.empty) (oidcHooks? : Option NativeOidcHooks := none)
    (oidcRt? : Option Qed.Auth.Oidc.OidcRuntime := none) (decodeTextBody : Bool := true) (skipUserAuth : Bool := false) : IO RequestCtx := do
  let bodyStr := if !decodeTextBody || body.isEmpty then "" else (String.fromUTF8? body).getD ""
  if !req.hasCookie && req.auth?.isNone then
    return { headers := req.headers.toList, cookies := [], bearerToken := none, auth := AuthToken.anonymous, clientIp, query := req.query, body := bodyStr }
  let cookies := if !req.hasCookie then [] else collectHeaderCookies req.headers
  let bearer? := match req.auth? with | some a => extractBearer a | none => none
  let auth : AuthToken ← if skipUserAuth then pure AuthToken.anonymous else do
    let (userId?, claims, authMethod) ← resolveAuthPrincipal cfg devMode oidcHooks? oidcRt? bearer? cookies
    pure <| match userId? with | some uid => AuthToken.ofUser uid claims authMethod | none => AuthToken.ofRaw .anonymous claims authMethod
  return { headers := req.headers.toList, cookies, bearerToken := bearer?, auth, clientIp, query := req.query, body := bodyStr }

private structure WireVariants where (headKA headClose body fullKA fullClose : ByteArray)
private def WireVariants.build (mime : String) (body : ByteArray) (etag cacheCtrl : String) (hdrs : List (String × String)) : WireVariants :=
  let headKA := formatHttpResponseHead 200 mime body.size true false (some etag) (some cacheCtrl) hdrs
  let headClose := formatHttpResponseHead 200 mime body.size false false (some etag) (some cacheCtrl) hdrs
  let small := body.size <= 65536
  { headKA, headClose, body,
    fullKA := if small then appendByteSlice headKA body else ByteArray.empty,
    fullClose := if small then appendByteSlice headClose body else ByteArray.empty }
private structure CachedStaticAsset where (fsize mtimeMs : Nat := 0) (etag : String) (notModKA notModClose : ByteArray) (plain : WireVariants) (gzip? : Option WireVariants := none)
@[inline] private def CachedStaticAsset.serve (c : CachedStaticAsset) (req : ParsedReqHead) (isHead keepAlive : Bool) : WireParts :=
  if req.hasIfNoneMatch && etagMatchesIfNoneMatch req.headers c.etag then (if keepAlive then c.notModKA else c.notModClose, ByteArray.empty)
  else let w := if req.acceptsGzip then c.gzip?.getD c.plain else c.plain
       if isHead then (if keepAlive then w.headKA else w.headClose, ByteArray.empty)
       else if keepAlive then (if !w.fullKA.isEmpty then (w.fullKA, ByteArray.empty) else (w.headKA, w.body))
       else if !w.fullClose.isEmpty then (w.fullClose, ByteArray.empty)
       else (w.headClose, w.body)

private def tryGzip (body : ByteArray) (compressible : Bool) : IO (Option ByteArray) := do
  if compressible && body.size >= 256 then let gz ← Prim.gzipCompress body; if !gz.isEmpty && gz.size < body.size then return some gz
  return none
private def addMissingHdrs (dst defs : List (String × String)) : List (String × String) :=
  dst ++ defs.filter fun (k, _) => !dst.any fun (dk, _) => eqCI dk k
private def maybeGzipParts (status : Nat) (contentType : String) (body : ByteArray) (isHead keepAlive noStore acceptsGzip compressible : Bool)
    (etag? cacheCtrl? : Option String := none) (extraHeaders : List (String × String) := []) (contentLen : Nat := body.size)
    (cookiesArr : Array SetCookie := #[]) (cookiesList : List SetCookie := []) : IO WireParts := do
  if !isHead && acceptsGzip then if let some gz ← tryGzip body compressible then
    let hdrs := ("Content-Encoding", "gzip") :: mergeVaryHeader extraHeaders "Accept-Encoding"
    return formatHttpPartsWithLen status contentType gz gz.size false keepAlive noStore etag? cacheCtrl? hdrs cookiesArr cookiesList
  return formatHttpPartsWithLen status contentType body contentLen isHead keepAlive noStore etag? cacheCtrl? extraHeaders cookiesArr cookiesList

@[noinline] private def serveStaticAsset (staticDirFd : Prim.StaticDir) (assetCache? : Option (Prim.StateBox (Std.HashMap String CachedStaticAsset)))
    (req : ParsedReqHead) (st : StaticTarget) (devMode : Bool) (prodSecHdrs : List (String × String)) : IO WireParts := do
  let missingResp : WireParts :=
    if st.isBuildId then formatHttpParts 200 st.mime (if st.relPath == "__dev_status" then "{\"id\":\"0\",\"status\":\"ok\"}".toUTF8 else "0".toUTF8) st.isHead req.keepAlive true (extraHeaders := prodSecHdrs)
    else if st.relPath == "favicon.ico" then (formatNoContentResponse req.keepAlive (some "public, max-age=86400") prodSecHdrs, ByteArray.empty)
    else formatTextParts 404 "not found" st.isHead req.keepAlive prodSecHdrs
  let (prodCacheable, compressible) := (assetCache?.isSome && !devMode && !st.noStore, isCompressibleMime st.mime)
  let baseHdrs := prodSecHdrs ++ (if compressible then [("Vary", "Accept-Encoding")] else [])
  if prodCacheable then if let some ac := assetCache? then
    if st.isHashed then if let some hit ← Prim.atomicRead ac (·[st.relPath]?) then return hit.serve req st.isHead req.keepAlive
    else match ← Prim.readStaticFile staticDirFd st.relPath 1 with
      | none => Prim.atomicModify ac fun m => (if m.contains st.relPath then m.erase st.relPath else m, ()); return missingResp
      | some (fsize, mtimeMs, _) =>
          if let some hit ← Prim.atomicRead ac (·[st.relPath]?) then if hit.fsize == fsize && hit.mtimeMs == mtimeMs then return hit.serve req st.isHead req.keepAlive
          if st.isHead && fsize > 2 * 1024 * 1024 then
            let etag := s!"W/\"{fsize}-{mtimeMs}\""
            if req.hasIfNoneMatch && etagMatchesIfNoneMatch req.headers etag then return (formatNotModifiedResponse etag req.keepAlive prodSecHdrs, ByteArray.empty)
            return formatHttpPartsWithLen 200 st.mime ByteArray.empty fsize true req.keepAlive false (some etag) (some "public, max-age=0, must-revalidate") baseHdrs
  if let some (fsize, mtimeMs, fbytes) ← Prim.readStaticFile staticDirFd st.relPath (if st.isHead && !prodCacheable then 1 else 0) then
    if st.noStore then return ← maybeGzipParts 200 st.mime fbytes st.isHead req.keepAlive true req.acceptsGzip compressible none none prodSecHdrs fsize
    let (etag, cacheCtrl) := (s!"W/\"{fsize}-{mtimeMs}\"", if st.isHashed then "public, max-age=31536000, immutable" else "public, max-age=0, must-revalidate")
    if prodCacheable && fsize <= 2 * 1024 * 1024 then if let some ac := assetCache? then
      let gzip? := (← tryGzip fbytes compressible).map fun gz => WireVariants.build st.mime gz etag cacheCtrl (("Content-Encoding", "gzip") :: ("Vary", "Accept-Encoding") :: prodSecHdrs)
      let entry : CachedStaticAsset := { fsize, mtimeMs, etag, notModKA := formatNotModifiedResponse etag true prodSecHdrs, notModClose := formatNotModifiedResponse etag false prodSecHdrs, plain := WireVariants.build st.mime fbytes etag cacheCtrl baseHdrs, gzip? }
      Prim.atomicModify ac fun m => ((if m.contains st.relPath || m.size < 64 then m.insert st.relPath entry else m), ())
      return entry.serve req st.isHead req.keepAlive
    if req.hasIfNoneMatch && etagMatchesIfNoneMatch req.headers etag then return (formatNotModifiedResponse etag req.keepAlive prodSecHdrs, ByteArray.empty)
    return ← maybeGzipParts 200 st.mime fbytes st.isHead req.keepAlive false req.acceptsGzip compressible (some etag) (some cacheCtrl) baseHdrs fsize
  else return missingResp

@[inline] private def finishHeadParts {Req Ctx : Type} (req : ParsedReqHead) (parts : WireParts) (bodyConsumed : Nat := 0) : Prim.HttpHeadAction Req Ctx :=
  if req.keepAlive then .doneKeepAlive parts.1 parts.2 bodyConsumed else .doneClose parts.1 parts.2 bodyConsumed
private def closedWsBytes {α : Type} (_ : α) (rx : ByteArray) (frag : WsFragState) (_ : WsSubs) (_ : Nat) : IO (Prim.WsStepOut WsFragState) :=
  pure { consumed := rx.size, outWire := ByteArray.empty, closeFlag := 1, fragState := frag, subOps := #[] }

private structure HttpLoopCtx where (cfg : ServerConfig) (staticDirFd : Prim.StaticDir) (healthKA healthClose : ByteArray) (prodSecHdrs htmlCspHdrs : List (String × String))
private def initHttpLoopCtx (staticDir : String) (devMode : Bool) (csp : String := defaultCsp) : IO HttpLoopCtx := do
  let (cfg, staticDirFd) := (← loadServerConfig devMode, ← Prim.openStaticDir staticDir)
  let prodSecHdrs : List (String × String) := if devMode then [] else [("Strict-Transport-Security", defaultHsts)]
  let mkH (ka : Bool) := formatHttpResponse 200 "application/json" "{\"ok\":true}".toUTF8 false ka false (extraHeaders := prodSecHdrs)
  return { cfg, staticDirFd, healthKA := mkH true, healthClose := mkH false, prodSecHdrs, htmlCspHdrs := prodSecHdrs ++ [("Content-Security-Policy", sanitizeHeader csp), ("Cross-Origin-Opener-Policy", defaultCoop)] }

structure FullstackMeta where
  (title serverShortName : String) (requiredSecrets : Array String := #[]) (port : UInt16) (staticDir : String)
  (devMode : Bool := false) (numWorkers : UInt32 := 0) (blockingMethods? : Option (Array String) := none)
  (authSpec? : Option Qed.Auth.OidcAuthSpec := none) (authHookFlags : Bool × Bool := (false, false))
  (primaryDb? : Option Db.DbConfig := none) (wsProjectFn? : Option (RequestCtx → String → ByteArray → ByteArray → WsProjectOut) := none)
  (blockingHttpRoutes? : Option (Array (String × String)) := none)
  (ssrHasBlocking? : Option Bool := none) (wsHasBlocking? : Option Bool := none)
  (nonCookieHttpRoutes? : Option (Array (String × String)) := none)
  (allowedOrigins : Qed.Cloud.EnvMap (Array String) := Qed.Cloud.EnvMap.ofDefault #[])
  (devLoopbackOrigins : Bool := false) (csp : String := defaultCsp)
  (rateLimits : Array Qed.Cloud.RateLimitSpec := #[]) (proxyHops? : Option Nat := none)
  (authPublicOrigins : Qed.Cloud.EnvMap (Option String) := Qed.Cloud.EnvMap.ofDefault none)

private def isRouteInGo (routes : Array (String × String)) (method path : String) (i : Nat) : Bool :=
  if h : i < routes.size then let (m, p) := routes[i]; if m == method && p == path then true else isRouteInGo routes method path (i + 1) else false
termination_by routes.size - i
@[inline] def isRouteIn (routes : Array (String × String)) (method path : String) : Bool := !routes.isEmpty && isRouteInGo routes method path 0

private abbrev SsrRenderFn := PrebuiltDocShell → String → String → String → (String → String → ByteArray → IO (Except String ByteArray)) → Option String → IO (Nat × HeadMeta × ByteArray)

private structure FullstackRt where
  (fm : FullstackMeta) (caps : NativeCapabilities) (ssrRender : SsrRenderFn)
  (dispatchFn : RequestCtx → String → ByteArray → IO (Except ApiError ByteArray × Array SetCookie))
  (wsDispatchFn? : Option WsDispatchOptBlkFn := none) (httpDispatchFn? : Option HttpDispatchFn := none)
  (authHookFn? : Option (RequestCtx → UInt8 → IO (Except ApiError Unit × Array SetCookie)) := none)
  (loop : HttpLoopCtx) (allowedOrigins? : Option String := none) (allowDevLoopback : Bool := false) (oidcRt? : Option Qed.Auth.Oidc.OidcRuntime) (htmlSecHdrs : List (String × String))
  (ssrPlainTailKA ssrPlainTailClose ssrGzipTailKA ssrGzipTailClose : ByteArray)
  (ssrAuthPlainTailKA ssrAuthPlainTailClose ssrAuthGzipTailKA ssrAuthGzipTailClose : ByteArray)
  (memSeenAuthUsers : Prim.StateBox (Std.HashSet String)) (hostScript rpcPrefix : String) (rpcPrefixBytes : Nat)
  (wsPath : String) (assetCache : Prim.StateBox (Std.HashMap String CachedStaticAsset)) (docShell : PrebuiltDocShell)
  (hasBlockingMethods ssrHasBlocking isStandalone isServerOnly : Bool)

private def apiErrWireParts (devMode : Bool) (req : ParsedReqHead) (pathOnly : String) (e : ApiError) (cs : Array SetCookie) (extraHdrs : List (String × String) := []) : IO WireParts := do
  return formatHttpParts e.httpStatus.toNat "text/plain; charset=utf-8" (← logAndRedactApiErr devMode s!"{req.method} {pathOnly}" e).toUTF8 (req.method == "HEAD") req.keepAlive false (extraHeaders := extraHdrs) (cookiesArr := cs)

@[noinline] private def handleFsAuthRoute (fs : FullstackRt) (hooks : NativeOidcHooks) (rt : Qed.Auth.Oidc.OidcRuntime) (req : ParsedReqHead) (ctx : RequestCtx)
    (pathOnly : String) (isHead : Bool) (body : ByteArray) (corsHdrs : List (String × String)) : IO (Option WireParts) := do
  if ((req.method == "POST" || req.method == "GET") && pathOnly == rt.cfg.logoutPath) || (req.method == "POST" && pathOnly == "/_qed/auth/onetap") then
    if let .error (code, msg) := checkOriginAndFetchSite req fs.allowedOrigins? false "auth endpoint" (!fs.fm.devMode) fs.allowDevLoopback then return some (formatTextParts code msg isHead req.keepAlive (mergeVaryHeader (applyCorsHeaders fs.loop.prodSecHdrs corsHdrs) fetchMetadataVary))
  let (hasOnCreate, hasOnSignIn) := fs.fm.authHookFlags
  let claimUser (sub : String) : IO (Except ApiError Bool) := match fs.fm.primaryDb?, fs.caps.db? with
    | some cfg, some db => db.claimAuthUser cfg sub
    | _, _ => .ok <$> Prim.atomicModify fs.memSeenAuthUsers fun s => if s.contains sub then (s, false) else (s.insert sub, true)
  let releaseUser (sub : String) : IO Unit := match fs.fm.primaryDb?, fs.caps.db? with
    | some cfg, some db => db.releaseAuthUser cfg sub
    | _, _ => Prim.atomicModify fs.memSeenAuthUsers fun s => (s.erase sub, ())
  let onAuthCallback? := fs.authHookFn?.map fun hookFn sub filteredClaims => ExceptT.run do
    let hookCtx : RequestCtx := ctx.withAuth (AuthToken.ofUser sub filteredClaims .session)
    let runHook (kind : UInt8) (onErr : IO Unit := pure ()) : ExceptT (Nat × String) IO (Array SetCookie) := do
      let (hRes, hCookies) ← hookFn hookCtx kind
      match hRes with | .ok () => return hCookies | .error e => onErr; throw (e.httpStatus.toNat, ← liftIO (logAndRedactApiErr fs.fm.devMode "auth hook" e))
    let c1 ← if hasOnCreate then match ← liftIO (claimUser sub) with
        | .error e => throw (e.httpStatus.toNat, ← liftIO (logAndRedactApiErr fs.fm.devMode "auth claim" e))
        | .ok claimed => if claimed then runHook 0 (releaseUser sub) else pure #[]
      else pure #[]
    return c1 ++ (← if hasOnSignIn then runHook 1 else pure #[])
  (·.map (·, ByteArray.empty)) <$> hooks.handleRoute rt req pathOnly ctx.query ctx.cookies ctx.userId ctx.claims isHead onAuthCallback? body corsHdrs

@[noinline] private def handleFsRpcRoute (fs : FullstackRt) (req : ParsedReqHead) (ctx : RequestCtx) (pathOnly : String) (isHead : Bool) (body : ByteArray) (corsHdrs : List (String × String)) : IO WireParts := do
  let t0 ← if fs.fm.devMode then IO.monoMsNow else pure 0
  let secCors := mergeVaryHeader (applyCorsHeaders fs.loop.prodSecHdrs corsHdrs) fetchMetadataVary
  let isProtoCt (v : String) := let (lo, hi) := trimWsRange v 0 ((findByte v 0 59).getD v.utf8ByteSize); eqCIRange v lo hi "application/x-protobuf" 0 22
  if let .error (code, msg) := (do checkOriginAndFetchSite req fs.allowedOrigins? false "RPC" (!fs.fm.devMode) fs.allowDevLoopback; if req.dupCt || !req.contentType?.any isProtoCt then throw (415, "RPC requires Content-Type: application/x-protobuf") : Except (Nat × String) Unit) then
    logDevReq fs.fm.devMode req.method pathOnly code t0
    return formatTextParts code msg isHead req.keepAlive secCors
  let (res, cookies) ← fs.dispatchFn ctx (Qed.Str.sliceBytes pathOnly fs.rpcPrefixBytes pathOnly.utf8ByteSize) body
  match res with
  | .ok respBytes =>
      logDevReq fs.fm.devMode req.method pathOnly 200 t0
      return if cookies.isEmpty && corsHdrs.isEmpty then formatOkProtoParts respBytes isHead req.keepAlive (!fs.fm.devMode) else formatHttpParts 200 "application/x-protobuf" respBytes isHead req.keepAlive false (cacheControl? := some "private, no-store") (extraHeaders := secCors) (cookiesArr := cookies)
  | .error apiErr =>
      logDevReq fs.fm.devMode req.method pathOnly apiErr.httpStatus.toNat t0
      apiErrWireParts fs.fm.devMode req pathOnly apiErr cookies secCors

@[noinline] private def serveSpaIndexFallback (fs : FullstackRt) (req : ParsedReqHead) (isHead : Bool) (corsHdrs : List (String × String)) : IO WireParts := do
  match ← Prim.readStaticFile fs.loop.staticDirFd "index.html" (if isHead then 1 else 0) with
  | some (fsize, _, bytes) =>
      maybeGzipParts 200 "text/html; charset=utf-8" bytes isHead req.keepAlive true req.acceptsGzip true
        (extraHeaders := applyCorsHeaders (mergeVaryHeader fs.htmlSecHdrs "Accept-Encoding") corsHdrs) (contentLen := fsize)
  | none => return formatTextParts 404 "not found" isHead req.keepAlive (applyCorsHeaders fs.loop.prodSecHdrs corsHdrs)

@[noinline] private def handleFsSsrRoute (fs : FullstackRt) (req : ParsedReqHead) (ctx : RequestCtx) (isHead : Bool) : IO WireParts := do
  let t0 ← if fs.fm.devMode then IO.monoMsNow else pure 0
  let ssrDispatchBytes (reqMethod url : String) (reqBody : ByteArray) : IO (Except String ByteArray) := do
    let uPath := (findByte url 0 63).elim url fun q => String.Pos.Raw.extract url ⟨0⟩ ⟨q⟩
    if reqMethod == "POST" && uPath.startsWith fs.rpcPrefix then
      match (← fs.dispatchFn ctx (Qed.Str.sliceBytes uPath fs.rpcPrefixBytes uPath.utf8ByteSize) reqBody).1 with
      | .ok bs => return .ok bs | .error e => return .error (← logAndRedactApiErr fs.fm.devMode s!"SSR {uPath}" e)
    return .error s!"SSR unknown binary RPC endpoint: {url}"
  let (ssrStatus, headMeta, rawHtml) ← fs.ssrRender fs.docShell fs.fm.title fs.hostScript req.target ssrDispatchBytes ctx.userId
  let isPriv := ctx.isAuthenticated || req.hasCookie || req.auth?.isSome
  if ssrStatus == 200 && !fs.fm.devMode then
    if !isHead && req.acceptsGzip then
      if let some gz ← tryGzip rawHtml true then
        return formatPrebuiltHtmlParts (if isPriv then (if req.keepAlive then fs.ssrAuthGzipTailKA else fs.ssrAuthGzipTailClose) else if req.keepAlive then fs.ssrGzipTailKA else fs.ssrGzipTailClose) gz false
    return formatPrebuiltHtmlParts (if isPriv then (if req.keepAlive then fs.ssrAuthPlainTailKA else fs.ssrAuthPlainTailClose) else if req.keepAlive then fs.ssrPlainTailKA else fs.ssrPlainTailClose) rawHtml isHead
  logDevReq fs.fm.devMode req.method req.pathOnly ssrStatus t0
  let finalHtml := if !fs.fm.devMode then rawHtml else (String.fromUTF8? rawHtml).elim rawHtml fun h => (h.replace "</body>" "<script type=\"module\" src=\"/qed_dev.mjs\"></script>\n</body>").toUTF8
  let redirectHdrs := if ssrStatus ∈ [301, 302, 303, 307, 308] then (headMeta.redirect.orElse fun _ => headMeta.canonical).elim [] fun loc => if isSafeUrl loc then [("Location", sanitizeHeader loc)] else [] else []
  let varyVal := if isPriv then "Accept-Encoding, Cookie" else "Accept-Encoding"
  maybeGzipParts ssrStatus "text/html; charset=utf-8" finalHtml isHead req.keepAlive false req.acceptsGzip true (cacheCtrl? := if isPriv then some "private, no-store" else none) (extraHeaders := redirectHdrs ++ fs.htmlSecHdrs ++ [("Vary", varyVal)])

private structure FsParsedReq where (req : ParsedReqHead) (staticTarget? : Option StaticTarget)
private def isBlockingRpcPathGo (methods : Array String) (pathOnly : String) (pfxBytes mLen i : Nat) : Bool :=
  if h : i < methods.size then
    let m := methods[i]
    if m.utf8ByteSize == mLen && eqBytesRange pathOnly pfxBytes pathOnly.utf8ByteSize m 0 mLen then true else isBlockingRpcPathGo methods pathOnly pfxBytes mLen (i + 1)
  else false
termination_by methods.size - i
private def isBlockingRpcPath (methods : Array String) (pathOnly : String) (pfxBytes : Nat) : Bool :=
  isBlockingRpcPathGo methods pathOnly pfxBytes (pathOnly.utf8ByteSize - pfxBytes) 0

@[noinline] private def dispatchFsAppReq (fs : FullstackRt) (req : ParsedReqHead) (body : ByteArray) (clientIp : String) (staticTarget? : Option StaticTarget) : IO WireParts := do
  let (pathOnly, isHead) := (req.pathOnly, req.method == "HEAD")
  if req.method == "GET" && pathOnly == "/_qed/health" then return (if req.keepAlive then fs.loop.healthKA else fs.loop.healthClose, ByteArray.empty)
  if let some preflight := handleCorsPreflight req fs.allowedOrigins? fs.loop.prodSecHdrs fs.allowDevLoopback then return preflight
  let corsHdrs := if req.origin?.isSome && (fs.allowedOrigins?.isSome || fs.allowDevLoopback) then corsResponseHeaders req fs.allowedOrigins? fs.allowDevLoopback else []
  let secCors := applyCorsHeaders fs.loop.prodSecHdrs corsHdrs
  let serveStatic (st : StaticTarget) := serveStaticAsset fs.loop.staticDirFd (if corsHdrs.isEmpty then some fs.assetCache else none) req st fs.fm.devMode secCors
  if let some st := staticTarget? then if st.isHashed || fs.httpDispatchFn?.isNone then return ← serveStatic st
  if fs.isStandalone && (req.method == "GET" || isHead) && !pathOnly.startsWith "/_qed/" then
    let ctx ← if !req.hasCookie && req.auth?.isNone then pure ({} : RequestCtx) else buildRequestCtxReq fs.loop.cfg fs.fm.devMode req clientIp body fs.caps.oidc? fs.oidcRt? false
    return ← handleFsSsrRoute fs req ctx isHead
  let isRpc := req.method == "POST" && pathOnly.startsWith fs.rpcPrefix
  let effMethod := if isHead then "GET" else req.method
  let isNonCookie := !isRpc && !pathOnly.startsWith "/_qed/" && fs.httpDispatchFn?.isSome && (fs.fm.nonCookieHttpRoutes?.any (isRouteIn · effMethod pathOnly))
  let ctx ← buildRequestCtxReq fs.loop.cfg fs.fm.devMode req clientIp body fs.caps.oidc? fs.oidcRt? (decodeTextBody := !isRpc) (skipUserAuth := isNonCookie)
  if pathOnly.startsWith "/_qed/auth/" then if let (some hooks, some rt) := (fs.caps.oidc?, fs.oidcRt?) then if let some r ← handleFsAuthRoute fs hooks rt req ctx pathOnly isHead body corsHdrs then return r
  if isRpc then return ← handleFsRpcRoute fs req ctx pathOnly isHead body corsHdrs
  if !pathOnly.startsWith "/_qed/" then if let some httpDispatchFn := fs.httpDispatchFn? then
    let t0 ← if fs.fm.devMode then IO.monoMsNow else pure 0
    let isCsrfGated := isMutatingHttpMethod effMethod && !isNonCookie
    let routeSecCors := if isCsrfGated then mergeVaryHeader secCors fetchMetadataVary else secCors
    if isCsrfGated then
      if let .error (code, msg) := checkOriginAndFetchSite req fs.allowedOrigins? false "HTTP route" (!fs.fm.devMode) fs.allowDevLoopback then
        logDevReq fs.fm.devMode effMethod pathOnly code t0
        return formatTextParts code msg isHead req.keepAlive routeSecCors
    let (hRes, cookies) ← httpDispatchFn ctx effMethod pathOnly
    match hRes with
    | .error apiErr =>
        logDevReq fs.fm.devMode effMethod pathOnly apiErr.httpStatus.toNat t0
        return ← apiErrWireParts fs.fm.devMode req pathOnly apiErr cookies routeSecCors
    | .ok (some resp) =>
        logDevReq fs.fm.devMode effMethod pathOnly resp.status t0
        let baseHdrs := addMissingHdrs resp.headers (if startsWithCI resp.contentType "text/html" then fs.htmlSecHdrs else fs.loop.prodSecHdrs)
        let isPriv := ctx.isAuthenticated || !cookies.isEmpty || !resp.cookies.isEmpty
        let extraHdrs := applyCorsHeaders (if isPriv then mergeVaryHeader baseHdrs "Cookie" else baseHdrs) corsHdrs
        let extraHdrs := if isCsrfGated then mergeVaryHeader extraHdrs fetchMetadataVary else extraHdrs
        let cc? := if isPriv && !resp.headers.any (fun (k, _) => eqCI k "cache-control") then some "private, no-store" else none
        return ← maybeGzipParts resp.status resp.contentType resp.body isHead req.keepAlive false req.acceptsGzip
          (!startsWithCI resp.contentType "text/event-stream" && isCompressibleMime resp.contentType) (cacheCtrl? := cc?) (extraHeaders := extraHdrs) (cookiesArr := cookies) (cookiesList := resp.cookies)
    | .ok none => pure ()
  if let some st := staticTarget? then return ← serveStatic st
  if (req.method == "GET" || isHead) && !pathOnly.startsWith "/_qed/" then
    return ← if fs.isServerOnly then serveSpaIndexFallback fs req isHead corsHdrs else handleFsSsrRoute fs req ctx isHead
  return formatTextParts 404 "not found" isHead req.keepAlive secCors

@[noinline] private def handleFsParsedHead (fs : FullstackRt) (req : ParsedReqHead) (inlineBody : ByteArray) (clientIp : String) (inline : Nat) : IO (Prim.HttpHeadAction FsParsedReq RequestCtx) := do
  let pathOnly := req.pathOnly
  if req.method == "OPTIONS" && req.contentLen == 0 then
    if let some preflight := handleCorsPreflight req fs.allowedOrigins? fs.loop.prodSecHdrs fs.allowDevLoopback then return finishHeadParts req preflight 0
  if fs.wsDispatchFn?.isSome && req.method == "GET" && pathOnly == fs.wsPath && req.upgrade?.any (eqCI · "websocket") then
    if !req.isHttp11 || (req.conn?.map (containsCI · "upgrade") != some true) || req.wsVer? != some "13" then return .doneClose (formatErrorResponse 400 "invalid WebSocket upgrade headers")
    let some acceptB64 := req.wsKey?.bind wsComputeAccept | return .doneClose (formatErrorResponse 400 "invalid Sec-WebSocket-Key")
    match checkOriginAndFetchSite req fs.allowedOrigins? true "WebSocket upgrade" (!fs.fm.devMode) fs.allowDevLoopback with
    | .error (code, msg) => return .doneClose (formatTextResponse code msg false false [("Vary", fetchMetadataVary)])
    | .ok () =>
        if inline != 0 && fs.oidcRt?.isSome && req.auth?.isSome then return .deferHead
        return .wsUpgrade (formatWsUpgradeResponse acceptB64) { ← buildRequestCtxReq fs.loop.cfg fs.fm.devMode req clientIp ByteArray.empty fs.caps.oidc? fs.oidcRt? with connId := "ws-" ++ (← Prim.randomHex 12) }
  let isGetOrHead := req.method == "GET" || req.method == "HEAD"
  let staticTarget? := if isGetOrHead then classifyStaticPathWith req.method pathOnly fs.fm.devMode else none
  let mkFpr (_ : Unit) : FsParsedReq := { req, staticTarget? }
  if inline != 0 then
    let deferBody (_ : Unit) : Prim.HttpHeadAction FsParsedReq RequestCtx :=
      let fpr := mkFpr (); if req.keepAlive then .deferBodyKeep req.contentLen fpr else .deferBodyClose req.contentLen fpr
    if let some st := staticTarget? then
      if req.contentLen == 0 && !fs.fm.devMode && !st.noStore && st.isHashed && (req.origin?.isNone || (fs.allowedOrigins?.isNone && !fs.allowDevLoopback)) then
        if let some hit ← Prim.atomicRead fs.assetCache (·[st.relPath]?) then return finishHeadParts req (hit.serve req st.isHead req.keepAlive)
      return deferBody ()
    if fs.oidcRt?.isSome && (pathOnly.startsWith "/_qed/auth/" || (req.auth?.any fun a => (extractBearer a).any hasExactlyTwoDots)) then return deferBody ()
    if fs.httpDispatchFn?.isSome && !pathOnly.startsWith "/_qed/" then
      match fs.fm.blockingHttpRoutes? with
      | some brs => if isRouteIn brs (if req.method == "HEAD" then "GET" else req.method) pathOnly then return deferBody ()
      | none => if !(inline == 1 && req.contentLen <= inlineBody.size && !fs.hasBlockingMethods && fs.fm.primaryDb?.isNone && fs.fm.requiredSecrets.isEmpty) then return deferBody ()
    if req.method == "POST" && pathOnly.startsWith fs.rpcPrefix then
      if fs.hasBlockingMethods && (match fs.fm.blockingMethods? with | some ms => isBlockingRpcPath ms pathOnly fs.rpcPrefixBytes | none => true) then return deferBody ()
    else if isGetOrHead && !pathOnly.startsWith "/_qed/" && (fs.ssrHasBlocking || fs.isServerOnly) then return deferBody ()
  if req.contentLen <= inlineBody.size then
    let body := if req.contentLen == 0 then ByteArray.empty else if req.contentLen == inlineBody.size then inlineBody else inlineBody.extract 0 req.contentLen
    return finishHeadParts req (← dispatchFsAppReq fs req body clientIp staticTarget?) req.contentLen
  let fpr := mkFpr ()
  return if req.keepAlive then .needBodyKeep req.contentLen fpr else .needBodyClose req.contentLen fpr

@[noinline] private def runFullstackCore (caps : NativeCapabilities) (styleCss : String) (stylesheets : List String) (ssrRender : SsrRenderFn) (fm : FullstackMeta)
    (dispatchFn : RequestCtx → String → ByteArray → IO (Except ApiError ByteArray × Array SetCookie)) (wsDispatchFn? : Option WsDispatchOptBlkFn := none)
    (httpDispatchFn? : Option HttpDispatchFn := none) (jobs : Array IoJob := #[])
    (authHookFn? : Option (RequestCtx → UInt8 → IO (Except ApiError Unit × Array SetCookie)) := none) (isStandalone : Bool := false) (isServerOnly : Bool := false) : IO UInt32 := do
  let activeEnv? := (← Prim.getEnv "QED_DEPLOY_ENV").bind fun s => Qed.Cloud.DeployEnv.parse? (trimWs s)
  let reqSecrets := fm.authSpec?.elim fm.requiredSecrets fun spec =>
    if spec.isManaged && !fm.devMode && activeEnv? != some .dev && activeEnv? != some .preview then
      spec.clientSecretEnv?.elim fm.requiredSecrets fun sec => if fm.requiredSecrets.contains sec then fm.requiredSecrets else fm.requiredSecrets.push sec else fm.requiredSecrets
  if !(← verifyRequiredSecrets reqSecrets) then return 1
  if fm.authHookFlags.1 then if let (some dbCfg, some db) := (fm.primaryDb?, caps.db?) then
    if let .error e ← db.ensureAuthUsers dbCfg then IO.eprintln s!"✗ `_qed_auth_users` schema check failed: {e.message}"; return 1
  let loop ← initHttpLoopCtx fm.staticDir fm.devMode fm.csp
  let authOrigin? := Qed.Cloud.resolveAuthOrigin fm.authPublicOrigins fm.devMode activeEnv?
  let oidcRt? ← match fm.authSpec?, caps.oidc? with | some spec, some hooks => hooks.initRuntime spec loop.cfg.authSecrets fm.devMode authOrigin? | _, _ => pure none
  let htmlSecHdrs := if oidcRt?.any (·.cfg.googleOneTapEnabled) && fm.csp == defaultCsp then
      loop.prodSecHdrs ++ [("Content-Security-Policy", "default-src 'self'; script-src 'self' https://accounts.google.com/gsi/client; style-src 'self' 'unsafe-inline' https://accounts.google.com/gsi/style; frame-src 'self' https://accounts.google.com/gsi/; connect-src 'self' https://accounts.google.com/gsi/; object-src 'none'; base-uri 'none'; form-action 'self'; frame-ancestors 'none'; require-trusted-types-for 'script'"),
       ("Cross-Origin-Opener-Policy", defaultCoop)] else loop.htmlCspHdrs
  let hostScript ← if fm.devMode then pure "/qed_host.mjs" else
    (fun r => (r.bind fun (_, _, bs) => (String.fromUTF8? bs).bind fun raw => (Json.parse raw).toOption.bind fun j => (j.strAt? "host").filter isSafeUrl).getD "/qed_host.mjs") <$> Prim.readStaticFile loop.staticDirFd "qed_manifest.json" 0
  let (rpcPrefix, hasBlockingMethods) := ("/_qed/rpc/" ++ fm.serverShortName ++ "/", fm.blockingMethods?.map (!·.isEmpty) |>.getD true)
  let allowedOrigins? := Qed.Cloud.resolveCorsOrigins fm.allowedOrigins fm.devMode activeEnv?
  let allowDevLoopback := fm.devMode && fm.devLoopbackOrigins
  let fs : FullstackRt := {
    fm, caps, ssrRender, dispatchFn, wsDispatchFn?, httpDispatchFn?, authHookFn?, loop, allowedOrigins?, allowDevLoopback, oidcRt?, htmlSecHdrs,
    ssrPlainTailKA := formatHtmlTail false true htmlSecHdrs, ssrPlainTailClose := formatHtmlTail false false htmlSecHdrs,
    ssrGzipTailKA := formatHtmlTail true true htmlSecHdrs, ssrGzipTailClose := formatHtmlTail true false htmlSecHdrs,
    ssrAuthPlainTailKA := formatHtmlTail false true htmlSecHdrs true, ssrAuthPlainTailClose := formatHtmlTail false false htmlSecHdrs true,
    ssrAuthGzipTailKA := formatHtmlTail true true htmlSecHdrs true, ssrAuthGzipTailClose := formatHtmlTail true false htmlSecHdrs true,
    memSeenAuthUsers := ← Prim.mkStateBox (∅ : Std.HashSet String), hostScript, rpcPrefix, rpcPrefixBytes := rpcPrefix.utf8ByteSize,
    wsPath := "/_qed/ws/" ++ fm.serverShortName, assetCache := ← Prim.mkStateBox (∅ : Std.HashMap String CachedStaticAsset),
    docShell := mkPrebuiltDocShell fm.title hostScript styleCss stylesheets,
    hasBlockingMethods, ssrHasBlocking := fm.ssrHasBlocking?.getD hasBlockingMethods, isStandalone, isServerOnly }
  let onHead (headBytes inlineBody : ByteArray) (clientIp : String) (inline : Nat) : IO (Prim.HttpHeadAction FsParsedReq RequestCtx) := do
    match parseRequestHead headBytes with
    | .error (code, msg) => return .doneClose (formatErrorResponse code msg)
    | .ok req =>
        if req.method == "GET" && req.pathOnly == "/_qed/health" && req.contentLen == 0 then return finishHeadParts req (if req.keepAlive then loop.healthKA else loop.healthClose, ByteArray.empty)
        handleFsParsedHead fs req inlineBody clientIp inline
  let onWsBytes := wsDispatchFn?.elim closedWsBytes fun fn ctx rx frag subs inline => do
    let run (blk? : Option (IO.Ref Bool)) := stepWsRxLoop (fn blk?) fm.wsProjectFn? fm.devMode ctx rx 0 frag subs ByteArray.empty #[]
    if inline == 0 || fm.wsHasBlocking? == some false then run none
    else if fm.wsHasBlocking? == some true || fm.blockingMethods?.isNone then pure { consumed := 0, outWire := ByteArray.empty, closeFlag := 6, fragState := frag, subOps := #[] }
    else do let blkRef ← IO.mkRef false; let out ← run (some blkRef); return if ← blkRef.get then { out with closeFlag := out.closeFlag ||| 4 } else out
  if !jobs.isEmpty then discard <| spawnServerJobs jobs
  let pushU64LE (b : ByteArray) (v : UInt64) : ByteArray :=
    (List.range 8).foldl (init := b) fun acc i => acc.push ((v >>> (i * 8).toUInt64) &&& 0xff).toUInt8
  let rlRulesBytes := fm.rateLimits.foldl (init := ByteArray.empty) fun acc rl =>
    pushU64LE (pushU64LE (pushU64LE acc rl.requests.toUInt64) rl.windowMs.toUInt64) rl.burst.toUInt64
  let proxyHopsU8 : UInt8 := match fm.proxyHops? with | some h => UInt8.ofNat (min h Qed.Cloud.maxTrustedProxyHops) | none => 255
  Prim.serveNativeCore loop.cfg.bindHost fm.port fm.numWorkers rlRulesBytes proxyHopsU8 ({} : WsFragState) onHead (fun fpr b ip => dispatchFsAppReq fs fpr.req b ip fpr.staticTarget?) onWsBytes
    (fun ctx ch params => if let some fn := wsDispatchFn? then discard <| fn none ctx 3 ch params ByteArray.empty else pure ()) fm.wsProjectFn?

@[noinline] def runConcreteFullstack {Model Msg : Type} (caps : NativeCapabilities) (app : Qed.App Model Msg) (fm : FullstackMeta)
    (dispatchFn : RequestCtx → String → ByteArray → IO (Except ApiError ByteArray × Array SetCookie)) (wsDispatchFn? : Option WsDispatchOptBlkFn := none)
    (httpDispatchFn? : Option HttpDispatchFn := none) (jobs : Array IoJob := #[]) (authHookFn? : Option (RequestCtx → UInt8 → IO (Except ApiError Unit × Array SetCookie)) := none) : IO UInt32 :=
  runFullstackCore caps (renderStyleSheet app.styles) app.stylesheets (fun sh t s p d u => app.ssrRenderNativeWithStatus sh t s p d (sessionUser := u)) fm dispatchFn wsDispatchFn? httpDispatchFn? jobs authHookFn?
@[noinline] def runConcreteServer (caps : NativeCapabilities) (fm : FullstackMeta)
    (dispatchFn : RequestCtx → String → ByteArray → IO (Except ApiError ByteArray × Array SetCookie)) (wsDispatchFn? : Option WsDispatchOptBlkFn := none)
    (httpDispatchFn? : Option HttpDispatchFn := none) (jobs : Array IoJob := #[]) (authHookFn? : Option (RequestCtx → UInt8 → IO (Except ApiError Unit × Array SetCookie)) := none) : IO UInt32 :=
  runFullstackCore caps "" [] (fun _ _ _ _ _ _ => pure (404, {}, "not found".toUTF8)) fm dispatchFn wsDispatchFn? httpDispatchFn? jobs authHookFn? (isServerOnly := true)
private def drainWorkOnce (job : IoJob) : Nat → IO (Except ApiError Unit)
  | 0 => pure (.ok ()) | fuel + 1 => do match ← job.runWorkOnce with | .ok true => drainWorkOnce job fuel | .ok false => pure (.ok ()) | .error e => pure (.error e)
private def parseMaxJobsArg : List String → Except String Nat
  | [] => .ok 10000
  | "--max-jobs" :: n :: _ => parseVal n
  | ["--max-jobs"] => .error "missing value for --max-jobs"
  | a :: rest => if a.startsWith "--max-jobs=" then parseVal (a.drop 11).toString else parseMaxJobsArg rest
where
  parseVal (n : String) : Except String Nat :=
    match n.toNat? with | some k => if k > 0 then .ok (min k 10000) else .error "--max-jobs must be > 0" | none => .error s!"invalid --max-jobs value `{n}`"
@[noinline] def runConcreteJobsOnly (srvName : String) (ioJobs : Array IoJob) (args : List String) (allowDev : Bool := true) : IO UInt32 := do
  if !allowDev && args.any (fun a => a == "--dev" || a == "--dev-ext" || a.startsWith "--dev-ext=") then
    IO.eprintln s!"[{srvName}] error: `--dev`/`--dev-ext` are not allowed in production binaries"; return 1
  if !args.contains "--once" then
    for t in ← spawnServerJobs ioJobs do discard <| IO.wait t
    return 0
  let maxJobs ← match parseMaxJobsArg args with
    | .ok n => pure n
    | .error e => IO.eprintln s!"[{srvName}] error: {e}"; return 1
  ioJobs.foldlM (init := (0 : UInt32)) fun code j => do match ← drainWorkOnce j maxJobs with | .ok () => return code | .error e => IO.eprintln s!"[{srvName}:{j.name}] error: {e.message}"; return 1
@[noinline, nospecialize] def runServerJobsOnly {σ : Type} (srvName : String) (primaryDb? : Option Db.DbConfig) (initState : σ) (jobs : Array (ServerJob σ)) (args : List String) (caps : NativeCapabilities := NativeCapabilities.full) : IO UInt32 := do
  let (box, srvEnv) := (← Prim.mkStateBox initState, ← mkNativeSrvEnv caps primaryDb? (args.contains "--dev"))
  runConcreteJobsOnly srvName (jobs.map (·.toIoJob (mkPlainSrvInst srvEnv) (withStateBox box))) args
private def parseDevExtPair (raw : String) : Except String (String × String) :=
  match raw.splitOn "=" with
  | svc :: rest =>
      let url := String.intercalate "=" rest
      if svc.isEmpty || !Qed.Cloud.isLoopbackOrigin url then
        .error s!"invalid `--dev-ext` override `{raw}` (expected `<Service>=<loopback-origin>`, e.g. `Stripe=http://127.0.0.1:4010`)"
      else .ok (svc, url)
  | [] => .error s!"invalid `--dev-ext` override `{raw}`"
private def parseServerArgsLoop (allowDev : Bool) (pos : List String) (dev : Bool) (workers : UInt32) (devExts : List (String × String)) :
    List String → Except String (List String × Bool × UInt32 × List (String × String))
  | [] =>
      if !dev && !devExts.isEmpty then .error "`--dev-ext` requires `--dev`"
      else .ok (pos.reverse, dev, workers, devExts.reverse)
  | "--dev" :: rest =>
      if !allowDev then .error "`--dev` is not allowed in production binaries"
      else parseServerArgsLoop allowDev pos true workers devExts rest
  | "--dev-ext" :: pair :: rest =>
      if !allowDev then .error "`--dev-ext` is not allowed in production binaries"
      else parseDevExtPair pair >>= fun p => parseServerArgsLoop allowDev pos dev workers (p :: devExts) rest
  | ["--dev-ext"] => .error (if !allowDev then "`--dev-ext` is not allowed in production binaries" else "missing argument for `--dev-ext`")
  | "--workers" :: n :: rest => parseServerArgsLoop allowDev pos dev (n.toNat?.getD 0).toUInt32 devExts rest
  | a :: rest =>
      if a.startsWith "--dev-ext=" then
        if !allowDev then .error "`--dev-ext` is not allowed in production binaries"
        else parseDevExtPair (a.drop 10).toString >>= fun p => parseServerArgsLoop allowDev pos dev workers (p :: devExts) rest
      else if a.startsWith "--workers=" then parseServerArgsLoop allowDev pos dev ((a.drop 10).toString.toNat?.getD 0).toUInt32 devExts rest
      else parseServerArgsLoop allowDev (a :: pos) dev workers devExts rest
private def parseServerArgsLogged (allowDev : Bool) (args : List String) : IO (Except String (List String × Bool × UInt32 × List (String × String))) := do
  match parseServerArgsLoop allowDev [] false 0 [] args with
  | .error e => IO.eprintln s!"✗ {e}"; return .error e
  | .ok r => return .ok r
private def parseServerArgsWithPort (allowDev : Bool) (args : List String) (defaultStaticDir : String := "dist") : IO (Except String (String × UInt16 × Bool × UInt32 × List (String × String))) := do
  match ← parseServerArgsLogged allowDev args with
  | .error e => return .error e
  | .ok (pos, dev, workers, devExts) =>
      let portStr ← match pos[1]? with | some p => pure p | none => (·.getD "8000") <$> Prim.getEnv "PORT"
      return .ok (pos[0]?.getD defaultStaticDir, (portStr.toNat?.getD 8000).toUInt16, allowDev && dev, workers, devExts)
def parseProdServerCliArgs (args : List String) (defaultStaticDir : String := "dist") : IO (Except String (String × UInt16 × UInt32)) :=
  (·.map fun (s, p, _, w, _) => (s, p, w)) <$> parseServerArgsWithPort false args defaultStaticDir
def parseDevServerCliArgs (args : List String) (defaultStaticDir : String := "dist") : IO (Except String (String × UInt16 × Bool × UInt32 × List (String × String))) :=
  parseServerArgsWithPort true args defaultStaticDir
def parseDevJobsCliArgs (args : List String) : IO (Except String (Bool × List (String × String))) :=
  (·.map fun (_, d, _, exts) => (d, exts)) <$> parseServerArgsLogged true args
def runStandaloneApp {Model Msg : Type} (app : Qed.App Model Msg) (title : String) (args : List String) (allowDev : Bool := true) : IO UInt32 := do
  let .ok (staticDir, port, devMode, numWorkers, _) ← parseServerArgsWithPort allowDev args | return 1
  runFullstackCore {} (renderStyleSheet app.styles) app.stylesheets (fun sh t s p d u => app.ssrRenderNativeWithStatus sh t s p d (sessionUser := u))
    { title, serverShortName := "_app", port, staticDir, devMode, numWorkers, blockingMethods? := some #[], ssrHasBlocking? := some false }
    (fun _ _ _ => pure (.error (ApiError.notFound "no RPC server configured"), #[])) (isStandalone := true)
private def mkStaticDirHandler (staticDir : String) (devMode : Bool) (host? : Option String := none) :
    IO (String × (ByteArray → ByteArray → String → Nat → IO (Prim.HttpHeadAction ParsedReqHead Unit)) × (ParsedReqHead → ByteArray → String → IO WireParts)) := do
  let (loop, assetCache?) := (← initHttpLoopCtx staticDir devMode, ← if devMode then pure none else some <$> Prim.mkStateBox (∅ : Std.HashMap String CachedStaticAsset))
  let dispatch (req : ParsedReqHead) (_ : ByteArray) (_ : String) : IO WireParts := do
    let isHead := req.method == "HEAD"
    if req.method == "GET" && req.pathOnly == "/_qed/health" then return (if req.keepAlive then loop.healthKA else loop.healthClose, ByteArray.empty)
    if req.method != "GET" && !isHead then return formatTextParts 405 "method not allowed" isHead req.keepAlive loop.prodSecHdrs
    if let some st := classifyStaticPathWith req.method req.pathOnly devMode then return ← serveStaticAsset loop.staticDirFd assetCache? req st devMode loop.prodSecHdrs
    match ← Prim.readStaticFile loop.staticDirFd "index.html" (if isHead then 1 else 0) with
    | some (fsize, _, bytes) => maybeGzipParts 200 "text/html; charset=utf-8" bytes isHead req.keepAlive true req.acceptsGzip true (extraHeaders := loop.htmlCspHdrs ++ [("Vary", "Accept-Encoding")]) (contentLen := fsize)
    | none => return formatTextParts 404 "not found" isHead req.keepAlive loop.prodSecHdrs
  let onHead (hB inB : ByteArray) (ip : String) (_ : Nat) : IO (Prim.HttpHeadAction ParsedReqHead Unit) := do
    match parseRequestHead hB with
    | .error (c, m) => return .doneClose (formatErrorResponse c m)
    | .ok req => if req.contentLen <= inB.size then return finishHeadParts req (← dispatch req ByteArray.empty ip) req.contentLen else return if req.keepAlive then .needBodyKeep req.contentLen req else .needBodyClose req.contentLen req
  return (host?.getD loop.cfg.bindHost, onHead, dispatch)

def runStaticDir (staticDir : String) (port : UInt16) (devMode : Bool := false) : IO UInt32 := do
  let (host, onHead, dispatch) ← mkStaticDirHandler staticDir devMode
  Prim.serveNativeCore (Ctx := Unit) host port 1 ByteArray.empty 255 ({} : WsFragState) onHead dispatch closedWsBytes (fun _ _ _ => pure ()) none

def startStaticDir (staticDir : String) (port : UInt16) (devMode : Bool := false) (host? : Option String := none) : IO (Except String (UInt64 × UInt16)) := do
  let (host, onHead, dispatch) ← mkStaticDirHandler staticDir devMode host?
  Prim.startNativeCore (Ctx := Unit) host port 1 ByteArray.empty 255 ({} : WsFragState) onHead dispatch closedWsBytes (fun _ _ _ => pure ()) none

end Qed.Server.Native

end
