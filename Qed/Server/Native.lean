import Std.Sync.Mutex
import Qed.Ssr
import Qed.Server.Core
import Qed.Server.Net
import Qed.Server.Http
import Qed.Server.Prim
import Qed.Server.Db.PgWire
import Qed.Server.Db.MigrateExec
import Qed.Auth.Oidc

namespace Qed.Server.Native
open Qed.Server.Net Qed.Server.Http
open Qed.Auth.Oidc (nowSec loadNonEmptyEnv resolveEnvWithDefault)

/-! ## Unified CSRF & CSWSH Origin / Fetch-Metadata Verification -/

def isOriginMatchingHost (origin host : String) : Bool :=
  let (h, o) := (trimWs host, trimWs origin)
  let s : Nat := if h.isEmpty then 0 else if startsWithCI o "http://" then 7 else if startsWithCI o "https://" then 8 else 0
  if s == 0 then false
  else
    let rec scanEnd (j : Nat) (hj : j ≤ o.utf8ByteSize) : Nat :=
      if _ : s < j then if o.getUTF8Byte ⟨j - 1⟩ (show j - 1 < o.utf8ByteSize by omega) == 47 then scanEnd (j - 1) (by omega) else j else s
    termination_by j
    let e := scanEnd o.utf8ByteSize (Nat.le_refl _)
    s < e && !hasByteInRange o s e 47 && eqCIRange o s e h 0 h.utf8ByteSize

private def originAllowMatchesLoop (allowed : String) (pos : Nat) (origin : String) (oLo oHi : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
      let n := allowed.utf8ByteSize
      if pos > n then false
      else
        let (segEnd, nextPos) := match findByteInRange allowed pos n 44 with
          | some c => (c, c + 1)
          | none => (n, n + 1)
        let (eLo, eHi) := trimWsRange allowed pos segEnd
        if eqCIRange allowed eLo eHi origin oLo oHi then true
        else originAllowMatchesLoop allowed nextPos origin oLo oHi fuel

def isOriginExplicitlyAllowed (allowed origin : String) : Bool :=
  let (aLo, aHi) := trimWsRange allowed 0 allowed.utf8ByteSize
  if aLo >= aHi then false
  else if aHi - aLo == 1 && eqBytesAt allowed aLo "*" then true
  else
    let (oLo, oHi) := trimWsRange origin 0 origin.utf8ByteSize
    oLo < oHi && originAllowMatchesLoop allowed aLo origin oLo oHi (aHi - aLo + 2)

private def checkOriginAndFetchSite (req : ParsedReqHead) (allowedOrigins? : Option String) (allowEmptyOrigin : Bool) (label : String) : Except (Nat × String) Unit := do
  if req.dupOrigin || req.dupSfs then throw (400, "duplicate origin or fetch-metadata header")
  if req.origin?.isSome || req.secFetchSite?.isSome then
    let allowed? := allowedOrigins?.bind fun s => let t := trimWs s; if t.isEmpty then none else some t
    let originExplicitOk := match req.origin?, allowed? with | some orig, some allow => isOriginExplicitlyAllowed allow orig | _, _ => false
    if let some orig := req.origin? then
      let ot := trimWs orig
      if !(allowEmptyOrigin && ot.isEmpty) && !(match allowed? with | some allow => isOriginExplicitlyAllowed allow ot | none => req.host?.any (isOriginMatchingHost ot ·)) then
        throw (403, s!"cross-origin {label} rejected")
    if let some sfs := req.secFetchSite? then
      let s := trimWs sfs; if !eqCI s "same-origin" && !eqCI s "none" && !originExplicitOk then throw (403, s!"cross-site {label} rejected")

/-! ## Total Outbound HTTP/1.1 Client -/

private def maxRespBodyBytes : Nat := 256 * 1024 * 1024
@[noinline] private def readLoop {α : Type} (handle : UInt64) (chunkSz : UInt32) (check : ByteArray → Nat → Except String (Option α))
    (onEof : ByteArray → Except String α) (buf : ByteArray) (fuel : Nat) (nextScan : ByteArray → Nat → Nat := fun _ s => s) (scanFrom : Nat := 0) : IO (Except String α) :=
  match fuel with
  | 0 => return .error "HTTP read limit exceeded"
  | fuel + 1 => do
      match check buf scanFrom with
      | .error e => return .error e | .ok (some v) => return .ok v
      | .ok none => match ← Prim.outboundReadSome handle chunkSz with
          | .error e => return .error e
          | .ok chunk => if chunk.isEmpty then return onEof buf else readLoop handle chunkSz check onEof (buf ++ chunk) fuel nextScan (nextScan buf scanFrom)
private def readUntilCrlfCrlf (h : UInt64) : IO (Except String (ByteArray × Nat)) :=
  readLoop h 8192 (fun b sf => if let some pos := findCrlfCrlf b sf then .ok (some (b, pos)) else if b.size > maxReqHdrBytes then .error "HTTP response headers too large" else .ok none)
    (fun _ => .error "unexpected EOF in HTTP response headers") ByteArray.empty 4096 (fun b _ => b.size - 3)
private def readAtLeast (h : UInt64) (buf : ByteArray) (target : Nat) : IO (Except String ByteArray) :=
  readLoop h 16384 (fun b _ => if b.size >= target then .ok (some b) else .ok none) (fun _ => .error "truncated HTTP response body") buf 65536
private def readUntilEof (h : UInt64) (buf : ByteArray) : IO (Except String ByteArray) :=
  readLoop h 16384 (fun b _ => if b.size > maxRespBodyBytes then .error "HTTP response body too large" else .ok none) .ok buf 65536
private def readCrlfLineAt (h : UInt64) (buf : ByteArray) (off : Nat) : IO (Except String (String × ByteArray × Nat)) :=
  readLoop h 4096 (fun b _ => if let some pos := findCrlf b off then
      (String.fromUTF8? (b.extract off pos)).elim (.error "invalid UTF-8 in chunked framing") fun line => .ok (some (line, b, pos + 2))
      else if b.size - off > 4096 then .error "chunked header line too long" else .ok none) (fun _ => .error "unexpected EOF in chunked framing") buf 256
private def drainChunkTrailers (h : UInt64) (rx : ByteArray) (off : Nat) : Nat → IO (Except String Bool)
  | 0 => return .error "too many chunked trailers"
  | fuel + 1 => do match ← readCrlfLineAt h rx off with
      | .error e => return .error e
      | .ok (line, rx1, off1) => if line.isEmpty then return .ok (off1 >= rx1.size) else drainChunkTrailers h rx1 off1 fuel
private def readChunkedBody (h : UInt64) (rx : ByteArray) (off : Nat) (out : ByteArray) : Nat → IO (Except String (ByteArray × Bool))
  | 0 => return .error "chunked response exceeded max chunks"
  | fuel + 1 => do
      let (rx0, off0) := if off >= rx.size then (ByteArray.empty, 0) else if off >= 65536 then (rx.extract off rx.size, 0) else (rx, off)
      match ← readCrlfLineAt h rx0 off0 with
      | .error e => return .error e
      | .ok (szLine, rx1, off1) =>
          let some sz := parseHexSize szLine maxRespBodyBytes | return .error "invalid chunk size"
          if sz == 0 then return (← drainChunkTrailers h rx1 off1 256).map (out, ·)
          if out.size + sz > maxRespBodyBytes then return .error "chunked HTTP response body too large"
          match ← readAtLeast h rx1 (off1 + sz + 2) with
          | .error e => return .error e
          | .ok full =>
              if hsz : off1 + sz + 1 < full.size then
                if full[off1 + sz]'(by omega) != 13 || full[off1 + sz + 1] != 10 then return .error "missing CRLF after chunk data"
                readChunkedBody h full (off1 + sz + 2) (full.copySlice off1 out out.size sz false) fuel
              else return .error "truncated chunk data"
@[noinline] private def readHttpRespBody (method : String) (handle : UInt64) (rxBuf : ByteArray) (hdrEnd : Nat) :
    IO (Except String (Nat × ByteArray × Array (String × String) × Bool)) := do
  match parseHttpResponseHead (rxBuf.extract 0 hdrEnd) with
  | .error e => return .error e
  | .ok head =>
      let (initBody, baseReuse) := (rxBuf.extract (hdrEnd + 4) rxBuf.size, !head.connClose)
      let res ←
        if method == "HEAD" || head.status == 204 || head.status == 304 then pure (.ok (ByteArray.empty, baseReuse && initBody.isEmpty))
        else if head.isChunked then (·.map fun (b, clean) => (b, baseReuse && clean)) <$> readChunkedBody handle initBody 0 ByteArray.empty 65536
        else if let some cl := head.contentLen then
          if cl > maxRespBodyBytes then pure (.error "Content-Length too large")
          else (·.map fun full => (if full.size == cl then full else full.extract 0 cl, baseReuse && full.size == cl)) <$> readAtLeast handle initBody cl
        else (·.map (·, false)) <$> readUntilEof handle initBody
      return res.map fun (b, reuse) => (head.status, b, head.headers, reuse)
@[noinline] private def execHttpAttempt (method : String) (u : ParsedUrl) (wireReq : ByteArray) (ssrfGuard : Bool) :
    Nat → IO (Except String (Nat × ByteArray × Array (String × String)))
  | 0 => return .error "HTTP call failed"
  | attemptsLeft + 1 => do
      let (handleNat, reusedNat) ← match ← Prim.outboundAcquire (if u.isTls then 1 else 0) u.host u.port (if ssrfGuard then 1 else 0) isBlockedIpBytes with
        | .ok p => pure p | .error e => return .error e
      let handle := UInt64.ofNat handleNat
      let headRes ← match ← Prim.outboundWriteAll handle wireReq with | .error e => pure (.error e) | .ok () => readUntilCrlfCrlf handle
      match headRes with
      | .error e =>
          Prim.outboundRelease handle 0
          if reusedNat != 0 && isIdempotentHttpMethod method && attemptsLeft > 0 then execHttpAttempt method u wireReq ssrfGuard attemptsLeft else return .error e
      | .ok (rxBuf, hdrEnd) =>
          match ← readHttpRespBody method handle rxBuf hdrEnd with
          | .error e => Prim.outboundRelease handle 0; return .error e
          | .ok (st, b, h, reuse) => Prim.outboundRelease handle (if reuse then 1 else 0); return .ok (st, b, h)
def execHttpCall (method url : String) (headers : Array (String × String)) (body : ByteArray) (ssrfGuard : Bool) : IO (Except String (Nat × ByteArray × Array (String × String))) :=
  match parseHttpUrl url with
  | .error e => pure (.error e)
  | .ok u => match formatOutboundRequest method u headers body with | .error e => pure (.error e) | .ok wire => execHttpAttempt method u wire ssrfGuard 2
def mkBearerHeaders (token? : Option String := none) (contentType? : Option String := none) (extraHeaders : Array (String × String) := #[]) : Array (String × String) :=
  (token?.elim #[] fun t => #[("Authorization", s!"Bearer {t}")]) ++ (contentType?.elim #[] fun ct => #[("Content-Type", ct)]) ++ extraHeaders
def execHttpJson (method url : String) (token? : Option String := none) (body : ByteArray := ByteArray.empty) (contentType? : Option String := none)
    (extraHeaders : Array (String × String) := #[]) (ssrfGuard : Bool := true) (okStatus : Nat → Bool := fun st => 200 ≤ st && st < 300)
    (allowEmptyBody : Bool := false) (requireUtf8 : Bool := false)
    (fmtTransportErr : String → String := fun e => s!"HTTP {method} {url}: {e}")
    (fmtStatusErr : Nat → String → String := fun st txt => s!"{method} {url} failed (HTTP {st}): {txt}")
    (fmtJsonErr : Nat → String → String := fun st e => s!"{method} {url} invalid JSON (HTTP {st}): {e}") : IO (Except String (Nat × Json)) :=
  Qed.Auth.Oidc.execJsonHttpStatusWith execHttpCall method url {
    headers := mkBearerHeaders token? contentType? extraHeaders, body, ssrfGuard, okStatus, allowEmptyBody, requireUtf8,
    fmtTransportErr := fun _ => fmtTransportErr, fmtStatusErr := fun _ => fmtStatusErr, fmtJsonErr := fun _ => fmtJsonErr }

/-! ## GCP RS256 OAuth2 Token Exchange -/

structure GcpTokenCacheEntry where (clientEmail scope tokenUrl accessToken : String) (expiresAt : Nat)
private def gcpCacheInsert (entries : Array GcpTokenCacheEntry) (entry : GcpTokenCacheEntry) : Array GcpTokenCacheEntry :=
  let f := entries.filter fun e => !(e.clientEmail == entry.clientEmail && e.scope == entry.scope && e.tokenUrl == entry.tokenUrl)
  if f.size < 8 then f.push entry
  else
    let ev := (List.range f.size).foldl (init := 0) fun best i => if h1 : i < f.size then (if h2 : best < f.size then if f[i].expiresAt < f[best].expiresAt then i else best else i) else best
    if h : ev < f.size then f.set ev entry else f
private def isAllowedGcpTokenEndpoint (u : ParsedUrl) : Bool :=
  u.isTls && u.port == 443 && match u.host.toLower, u.pathAndQuery with
  | "oauth2.googleapis.com", "/token" | "www.googleapis.com", "/oauth2/v4/token" | "www.googleapis.com", "/oauth2/v3/token" | "accounts.google.com", "/o/oauth2/token" => true | _, _ => false
private def parseGcpExpiresIn (j : Json) : Nat := match j.natAt? "expires_in" with | some n => if n > 0 then min n (86400 * 365) else 3600 | none => 3600
@[noinline] private def withGcpTokenCache (cache? : Option (Prim.StateBox (Array GcpTokenCacheEntry))) (useCache : Bool)
    (clientEmail scope tokenUrl : String) (fetch : Nat → IO (Except String (String × Nat))) : IO (Except String String) := do
  let now ← nowSec
  if useCache then if let some c := cache? then
    if let some hit ← Prim.atomicRead c (·.findSome? fun e => if e.expiresAt > now + 60 && e.clientEmail == clientEmail && e.scope == scope && e.tokenUrl == tokenUrl then some e.accessToken else none) then
      return .ok hit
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
  let tokenUri := (← resolveEnvWithDefault "QED_GCP_TOKEN_URL" (j.strAt? "token_uri")).getD "https://oauth2.googleapis.com/token"
  if ssrfGuard then
    if !tokenUri.startsWith "https://" || tokenUri.contains '#' then return .error s!"GCP token_uri `{tokenUri}` must be a canonical https:// Google OAuth2 token endpoint"
    match parseHttpUrl tokenUri with
    | .error e => return .error e
    | .ok u => if !isAllowedGcpTokenEndpoint u then return .error s!"GCP token_uri `{tokenUri}` is not an allowed Google OAuth2 token endpoint"
  withGcpTokenCache cache? (!isIdToken) clientEmail scopeOrAudience tokenUri fun now => ExceptT.run do
    let jwtHdr := Json.render (.obj [("alg", .str "RS256"), ("typ", .str "JWT")])
    let claims := Json.render (.obj [("iss", .str clientEmail), (if isIdToken then "target_audience" else "scope", .str scopeOrAudience),
      ("aud", .str tokenUri), ("iat", .num ⟨Int.ofNat now, 0⟩), ("exp", .num ⟨Int.ofNat (now + if isIdToken then 300 else 3600), 0⟩)])
    let signingInput := Qed.Base64.encodeUrl jwtHdr.toUTF8 ++ "." ++ Qed.Base64.encodeUrl claims.toUTF8
    let sig ← liftE (Prim.rsaSha256Sign privateKey signingInput.toUTF8)
    let formBody := "grant_type=urn%3Aietf%3Aparams%3Aoauth%3Agrant-type%3Ajwt-bearer&assertion=" ++ signingInput ++ "." ++ Qed.Base64.encodeUrl sig
    let rj ← liftE (Qed.Auth.Oidc.execJsonHttp execHttpCall "POST" tokenUri #[("Content-Type", "application/x-www-form-urlencoded")] formBody.toUTF8 ssrfGuard (if isIdToken then "GCP OIDC" else "GCP OAuth2"))
    let respField := if isIdToken then "id_token" else "access_token"
    let some tok := rj.strAt? respField | throw s!"GCP token response missing `{respField}`"
    return (tok, parseGcpExpiresIn rj)

@[noinline] def fetchGcpMetadataToken (cache? : Option (Prim.StateBox (Array GcpTokenCacheEntry)))
    (audience? : Option String := none) (metadataBaseUrl? : Option String := none) : IO (Except String String) := do
  if audience?.isNone && metadataBaseUrl?.isNone then if let some tok ← loadNonEmptyEnv "QED_GCP_TOKEN" then return .ok tok
  let rawBase ← match metadataBaseUrl? with | some u => pure u | none => (·.getD "http://metadata.google.internal") <$> loadNonEmptyEnv "QED_GCP_METADATA_URL"
  let base := stripTrailingSlashes rawBase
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

private def allDigitsRange (s : String) (lo hi : Nat) : Bool :=
  let hiCap := min hi s.utf8ByteSize
  if lo >= hiCap then false
  else
    let rec go (i : Nat) : Bool :=
      if h : i < hiCap then
        let b := s.getUTF8Byte ⟨i⟩ (Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))
        if b >= 48 && b <= 57 then go (i + 1) else false
      else true
    termination_by min hi s.utf8ByteSize - i
    go lo

private def isReservedTokenTagRange (s : String) (lo hi : Nat) : Bool :=
  let hiCap := min hi s.utf8ByteSize
  if h1 : lo + 1 < hiCap then
    let b0 := s.getUTF8Byte ⟨lo⟩ (show lo < s.utf8ByteSize by have := Nat.min_le_right hi s.utf8ByteSize; omega)
    if b0 == 118 then allDigitsRange s (lo + 1) hiCap
    else if h2 : lo + 2 < hiCap then
      let b1 := s.getUTF8Byte ⟨lo + 1⟩ (show lo + 1 < s.utf8ByteSize by have := Nat.min_le_right hi s.utf8ByteSize; omega)
      if (b0 == 116 && b1 == 120) || (b0 == 111 && b1 == 116) then allDigitsRange s (lo + 2) hiCap else false
    else false
  else false

def verifyUserTokenWithNowPrepared (keys : Array ByteArray) (token : String) (now : Nat) (requireExpiring : Bool := false) : IO (Option String) := do
  if keys.isEmpty then return none
  let n := token.utf8ByteSize
  if n < 66 then return none
  let lastDot := n - 65
  if hDot : lastDot < n then
    if token.getUTF8Byte ⟨lastDot⟩ hDot != 46 then return none
    let some sigBytes := Qed.Auth.Oidc.decodeHexSigRange token (lastDot + 1) n | return none
    let d0 := (findByteInRange token 0 lastDot 46).getD lastDot
    let uidBounds? : Option (Nat × Nat) :=
      if d0 == 2 && d0 < lastDot && eqBytesAt token 0 "v3" then
        (findByteInRange token 3 lastDot 46).bind fun d1 => (findByteInRange token (d1 + 1) lastDot 46).bind fun d2 =>
          if d2 > d1 + 1 && lastDot > d2 + 1 && Qed.Auth.Oidc.checkNotExpiredRange token 3 d1 now then some (d2 + 1, lastDot) else none
      else if d0 == 2 && d0 < lastDot && eqBytesAt token 0 "v1" then
        (findByteInRange token 3 lastDot 46).bind fun d1 =>
          if lastDot > d1 + 1 && Qed.Auth.Oidc.checkNotExpiredRange token 3 d1 now then some (d1 + 1, lastDot) else none
      else if requireExpiring || lastDot == 0 || hasByteInRange token 0 lastDot 0 ||
              (lastDot >= 7 && token.startsWith "qed-tx:") || isReservedTokenTagRange token 0 d0 then none
      else some (0, lastDot)
    let some (uLo, uHi) := uidBounds? | return none
    if ← Qed.Auth.Oidc.anySecretVerifyBytes keys (token.toByteArray.extract 0 lastDot) sigBytes then
      return some (String.Pos.Raw.extract token ⟨uLo⟩ ⟨uHi⟩)
    else return none
  else return none

def verifyUserTokenWithNow (secrets : List String) (token : String) (now : Nat) (requireExpiring : Bool := false) : IO (Option String) :=
  verifyUserTokenWithNowPrepared (secrets.toArray.map String.toUTF8) token now requireExpiring

structure ServerConfig where
  (authSecrets : List String := []) (preparedSecrets : Qed.Auth.Oidc.PreparedAuthSecrets := {})
  (requireExpiring : Bool := false)
  (rpcAllowedOrigins? wsAllowedOrigins? : Option String := none) (bindHost : String := "0.0.0.0") (csp? : Option String := some defaultCsp)

def loadServerConfig (devMode : Bool) : IO ServerConfig := do
  let authSecrets := ([← Prim.getEnv "QED_AUTH_SECRET", ← Prim.getEnv "QED_AUTH_SECRET_PREV"].filterMap id).filter (!·.isEmpty)
  let preparedSecrets ← Qed.Auth.Oidc.prepareAuthSecrets authSecrets
  let bindHost ← match ← loadNonEmptyEnv "QED_HOST" with | some h => pure h | none => (·.getD (if devMode then "127.0.0.1" else "0.0.0.0")) <$> loadNonEmptyEnv "HOST"
  let csp? := match ← loadNonEmptyEnv "QED_CSP" with
    | some v => let lv := v.toLower; if lv == "off" || lv == "none" || lv == "disabled" then none else some (sanitizeHeader v) | none => some defaultCsp
  return { authSecrets, preparedSecrets, requireExpiring := (← loadNonEmptyEnv "QED_AUTH_REQUIRE_EXP") == some "1",
           rpcAllowedOrigins? := ← loadNonEmptyEnv "QED_RPC_ALLOWED_ORIGINS", wsAllowedOrigins? := ← loadNonEmptyEnv "QED_WS_ALLOWED_ORIGINS", bindHost, csp? }

private def parseCookiePairsLoop (raw : String) (pos : Nat) (acc : List (String × String)) : Nat → List (String × String)
  | 0 => acc.reverse
  | fuel + 1 =>
      let n := raw.utf8ByteSize
      if pos > n then acc.reverse
      else
        let (segEnd, nextPos) := match findByteInRange raw pos n 59 with
          | some c => (c, c + 1)
          | none => (n, n + 1)
        let (tLo, tHi) := trimWsRange raw pos segEnd
        if tLo >= tHi then parseCookiePairsLoop raw nextPos acc fuel
        else
          let pair := match findByteInRange raw tLo tHi 61 with
            | none => (String.Pos.Raw.extract raw ⟨tLo⟩ ⟨tHi⟩, "")
            | some eqPos =>
                let (kLo, kHi) := trimWsRange raw tLo eqPos
                let (vLo, vHi) := trimWsRange raw (eqPos + 1) tHi
                (String.Pos.Raw.extract raw ⟨kLo⟩ ⟨kHi⟩, String.Pos.Raw.extract raw ⟨vLo⟩ ⟨vHi⟩)
          parseCookiePairsLoop raw nextPos (pair :: acc) fuel

private def parseCookiePairs (raw : String) : List (String × String) :=
  parseCookiePairsLoop raw 0 [] (raw.utf8ByteSize + 2)

private def collectHeaderCookies (headers : Array (String × String)) : List (String × String) :=
  headers.foldl (init := []) fun acc (k, v) => if eqCI k "cookie" then acc ++ parseCookiePairs v else acc

private def extractBearer (authHdr : String) : Option String :=
  let (lo, hi) := trimWsRange authHdr 0 authHdr.utf8ByteSize
  if hi - lo >= 7 && eqCIRange authHdr lo (lo + 7) "bearer " 0 7 then
    let (tLo, tHi) := trimWsRange authHdr (lo + 7) hi
    if tLo >= tHi then none else some (String.Pos.Raw.extract authHdr ⟨tLo⟩ ⟨tHi⟩)
  else none

private def hasExactlyTwoDots (s : String) : Bool :=
  match findByte s 0 46 with
  | none => false
  | some d1 =>
      match findByte s (d1 + 1) 46 with
      | none => false
      | some d2 => (findByte s (d2 + 1) 46).isNone

/-! ## Native `MonadServer IO`, Database Transports & Transactions -/

private def mapApi {α : Type} (x : IO (Except String α)) : IO (Except ApiError α) := (·.mapError ApiError.internal) <$> x
private def runListExcept {α : Type} (f : α → IO (Except ApiError Unit)) : List α → IO (Except ApiError Unit)
  | [] => pure (.ok ())
  | x :: xs => do match ← f x with | .error e => return .error e | .ok () => runListExcept f xs
private def resolveBaseOrigin (req : OutboundReq) (allowDevOverride : Bool) : IO (String × Bool) := do
  if req.serviceName == "Webhook" then return (stripTrailingSlashes req.baseOrigin, true)
  if allowDevOverride || !req.ssrfGuard then
    if let some t ← loadNonEmptyEnv ("QED_EXT_" ++ req.serviceName.toUpper ++ "_BASE") then return (stripTrailingSlashes t, false)
    if let some t ← loadNonEmptyEnv ("QED_EXT_" ++ req.serviceName ++ "_BASE") then return (stripTrailingSlashes t, false)
  return (stripTrailingSlashes req.baseOrigin, req.ssrfGuard)
private def requireSecretEnv (envVar : String) : IO (Except ApiError String) := do
  match ← Prim.getEnv envVar with
  | some tok => return if tok.isEmpty then .error (ApiError.internal s!"secret environment variable `{envVar}` is empty") else .ok tok
  | none => return .error (ApiError.internal s!"missing secret environment variable `{envVar}`")
@[noinline] private def resolveAuthHeaders (gcpCache? : Option (Prim.StateBox (Array GcpTokenCacheEntry))) (spec : AuthSpec) (ssrfGuard : Bool := true) : IO (Except ApiError (List (String × String))) :=
  let bearer (r : Except ApiError String) := r.map fun tok => [("Authorization", "Bearer " ++ sanitizeHeader tok)]
  match spec with
  | .none => pure (.ok [])
  | .bearerSecret envVar => bearer <$> requireSecretEnv envVar
  | .headerSecret hdrName envVar => (·.map fun tok => [(sanitizeHeader hdrName, sanitizeHeader tok)]) <$> requireSecretEnv envVar
  | .gcpServiceAccount envVar scope => do
      match ← requireSecretEnv envVar with
      | .error e => return .error e
      | .ok saJson => bearer <$> ((·.mapError fun e => ApiError.internal s!"GCP OAuth2 token exchange failed: {e}") <$> fetchGcpBearerToken gcpCache? saJson scope (ssrfGuard := ssrfGuard))
  | .gcpMetadata audience? => bearer <$> ((·.mapError fun e => ApiError.internal s!"GCP metadata token fetch failed: {e}") <$> fetchGcpMetadataToken gcpCache? audience?)

structure ResolvedDbTransport where
  url       : String
  ssrfGuard : Bool := false
deriving Inhabited

private def classifyDbUrl (raw : String) : Except String ResolvedDbTransport :=
  let t := trimWs raw
  if t.startsWith "postgres://" || t.startsWith "postgresql://" then .ok { url := t }
  else .error s!"unrecognized database URL scheme: `{t}` (expected postgres:// or postgresql://)"
@[noinline] private def reqEnvE (envVar label : String) (default? : Option String := none) : ExceptT String IO String := do
  match ← liftIO (resolveEnvWithDefault envVar default?) with | some v => return v | none => throw s!"missing {label} `{envVar}`"
@[noinline] private def resolveDbEndpoint (ep : Db.DbEndpoint) : IO (Except String ResolvedDbTransport) := ExceptT.run do
  match ep with
  | .urlEnv v => liftP (classifyDbUrl (← reqEnvE v "database URL environment variable"))
  | .postgresEnv v => return { url := ← reqEnvE v "PostgreSQL URL environment variable" }
  | .postgresUrl u g => return { url := trimWs u, ssrfGuard := g }
  | .localPostgres dbName => return { url := ← liftE (Db.PgWire.LocalPg.resolveLocalUrl dbName) }
  | .managedPostgres dbName _ => return { url := ← reqEnvE (Qed.Cloud.managedPostgresSecretVar dbName) "managed PostgreSQL secret" }
private def isExplicitEnvEndpointSet : Db.DbEndpoint → IO Bool
  | .urlEnv v | .postgresEnv v => (·.isSome) <$> loadNonEmptyEnv v
  | .managedPostgres dbName _ => (·.isSome) <$> loadNonEmptyEnv (Qed.Cloud.managedPostgresSecretVar dbName)
  | .postgresUrl _ _ | .localPostgres _ => pure false
private def canonicalPgHost (h : String) : String :=
  let lo := h.toLower
  if lo == "localhost" || lo == "::1" || lo == "[::1]" then "127.0.0.1" else lo

private def canonicalTransportKey (tr : ResolvedDbTransport) : String :=
  match Db.PgWire.parsePgUrl tr.url with
  | .ok p => s!"pg:{canonicalPgHost p.host}:{p.port}/{p.database}"
  | .error _ => s!"pgraw:{trimWs tr.url}"

initialize appDbRegistry : Std.Mutex (Std.HashSet String) ← Std.Mutex.new {}

private def checkOrRegisterAppDb (isDynamicExternal : Bool) (tr : ResolvedDbTransport) : IO (Except ApiError ResolvedDbTransport) := do
  let k := canonicalTransportKey tr
  if isDynamicExternal then
    if ← appDbRegistry.atomically (return (← get).contains k) then
      return .error (ApiError.forbidden "dynamic read-only database handle cannot target an application-owned database")
  else
    appDbRegistry.atomically (modify (·.insert k))
  return .ok tr

def resolveDbConfigCore (rawDeployEnv? : Option String) (onCloudRun : Bool) (cfg : Db.DbConfig) : IO (Except ApiError ResolvedDbTransport) := do
  let run (ep : Db.DbEndpoint) (fmt : String → String) : IO (Except ApiError ResolvedDbTransport) := do
    match ← resolveDbEndpoint ep with
    | .error e => return .error (ApiError.internal (fmt e))
    | .ok tr => checkOrRegisterAppDb cfg.isDynamicExternal tr
  match rawDeployEnv? with
  | some rawEnv => match Qed.Cloud.DeployEnv.parse? (trimWs rawEnv).toLower with
      | none => return .error (ApiError.internal s!"invalid QED_DEPLOY_ENV `{rawEnv}` (expected dev, preview, staging, or prod)")
      | some env =>
          let epEnv := cfg.endpointForEnv env
          let ep ← if env == .dev && epEnv != cfg.endpoint then do if ← isExplicitEnvEndpointSet cfg.endpoint then pure cfg.endpoint else pure epEnv else pure epEnv
          run ep fun e => s!"database `{cfg.name}` unavailable for env `{env}`: {e}"
  | none => match ← resolveDbEndpoint cfg.endpoint with
      | .ok tr => checkOrRegisterAppDb cfg.isDynamicExternal tr
      | .error primaryErr =>
          if onCloudRun then return .error (ApiError.internal s!"database `{cfg.name}` unavailable on Cloud Run (fail-closed, no dev fallback): {primaryErr}")
          match cfg.devFallback? with
          | some fb => run fb fun fbErr => s!"database `{cfg.name}` unavailable: {primaryErr} (fallback: {fbErr})"
          | none => return .error (ApiError.internal s!"database `{cfg.name}` unavailable: {primaryErr}")
private def loadDeployEnvFlags : IO (Option String × Bool) := do
  let r ← loadNonEmptyEnv "QED_DEPLOY_ENV"
  let onCr ← if r.isNone then (·.isSome) <$> loadNonEmptyEnv "K_SERVICE" else pure false
  return (r, onCr)
private abbrev DbCfgKey := Db.DbEndpoint × Option Db.DbEndpoint × Option (Qed.Cloud.EnvMap Db.DbEndpoint)
private def dbCfgKey (c : Db.DbConfig) : DbCfgKey := (c.endpoint, c.devFallback?, c.envEndpoints?)
private structure DbResolveCache where
  (rawDeployEnv? : Option String) (onCloudRun : Bool)
  (primary? : Option (String × DbCfgKey × ResolvedDbTransport))
  (byName : Prim.StateBox (Std.HashMap String (DbCfgKey × ResolvedDbTransport)))
private def mkDbResolveCache (primaryDb? : Option Db.DbConfig) : IO DbResolveCache := do
  let (rawDeployEnv?, onCloudRun) ← loadDeployEnvFlags
  let primary? ← primaryDb?.bindM fun cfg => do match ← resolveDbConfigCore rawDeployEnv? onCloudRun cfg with | .ok tr => pure (some (cfg.name, dbCfgKey cfg, tr)) | .error _ => pure none
  return { rawDeployEnv?, onCloudRun, primary?, byName := ← Prim.mkStateBox (∅ : Std.HashMap String (DbCfgKey × ResolvedDbTransport)) }
private def resolveDbConfig (cfg : Db.DbConfig) (cache? : Option DbResolveCache := none) : IO (Except ApiError ResolvedDbTransport) := do
  if cfg.isDynamicExternal then
    let (r, c) ← loadDeployEnvFlags
    return ← resolveDbConfigCore r c cfg
  match cache? with
  | none => let (r, c) ← loadDeployEnvFlags; resolveDbConfigCore r c cfg
  | some cache =>
      let key := dbCfgKey cfg
      if let some (pName, pKey, pTr) := cache.primary? then if cfg.name == pName && pKey == key then return .ok pTr
      if let some (hKey, hTr) ← Prim.atomicRead cache.byName (·[cfg.name]?) then if hKey == key then return .ok hTr
      match ← resolveDbConfigCore cache.rawDeployEnv? cache.onCloudRun cfg with
      | .ok tr => Prim.atomicModify cache.byName fun m => ((if m.size < 32 then m.insert cfg.name (key, tr) else m), ()); return .ok tr
      | .error e => return .error e
private def withResolvedDb {α : Type} (cfg : Db.DbConfig) (cache? : Option DbResolveCache) (f : ResolvedDbTransport → IO (Except ApiError α)) : IO (Except ApiError α) := do
  match ← resolveDbConfig cfg cache? with | .error e => return .error e | .ok tr => f tr

private def introspectPgTable (url : String) (ssrfGuard : Bool) (tblName : String) : IO (Except String (Bool × List String × List String)) := do
  let getCol (r : Db.DbRow) := match r[0]? with | some (Db.SqlVal.text s) => some s | _ => none
  match ← Db.PgWire.execParameterized url
      "SELECT column_name FROM information_schema.columns WHERE table_schema = current_schema() AND table_name = $1"
      #[.text tblName] ssrfGuard with
  | .error e => return .error e
  | .ok colRes =>
      if colRes.rows.isEmpty then return .ok (false, [], [])
      match ← Db.PgWire.execParameterized url
          "SELECT indexname FROM pg_indexes WHERE schemaname = current_schema() AND tablename = $1"
          #[.text tblName] ssrfGuard with
      | .ok r => return .ok (true, colRes.rows.toList.filterMap getCol, r.rows.toList.filterMap getCol)
      | .error e => return .error e

private def applyMigrationSteps (steps : List Db.MigrationStep) (runDdl : String → IO (Except String Unit)) : IO (Except ApiError (List Db.MigrationStep)) := do
  match Db.verifyMigrationSafe steps with
  | .error e => return .error (ApiError.internal e)
  | .ok () =>
      let ddl := Db.renderMigrationDdl steps
      if ddl.isEmpty then return .ok steps else (·.map fun _ => steps) <$> mapApi (runDdl ddl)

private inductive PgTxEntry where
  | pending (conn : Db.PgWire.PgConn) (wasReused : Bool) (cfg : Db.PgWire.PgConnParams) (uid ptag claimsJson : String)
  | active  (conn : Db.PgWire.PgConn)

initialize pgTxBox : Std.Mutex (UInt64 × Std.HashMap UInt64 PgTxEntry) ← Std.Mutex.new (1, {})
private def popPgTx (txId : UInt64) : IO (Option PgTxEntry) :=
  pgTxBox.atomically <| modifyGet fun (n, m) => match m[txId]? with | some e => (some e, (n, m.erase txId)) | none => (none, (n, m))
private def putPgTx (txId : UInt64) (e : PgTxEntry) : IO Unit :=
  pgTxBox.atomically <| modify fun (n, m) => (n, m.insert txId e)
private def withPgTx {α : Type} (txId : UInt64) (f : PgTxEntry → IO (Except ApiError α)) : IO (Except ApiError α) := do
  let some entry ← popPgTx txId | return .error (ApiError.internal "unknown or closed PostgreSQL transaction")
  f entry
private def execPgTagAndRelease (conn : Db.PgWire.PgConn) (cmd : String) : IO (Except String String) := do
  let (res, conn') ← Db.PgWire.execSimpleOnConnTag conn cmd
  match res with | .ok (tag, cFinal) => Db.PgWire.releaseConn cFinal; return .ok tag | .error e => Db.PgWire.releaseConn { conn' with healthy := false }; return .error e
private def finishPgTx (conn : Db.PgWire.PgConn) (cmd : String) : IO (Except ApiError Unit) := do
  if cmd == "COMMIT" && conn.txStatus == 0x45 then
    discard <| execPgTagAndRelease conn "ROLLBACK"; return .error (ApiError.internal "postgres COMMIT failed: transaction was already aborted (25P02)")
  match ← execPgTagAndRelease conn cmd with
  | .ok tag => return if cmd == "COMMIT" && !tag.isEmpty && tag != "COMMIT" then .error (ApiError.internal s!"postgres COMMIT was rolled back by server (tag `{tag}`, aborted transaction 25P02)") else .ok ()
  | .error e => return .error (ApiError.internal s!"postgres {cmd} failed: {e}")
private def finishPgTxEntry (entry : PgTxEntry) (cmd : String) : IO (Except ApiError Unit) :=
  match entry with
  | .pending conn _ _ _ _ _ => do Db.PgWire.releaseConn conn; return .ok ()
  | .active conn => finishPgTx conn cmd

/-- Run compile-time verified `backfill` updates inside a single atomic transaction,
    temporarily disabling RLS / user update triggers ONLY on tables that actually declare them,
    and re-enabling before `COMMIT` (automatically rolled back on any failure). -/
private def runPgBackfills (url : String) (ssrfGuard : Bool) (tables : List Db.TableSchema) (backfills : List Db.SqlQuery) : IO (Except ApiError Unit) := do
  if backfills.isEmpty then return .ok ()
  let pgCfg ← match Db.PgWire.parsePgUrl url with | .ok c => pure c | .error e => return .error (ApiError.internal e)
  let (conn, _) ← match ← Db.PgWire.acquireConn { pgCfg with ssrfGuard } with | .ok c => pure c | .error e => return .error (ApiError.internal e)
  let abort (c : Db.PgWire.PgConn) (msg : String) : IO (Except ApiError Unit) := do
    discard <| execPgTagAndRelease c "ROLLBACK"
    return .error (ApiError.internal msg)
  let (bRes, c1) ← Db.PgWire.execSimpleOnConn conn "BEGIN"
  let cBegun ← match bRes with
    | .ok c => pure c
    | .error e => Db.PgWire.releaseConn { c1 with healthy := false }; return .error (ApiError.internal s!"backfill BEGIN failed: {e}")
  let tbls := (backfills.filterMap fun | .update tbl _ _ _ => some tbl | _ => none).eraseDups
  let mkToggle (enable : Bool) : List String :=
    let verb := if enable then "ENABLE" else "DISABLE"
    tbls.flatMap fun t =>
      match tables.find? (·.name == t) with
      | none => []
      | some ts =>
          let rlsStmt := if ts.hasAnyRls then [s!"ALTER TABLE {t.quoteIdent} {verb} ROW LEVEL SECURITY"] else []
          let trgStmt := if ts.rlsUpdateTrigger?.isSome then [s!"ALTER TABLE {t.quoteIdent} {verb} TRIGGER USER"] else []
          if enable then trgStmt ++ rlsStmt else rlsStmt ++ trgStmt
  let disableDdl := String.intercalate "; " (mkToggle false)
  let cDis ← if disableDdl.isEmpty then pure cBegun else
    match ← Db.PgWire.execSimpleOnConn cBegun disableDdl with
    | (.ok c, _) => pure c
    | (.error e, cErr) => return ← abort cErr s!"backfill DISABLE RLS failed: {e}"
  let rec runEach (c : Db.PgWire.PgConn) : List Db.SqlQuery → IO (Except (String × Db.PgWire.PgConn) Db.PgWire.PgConn)
    | [] => pure (.ok c)
    | q :: qs => do
        let (sql, params) := q.compile
        let (res, c') ← Db.PgWire.execOnConn c sql params
        match res with
        | .ok (_, cNext) => runEach cNext qs
        | .error e => pure (.error (s!"backfill failed: {e}", c'))
  match ← runEach cDis backfills with
  | .error (msg, cErr) => abort cErr msg
  | .ok cAfter =>
      let enableDdl := String.intercalate "; " (mkToggle true)
      let cEn ← if enableDdl.isEmpty then pure cAfter else
        match ← Db.PgWire.execSimpleOnConn cAfter enableDdl with
        | (.ok c, _) => pure c
        | (.error e, cErr) => return ← abort cErr s!"backfill ENABLE RLS failed: {e}"
      finishPgTx cEn "COMMIT"

initialize trgmEnsuredUrls : Std.Mutex (Std.HashSet String) ← Std.Mutex.new {}

private def ensurePgTrgmOnUrl (url : String) (ssrfGuard : Bool) : IO (Except ApiError Unit) := do
  if ← trgmEnsuredUrls.atomically (return (← get).contains url) then return .ok ()
  match ← mapApi (Db.PgWire.execDdl url "CREATE EXTENSION IF NOT EXISTS \"pg_trgm\";" ssrfGuard) with
  | .ok () => trgmEnsuredUrls.atomically (modify (·.insert url)); return .ok ()
  | .error e => return .error e

@[noinline] def migrateDatabase (cfg : Db.DbConfig) : IO (Except ApiError (List Db.MigrationStep)) := do
  if cfg.tables.isEmpty then return .ok []
  withResolvedDb cfg none fun tr => do
    if !cfg.extensions.isEmpty then
      if cfg.extensions.contains "vector" && (tr.url.contains "127.0.0.1" || tr.url.contains "localhost") then
        if let .error e ← mapApi Db.PgWire.LocalPg.ensurePgvectorInstalled then return .error e
      let extDdl := Db.renderDatabaseExtensionsDdl cfg.extensions
      if !extDdl.isEmpty then
        if let .error e ← mapApi (Db.PgWire.execDdl tr.url extDdl tr.ssrfGuard) then return .error e
    let allSteps ← match ← cfg.tables.foldlM (init := (Except.ok [] : Except String (List Db.MigrationStep))) fun acc tbl => match acc with
        | .error e => pure (.error e)
        | .ok steps => (·.map fun (ex, cols, idxs) => steps ++ Db.diffTableSchema cols idxs tbl ex) <$> introspectPgTable tr.url tr.ssrfGuard tbl.name.raw with
      | .error e => return .error (ApiError.internal s!"postgres introspection failed: {e}")
      | .ok s => pure s
    let steps ← match ← applyMigrationSteps allSteps (Db.PgWire.execDdl tr.url · tr.ssrfGuard) with
      | .ok s => pure s | .error e => return .error e
    if let .error e ← runPgBackfills tr.url tr.ssrfGuard cfg.tables cfg.backfills then return .error e
    let chkDdl := Db.renderDatabaseCheckDdl cfg.tables
    if !chkDdl.isEmpty then if let .error e ← mapApi (Db.PgWire.execDdl tr.url chkDdl tr.ssrfGuard) then return .error e
    let rlsDdl := Db.renderDatabaseRlsDdl cfg.tables
    if !rlsDdl.isEmpty then if let .error e ← mapApi (Db.PgWire.execDdl tr.url rlsDdl tr.ssrfGuard) then return .error e
    return .ok steps

private def runAead (op : ByteArray → ByteArray → ByteArray → IO (Except String ByteArray)) (keyEnv : String) (fallback? : Option String) (aad data : ByteArray) : IO (Except ApiError ByteArray) := do
  match ← resolveEnvWithDefault keyEnv (fallback?.bind fun s => if s.isEmpty then none else some s) with
  | some k => mapApi (op k.toUTF8 aad data) | none => return .error (ApiError.internal s!"missing required encryption key `{keyEnv}`")

@[noinline] private def execNativeHttp (gcpCache? : Option (Prim.StateBox (Array GcpTokenCacheEntry))) (ssrfGuard : Bool) (req : OutboundReq) : IO (Except ApiError OutboundResp) := do
  let authHdrs ← match ← resolveAuthHeaders gcpCache? req.auth ssrfGuard with | .ok h => pure h | .error e => return .error e
  let allHdrs := (req.headers.map (fun (k, v) => (sanitizeHeader k, sanitizeHeader v)) ++ authHdrs).toArray
  let (baseOrigin, effSsrf) ← resolveBaseOrigin req (!ssrfGuard)
  match ← execHttpCall req.method (baseOrigin ++ req.pathAndQuery) allHdrs req.body effSsrf with
  | .error e =>
      let hint := if effSsrf && req.serviceName != "Webhook" && e.startsWith "SSRF blocked:" then s!" (add `ssrf_guard false` to `external {req.serviceName}` if this service intentionally targets a private/localhost address)" else ""
      return .error (ApiError.internal s!"external HTTP transport error ({req.serviceName}): {e}{hint}")
  | .ok (st, respBody, respHdrs) => return .ok { status := st.toUInt32, body := respBody, headers := respHdrs.toList }

@[noinline] private def execPgTxBegin (url : String) (ssrfGuard : Bool) (auth : AuthToken) : IO (Except ApiError UInt64) := mapApi do
  let pgCfg ← match Db.PgWire.parsePgUrl url with | .ok c => pure c | .error e => return .error e
  let cfg := { pgCfg with ssrfGuard }
  let (conn, wasReused) ← match ← Db.PgWire.acquireConn cfg with | .ok c => pure c | .error e => return .error e
  let (uid, ptag, claimsJson) := auth.rlsSessionTriple
  let entry := PgTxEntry.pending conn wasReused cfg uid ptag claimsJson
  return .ok (← pgTxBox.atomically <| modifyGet fun (n, m) => (n, (n + 1, m.insert n entry)))

private def sanitizeTmpPrefix (pfx : String) : String :=
  let clean := String.ofList (pfx.toList.filter fun c => c.isAlphanum || c == '-' || c == '_')
  if clean.isEmpty then "qed-" else clean

private def runNativeIo {α : Type} (act : IO α) : IO (Except ApiError α) :=
  try .ok <$> act catch e => return .error (ApiError.internal e.toString)

private structure NativeSrvEnv where
  (gcpCache? : Option (Prim.StateBox (Array GcpTokenCacheEntry)) := none)
  (dbCache? : Option DbResolveCache := none)
  (ssrfGuard : Bool := true)

private inductive NativeSinkMode where
  | none
  | cookies (ref : IO.Ref (Array SetCookie))
  | http (ref : IO.Ref (Array SetCookie × Array SseEvent))
  | split (cookieSink? : Option (IO.Ref (Array SetCookie))) (sseSink? : Option (IO.Ref (Array SseEvent)))

@[implicit_reducible] private def mkNativeServerInstCore (env : NativeSrvEnv) (sink : NativeSinkMode) : MonadServer IO where
  exec
    | .httpCall req => execNativeHttp env.gcpCache? env.ssrfGuard req
    | .dbExec cfg q auth => withResolvedDb cfg env.dbCache? fun tr => do
        if q.usesTrgm then
          if let .error e ← ensurePgTrgmOnUrl tr.url tr.ssrfGuard then return .error e
        let (sqlPg, pPg) := q.compile
        if cfg.isDynamicExternal then
          mapApi (Db.PgWire.execParameterized tr.url sqlPg pPg tr.ssrfGuard (!q.isWrite))
        else
          let (uid, ptag, claimsJson) := auth.rlsSessionTriple
          mapApi (Db.PgWire.execParameterizedWithSession tr.url sqlPg pPg uid ptag tr.ssrfGuard claimsJson (!q.isWrite))
    | .dbExecDdl cfg => (·.map fun _ => ()) <$> migrateDatabase cfg
    | .dbTxBegin cfg auth => withResolvedDb cfg env.dbCache? fun tr => execPgTxBegin tr.url tr.ssrfGuard auth
    | .dbTxExec _ tid q => withPgTx tid fun entry => do
        let (s, p) := q.compile
        match entry with
        | .pending conn wasReused pgCfg uid ptag claimsJson =>
            match ← Db.PgWire.beginSessionExec pgCfg conn wasReused uid ptag claimsJson s p (!q.isWrite) with
            | .ok (dbRes, cNext) => putPgTx tid (.active cNext); return .ok dbRes
            | .error (e, some cAborted) => putPgTx tid (.active cAborted); return .error (ApiError.internal e)
            | .error (e, none) => return .error (ApiError.internal e)
        | .active conn =>
            let (res, conn') ← Db.PgWire.execOnConn conn s p
            match res with
            | .ok (dbRes, cNext) => putPgTx tid (.active cNext); return .ok dbRes
            | .error e => (if conn'.healthy then putPgTx tid (.active conn') else Db.PgWire.releaseConn conn'); return .error (ApiError.internal e)
    | .dbTxCommit _ tid => withPgTx tid (finishPgTxEntry · "COMMIT")
    | .dbTxRollback _ tid => do if let some entry ← popPgTx tid then discard <| finishPgTxEntry entry "ROLLBACK"
    | .setCookie c => match sink with
        | .none => pure ()
        | .cookies ref => ref.modify (·.push c)
        | .http ref => ref.modify fun (cs, ss) => (cs.push c, ss)
        | .split (some ref) _ => ref.modify (·.push c)
        | .split none _ => pure ()
    | .sendSse ev => match sink with
        | .http ref => ref.modify fun (cs, ss) => (cs, ss.push ev)
        | .split _ (some ref) => ref.modify (·.push ev)
        | _ => pure ()
    | .readEnv v => Prim.getEnv v | .nowMs => Prim.nowMs | .sleep ms => IO.sleep ms.toUInt32
    | .randomHex n => Prim.randomHex n
    | .randomBytes n => Prim.randomBytes n | .wsBroadcast t p => Prim.wsBroadcast t p
    | .aeadEncrypt kEnv fb aad pt => runAead Prim.aeadEncrypt kEnv fb aad pt
    | .aeadDecrypt kEnv fb aad ct => runAead Prim.aeadDecrypt kEnv fb aad ct
    | .procExec cmd args cwd? envVars => runNativeIo do
        let out ← IO.Process.output { cmd, args, cwd := cwd?.map System.FilePath.mk, env := envVars.toArray }
        return { exitCode := out.exitCode, stdout := out.stdout, stderr := out.stderr }
    | .fsRead path => runNativeIo (IO.FS.readBinFile path)
    | .fsWrite path data => runNativeIo (IO.FS.writeBinFile path data)
    | .fsMkdirAll path => runNativeIo (IO.FS.createDirAll path)
    | .fsRemoveAll path => runNativeIo do
        let p : System.FilePath := path
        if ← p.pathExists then
          if ← p.isDir then IO.FS.removeDirAll p else IO.FS.removeFile p
    | .fsExists path => (System.FilePath.mk path).pathExists
    | .fsMktempDir pfx => runNativeIo do
        let base := (← IO.getEnv "TMPDIR").getD "/tmp"
        let dir := s!"{base}/{sanitizeTmpPrefix pfx}{← Prim.randomHex 8}"
        IO.FS.createDirAll dir
        return dir

@[implicit_reducible] def mkNativeServerInst (gcpCache? : Option (Prim.StateBox (Array GcpTokenCacheEntry)))
    (cookieSink? : Option (IO.Ref (Array SetCookie)) := none) (sseSink? : Option (IO.Ref (Array SseEvent)) := none) : MonadServer IO :=
  mkNativeServerInstCore { gcpCache? } (.split cookieSink? sseSink?)
instance : MonadServer IO := mkNativeServerInstCore {} .none
@[implicit_reducible] def withStateBox {σ : Type} (box : Prim.StateBox σ) : MonadAtomic σ IO where
  runAtomic := Prim.atomicModify box; runAtomicRead := Prim.atomicRead box

/-! ## Startup Checks & Auth User Tracking -/

private def checkAllStartup {α β ε : Type} (xs : Array α) (run : α → IO (Except ε β)) (errMsg : α → ε → String) : IO Bool :=
  xs.foldlM (init := true) fun ok x => do match ← run x with | .ok _ => return ok | .error e => IO.eprintln (errMsg x e); return false
def verifyRequiredSecrets (secrets : Array String) : IO Bool :=
  checkAllStartup secrets requireSecretEnv fun name _ => s!"✗ missing required secret `{name}` (set `{name}` before starting the server)"
private def shouldReadOnlyVerifyOnBoot : IO Bool := do
  match (← loadNonEmptyEnv "QED_AUTO_MIGRATE").map (fun s => (trimWs s).toLower) with
  | some "1" | some "true" => return false
  | some "0" | some "false" => return true
  | _ =>
      let (rawEnv?, onCr) ← loadDeployEnvFlags
      match rawEnv?.bind fun s => Qed.Cloud.DeployEnv.parse? (trimWs s).toLower with
      | some .prod | some .staging => return true
      | some .dev | some .preview => return false
      | none => return onCr

def initDatabases (dbs : Array Db.DbConfig) : IO Bool := do
  let readOnly ← shouldReadOnlyVerifyOnBoot
  checkAllStartup dbs (fun cfg => do
    if readOnly then
      withResolvedDb cfg none fun tr => Db.MigrateExec.verifyDatabaseSchema tr.url tr.ssrfGuard cfg
    else
      (·.map fun _ => ()) <$> migrateDatabase cfg)
    fun cfg e => s!"✗ database `{cfg.name}` initialization failed: {e.message}"

private def ensureAuthUsersTable (cfg : Db.DbConfig) : IO (Except ApiError Unit) := do
  let readOnly ← shouldReadOnlyVerifyOnBoot
  withResolvedDb cfg none fun tr =>
    if readOnly then
      Db.MigrateExec.verifyAuthUsersTable tr.url tr.ssrfGuard cfg.name
    else
      mapApi (Db.PgWire.execDdl tr.url "CREATE TABLE IF NOT EXISTS \"_qed_auth_users\" (\"sub\" TEXT PRIMARY KEY, \"created_at\" BIGINT NOT NULL)" tr.ssrfGuard)
private def claimAuthUser (primaryDb? : Option Db.DbConfig) (memSeen : Prim.StateBox (Std.HashSet String)) (sub : String) : IO (Except ApiError Bool) := do
  match primaryDb? with
  | none => .ok <$> Prim.atomicModify memSeen fun s => if s.contains sub then (s, false) else (s.insert sub, true)
  | some cfg => withResolvedDb cfg none fun tr => do
      let sqlPg := "INSERT INTO \"_qed_auth_users\" (\"sub\", \"created_at\") VALUES ($1, $2) ON CONFLICT (\"sub\") DO NOTHING RETURNING \"sub\""
      (·.map fun res => !res.rows.isEmpty) <$>
        mapApi (Db.PgWire.execParameterized tr.url sqlPg #[.text sub, .int (Int.ofNat (← Prim.nowMs).toNat)] tr.ssrfGuard)
private def releaseAuthUser (primaryDb? : Option Db.DbConfig) (memSeen : Prim.StateBox (Std.HashSet String)) (sub : String) : IO Unit := do
  match primaryDb? with
  | none => Prim.atomicModify memSeen fun s => (s.erase sub, ())
  | some cfg => if let .ok tr ← resolveDbConfig cfg then discard <| Db.PgWire.execParameterized tr.url "DELETE FROM \"_qed_auth_users\" WHERE \"sub\" = $1" #[.text sub] tr.ssrfGuard

/-! ## Full-Stack Native Server Runner (HTTP/1.1 + Static + RFC 6455 WS + SSR) -/

private abbrev WsDispatchFn := RequestCtx → UInt8 → String → ByteArray → ByteArray → IO (Except ApiError ByteArray)
private abbrev WsSubs := Array (Nat × String × ByteArray)
private structure WsFragState where (active : Bool := false) (opcode : UInt8 := 0) (buf : ByteArray := ByteArray.empty)

private def logAndRedactApiErr (devMode : Bool) (scope : String) (e : ApiError) : IO String := do
  if !devMode && e.httpStatus >= 500 then IO.eprintln s!"[qed 5xx] {scope}: {e.message}"
  return e.wireMessage devMode

@[noinline] private def handleMuxPayload (wsDispatchFn : WsDispatchFn) (devMode : Bool) (ctx : RequestCtx) (rawFrame : ByteArray) (subs : WsSubs) :
    IO (ByteArray × WsSubs × Array Prim.WsSubOp) := do
  let findSub (sid : UInt32) := subs.find? (·.1 == sid.toNat); let dropSub (sid : Nat) (arr : WsSubs) := arr.filter (·.1 != sid)
  let errWire (sid : UInt32) (msg : String) := encodeWsFrame 0x02 (WsMuxFrame.encode (.err sid msg))
  match WsMuxFrame.decode rawFrame with
  | .error errMsg => return ((readU32BE rawFrame 1).elim ByteArray.empty fun s => errWire (UInt32.ofNat s) errMsg, subs, #[])
  | .ok (.sub sid ch params) =>
      if ch.isEmpty || ch.utf8ByteSize > 256 then return (errWire sid "invalid channel name length", subs, #[])
      let oldSub? := findSub sid; let subsNoOld := dropSub sid.toNat subs
      if let some (_, oldCh, oldParams) := oldSub? then discard <| wsDispatchFn ctx 3 oldCh oldParams ByteArray.empty
      let remOps := if oldSub?.isSome then #[Prim.WsSubOp.removeSub sid.toNat] else #[]
      if subsNoOld.size >= 64 then return (errWire sid "too many subscriptions on connection", subsNoOld, remOps)
      match ← wsDispatchFn ctx 1 ch params ByteArray.empty with
      | .ok snap => return (encodeWsFrame 0x02 (WsMuxFrame.encode (.joinOk sid snap)), subsNoOld.push (sid.toNat, ch, params), #[.addSub sid.toNat (ch ++ ":" ++ Proto.encodeHex params) ch params])
      | .error e => return (errWire sid (← logAndRedactApiErr devMode s!"WS join {ch}" e), subsNoOld, remOps)
  | .ok (.unsub sid) =>
      if let some (_, ch, params) := findSub sid then discard <| wsDispatchFn ctx 3 ch params ByteArray.empty; return (ByteArray.empty, dropSub sid.toNat subs, #[.removeSub sid.toNat])
      return (ByteArray.empty, subs, #[])
  | .ok (.send sid payload) =>
      if let some (_, ch, params) := findSub sid then discard <| wsDispatchFn ctx 2 ch params payload
      return (ByteArray.empty, subs, #[])
  | .ok _ => return (ByteArray.empty, subs, #[])

private def stepWsRxLoop (wsDispatchFn : WsDispatchFn) (devMode : Bool) (ctx : RequestCtx) (rx : ByteArray) (off : Nat) (frag : WsFragState)
    (subs : WsSubs) (outWire : ByteArray) (ops : Array Prim.WsSubOp) : IO (Prim.WsStepOut WsFragState) := do
  let mkOut (c : Nat) (w : ByteArray) (cl : Nat) (f := frag) (o := ops) : Prim.WsStepOut WsFragState := { consumed := c, outWire := w, closeFlag := cl, fragState := f, subOps := o }
  match decodeWsFrame rx off with
  | .needMore => return mkOut off outWire 0
  | .protocolErr code => return mkOut rx.size (outWire ++ encodeWsCloseFrame code) 1
  | .frame fin opcode payload consumed =>
      if _ : consumed = 0 then return mkOut off outWire 0
      else
      let nextOff := off + consumed; let closeWith (code : UInt16) (f := frag) := pure (true, f, subs, outWire ++ encodeWsCloseFrame code, ops)
      let dispatchMsg (op : UInt8) (data : ByteArray) (f : WsFragState) := do
        let (w', s', o') ← if op == 0x02 then handleMuxPayload wsDispatchFn devMode ctx data subs else pure (ByteArray.empty, subs, #[])
        pure (false, f, s', outWire ++ w', ops ++ o')
      let (close, frag', subs', outWire', ops') ←
        if opcode == 0x08 then closeWith 1000
        else if opcode == 0x09 then pure (false, frag, subs, outWire ++ encodeWsFrame 0x0A payload, ops)
        else if opcode == 0x0A then pure (false, frag, subs, outWire, ops)
        else if opcode == 0x01 || opcode == 0x02 then
          if frag.active then closeWith 1002 else if fin then dispatchMsg opcode payload frag else pure (false, { active := true, opcode, buf := payload }, subs, outWire, ops)
        else if opcode == 0x00 then
          if !frag.active then closeWith 1002 else if frag.buf.size + payload.size > maxWsMsgBytes then closeWith 1009 {}
          else let combined := frag.buf ++ payload; if fin then dispatchMsg frag.opcode combined {} else pure (false, { frag with buf := combined }, subs, outWire, ops)
        else closeWith 1002
      if !close ∧ nextOff < rx.size then stepWsRxLoop wsDispatchFn devMode ctx rx nextOff frag' subs' outWire' ops'
      else return mkOut nextOff outWire' (if close then 1 else 0) frag' ops'
termination_by rx.size - off

private def stripQuery (target : String) : String := (findByte target 0 63).elim target fun q => String.Pos.Raw.extract target ⟨0⟩ ⟨q⟩
private def dropPrefixBytes (s : String) (byteLen : Nat) : String := if byteLen >= s.utf8ByteSize then "" else String.Pos.Raw.extract s ⟨byteLen⟩ ⟨s.utf8ByteSize⟩
private def resolveAuthPrincipal (cfg : ServerConfig) (oidcRt? : Option Qed.Auth.Oidc.OidcRuntime) (bearer? : Option String) (cookies : List (String × String)) :
    IO (Option String × List (String × String) × AuthMethod) := do
  let pSecs := match oidcRt? with | some rt => if !rt.cfg.preparedSecrets.isEmpty then rt.cfg.preparedSecrets else cfg.preparedSecrets | none => cfg.preparedSecrets
  if let some tok := bearer? then
    if let some rt := oidcRt? then if hasExactlyTwoDots tok then
      return match ← Qed.Auth.Oidc.verifyOidcJwt execHttpCall rt tok with | .ok jc => (some jc.sub, jc.flatClaims, .oidcJwt) | .error _ => (none, [], .none)
    if tok.startsWith "v2." || tok.startsWith "tx1." || tok.startsWith "ot1." || pSecs.isEmpty then return (none, [], .none)
    return (← verifyUserTokenWithNowPrepared pSecs.rawKeys tok (← nowSec) cfg.requireExpiring).elim (none, [], .none) fun uid => (some uid, [], .bearer)
  if let some tok := cookies.lookup "qed_session" then if tok.startsWith "v2." then
    return (← Qed.Auth.Oidc.verifySessionCookieV2Prepared pSecs tok (← nowSec)).elim (none, [], .none) fun p => (some p.userId, p.claims, .session)
  return (none, [], .none)
private def buildRequestCtxReq (cfg : ServerConfig) (req : ParsedReqHead) (clientIp : String)
    (body : ByteArray := ByteArray.empty) (oidcRt? : Option Qed.Auth.Oidc.OidcRuntime := none) (decodeTextBody : Bool := true) : IO RequestCtx := do
  let bodyStr := if !decodeTextBody || body.isEmpty then "" else (String.fromUTF8? body).getD ""
  if !req.hasCookie && req.auth?.isNone then
    return { headers := req.headers.toList, cookies := [], bearerToken := none, auth := AuthToken.anonymous, clientIp, query := req.query, body := bodyStr }
  let cookies := if !req.hasCookie then [] else collectHeaderCookies req.headers
  let bearer? := req.auth?.bind extractBearer
  let (userId?, claims, authMethod) ← resolveAuthPrincipal cfg oidcRt? bearer? cookies
  let auth : AuthToken := match userId? with | some uid => AuthToken.ofUser uid claims authMethod | none => AuthToken.ofRaw .anonymous claims authMethod
  return { headers := req.headers.toList, cookies, bearerToken := bearer?, auth, clientIp, query := req.query, body := bodyStr }

private structure WireVariants where (headKA headClose fullKA fullClose : ByteArray)
private def WireVariants.build (mime : String) (body : ByteArray) (etag cacheCtrl : String) (hdrs : List (String × String)) : WireVariants :=
  { headKA := formatHttpResponseHead 200 mime body.size true false (some etag) (some cacheCtrl) hdrs,
    headClose := formatHttpResponseHead 200 mime body.size false false (some etag) (some cacheCtrl) hdrs,
    fullKA := formatHttpResponse 200 mime body false true false (some etag) (some cacheCtrl) hdrs,
    fullClose := formatHttpResponse 200 mime body false false false (some etag) (some cacheCtrl) hdrs }
private structure CachedStaticAsset where (fsize mtimeMs : Nat := 0) (etag : String) (plain : WireVariants) (gzip? : Option WireVariants := none)
private def CachedStaticAsset.serve (c : CachedStaticAsset) (req : ParsedReqHead) (isHead keepAlive : Bool) : ByteArray :=
  if req.hasIfNoneMatch && etagMatchesIfNoneMatch req.headers c.etag then formatNotModifiedResponse c.etag keepAlive
  else let w := if req.acceptsGzip then c.gzip?.getD c.plain else c.plain; if isHead then (if keepAlive then w.headKA else w.headClose) else (if keepAlive then w.fullKA else w.fullClose)

private def tryGzip (body : ByteArray) (compressible : Bool) : IO (Option ByteArray) := do
  if compressible && body.size >= 256 then let gz ← Prim.gzipCompress body; if !gz.isEmpty && gz.size < body.size then return some gz
  return none
private def maybeGzipResponse (status : Nat) (contentType : String) (body : ByteArray) (isHead keepAlive noStore acceptsGzip compressible : Bool)
    (etag? cacheCtrl? : Option String := none) (extraHeaders : List (String × String) := []) (contentLen : Nat := body.size)
    (cookiesArr : Array SetCookie := #[]) (cookiesList : List SetCookie := []) : IO ByteArray := do
  if !isHead && acceptsGzip then if let some gz ← tryGzip body compressible then
    let hdrs := ("Content-Encoding", "gzip") :: (if extraHeaders.any (fun (k, _) => eqCI k "vary") then extraHeaders else ("Vary", "Accept-Encoding") :: extraHeaders)
    return formatHttpResponseWithLen status contentType gz gz.size false keepAlive noStore etag? cacheCtrl? hdrs cookiesArr cookiesList
  return formatHttpResponseWithLen status contentType body contentLen isHead keepAlive noStore etag? cacheCtrl? extraHeaders cookiesArr cookiesList

private def buildAndCacheStatic (ac : Prim.StateBox (Std.HashMap String CachedStaticAsset)) (st : StaticTarget)
    (fsize mtimeMs : Nat) (fbytes : ByteArray) (compressible : Bool) (etag cacheCtrl : String) (varyHdrs : List (String × String)) : IO CachedStaticAsset := do
  let gzip? := (← tryGzip fbytes compressible).map fun gz => WireVariants.build st.mime gz etag cacheCtrl [("Content-Encoding", "gzip"), ("Vary", "Accept-Encoding")]
  let entry : CachedStaticAsset := { fsize, mtimeMs, etag, plain := WireVariants.build st.mime fbytes etag cacheCtrl varyHdrs, gzip? }
  Prim.atomicModify ac fun m => ((if m.contains st.relPath || m.size < 64 then m.insert st.relPath entry else m), ())
  return entry

@[noinline] private def serveStaticAsset (staticDirFd : Prim.StaticDir) (assetCache? : Option (Prim.StateBox (Std.HashMap String CachedStaticAsset)))
    (req : ParsedReqHead) (st : StaticTarget) (devMode : Bool) : IO ByteArray := do
  let missingResp : ByteArray :=
    if st.isBuildId then formatHttpResponse 200 st.mime (if st.relPath == "__dev_status" then "{\"id\":\"0\",\"status\":\"ok\"}".toUTF8 else "0".toUTF8) st.isHead req.keepAlive true
    else if st.relPath == "favicon.ico" then formatNoContentResponse req.keepAlive (some "public, max-age=86400")
    else formatTextResponse 404 "not found" st.isHead req.keepAlive
  let prodCacheable := assetCache?.isSome && !devMode && !st.noStore
  if prodCacheable && st.isHashed then
    if let some ac := assetCache? then if let some hit ← Prim.atomicRead ac (·[st.relPath]?) then return hit.serve req st.isHead req.keepAlive
  let compressible := isCompressibleMime st.mime
  if prodCacheable && !st.isHashed then
    if let some ac := assetCache? then
      match ← Prim.readStaticFile staticDirFd st.relPath 1 with
      | none =>
          Prim.atomicModify ac fun m => (if m.contains st.relPath then m.erase st.relPath else m, ())
          return missingResp
      | some (fsize, mtimeMs, _) =>
          if let some hit ← Prim.atomicRead ac (·[st.relPath]?) then
            if hit.fsize == fsize && hit.mtimeMs == mtimeMs then return hit.serve req st.isHead req.keepAlive
          if st.isHead && fsize > 2 * 1024 * 1024 then
            let etag := s!"W/\"{fsize}-{mtimeMs}\""
            if req.hasIfNoneMatch && etagMatchesIfNoneMatch req.headers etag then return formatNotModifiedResponse etag req.keepAlive
            return formatHttpResponseWithLen 200 st.mime ByteArray.empty fsize true req.keepAlive false (some etag) (some "public, max-age=0, must-revalidate") (if compressible then [("Vary", "Accept-Encoding")] else [])
  if let some (fsize, mtimeMs, fbytes) ← Prim.readStaticFile staticDirFd st.relPath (if st.isHead && !prodCacheable then 1 else 0) then
    if st.noStore then return ← maybeGzipResponse 200 st.mime fbytes st.isHead req.keepAlive true req.acceptsGzip compressible none none [] fsize
    let (etag, varyHdrs, cacheCtrl) := (s!"W/\"{fsize}-{mtimeMs}\"", if compressible then [("Vary", "Accept-Encoding")] else [], if st.isHashed then "public, max-age=31536000, immutable" else "public, max-age=0, must-revalidate")
    if prodCacheable && fsize <= 2 * 1024 * 1024 then
      if let some ac := assetCache? then return (← buildAndCacheStatic ac st fsize mtimeMs fbytes compressible etag cacheCtrl varyHdrs).serve req st.isHead req.keepAlive
    if req.hasIfNoneMatch && etagMatchesIfNoneMatch req.headers etag then return formatNotModifiedResponse etag req.keepAlive
    return ← maybeGzipResponse 200 st.mime fbytes st.isHead req.keepAlive false req.acceptsGzip compressible (some etag) (some cacheCtrl) varyHdrs fsize
  else return missingResp

private def finishHeadWire {Req Ctx : Type} (req : ParsedReqHead) (wire : ByteArray) : Prim.HttpHeadAction Req Ctx := if req.keepAlive then .doneKeepAlive wire else .doneClose wire
private def closedWsBytes {α : Type} (_ : α) (rx : ByteArray) (frag : WsFragState) (_ : WsSubs) : IO (Prim.WsStepOut WsFragState) := pure { consumed := rx.size, outWire := ByteArray.empty, closeFlag := 1, fragState := frag, subOps := #[] }

def serveSimpleHttp (bindHost : String) (port : UInt16) (numWorkers : UInt32 := 1)
    (dispatchReq : ParsedReqHead → ByteArray → String → IO ByteArray) : IO UInt32 :=
  let onHead (headBytes : ByteArray) (clientIp : String) (_inline : Nat) : IO (Prim.HttpHeadAction ParsedReqHead Unit) := do
    match parseRequestHead headBytes with
    | .error (code, msg) => return .doneClose (formatErrorResponse code msg)
    | .ok req =>
        if req.contentLen == 0 then finishHeadWire req <$> dispatchReq req ByteArray.empty clientIp
        else return if req.keepAlive then .needBodyKeep req.contentLen req else .needBodyClose req.contentLen req
  Prim.serveNative bindHost port numWorkers ({} : WsFragState) onHead dispatchReq closedWsBytes (fun _ _ _ => pure ()) none

private structure HttpLoopCtx where
  (cfg : ServerConfig) (staticDirFd : Prim.StaticDir) (healthKA healthClose : ByteArray) (htmlCspHdrs : List (String × String))
private def initHttpLoopCtx (staticDir : String) (devMode : Bool) : IO HttpLoopCtx := do
  let (cfg, staticDirFd) := (← loadServerConfig devMode, ← Prim.openStaticDir staticDir)
  let mkH (ka : Bool) := formatHttpResponse 200 "application/json" "{\"ok\":true}".toUTF8 false ka false
  return { cfg, staticDirFd, healthKA := mkH true, healthClose := mkH false, htmlCspHdrs := cfg.csp?.elim [] fun p => [("Content-Security-Policy", p)] }

structure FullstackMeta where
  (title serverShortName : String) (requiredSecrets : Array String := #[]) (port : UInt16) (staticDir : String)
  (devMode : Bool := false) (numWorkers : UInt32 := 0) (blockingMethods? : Option (Array String) := none)
  (authSpec? : Option Qed.Auth.OidcAuthSpec := none) (authHookFlags : Bool × Bool := (false, false))
  (primaryDb? : Option Db.DbConfig := none)
  (wsProjectFn? : Option (RequestCtx → String → ByteArray → ByteArray → WsProjectOut) := none)

private abbrev SsrRenderFn := PrebuiltDocShell → String → String → String → (String → String → ByteArray → IO (Except String ByteArray)) → Option String → IO (Nat × HeadMeta × ByteArray)

private structure FullstackRt where
  (fm : FullstackMeta) (ssrRender : SsrRenderFn)
  (dispatchFn : RequestCtx → String → ByteArray → IO (Except ApiError ByteArray × Array SetCookie))
  (wsDispatchFn? : Option WsDispatchFn := none)
  (httpDispatchFn? : Option (RequestCtx → String → String → IO (Except ApiError (Option HttpResponse) × Array SetCookie)) := none)
  (authHookFn? : Option (RequestCtx → UInt8 → IO (Except ApiError Unit × Array SetCookie)) := none)
  (loop : HttpLoopCtx) (oidcRt? : Option Qed.Auth.Oidc.OidcRuntime) (htmlSecHdrs : List (String × String))
  (memSeenAuthUsers : Prim.StateBox (Std.HashSet String)) (hostScript rpcPrefix : String) (rpcPrefixBytes : Nat)
  (wsPath : String) (assetCache : Prim.StateBox (Std.HashMap String CachedStaticAsset)) (docShell : PrebuiltDocShell) (hasBlockingMethods : Bool)

private def apiErrWireResp (devMode : Bool) (req : ParsedReqHead) (pathOnly : String) (e : ApiError) (cs : Array SetCookie) : IO ByteArray := do
  return formatTextResponse e.httpStatus.toNat (← logAndRedactApiErr devMode s!"{req.method} {pathOnly}" e) (req.method == "HEAD") req.keepAlive (setCookieHeaders cs.toList)

@[noinline] private def handleFsAuthRoute (fs : FullstackRt) (rt : Qed.Auth.Oidc.OidcRuntime) (req : ParsedReqHead) (ctx : RequestCtx)
    (pathOnly : String) (isHead : Bool) (body : ByteArray) : IO (Option ByteArray) := do
  if ((req.method == "POST" || req.method == "GET") && pathOnly == rt.cfg.logoutPath) || (req.method == "POST" && pathOnly == "/_qed/auth/onetap") then
    if let .error (code, msg) := checkOriginAndFetchSite req fs.loop.cfg.rpcAllowedOrigins? false "auth endpoint" then return some (formatTextResponse code msg isHead req.keepAlive)
  let (hasOnCreate, hasOnSignIn) := fs.fm.authHookFlags
  let onAuthCallback? := fs.authHookFn?.map fun hookFn sub filteredClaims => ExceptT.run do
    let hookCtx : RequestCtx := ctx.withAuth (AuthToken.ofUser sub filteredClaims .session)
    let runHook (kind : UInt8) (onErr : IO Unit := pure ()) : ExceptT (Nat × String) IO (Array SetCookie) := do
      let (hRes, hCookies) ← hookFn hookCtx kind
      match hRes with | .ok () => return hCookies | .error e => onErr; throw (e.httpStatus.toNat, ← liftIO (logAndRedactApiErr fs.fm.devMode "auth hook" e))
    let c1 ← if hasOnCreate then
        match ← liftIO (claimAuthUser fs.fm.primaryDb? fs.memSeenAuthUsers sub) with
        | .error e => throw (e.httpStatus.toNat, ← liftIO (logAndRedactApiErr fs.fm.devMode "auth claim" e))
        | .ok claimed => if claimed then runHook 0 (releaseAuthUser fs.fm.primaryDb? fs.memSeenAuthUsers sub) else pure #[]
      else pure #[]
    return c1 ++ (← if hasOnSignIn then runHook 1 else pure #[])
  Qed.Auth.Oidc.handleAuthRoute execHttpCall rt req pathOnly ctx.query ctx.cookies ctx.userId ctx.claims isHead onAuthCallback? body

@[noinline] private def handleFsRpcRoute (fs : FullstackRt) (req : ParsedReqHead) (ctx : RequestCtx) (pathOnly : String) (isHead : Bool) (body : ByteArray) : IO ByteArray := do
  let isProtoCt (v : String) := let (lo, hi) := trimWsRange v 0 ((findByte v 0 59).getD v.utf8ByteSize); eqCIRange v lo hi "application/x-protobuf" 0 22
  if let .error (code, msg) := (do checkOriginAndFetchSite req fs.loop.cfg.rpcAllowedOrigins? false "RPC"; if req.dupCt || !req.contentType?.any isProtoCt then throw (415, "RPC requires Content-Type: application/x-protobuf") : Except (Nat × String) Unit) then
    return formatTextResponse code msg isHead req.keepAlive
  let (res, cookies) ← fs.dispatchFn ctx (dropPrefixBytes pathOnly fs.rpcPrefixBytes) body
  match res with
  | .ok respBytes => return if cookies.isEmpty then formatOkProtoResponse respBytes isHead req.keepAlive else formatHttpResponse 200 "application/x-protobuf" respBytes isHead req.keepAlive false (cookiesArr := cookies)
  | .error apiErr => apiErrWireResp fs.fm.devMode req pathOnly apiErr cookies

@[noinline] private def handleFsSsrRoute (fs : FullstackRt) (req : ParsedReqHead) (ctx : RequestCtx) (isHead : Bool) : IO ByteArray := do
  let ssrDispatchBytes (reqMethod url : String) (reqBody : ByteArray) : IO (Except String ByteArray) := do
    let uPath := stripQuery url
    if reqMethod == "POST" && uPath.startsWith fs.rpcPrefix then
      match (← fs.dispatchFn ctx (dropPrefixBytes uPath fs.rpcPrefixBytes) reqBody).1 with
      | .ok bs => return .ok bs | .error e => return .error (← logAndRedactApiErr fs.fm.devMode s!"SSR {uPath}" e)
    return .error s!"SSR unknown binary RPC endpoint: {url}"
  let (ssrStatus, headMeta, rawHtml) ← fs.ssrRender fs.docShell fs.fm.title fs.hostScript req.target ssrDispatchBytes ctx.userId
  let finalHtml := if !fs.fm.devMode then rawHtml else (String.fromUTF8? rawHtml).elim rawHtml fun h => (h.replace "</body>" "<script type=\"module\" src=\"/qed_dev.mjs\"></script>\n</body>").toUTF8
  let redirectHdrs := if ssrStatus ∈ [301, 302, 303, 307, 308] then (headMeta.redirect.orElse fun _ => headMeta.canonical).elim [] fun loc => if isSafeUrl loc then [("Location", sanitizeHeader loc)] else [] else []
  maybeGzipResponse ssrStatus "text/html; charset=utf-8" finalHtml isHead req.keepAlive false req.acceptsGzip true (extraHeaders := redirectHdrs ++ fs.htmlSecHdrs ++ [("Vary", "Accept-Encoding")])

private structure FsParsedReq where
  (req : ParsedReqHead) (staticTarget? : Option StaticTarget)

private def isBlockingRpcPath (methods : Array String) (pathOnly : String) (pfxBytes : Nat) : Bool :=
  let mLen := pathOnly.utf8ByteSize - pfxBytes
  methods.any fun m => m.utf8ByteSize == mLen && eqBytesRange pathOnly pfxBytes pathOnly.utf8ByteSize m 0 mLen

@[noinline] private def dispatchFsAppReq (fs : FullstackRt) (req : ParsedReqHead) (body : ByteArray) (clientIp : String) (staticTarget? : Option StaticTarget) : IO ByteArray := do
  let pathOnly := req.pathOnly
  let isHead := req.method == "HEAD"; let serveStatic (st : StaticTarget) := serveStaticAsset fs.loop.staticDirFd (some fs.assetCache) req st fs.fm.devMode
  if req.method == "GET" && pathOnly == "/_qed/health" then return if req.keepAlive then fs.loop.healthKA else fs.loop.healthClose
  if let some st := staticTarget? then
    if st.isHashed || fs.httpDispatchFn?.isNone then return ← serveStatic st
  let isRpc := req.method == "POST" && pathOnly.startsWith fs.rpcPrefix
  let ctx ← buildRequestCtxReq fs.loop.cfg req clientIp body fs.oidcRt? (decodeTextBody := !isRpc)
  if pathOnly.startsWith "/_qed/auth/" then if let some rt := fs.oidcRt? then if let some r ← handleFsAuthRoute fs rt req ctx pathOnly isHead body then return r
  if isRpc then return ← handleFsRpcRoute fs req ctx pathOnly isHead body
  if !pathOnly.startsWith "/_qed/" then if let some httpDispatchFn := fs.httpDispatchFn? then
    let (hRes, cookies) ← httpDispatchFn ctx (if isHead then "GET" else req.method) pathOnly
    match hRes with
    | .error apiErr => return ← apiErrWireResp fs.fm.devMode req pathOnly apiErr cookies
    | .ok (some resp) =>
        let extraHdrs := if startsWithCI resp.contentType "text/html" && !resp.headers.any (fun (k, _) => eqCI k "content-security-policy") then resp.headers ++ fs.htmlSecHdrs else resp.headers
        return ← maybeGzipResponse resp.status resp.contentType resp.body isHead req.keepAlive false req.acceptsGzip
          (!startsWithCI resp.contentType "text/event-stream" && isCompressibleMime resp.contentType) (extraHeaders := extraHdrs)
          (cookiesArr := cookies) (cookiesList := resp.cookies)
    | .ok none => pure ()
  if let some st := staticTarget? then return ← serveStatic st
  if (req.method == "GET" || isHead) && !pathOnly.startsWith "/_qed/" then return ← handleFsSsrRoute fs req ctx isHead
  return formatTextResponse 404 "not found" isHead req.keepAlive

@[noinline] private def handleFsParsedHead (fs : FullstackRt) (req : ParsedReqHead) (clientIp : String) (inline : Nat) : IO (Prim.HttpHeadAction FsParsedReq RequestCtx) := do
  let pathOnly := req.pathOnly
  if fs.wsDispatchFn?.isSome && req.method == "GET" && pathOnly == fs.wsPath && req.upgrade?.any (eqCI · "websocket") then
    if !req.isHttp11 || (req.conn?.map (containsCI · "upgrade") != some true) || req.wsVer? != some "13" then return .doneClose (formatErrorResponse 400 "invalid WebSocket upgrade headers")
    let some acceptB64 := req.wsKey?.bind wsComputeAccept | return .doneClose (formatErrorResponse 400 "invalid Sec-WebSocket-Key")
    match checkOriginAndFetchSite req fs.loop.cfg.wsAllowedOrigins? true "WebSocket upgrade" with
    | .error (code, msg) => return .doneClose (formatErrorResponse code msg)
    | .ok () =>
        if inline != 0 && fs.oidcRt?.isSome && req.auth?.isSome then return .deferHead
        return .wsUpgrade (formatWsUpgradeResponse acceptB64) { ← buildRequestCtxReq fs.loop.cfg req clientIp ByteArray.empty fs.oidcRt? with connId := "ws-" ++ (← Prim.randomHex 12) }
  let isGetOrHead := req.method == "GET" || req.method == "HEAD"
  let staticTarget? := if isGetOrHead then classifyStaticPathWith req.method pathOnly fs.fm.devMode else none
  let fpr : FsParsedReq := { req, staticTarget? }
  if inline != 0 then
    let deferBody : Prim.HttpHeadAction FsParsedReq RequestCtx := if req.keepAlive then .deferBodyKeep req.contentLen fpr else .deferBodyClose req.contentLen fpr
    if let some st := staticTarget? then
      if !fs.fm.devMode && !st.noStore && st.isHashed then
        if let some hit ← Prim.atomicRead fs.assetCache (·[st.relPath]?) then return finishHeadWire req (hit.serve req st.isHead req.keepAlive)
      return deferBody
    let oidcMayBlock := fs.oidcRt?.isSome && (pathOnly.startsWith "/_qed/auth/" || (req.auth?.any fun a => (extractBearer a).any hasExactlyTwoDots))
    if oidcMayBlock || (fs.httpDispatchFn?.isSome && !pathOnly.startsWith "/_qed/") then return deferBody
    if fs.hasBlockingMethods then
      if req.method == "POST" && pathOnly.startsWith fs.rpcPrefix then
        if fs.fm.blockingMethods?.map (isBlockingRpcPath · pathOnly fs.rpcPrefixBytes) |>.getD true then return deferBody
      else if isGetOrHead && !pathOnly.startsWith "/_qed/" then return deferBody
  if req.contentLen == 0 then return finishHeadWire req (← dispatchFsAppReq fs req ByteArray.empty clientIp staticTarget?)
  else return if req.keepAlive then .needBodyKeep req.contentLen fpr else .needBodyClose req.contentLen fpr

@[noinline] private def runFullstackCore (styleCss : String) (stylesheets : List String) (ssrRender : SsrRenderFn) (fm : FullstackMeta)
    (dispatchFn : RequestCtx → String → ByteArray → IO (Except ApiError ByteArray × Array SetCookie)) (wsDispatchFn? : Option WsDispatchFn := none)
    (httpDispatchFn? : Option (RequestCtx → String → String → IO (Except ApiError (Option HttpResponse) × Array SetCookie)) := none)
    (jobs : Array IoJob := #[]) (authHookFn? : Option (RequestCtx → UInt8 → IO (Except ApiError Unit × Array SetCookie)) := none) : IO UInt32 := do
  let activeEnv? := (← Prim.getEnv "QED_DEPLOY_ENV").bind fun s => Qed.Cloud.DeployEnv.parse? (trimWs s)
  let reqSecrets := match fm.authSpec? with
    | some spec => if spec.isManaged && !fm.devMode && activeEnv? != some .dev && activeEnv? != some .preview then
        spec.clientSecretEnv?.elim fm.requiredSecrets fun sec => if fm.requiredSecrets.contains sec then fm.requiredSecrets else fm.requiredSecrets.push sec
      else fm.requiredSecrets
    | none => fm.requiredSecrets
  if !(← verifyRequiredSecrets reqSecrets) then return 1
  if fm.authHookFlags.1 then if let some dbCfg := fm.primaryDb? then
    if let .error e ← ensureAuthUsersTable dbCfg then IO.eprintln s!"✗ failed to initialize `_qed_auth_users` table: {e.message}"; return 1
  let loop ← initHttpLoopCtx fm.staticDir fm.devMode
  let oidcRt? ← fm.authSpec?.bindM fun spec => Qed.Auth.Oidc.initOidcRuntime spec loop.cfg.authSecrets fm.devMode
  let htmlSecHdrs : List (String × String) :=
    if oidcRt?.any (·.cfg.googleOneTapEnabled) && loop.cfg.csp? == some defaultCsp then
      [("Content-Security-Policy", "default-src 'self'; script-src 'self' https://accounts.google.com/gsi/client; style-src 'self' 'unsafe-inline' https://accounts.google.com/gsi/style; frame-src 'self' https://accounts.google.com/gsi/; connect-src 'self' https://accounts.google.com/gsi/; object-src 'none'; base-uri 'self'; frame-ancestors 'none'"),
       ("Cross-Origin-Opener-Policy", "same-origin-allow-popups")]
    else loop.htmlCspHdrs
  let hostScript ← if fm.devMode then pure "/qed_host.mjs" else do
    let h? := (← Prim.readStaticFile loop.staticDirFd "qed_manifest.json" 0).bind fun (_, _, bytes) =>
      (String.fromUTF8? bytes).bind fun raw => (Json.parse raw).toOption.bind fun j => (j.strAt? "host").filter isSafeUrl
    pure (h?.getD "/qed_host.mjs")
  let rpcPrefix := "/_qed/rpc/" ++ fm.serverShortName ++ "/"
  let fs : FullstackRt := {
    fm, ssrRender, dispatchFn, wsDispatchFn?, httpDispatchFn?, authHookFn?, loop, oidcRt?, htmlSecHdrs,
    memSeenAuthUsers := ← Prim.mkStateBox (∅ : Std.HashSet String), hostScript, rpcPrefix, rpcPrefixBytes := rpcPrefix.utf8ByteSize,
    wsPath := "/_qed/ws/" ++ fm.serverShortName, assetCache := ← Prim.mkStateBox (∅ : Std.HashMap String CachedStaticAsset),
    docShell := mkPrebuiltDocShell fm.title hostScript styleCss stylesheets,
    hasBlockingMethods := fm.blockingMethods?.map (!·.isEmpty) |>.getD true }
  let onHead (headBytes : ByteArray) (clientIp : String) (inline : Nat) : IO (Prim.HttpHeadAction FsParsedReq RequestCtx) := do
    match parseRequestHead headBytes with
    | .error (code, msg) => return .doneClose (formatErrorResponse code msg)
    | .ok req =>
        if req.method == "GET" && req.pathOnly == "/_qed/health" && req.contentLen == 0 then
          return finishHeadWire req (if req.keepAlive then loop.healthKA else loop.healthClose)
        handleFsParsedHead fs req clientIp inline
  let dispatchAppReq (fpr : FsParsedReq) (body : ByteArray) (clientIp : String) : IO ByteArray :=
    dispatchFsAppReq fs fpr.req body clientIp fpr.staticTarget?
  let onWsBytes := wsDispatchFn?.elim closedWsBytes fun fn ctx rx frag subs => stepWsRxLoop fn fm.devMode ctx rx 0 frag subs ByteArray.empty #[]
  let onWsLeave (ctx : RequestCtx) (ch : String) (params : ByteArray) : IO Unit := do if let some fn := wsDispatchFn? then discard <| fn ctx 3 ch params ByteArray.empty
  let _ ← if jobs.isEmpty then pure #[] else spawnServerJobs jobs
  Prim.serveNative loop.cfg.bindHost fm.port fm.numWorkers ({} : WsFragState) onHead dispatchAppReq onWsBytes onWsLeave fm.wsProjectFn?

private def runFullstackApp {Model Msg : Type} (app : Qed.App Model Msg) (fm : FullstackMeta)
    (dispatchFn : RequestCtx → String → ByteArray → IO (Except ApiError ByteArray × Array SetCookie)) (wsDispatchFn? : Option WsDispatchFn := none)
    (httpDispatchFn? : Option (RequestCtx → String → String → IO (Except ApiError (Option HttpResponse) × Array SetCookie)) := none)
    (jobs : Array IoJob := #[]) (authHookFn? : Option (RequestCtx → UInt8 → IO (Except ApiError Unit × Array SetCookie)) := none) : IO UInt32 :=
  runFullstackCore (renderStyleSheet app.styles) app.stylesheets
    (fun sh t s p d u => app.ssrRenderNativeWithStatus sh t s p d (sessionUser := u)) fm dispatchFn wsDispatchFn? httpDispatchFn? jobs authHookFn?

private abbrev SrvHandlerM (σ : Type) (F : (Type → Type) → Type) := {m : Type → Type} → [Monad m] → [MonadServer m] → [MonadAtomic σ m] → F m

@[noinline, nospecialize] private def runStatefulCore {σ : Type} (styleCss : String) (stylesheets : List String) (ssrRender : SsrRenderFn)
    (fm : FullstackMeta) (initState : σ)
    (dispatchM : SrvHandlerM σ fun m => RequestCtx → String → ByteArray → m (Except ApiError ByteArray))
    (wsDispatchM? : Option (SrvHandlerM σ fun m => RequestCtx → UInt8 → String → ByteArray → ByteArray → m (Except ApiError ByteArray)) := none)
    (httpDispatchM? : Option (SrvHandlerM σ fun m => RequestCtx → String → String → m (Except ApiError (Option HttpResponse))) := none)
    (jobs : Array (ServerJob σ) := #[]) (authHookM? : Option (SrvHandlerM σ fun m => RequestCtx → UInt8 → m (Except ApiError Unit)) := none) : IO UInt32 := do
  let (box, gcpCache, dbCache) := (← Prim.mkStateBox initState, ← Prim.mkStateBox (#[] : Array GcpTokenCacheEntry), ← mkDbResolveCache fm.primaryDb?)
  let srvEnv : NativeSrvEnv := { gcpCache? := some gcpCache, dbCache? := some dbCache, ssrfGuard := !fm.devMode }
  let (wsSrvInst, atomicInst) := (mkNativeServerInstCore srvEnv .none, withStateBox box)
  let withCookies {α : Type} (f : MonadServer IO → IO α) : IO (α × Array SetCookie) := do
    let cRef ← IO.mkRef (#[] : Array SetCookie)
    return (← f (mkNativeServerInstCore srvEnv (.cookies cRef)), ← cRef.get)
  runFullstackCore styleCss stylesheets ssrRender fm
    (fun ctx mName reqBytes => withCookies fun srv => @dispatchM IO _ srv atomicInst ctx mName reqBytes)
    (wsDispatchM?.map fun wsM ctx kind ch params payload => @wsM IO _ wsSrvInst atomicInst ctx kind ch params payload)
    (httpDispatchM?.map fun httpM ctx method path => do
      let sinkRef ← IO.mkRef ((#[] : Array SetCookie), (#[] : Array SseEvent))
      let res ← @httpM IO _ (mkNativeServerInstCore srvEnv (.http sinkRef)) atomicInst ctx method path
      let (cookies, sseEvs) ← sinkRef.get
      return (match res with | .ok (some resp) => .ok (some (if !sseEvs.isEmpty && startsWithCI resp.contentType "text/event-stream" then { resp with body := SseEvent.formatStreamArray sseEvs } else resp)) | other => other, cookies))
    (jobs.map (·.toIoJob wsSrvInst atomicInst))
    (authHookM?.map fun hookM ctx kind => withCookies fun srv => @hookM IO _ srv atomicInst ctx kind)

@[noinline, nospecialize] def runStatefulFullstack {σ Model Msg : Type} (app : Qed.App Model Msg) (fm : FullstackMeta) (initState : σ)
    (dispatchM : SrvHandlerM σ fun m => RequestCtx → String → ByteArray → m (Except ApiError ByteArray))
    (wsDispatchM? : Option (SrvHandlerM σ fun m => RequestCtx → UInt8 → String → ByteArray → ByteArray → m (Except ApiError ByteArray)) := none)
    (httpDispatchM? : Option (SrvHandlerM σ fun m => RequestCtx → String → String → m (Except ApiError (Option HttpResponse))) := none)
    (jobs : Array (ServerJob σ) := #[]) (authHookM? : Option (SrvHandlerM σ fun m => RequestCtx → UInt8 → m (Except ApiError Unit)) := none) : IO UInt32 :=
  runStatefulCore (renderStyleSheet app.styles) app.stylesheets
    (fun sh t s p d u => app.ssrRenderNativeWithStatus sh t s p d (sessionUser := u)) fm initState dispatchM wsDispatchM? httpDispatchM? jobs authHookM?

@[noinline, nospecialize] def runStatefulServer {σ : Type} (fm : FullstackMeta) (initState : σ)
    (dispatchM : SrvHandlerM σ fun m => RequestCtx → String → ByteArray → m (Except ApiError ByteArray))
    (wsDispatchM? : Option (SrvHandlerM σ fun m => RequestCtx → UInt8 → String → ByteArray → ByteArray → m (Except ApiError ByteArray)) := none)
    (httpDispatchM? : Option (SrvHandlerM σ fun m => RequestCtx → String → String → m (Except ApiError (Option HttpResponse))) := none)
    (jobs : Array (ServerJob σ) := #[]) (authHookM? : Option (SrvHandlerM σ fun m => RequestCtx → UInt8 → m (Except ApiError Unit)) := none) : IO UInt32 :=
  runStatefulCore "" [] (fun _ _ _ _ _ _ => pure (404, {}, "not found".toUTF8)) fm initState dispatchM wsDispatchM? httpDispatchM? jobs authHookM?

private def drainWorkOnce (job : IoJob) : Nat → IO (Except ApiError Unit)
  | 0 => pure (.ok ())
  | fuel + 1 => do
      match ← job.runWorkOnce with
      | .ok true => drainWorkOnce job fuel
      | .ok false => pure (.ok ())
      | .error e => pure (.error e)

@[noinline, nospecialize] def runServerJobsOnly {σ : Type} (srvName : String) (primaryDb? : Option Db.DbConfig)
    (initState : σ) (jobs : Array (ServerJob σ)) (args : List String) : IO UInt32 := do
  let devMode := args.contains "--dev"
  let once := args.contains "--once"
  let (box, gcpCache, dbCache) := (← Prim.mkStateBox initState, ← Prim.mkStateBox (#[] : Array GcpTokenCacheEntry), ← mkDbResolveCache primaryDb?)
  let (srvInst, atomicInst) := (mkNativeServerInstCore { gcpCache? := some gcpCache, dbCache? := some dbCache, ssrfGuard := !devMode } .none, withStateBox box)
  let ioJobs := jobs.map (·.toIoJob srvInst atomicInst)
  if once then
    let mut exitCode : UInt32 := 0
    for j in ioJobs do
      match ← drainWorkOnce j 10000 with
      | .ok () => pure ()
      | .error e => IO.eprintln s!"[{srvName}:{j.name}] error: {e.message}"; exitCode := 1
    return exitCode
  let tasks ← spawnServerJobs ioJobs
  for t in tasks do discard <| IO.wait t
  return 0

def parseServerCliArgs (args : List String) : IO (String × UInt16 × Bool × UInt32) := do
  let portStr ← match args[1]? with | some p => pure p | none => (·.getD "8000") <$> Prim.getEnv "PORT"
  return (args[0]?.getD "dist", (portStr.toNat?.getD 8000).toUInt16, args.contains "--dev", (((← Prim.getEnv "QED_WORKERS").bind String.toNat?).getD 0).toUInt32)
def runStandaloneApp {Model Msg : Type} (app : Qed.App Model Msg) (title : String) (args : List String) : IO UInt32 := do
  let (staticDir, port, devMode, numWorkers) ← parseServerCliArgs args
  runFullstackApp app { title, serverShortName := "_app", port, staticDir, devMode, numWorkers, blockingMethods? := some #[] } (fun _ _ _ => pure (.error (ApiError.notFound "no RPC server configured"), #[]))
def runStaticDir (staticDir : String) (port : UInt16) (devMode : Bool := false) : IO UInt32 := do
  let loop ← initHttpLoopCtx staticDir devMode
  let assetCache? ← if devMode then pure none else some <$> Prim.mkStateBox (∅ : Std.HashMap String CachedStaticAsset)
  serveSimpleHttp loop.cfg.bindHost port 1 fun req _ _ => do
    let isHead := req.method == "HEAD"
    if req.method == "GET" && req.pathOnly == "/_qed/health" then return if req.keepAlive then loop.healthKA else loop.healthClose
    if req.method != "GET" && !isHead then return formatTextResponse 405 "method not allowed" isHead req.keepAlive
    if let some st := classifyStaticPathWith req.method req.pathOnly devMode then return ← serveStaticAsset loop.staticDirFd assetCache? req st devMode
    match ← Prim.readStaticFile loop.staticDirFd "index.html" (if isHead then 1 else 0) with
    | some (fsize, _, bytes) => maybeGzipResponse 200 "text/html; charset=utf-8" bytes isHead req.keepAlive true req.acceptsGzip true (extraHeaders := loop.htmlCspHdrs ++ [("Vary", "Accept-Encoding")]) (contentLen := fsize)
    | none => return formatTextResponse 404 "not found" isHead req.keepAlive

end Qed.Server.Native
