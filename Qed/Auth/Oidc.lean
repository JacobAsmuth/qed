module
prelude
public import Qed.Prelude
public import Qed.Auth.Core
public import Qed.Server.Core
public import Qed.Server.Net
public import Qed.Server.Http
public import Qed.Server.Prim
import Init.Data.BitVec.Lemmas
import Init.Data.UInt.Lemmas

public section

namespace Qed.Auth.Oidc
open Qed.Auth Qed.Server Qed.Server.Net Qed.Server.Http

/-! ## Native OIDC / JWKS Verifier & Auth Code + PKCE (`S256`) BFF Runtime -/

abbrev HttpExecFn := String → String → Array (String × String) → ByteArray → Bool → IO (Except String (Nat × ByteArray × Array (String × String)))

structure OidcDiscovery where (issuer authorizationEndpoint tokenEndpoint jwksUri : String) (fetchedAtSec : Nat) deriving Inhabited
structure OidcCacheState where (discovery? : Option OidcDiscovery := none) (jwks : Array JwkKey := #[]) (jwksFetchedAt lastMissRefresh : Nat := 0) deriving Inhabited
structure PreparedAuthSecrets where (rawKeys tx1Keys ot1Keys : Array ByteArray := #[]) deriving Inhabited
def PreparedAuthSecrets.isEmpty (p : PreparedAuthSecrets) : Bool := p.rawKeys.isEmpty
def prepareAuthSecrets (secrets : List String) : IO PreparedAuthSecrets := do
  if secrets.isEmpty then return {}
  let rawKeys := secrets.toArray.map String.toUTF8
  return { rawKeys, tx1Keys := ← rawKeys.mapM (Prim.hmacSha256 · "qed-tx-subkey-v1".toUTF8), ot1Keys := ← rawKeys.mapM (Prim.hmacSha256 · "qed-ot-subkey-v1".toUTF8) }

structure ResolvedOidcConfig where
  (name issuer audience clientId : String) (clientSecret? : Option String := none) (sessionSecrets : List String := []) (preparedSecrets : PreparedAuthSecrets := {})
  (sessionTtlSec : Nat := 86400) (loginPath : String := "/_qed/auth/login") (callbackPath : String := "/_qed/auth/callback")
  (logoutPath : String := "/_qed/auth/logout") (mePath : String := "/_qed/auth/me") (claimNames : List String := [])
  (publicOrigin? : Option String := none) (devMode : Bool := false)
deriving Inhabited

def normalizePublicOrigin? (raw : String) : Option String :=
  let cs := (((Qed.Str.toChars raw).dropWhile Qed.isWs).reverse.dropWhile fun c => Qed.isWs c || c == '/').reverse
  let rest? :=
    if cs.take 8 == Qed.Str.toChars "https://" then some (cs.drop 8)
    else if cs.take 7 == Qed.Str.toChars "http://" then some (cs.drop 7)
    else none
  match rest? with
  | none => none
  | some auth =>
      if auth.isEmpty || auth.length > 255 then none
      else if auth.any fun c => c.toNat ≤ 0x20 || c.toNat == 0x7F || c == '/' || c == '?' || c == '#' || c == '@' || c == '\\' then none
      else some (Qed.Str.ofListFast cs)

theorem normalizePublicOrigin_smoke :
    normalizePublicOrigin? " https://app.example.com/ " = some "https://app.example.com" ∧
    normalizePublicOrigin? "http://127.0.0.1:8085" = some "http://127.0.0.1:8085" ∧
    normalizePublicOrigin? "https://app.example.com/path" = none ∧
    normalizePublicOrigin? "https://evil@app.example.com" = none ∧
    normalizePublicOrigin? "javascript:alert(1)" = none ∧
    normalizePublicOrigin? "" = none := by decide

def ResolvedOidcConfig.googleOneTapEnabled (cfg : ResolvedOidcConfig) : Bool := cfg.issuer == "https://accounts.google.com" && !cfg.clientId.isEmpty
private def isLoopbackHttpUrl (u : String) : Bool :=
  ["http://127.0.0.1", "http://localhost"].any fun p => u == p || u.startsWith (p ++ ":") || u.startsWith (p ++ "/")
private def ResolvedOidcConfig.ssrfGuard (cfg : ResolvedOidcConfig) : Bool := !(cfg.devMode && isLoopbackHttpUrl cfg.issuer)
structure OidcRuntime where (cfg : ResolvedOidcConfig) (cache : Prim.StateBox OidcCacheState)

abbrev nowSec : IO Nat := Prim.nowSec
def loadNonEmptyEnv (envName : String) : IO (Option String) := do return (← Prim.getEnv envName).bind fun v => let t := trimWs v; if t.isEmpty then none else some t
def resolveEnvWithDefault (envName : String) (default? : Option String) : IO (Option String) := do return (← loadNonEmptyEnv envName).orElse fun _ => default?

def initOidcRuntime (spec : OidcAuthSpec) (baseSecrets : List String) (devMode : Bool) (publicOrigin? : Option String := none) : IO (Option OidcRuntime) := do
  let some rawIss ← resolveEnvWithDefault spec.issuerEnv spec.issuerDefault? | return none
  let issuer := stripTrailingSlashes (trimWs rawIss); if issuer.isEmpty then return none
  let audience := (← resolveEnvWithDefault spec.audienceEnv spec.audienceDefault?).getD spec.name
  let clientId := ((← spec.clientIdEnv?.bindM (resolveEnvWithDefault · spec.clientIdDefault?)).orElse fun _ => spec.clientIdDefault?).getD audience
  let clientSecret? ← spec.clientSecretEnv?.bindM (resolveEnvWithDefault · none)
  let publicOrigin? := publicOrigin?.bind normalizePublicOrigin?
  let sessionSecrets ← if !baseSecrets.isEmpty then pure baseSecrets else if devMode then pure [← Prim.randomHex 32] else pure []
  return some {
    cfg := { name := spec.name, issuer, audience, clientId, clientSecret?, sessionSecrets, preparedSecrets := ← prepareAuthSecrets sessionSecrets,
             sessionTtlSec := if spec.sessionTtlSec == 0 then 86400 else spec.sessionTtlSec, loginPath := spec.loginPath, callbackPath := spec.callbackPath,
             logoutPath := spec.logoutPath, mePath := spec.mePath, claimNames := spec.claims.map (·.name), publicOrigin?, devMode },
    cache := ← Prim.mkStateBox ({} : OidcCacheState) }

def verifyJwkSignature (key : JwkKey) (signingInput : String) (sig : ByteArray) : IO Bool :=
  match key with | .rsa _ n e => Prim.rsaJwkVerify n e signingInput.toUTF8 sig | .ecP256 _ x y => Prim.ecP256JwkVerify x y signingInput.toUTF8 sig
private def verifyParsedJwtWithKeys (cfg : OidcValidationCfg) (keys : Array JwkKey) (parsed : CompactJwt) (now : Nat) : IO (Except String (VerifiedClaims cfg now)) := do
  let some key := findMatchingJwk keys parsed.header.alg parsed.header.kid? | return .error "jwt: no matching signing key in JWKS"
  if !(← verifyJwkSignature key parsed.signingInput parsed.signature) then return .error "jwt: invalid cryptographic signature"
  return (parseJwtClaims parsed.payloadJson).bind (validateJwtClaims cfg now parsed.header.alg)
def verifyJwtWithKeys (cfg : OidcValidationCfg) (keys : Array JwkKey) (token : String) (now : Nat) : IO (Except String (VerifiedClaims cfg now)) :=
  match parseCompactJwt token with | .error e => pure (.error e) | .ok p => verifyParsedJwtWithKeys cfg keys p now

structure HttpJsonOpts where
  (headers : Array (String × String) := #[("Accept", "application/json")]) (body : ByteArray := ByteArray.empty) (ssrfGuard : Bool := true)
  (okStatus : Nat → Bool := fun st => 200 ≤ st && st < 300) (allowEmptyBody : Bool := false) (requireUtf8 : Bool := true)
  (fmtTransportErr : String → String → String := fun url e => s!"HTTP error calling `{url}`: {e}")
  (fmtStatusErr : String → Nat → String → String := fun url st raw => s!"`{url}` returned HTTP {st}{if raw.isEmpty then "" else s!": {raw}"}")
  (fmtJsonErr : String → Nat → String → String := fun url _ e => s!"invalid JSON from `{url}`: {e}")
  (fmtNonUtf8Err : String → String := fun url => s!"`{url}` returned non-UTF-8 body")

def execJsonHttpStatusWith (httpExec : HttpExecFn) (method url : String) (opts : HttpJsonOpts := {}) : IO (Except String (Nat × Json)) := do
  match ← httpExec method url opts.headers opts.body opts.ssrfGuard with
  | .error e => return .error (opts.fmtTransportErr url e)
  | .ok (status, respBody, _) =>
      let raw ← match String.fromUTF8? respBody with | some s => pure s | none => if opts.requireUtf8 then return .error (opts.fmtNonUtf8Err url) else pure ""
      if !opts.okStatus status then return .error (opts.fmtStatusErr url status raw)
      let trimmed := trimWs raw; if opts.allowEmptyBody && trimmed.isEmpty then return .ok (status, .obj [])
      return (Json.parse trimmed).map (status, ·) |>.mapError (opts.fmtJsonErr url status)

def execJsonHttp (httpExec : HttpExecFn) (method url : String) (headers : Array (String × String) := #[("Accept", "application/json")])
    (body : ByteArray := ByteArray.empty) (ssrfGuard : Bool := true) (label : String := s!"oidc endpoint `{url}`") : IO (Except String Json) :=
  (·.map Prod.snd) <$> execJsonHttpStatusWith httpExec method url {
    headers, body, ssrfGuard, fmtTransportErr := fun _ e => s!"HTTP error calling {label}: {e}",
    fmtStatusErr := fun _ st raw => s!"{label} returned HTTP {st}{if raw.isEmpty then "" else s!": {if raw.utf8ByteSize <= 400 then raw else (raw.take 400).toString}"}",
    fmtJsonErr := fun _ _ e => s!"invalid JSON from {label}: {e}", fmtNonUtf8Err := fun _ => s!"{label} returned non-UTF-8 body" }

private def cachedTtl {α : Type} (rt : OidcRuntime) (force : Bool) (readHit : OidcCacheState → Option (α × Nat)) (fetch : Nat → IO (Except String α)) (store : α → Nat → OidcCacheState → OidcCacheState) : IO (Except String α) := do
  let now ← nowSec
  if !force then if let some (v, ts) ← Prim.atomicRead rt.cache readHit then if now < ts + 300 then return .ok v
  match ← fetch now with | .error e => return .error e | .ok v => Prim.atomicModify rt.cache fun st => (store v now st, ()); return .ok v

private def isAllowedOidcEndpointUrl (devMode : Bool) (u : String) : Bool :=
  !u.isEmpty && !hasCtlOrCrlf u false && !u.contains ' ' &&
    (u.startsWith "https://" || (devMode && isLoopbackHttpUrl u))

def isAllowedOidcIssuerUrl (devMode : Bool) (u : String) : Bool :=
  isAllowedOidcEndpointUrl devMode u && !u.contains '?' && !u.contains '#' && !u.contains '\\' && !u.contains '@'

def fetchDiscovery (httpExec : HttpExecFn) (rt : OidcRuntime) (force : Bool := false) : IO (Except String OidcDiscovery) :=
  cachedTtl rt force (fun st => st.discovery?.map fun c => (c, c.fetchedAtSec)) (fun now => do
    let issBase := stripTrailingSlashes rt.cfg.issuer
    match ← execJsonHttp httpExec "GET" (issBase ++ "/.well-known/openid-configuration") (ssrfGuard := rt.cfg.ssrfGuard) with
    | .error e => return .error e
    | .ok j =>
        let some rawIss := j.strAt? "issuer" | return .error "oidc discovery missing `issuer`"
        let iss := stripTrailingSlashes (trimWs rawIss)
        if iss != issBase then return .error s!"oidc discovery issuer mismatch: expected `{rt.cfg.issuer}`, got `{trimWs rawIss}`"
        let some jwksUri := j.strAt? "jwks_uri" | return .error "oidc discovery missing `jwks_uri`"
        let authEp := j.strAtD "authorization_endpoint" (issBase ++ "/authorize")
        let tokEp := j.strAtD "token_endpoint" (issBase ++ "/token")
        if !isAllowedOidcEndpointUrl rt.cfg.devMode jwksUri || !isAllowedOidcEndpointUrl rt.cfg.devMode authEp || !isAllowedOidcEndpointUrl rt.cfg.devMode tokEp then
          return .error "oidc discovery endpoint URL has disallowed scheme or control characters"
        return .ok { issuer := iss, jwksUri, fetchedAtSec := now, authorizationEndpoint := authEp, tokenEndpoint := tokEp })
    (fun disc _ st => { st with discovery? := some disc })

def fetchJwks (httpExec : HttpExecFn) (rt : OidcRuntime) (force : Bool := false) : IO (Except String (Array JwkKey)) :=
  cachedTtl rt force (fun st => if st.jwks.isEmpty then none else some (st.jwks, st.jwksFetchedAt)) (fun _ => do
    match ← fetchDiscovery httpExec rt force with
    | .error e => return .error e
    | .ok disc => match ← execJsonHttp httpExec "GET" disc.jwksUri (ssrfGuard := rt.cfg.ssrfGuard) with
        | .error e => return .error e | .ok j => let keys := parseJwks j; return if keys.isEmpty then .error "oidc JWKS contained no supported RS256/ES256 signing keys" else .ok keys)
    (fun keys now st => { st with jwks := keys, jwksFetchedAt := now, lastMissRefresh := if force then now else st.lastMissRefresh })

private def verifyOidcJwtWith (httpExec : HttpExecFn) (rt : OidcRuntime) (vcfg : OidcValidationCfg) (token : String) : IO (Except (Bool × String) JwtClaims) := do
  let parsed ← match parseCompactJwt token with | .ok p => pure p | .error e => return .error (false, e)
  let keys0 ← match ← fetchJwks httpExec rt false with | .ok k => pure k | .error e => return .error (true, e)
  let now ← nowSec
  let keys ← match findMatchingJwk keys0 parsed.header.alg parsed.header.kid? with
    | some _ => pure keys0
    | none =>
        let shouldRefresh ← Prim.atomicModify rt.cache fun st =>
          if now >= st.lastMissRefresh + 10 then ({ st with lastMissRefresh := now }, true) else (st, false)
        if shouldRefresh then
          match ← fetchJwks httpExec rt true with | .ok k => pure k | .error e => return .error (true, e)
        else pure keys0
  match ← verifyParsedJwtWithKeys vcfg keys parsed now with
  | .ok vc => return .ok vc.claims
  | .error e => return .error (false, e)

def verifyOidcJwt (httpExec : HttpExecFn) (rt : OidcRuntime) (token : String) (expectedNonce? : Option String := none) (maxIatAgeSec : Nat := 3600) : IO (Except String JwtClaims) :=
  (·.mapError Prod.snd) <$> verifyOidcJwtWith httpExec rt { issuer := rt.cfg.issuer, audience := rt.cfg.audience, clockSkewSec := 60, expectedNonce?, clientId? := some rt.cfg.clientId, maxIatAgeSec } token

abbrev SystemOidcCache := Prim.StateBox (Array (String × OidcRuntime))

def mkSystemOidcCache : IO SystemOidcCache := Prim.mkStateBox #[]

private def getOrCreateSystemOidcRt (cache : SystemOidcCache) (issuer : String) (devMode : Bool) : IO OidcRuntime := do
  if let some (_, rt) ← Prim.atomicRead cache (·.find? fun (k, _) => k == issuer) then return rt
  let fresh : OidcRuntime := {
    cfg := { name := "system", issuer, audience := "", clientId := "", devMode },
    cache := ← Prim.mkStateBox ({} : OidcCacheState) }
  Prim.atomicModify cache fun arr =>
    match arr.find? fun (k, _) => k == issuer with
    | some (_, existing) => (arr, existing)
    | none => if arr.size < 64 then (arr.push (issuer, fresh), fresh) else (arr, fresh)

def verifySystemOidcJwt (httpExec : HttpExecFn) (cache? : Option SystemOidcCache) (devMode : Bool) (issuer audience token : String) : IO (Except ApiError OidcTokenClaims) := do
  let iss := trimWs issuer
  if !isAllowedOidcIssuerUrl devMode iss then
    return .error (ApiError.internal "invalid OIDC issuer URL (HTTPS required)")
  let rt ← match cache? with
    | some c => getOrCreateSystemOidcRt c iss devMode
    | none => pure { cfg := { name := "system", issuer := iss, audience := "", clientId := "", devMode }, cache := ← Prim.mkStateBox ({} : OidcCacheState) }
  let vcfg : OidcValidationCfg := { issuer := iss, audience, clockSkewSec := 60, expectedNonce? := none, clientId? := none, maxIatAgeSec := 86400, allowSingleAudAzp := true }
  match ← verifyOidcJwtWith httpExec rt vcfg token with
  | .ok jc => return .ok { iss := jc.iss, sub := jc.sub, aud := jc.aud, exp := jc.exp, email? := jc.email?, emailVerified := jc.emailVerified }
  | .error (true, _) => return .error ⟨503, "OIDC provider unavailable"⟩
  | .error (false, _) => return .error (ApiError.unauthorized "invalid OIDC token")

@[inline] private def hmacVerifyPure (key payload sigBytes : @& ByteArray) : Bool :=
  Qed.Crypto.constEqBytes (Qed.Crypto.hmacSha256Bytes key payload) sigBytes

private def anySecretVerifyBytesLoop (keys : @& Array ByteArray) (payload sigBytes : @& ByteArray) (i : Nat) : Bool :=
  if h : i < keys.size then if hmacVerifyPure keys[i] payload sigBytes then true else anySecretVerifyBytesLoop keys payload sigBytes (i + 1)
  else false
termination_by keys.size - i

def anySecretVerifyBytesPure (keys : @& Array ByteArray) (payload sigBytes : @& ByteArray) : Bool := anySecretVerifyBytesLoop keys payload sigBytes 0
def anySecretVerifyBytes (keys : Array ByteArray) (payload sigBytes : ByteArray) : IO Bool := pure (anySecretVerifyBytesPure keys payload sigBytes)
def anySecretVerify (secrets : List String) (payload sigBytes : ByteArray) : IO Bool := pure (secrets.any fun sec => hmacVerifyPure sec.toUTF8 payload sigBytes)

private def decodeHexSigLoop (s : @& String) (i hi : Nat) (hhi : hi ≤ s.utf8ByteSize) (out : ByteArray) : Option ByteArray :=
  if h : i + 1 < hi then
    let hiN := unhexByteVal (strByteAt s i (by omega)); let loN := unhexByteVal (strByteAt s (i + 1) (by omega))
    if (hiN ||| loN) < 16 then decodeHexSigLoop s (i + 2) hi hhi (out.push ((hiN <<< 4) ||| loN)) else none
  else some out
termination_by hi - i
decreasing_by omega

def decodeHexSigRange (s : @& String) (lo hi : Nat) : Option ByteArray :=
  if h : hi - lo = 64 ∧ hi ≤ s.utf8ByteSize ∧ lo ≤ hi then decodeHexSigLoop s lo hi h.2.1 (ByteArray.emptyWithCapacity 32) else none
def decodeHexSig (sigHex : String) : Option ByteArray := decodeHexSigRange sigHex 0 sigHex.utf8ByteSize

private def parseExpDigitsLoop (s : @& String) (i hi : Nat) (hhi : hi ≤ s.utf8ByteSize) (acc : Nat) : Nat :=
  if h : i < hi then
    let b := strByteAt s i (by omega)
    if 48 ≤ b && b ≤ 57 then let d := (b.toUInt32 - 48).toNat; if acc < 1844674407370955161 || (acc == 1844674407370955161 && d ≤ 5) then parseExpDigitsLoop s (i + 1) hi hhi (acc * 10 + d) else 0
    else 0
  else acc
termination_by hi - i
decreasing_by exact Nat.sub_succ_lt_self hi i h

@[inline] def checkNotExpiredRange (s : @& String) (lo hi nowSec : Nat) : Bool := if h : lo < hi ∧ hi ≤ s.utf8ByteSize then nowSec < parseExpDigitsLoop s lo hi h.2 0 else false
def checkNotExpired (expStr : String) (nowSec : Nat) : Bool := checkNotExpiredRange expStr 0 expStr.utf8ByteSize nowSec
def envelopeTagInfo : String → Option (String × String) | "tx1" => some ("qed-tx-subkey-v1", "qed-tx\x00") | "ot1" => some ("qed-ot-subkey-v1", "qed-ot\x00") | _ => none
private def envelopeSigningKeyPure (secret tag : String) : ByteArray := match envelopeTagInfo tag with | some (subkey, _) => Qed.Crypto.hmacSha256Bytes secret.toUTF8 subkey.toUTF8 | none => secret.toUTF8
private def envelopeMacInputRange (tag raw : @& String) (bodyEnd : Nat) : ByteArray :=
  let src := raw.toByteArray
  match envelopeTagInfo tag with | some (_, pfx) => src.copySlice 0 (pushStr (ByteArray.emptyWithCapacity (pfx.utf8ByteSize + bodyEnd)) pfx) pfx.utf8ByteSize bodyEnd false | none => src.extract 0 bodyEnd
private def signHmacEnvelopeWithKey (key : ByteArray) (tag : String) (expSec : Nat) (b64 : String) : IO String := do
  let body := s!"{tag}.{expSec}.{b64}"; return s!"{body}.{Proto.encodeHex (Qed.Crypto.hmacSha256Bytes key (envelopeMacInputRange tag body body.utf8ByteSize))}"
private def signHmacEnvelope (secret tag : String) (expSec : Nat) (b64 : String) : IO String := signHmacEnvelopeWithKey (envelopeSigningKeyPure secret tag) tag expSec b64

@[inline] def parseEnvelopeBounds (tag raw : @& String) (nowSec : Nat) : Option (Nat × Nat × ByteArray) :=
  let tLen := tag.utf8ByteSize; let n := raw.utf8ByteSize
  if hlen : tLen + 67 ≤ n then
    let d3 := n - 65
    if strByteAt raw d3 (by omega) == 46 && strByteAt raw tLen (by omega) == 46 && strEqBytesAt raw tag 0 then
      let d2 := scanByteUntil raw (· == 46) (tLen + 1)
      if d2 < d3 && checkNotExpiredRange raw (tLen + 1) d2 nowSec && scanByteUntil raw (· == 46) (d2 + 1) == d3 then
        match decodeHexSigRange raw (d3 + 1) n with | some sigBytes => some (d2 + 1, d3, sigBytes) | none => none
      else none
    else none
  else none

private def PreparedAuthSecrets.keysForTag (p : @& PreparedAuthSecrets) (tag : @& String) : Array ByteArray := if tag == "tx1" then p.tx1Keys else if tag == "ot1" then p.ot1Keys else p.rawKeys
@[inline] private def verifyEnvelopeWith (empty : Bool) (check : ByteArray → ByteArray → Bool) (tag raw : @& String) (nowSec : Nat) : Option String :=
  if empty then none else match parseEnvelopeBounds tag raw nowSec with | none => none | some (b64Lo, d3, sig) => if check (envelopeMacInputRange tag raw d3) sig then some (String.Pos.Raw.extract raw ⟨b64Lo⟩ ⟨d3⟩) else none
@[inline] private def verifySessionV2With (empty : Bool) (check : ByteArray → ByteArray → Bool) (token : @& String) (nowSec : Nat) : Option SessionPayloadV2 :=
  if empty then none else match parseEnvelopeBounds "v2" token nowSec with | none => none | some (b64Lo, d3, sig) => if check (token.toByteArray.extract 0 d3) sig then (Base64.decodeUrlRange token b64Lo d3).bind decodeSessionPayloadV2Bytes else none

def verifyHmacEnvelopePreparedPure (secrets : @& PreparedAuthSecrets) (tag raw : @& String) (nowSec : Nat) : Option String := let keys := secrets.keysForTag tag; verifyEnvelopeWith keys.isEmpty (anySecretVerifyBytesPure keys) tag raw nowSec
def verifyHmacEnvelopePure (secrets : List String) (tag raw : @& String) (nowSec : Nat) : Option String := verifyEnvelopeWith secrets.isEmpty (fun m sig => secrets.any fun s => hmacVerifyPure (envelopeSigningKeyPure s tag) m sig) tag raw nowSec
def verifyHmacEnvelopePrepared (secrets : PreparedAuthSecrets) (tag raw : String) (nowSec : Nat) : IO (Option String) := pure (verifyHmacEnvelopePreparedPure secrets tag raw nowSec)
def verifyHmacEnvelope (secrets : List String) (tag raw : String) (nowSec : Nat) : IO (Option String) := pure (verifyHmacEnvelopePure secrets tag raw nowSec)
def signSessionCookieV2 (secret : String) (payload : SessionPayloadV2) (ttlSec : Nat := 86400) : IO String := do signHmacEnvelope secret "v2" ((← nowSec) + ttlSec) (encodeSessionPayloadV2 payload)
def verifySessionCookieV2PreparedPure (secrets : @& PreparedAuthSecrets) (token : @& String) (nowSec : Nat) : Option SessionPayloadV2 := verifySessionV2With secrets.rawKeys.isEmpty (anySecretVerifyBytesPure secrets.rawKeys) token nowSec
def verifySessionCookieV2Pure (secrets : List String) (token : @& String) (nowSec : Nat) : Option SessionPayloadV2 := verifySessionV2With secrets.isEmpty (fun m sig => secrets.any fun s => hmacVerifyPure s.toUTF8 m sig) token nowSec
def verifySessionCookieV2Prepared (secrets : PreparedAuthSecrets) (token : String) (nowSec : Nat) : IO (Option SessionPayloadV2) := pure (verifySessionCookieV2PreparedPure secrets token nowSec)
def verifySessionCookieV2 (secrets : List String) (token : String) (nowSec : Nat) : IO (Option SessionPayloadV2) := pure (verifySessionCookieV2Pure secrets token nowSec)

/-! ## Kernel-Verified OIDC Envelope Security Theorems (Domain Separation & Expiry Rejection) -/

theorem envelopeTagInfo_domain_separation :
    envelopeTagInfo "v2" = none ∧ envelopeTagInfo "tx1" = some ("qed-tx-subkey-v1", "qed-tx\x00") ∧ envelopeTagInfo "ot1" = some ("qed-ot-subkey-v1", "qed-ot\x00") ∧
    envelopeTagInfo "v2" ≠ envelopeTagInfo "tx1" ∧ envelopeTagInfo "v2" ≠ envelopeTagInfo "ot1" ∧ envelopeTagInfo "tx1" ≠ envelopeTagInfo "ot1" := by decide

private theorem str_no_dot_bytes {s : String} (hd : ∀ c ∈ s.toList, c ≠ '.') : ∀ b ∈ s.toByteArray.data.toList, b ≠ 46 := fun b hb => by
  rw [string_toByteArray_data] at hb; rcases List.mem_flatMap.1 hb with ⟨c, hc, hbc⟩
  by_cases h127 : c.toNat ≤ 127
  · rw [utf8EncodeChar_le_127 c h127, List.mem_singleton] at hbc; subst hbc; intro heq; apply hd c hc
    have h := congrArg UInt8.toNat heq; rw [u8_ofNat_toNat_le_127 h127] at h; exact Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  · have := utf8EncodeChar_gt_127 c (by omega) b hbc; rintro rfl; exact absurd this (by decide)

private theorem append_bytes (a b : String) : (a ++ b).toByteArray.data.toList = a.toByteArray.data.toList ++ b.toByteArray.data.toList := by simp only [string_toByteArray_data, String.toList_append, List.flatMap_append]
private theorem eqBytesAtLoop_get {s pat : String} {off i : Nat} {hle : off + pat.utf8ByteSize ≤ s.utf8ByteSize} (heq : eqBytesAtLoop s pat off i hle = true) :
    ∀ j (_ : i ≤ j) (hjp : j < pat.utf8ByteSize), strByteAt s (off + j) (by omega) = strByteAt pat j hjp := by
  fun_induction eqBytesAtLoop s pat off i hle with
  | case1 i _ hm ih => intro j hj hjp; if hji : j = i then subst hji; exact beq_iff_eq.1 hm else exact ih heq j (by omega) hjp
  | case2 => cases heq | case3 => intro _ _ _; omega

theorem parseEnvelopeBounds_domain_separation (t1 t2 rest : String) (nowSec : Nat) (hne : t1 ≠ t2) (hd1 : ∀ c ∈ t1.toList, c ≠ '.') (hd2 : ∀ c ∈ t2.toList, c ≠ '.') :
    parseEnvelopeBounds t2 (t1 ++ "." ++ rest) nowSec = none := by
  generalize hrawEq : t1 ++ "." ++ rest = raw; unfold parseEnvelopeBounds; dsimp only; split; rotate_left; · rfl
  rename_i hlen; have hrawB : raw.toByteArray.data.toList = t1.toByteArray.data.toList ++ [46] ++ rest.toByteArray.data.toList := by rw [← hrawEq]; simp only [append_bytes]; rfl
  have hlt1 := string_bytes_len t1; have hlt2 := string_bytes_len t2
  have hgetR (k : Nat) (hk : k < raw.utf8ByteSize) : strByteAt raw k hk = (t1.toByteArray.data.toList ++ [46] ++ rest.toByteArray.data.toList)[k]'(hrawB ▸ string_bytes_len raw ▸ hk) := by change raw.toByteArray.data.toList[k]'_ = _; simp only [hrawB]
  have hfail : (strByteAt raw t2.utf8ByteSize (by omega) == 46 && strEqBytesAt raw t2 0) = false := Bool.eq_false_iff.2 fun hok => by
    rcases Bool.and_eq_true_iff.1 hok with ⟨hdot, heq⟩; unfold strEqBytesAt at heq; rw [dite_eq_left (by omega)] at heq; have hget := eqBytesAtLoop_get heq
    by_cases h1 : t2.utf8ByteSize < t1.utf8ByteSize
    · exact str_no_dot_bytes hd1 _ (List.getElem_mem (hlt1 ▸ h1)) ((by rw [hgetR, List.getElem_append_left (by simp only [List.length_append, hlt1]; omega), List.getElem_append_left (hlt1 ▸ h1)] : strByteAt raw t2.utf8ByteSize (by omega) = _).symm.trans (beq_iff_eq.1 hdot))
    · by_cases h2 : t1.utf8ByteSize < t2.utf8ByteSize
      · have he1 := hget t1.utf8ByteSize (Nat.zero_le _) h2; simp only [Nat.zero_add] at he1
        exact str_no_dot_bytes hd2 _ (List.getElem_mem (hlt2 ▸ h2)) (he1.symm.trans (by rw [hgetR, List.getElem_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hlt1]; omega), List.getElem_append_right (hlt1 ▸ Nat.le_refl _)]; simp [hlt1]))
      · apply hne; apply String.toByteArray_inj.1; apply ByteArray.ext; apply Array.ext'
        refine List.ext_getElem (by rw [hlt1, hlt2]; omega) fun j hj1 hj2 => ?_
        have he1 := hget j (Nat.zero_le _) (hlt2 ▸ hj2); simp only [Nat.zero_add] at he1
        exact (by rw [hgetR, List.getElem_append_left (by simp only [List.length_append, hlt1]; omega), List.getElem_append_left hj1] : strByteAt raw j (by omega) = _).symm.trans he1
  cases (strByteAt raw (raw.utf8ByteSize - 65) (by omega) == 46) <;> simp only [Bool.false_and, Bool.true_and, hfail, Bool.false_eq_true, ↓reduceIte]

private theorem verifyEnv_of_bounds_none {e : Bool} {c : ByteArray → ByteArray → Bool} {tag raw : String} {now : Nat} (h : parseEnvelopeBounds tag raw now = none) : verifyEnvelopeWith e c tag raw now = none := by simp only [verifyEnvelopeWith, h, ite_self]
private theorem verifySess_of_bounds_none {e : Bool} {c : ByteArray → ByteArray → Bool} {tok : String} {now : Nat} (h : parseEnvelopeBounds "v2" tok now = none) : verifySessionV2With e c tok now = none := by simp only [verifySessionV2With, h, ite_self]
theorem verifyHmacEnvelopePrepared_domain_separation (secrets : PreparedAuthSecrets) (t1 t2 rest : String) (nowSec : Nat) (hne : t1 ≠ t2) (hd1 : ∀ c ∈ t1.toList, c ≠ '.') (hd2 : ∀ c ∈ t2.toList, c ≠ '.') :
    verifyHmacEnvelopePrepared secrets t2 (t1 ++ "." ++ rest) nowSec = pure none := congrArg pure (verifyEnv_of_bounds_none (parseEnvelopeBounds_domain_separation t1 t2 rest nowSec hne hd1 hd2))
theorem verifyHmacEnvelope_domain_separation (secrets : List String) (t1 t2 rest : String) (nowSec : Nat) (hne : t1 ≠ t2) (hd1 : ∀ c ∈ t1.toList, c ≠ '.') (hd2 : ∀ c ∈ t2.toList, c ≠ '.') :
    verifyHmacEnvelope secrets t2 (t1 ++ "." ++ rest) nowSec = pure none := congrArg pure (verifyEnv_of_bounds_none (parseEnvelopeBounds_domain_separation t1 t2 rest nowSec hne hd1 hd2))
theorem verifySessionCookieV2Prepared_rejects_tx1_ot1 (secrets : PreparedAuthSecrets) (rest : String) (nowSec : Nat) :
    verifySessionCookieV2Prepared secrets ("tx1." ++ rest) nowSec = pure none ∧ verifySessionCookieV2Prepared secrets ("ot1." ++ rest) nowSec = pure none :=
  ⟨congrArg pure (verifySess_of_bounds_none (parseEnvelopeBounds_domain_separation "tx1" "v2" rest nowSec (by decide) (by decide) (by decide))),
   congrArg pure (verifySess_of_bounds_none (parseEnvelopeBounds_domain_separation "ot1" "v2" rest nowSec (by decide) (by decide) (by decide)))⟩
theorem verifySessionCookieV2_rejects_tx1_ot1 (secrets : List String) (rest : String) (nowSec : Nat) :
    verifySessionCookieV2 secrets ("tx1." ++ rest) nowSec = pure none ∧ verifySessionCookieV2 secrets ("ot1." ++ rest) nowSec = pure none :=
  ⟨congrArg pure (verifySess_of_bounds_none (parseEnvelopeBounds_domain_separation "tx1" "v2" rest nowSec (by decide) (by decide) (by decide))),
   congrArg pure (verifySess_of_bounds_none (parseEnvelopeBounds_domain_separation "ot1" "v2" rest nowSec (by decide) (by decide) (by decide)))⟩

private theorem parseExpDigitsLoop_le (s : String) : ∀ (cs : List Char) (i hi : Nat) (hhi : hi ≤ s.utf8ByteSize) (acc v : Nat),
    Str.parseNatAux acc cs = some v → (hlen : hi = i + cs.length) → (∀ j (hj : j < cs.length), strByteAt s (i + j) (by omega) = UInt8.ofNat cs[j].toNat) → parseExpDigitsLoop s i hi hhi acc ≤ v
  | [], i, hi, hhi, acc, _, hpn, hlen, _ => by cases hpn; rw [parseExpDigitsLoop, dite_eq_right (by simp only [List.length_nil] at hlen; omega)]; exact Nat.le_refl _
  | c :: cs, i, hi, hhi, acc, v, hpn, hlen, hbytes => by
      unfold Str.parseNatAux at hpn; split at hpn; rotate_left; · cases hpn
      rename_i hdig; rcases Bool.and_eq_true_iff.1 hdig with ⟨hc1, hc2⟩; have hcr1 : 48 ≤ c.toNat := of_decide_eq_true hc1; have hcr2 : c.toNat ≤ 57 := of_decide_eq_true hc2
      have hbn : (UInt8.ofNat c.toNat).toNat = c.toNat := u8_ofNat_toNat_le_127 (by omega)
      have hd : ((UInt8.ofNat c.toNat).toUInt32 - 48).toNat = c.toNat - 48 := by rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 (by rw [UInt8.toNat_toUInt32, hbn]; exact hcr1)), UInt8.toNat_toUInt32, hbn]; rfl
      rw [parseExpDigitsLoop, dite_eq_left (by simp only [List.length_cons] at hlen; omega)]; dsimp only
      rw [show strByteAt s i (by simp only [List.length_cons] at hlen; omega) = UInt8.ofNat c.toNat by simpa only [Nat.add_zero, List.getElem_cons_zero] using hbytes 0 (Nat.zero_lt_succ _),
          decide_eq_true (UInt8.le_iff_toNat_le.2 (by rw [hbn]; exact hcr1)), decide_eq_true (UInt8.le_iff_toNat_le.2 (by rw [hbn]; exact hcr2))]; simp only [Bool.and_self, ↓reduceIte, hd]
      split; · exact parseExpDigitsLoop_le s cs (i + 1) hi hhi _ v hpn (by simp only [List.length_cons] at hlen; omega) fun j hj => by simpa only [show i + 1 + j = i + (j + 1) by omega, List.getElem_cons_succ] using hbytes (j + 1) (Nat.succ_lt_succ hj)
      exact Nat.zero_le _

private theorem checkNotExpiredRange_of_digits (s : String) (lo hi expSec nowSec : Nat) (hexp : expSec ≤ nowSec) (hhi : hi ≤ s.utf8ByteSize) (hlen : hi = lo + (toString expSec).toList.length)
    (hbytes : ∀ j (hj : j < (toString expSec).toList.length), strByteAt s (lo + j) (by omega) = UInt8.ofNat (toString expSec).toList[j].toNat) : checkNotExpiredRange s lo hi nowSec = false := by
  have hpn : Str.parseNatAux 0 (toString expSec).toList = some expSec := by have h := Str.parseNat?_repr expSec; unfold Str.parseNat? at h; rw [Str.toChars_eq_toList] at h; cases htl : (Nat.repr expSec).toList with | nil => rw [htl] at h; cases h | cons _ _ => rw [htl] at h; dsimp only at h; exact htl.symm ▸ h
  unfold checkNotExpiredRange; split; · have := parseExpDigitsLoop_le s (toString expSec).toList lo hi hhi 0 expSec hpn hlen hbytes; exact decide_eq_false (by omega)
  rfl

theorem checkNotExpired_rejects_expired (expSec nowSec : Nat) (hexp : expSec ≤ nowSec) : checkNotExpired (toString expSec) nowSec = false := by
  have hbf : (toString expSec).toByteArray.data.toList = (toString expSec).toList.map (fun c => UInt8.ofNat c.toNat) := by rw [string_toByteArray_data, flatMap_utf8_ascii _ fun c hc => by have : c.toNat ≤ 57 := (Str.nat_toString_digits expSec c hc).2; omega]
  have hlen : (toString expSec).utf8ByteSize = (toString expSec).toList.length := by rw [← string_bytes_len, hbf, List.length_map]
  exact checkNotExpiredRange_of_digits _ 0 _ expSec nowSec hexp (Nat.le_refl _) (by omega) fun j hj => by change (toString expSec).toByteArray.data.toList[0 + j]'_ = _; simp only [Nat.zero_add, hbf, List.getElem_map]

theorem parseEnvelopeBounds_rejects_expired (tag rest : String) (expSec nowSec : Nat) (hexp : expSec ≤ nowSec) :
    parseEnvelopeBounds tag (tag ++ "." ++ toString expSec ++ "." ++ rest) nowSec = none := by
  generalize hexpS : toString expSec = expS; generalize hrawEq : tag ++ "." ++ expS ++ "." ++ rest = raw
  have hd : ∀ c ∈ expS.toList, 48 ≤ c.toNat ∧ c.toNat ≤ 57 := fun c hc => Str.nat_toString_digits expSec c (hexpS ▸ hc)
  have hexpB : expS.toByteArray.data.toList = expS.toList.map (fun c => UInt8.ofNat c.toNat) := by rw [string_toByteArray_data, flatMap_utf8_ascii _ fun c hc => by have := (hd c hc).2; omega]
  have hexpLen : expS.toList.length = expS.utf8ByteSize := by rw [← string_bytes_len, hexpB, List.length_map]
  have hrawB : raw.toByteArray.data.toList = (tag.toByteArray.data.toList ++ [46]) ++ expS.toByteArray.data.toList ++ ([46] ++ rest.toByteArray.data.toList) := by rw [← hrawEq]; simp only [append_bytes, List.append_assoc]; rfl
  have htLen : (tag.toByteArray.data.toList ++ [46]).length = tag.utf8ByteSize + 1 := by simp
  unfold parseEnvelopeBounds; dsimp only; split; rotate_left; · rfl
  rename_i hlen; have hexpBound : tag.utf8ByteSize + 1 + expS.utf8ByteSize < raw.utf8ByteSize := by rw [← string_bytes_len raw, hrawB]; simp only [List.length_append, List.length_cons, List.length_nil, string_bytes_len]; omega
  have hgetExp : ∀ j (hj : j < expS.toList.length), strByteAt raw (tag.utf8ByteSize + 1 + j) (by omega) = UInt8.ofNat expS.toList[j].toNat := fun j hj => by
    change raw.toByteArray.data.toList[tag.utf8ByteSize + 1 + j]'_ = _; simp only [hrawB]; rw [List.getElem_append_left (by simp only [List.length_append, htLen, string_bytes_len]; omega), List.getElem_append_right (by rw [htLen]; omega)]
    simp only [htLen, show tag.utf8ByteSize + 1 + j - (tag.utf8ByteSize + 1) = j by omega, hexpB, List.getElem_map]
  have hdotAfter : strByteAt raw (tag.utf8ByteSize + 1 + expS.utf8ByteSize) hexpBound = 46 := by
    change raw.toByteArray.data.toList[tag.utf8ByteSize + 1 + expS.utf8ByteSize]'_ = _; simp only [hrawB]; rw [List.getElem_append_right (by simp only [List.length_append, htLen, string_bytes_len]; omega)]; simp only [List.length_append, htLen, string_bytes_len, Nat.sub_self]; rfl
  have hd2 : scanByteUntil raw (· == 46) (tag.utf8ByteSize + 1) = tag.utf8ByteSize + 1 + expS.utf8ByteSize := by
    rw [scanByteUntil_skip raw (· == 46) (tag.utf8ByteSize + 1) expS.utf8ByteSize (by omega)
      (fun j hj => by rw [hgetExp j (hexpLen.symm ▸ hj)]; have := hd _ (List.getElem_mem (hexpLen.symm ▸ hj)); exact beq_eq_false_iff_ne.2 fun h => by have := congrArg UInt8.toNat h; rw [u8_ofNat_toNat_le_127 (by omega)] at this; change _ = 46 at this; omega)]
    rw [scanByteUntil_unfold, dite_eq_left hexpBound]; exact ite_eq_left (beq_iff_eq.2 hdotAfter)
  have hchk := checkNotExpiredRange_of_digits raw (tag.utf8ByteSize + 1) (tag.utf8ByteSize + 1 + expS.utf8ByteSize) expSec nowSec hexp (by omega) (by rw [hexpS]; omega) (by simpa only [hexpS] using hgetExp)
  split; · rw [hd2, hchk]; simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem verifyHmacEnvelopePrepared_rejects_expired (secrets : PreparedAuthSecrets) (tag rest : String) (expSec nowSec : Nat) (hexp : expSec ≤ nowSec) :
    verifyHmacEnvelopePrepared secrets tag (tag ++ "." ++ toString expSec ++ "." ++ rest) nowSec = pure none := congrArg pure (verifyEnv_of_bounds_none (parseEnvelopeBounds_rejects_expired tag rest expSec nowSec hexp))
theorem verifyHmacEnvelope_rejects_expired (secrets : List String) (tag rest : String) (expSec nowSec : Nat) (hexp : expSec ≤ nowSec) :
    verifyHmacEnvelope secrets tag (tag ++ "." ++ toString expSec ++ "." ++ rest) nowSec = pure none := congrArg pure (verifyEnv_of_bounds_none (parseEnvelopeBounds_rejects_expired tag rest expSec nowSec hexp))
theorem verifySessionCookieV2Prepared_rejects_expired (secrets : PreparedAuthSecrets) (rest : String) (expSec nowSec : Nat) (hexp : expSec ≤ nowSec) :
    verifySessionCookieV2Prepared secrets ("v2." ++ toString expSec ++ "." ++ rest) nowSec = pure none := congrArg pure (verifySess_of_bounds_none (parseEnvelopeBounds_rejects_expired "v2" rest expSec nowSec hexp))
theorem verifySessionCookieV2_rejects_expired (secrets : List String) (rest : String) (expSec nowSec : Nat) (hexp : expSec ≤ nowSec) :
    verifySessionCookieV2 secrets ("v2." ++ toString expSec ++ "." ++ rest) nowSec = pure none := congrArg pure (verifySess_of_bounds_none (parseEnvelopeBounds_rejects_expired "v2" rest expSec nowSec hexp))

def sessionCookieName (devMode : Bool) : String := if devMode then "qed_session" else "__Host-qed_session"
def authTxCookieName  (devMode : Bool) : String := if devMode then "qed_auth_tx" else "__Host-qed_auth_tx"
def onetapCookieName  (devMode : Bool) : String := if devMode then "qed_onetap_nonce" else "__Host-qed_onetap_nonce"
def mkHardenedCookie (name value : String) (maxAge : Nat) (devMode : Bool) : SetCookie :=
  { name, value, path := "/", maxAge? := some maxAge, httpOnly := true, secure := !devMode, sameSite := .lax, domain? := none }
theorem prodSessionCookie_hardened (tok : String) (ttl : Nat) :
    let c := mkHardenedCookie (sessionCookieName false) tok ttl false
    c.name = "__Host-qed_session" ∧ c.path = "/" ∧ c.httpOnly = true ∧ c.secure = true ∧ c.domain? = none ∧ c.sameSite = .lax :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem prodSessionCookie_valid (tok : String) (ttl : Nat) :
    SetCookie.isValid (mkHardenedCookie (sessionCookieName false) tok ttl false) = true := by
  have hne : (sanitizeCookieName "__Host-qed_session").isEmpty = false := by
    unfold sanitizeCookieName filterAsciiChars String.isEmpty
    rw [Qed.Str.str_utf8ByteSize_ofList]; decide
  simp [SetCookie.isValid, mkHardenedCookie, sessionCookieName, hne]
private def filterSessionClaims (claimNames : List String) (c : JwtClaims) : List (String × String) :=
  let base := c.flatClaims.filter fun (k, _) => k == "email" || k == "name" || (k != "email_verified" && claimNames.contains k)
  let withEmail := c.email?.elim base fun e => if base.any (·.1 == "email") then base else base ++ [("email", e)]
  withEmail ++ [("email_verified", if c.emailVerified then "true" else "false")]

@[noinline] def handleAuthRoute (httpExec : HttpExecFn) (rt : OidcRuntime) (req : ParsedReqHead) (pathOnly queryStr : String)
    (cookies : List (String × String)) (resolvedUser? : Option String) (resolvedClaims : List (String × String)) (isHead : Bool)
    (onCallbackAuthenticated? : Option (String → List (String × String) → IO (Except (Nat × String) (Array SetCookie))) := none)
    (reqBody : ByteArray := ByteArray.empty) (corsHdrs : List (String × String) := []) : IO (Option ByteArray) := do
  let cfg := rt.cfg
  let hstsHdrs : List (String × String) := if cfg.devMode then [] else [("Strict-Transport-Security", defaultHsts)]
  let (sessCkName, txCkName, otCkName) := (sessionCookieName cfg.devMode, authTxCookieName cfg.devMode, onetapCookieName cfg.devMode)
  let jsonResp (st : Nat) (body : String) (hdrs : List (String × String) := []) :=
    formatHttpResponse st "application/json" body.toUTF8 isHead req.keepAlive false (cacheControl? := some "private, no-store") (extraHeaders := applyCorsHeaders (hstsHdrs ++ hdrs) corsHdrs)
  let redirectResp (loc : String) (hdrs : List (String × String)) :=
    formatHttpResponse 302 "text/plain; charset=utf-8" ByteArray.empty isHead req.keepAlive false (cacheControl? := some "private, no-store") (extraHeaders := ("Location", loc) :: (hstsHdrs ++ hdrs))
  let runRoute (m : ExceptT (Nat × String) IO ByteArray) (errExtra : List (String × String) := []) : IO (Option ByteArray) := do
    match ← m.run with
    | .ok resp => return some resp
    | .error (st, msg) => return some (formatHttpResponse st "text/plain; charset=utf-8" msg.toUTF8 isHead req.keepAlive false (cacheControl? := some "private, no-store") (extraHeaders := applyCorsHeaders (hstsHdrs ++ errExtra) corsHdrs))
  let requireSignKey : ExceptT (Nat × String) IO String := cfg.sessionSecrets.head?.elim (throw (500, "auth error: QED_AUTH_SECRET is not configured")) pure
  let liftErr {α : Type} (st : Nat) (x : IO (Except String α)) (fmt : String → String := id) : ExceptT (Nat × String) IO α := ExceptT.mk ((·.mapError fun e => (st, fmt e)) <$> x)
  let reqOpt {α : Type} (st : Nat) (msg : String) (o : Option α) : ExceptT (Nat × String) IO α := o.elim (throw (st, msg)) pure
  let verifyAndIssue (signKey clearCookie tok nonce errPfx : String) : ExceptT (Nat × String) IO (List (String × String)) := do
    let claims ← liftErr 401 (verifyOidcJwt httpExec rt tok (expectedNonce? := some nonce) (maxIatAgeSec := 600)) (s!"{errPfx}: {·}")
    let sessPayload : SessionPayloadV2 := { userId := claims.sub, claims := filterSessionClaims cfg.claimNames claims }
    let extraHookCookies ← match onCallbackAuthenticated? with | some onAuth => setCookieHeaders <$> Array.toList <$> ExceptT.mk (onAuth sessPayload.userId sessPayload.claims) | none => pure []
    let sessTok ← signSessionCookieV2 signKey sessPayload cfg.sessionTtlSec
    return setCookieHeaders [SetCookie.clear clearCookie "/" (!cfg.devMode), mkHardenedCookie sessCkName sessTok cfg.sessionTtlSec cfg.devMode] ++ extraHookCookies
  let signEnvCookie (signKey tag cookieName : String) (payload : ByteArray) : ExceptT (Nat × String) IO (List (String × String)) := do
    let exp := (← nowSec) + 600; let b64 := base64UrlEncode payload
    let v ← match (cfg.preparedSecrets.keysForTag tag)[0]? with | some k => signHmacEnvelopeWithKey k tag exp b64 | none => signHmacEnvelope signKey tag exp b64
    return setCookieHeaders [mkHardenedCookie cookieName v 600 cfg.devMode]
  let readEnvCookie (tag cookieName missingMsg invalidMsg : String) : ExceptT (Nat × String) IO String := do
    let raw ← reqOpt 400 missingMsg (cookies.lookup cookieName); let now ← nowSec
    reqOpt 400 invalidMsg (← if !cfg.preparedSecrets.isEmpty then verifyHmacEnvelopePrepared cfg.preparedSecrets tag raw now else verifyHmacEnvelope cfg.sessionSecrets tag raw now)
  if req.method == "GET" && pathOnly == cfg.loginPath then
    runRoute do
      let (signKey, disc) := (← requireSignKey, ← liftErr 502 (fetchDiscovery httpExec rt false))
      let (returnTo, state, nonce, codeVerifier) := (sanitizeReturnTo ((parseQueryParams queryStr).lookup "returnTo"), ← Prim.randomHex 24, ← Prim.randomHex 24, ← Prim.randomHex 32)
      let origin := match cfg.publicOrigin? with
        | some o => o
        | none =>
            let host := (req.host?.map trimWs).getD "127.0.0.1:8000"
            s!"{if cfg.devMode || isLoopbackHost host then "http" else "https"}://{host}"
      let redirectUri := s!"{origin}{cfg.callbackPath}"
      let txJson := Json.render (.obj [("state", .str state), ("nonce", .str nonce), ("verifier", .str codeVerifier), ("returnTo", .str returnTo), ("redirectUri", .str redirectUri)])
      let authQuery := encodeFormBody [("response_type", "code"), ("client_id", cfg.clientId), ("redirect_uri", redirectUri), ("scope", "openid email profile"),
        ("state", state), ("nonce", nonce), ("code_challenge", base64UrlEncode (← Prim.sha256 codeVerifier.toUTF8)), ("code_challenge_method", "S256")]
      return redirectResp (sanitizeHeader (disc.authorizationEndpoint ++ (if disc.authorizationEndpoint.contains "?" then "&" else "?") ++ authQuery)) (← signEnvCookie signKey "tx1" txCkName txJson.toUTF8)
  else if req.method == "GET" && pathOnly == cfg.callbackPath then
    runRoute do
      let (signKey, qParams, badTx) := (← requireSignKey, parseQueryParams queryStr, "auth callback invalid or expired transaction cookie")
      let code ← reqOpt 400 "auth callback missing `code`" (qParams.lookup "code"); let state ← reqOpt 400 "auth callback missing `state`" (qParams.lookup "state")
      let txB64 ← readEnvCookie "tx1" txCkName "auth callback missing transaction cookie" badTx
      let txJ ← reqOpt 400 badTx (decodeBase64UrlJson txB64 "tx").toOption
      let (txState, txNonce, txVer, txRedir) ← reqOpt 400 badTx (do some (← txJ.strAt? "state", ← txJ.strAt? "nonce", ← txJ.strAt? "verifier", ← txJ.strAt? "redirectUri"))
      if !Qed.Crypto.constEq state txState then throw (403, "auth callback state mismatch")
      let disc ← liftErr 502 (fetchDiscovery httpExec rt false)
      let formPairs := [("grant_type", "authorization_code"), ("code", code), ("redirect_uri", txRedir), ("client_id", cfg.clientId), ("code_verifier", txVer)] ++ cfg.clientSecret?.elim [] fun cs => [("client_secret", cs)]
      let tokJson ← liftErr 502 (execJsonHttp httpExec "POST" disc.tokenEndpoint #[("Content-Type", "application/x-www-form-urlencoded"), ("Accept", "application/json")] (encodeFormBody formPairs).toUTF8 cfg.ssrfGuard "oidc token endpoint")
      let idToken ← reqOpt 502 "oidc token response missing `id_token`" (tokJson.strAt? "id_token")
      return redirectResp (sanitizeReturnTo (txJ.strAt? "returnTo")) (← verifyAndIssue signKey txCkName idToken txNonce "oidc id_token verification failed")
  else if req.method == "GET" && pathOnly == "/_qed/auth/onetap" then
    if resolvedUser?.isSome || !cfg.googleOneTapEnabled then return some (jsonResp 200 "{\"enabled\":false}")
    runRoute do
      let (signKey, nonce) := (← requireSignKey, ← Prim.randomHex 24)
      return jsonResp 200 (Json.render (Json.obj [("enabled", .bool true), ("clientId", .str cfg.clientId), ("nonce", .str nonce)])) (← signEnvCookie signKey "ot1" otCkName nonce.toUTF8)
  else if req.method == "POST" && pathOnly == "/_qed/auth/onetap" then
    let varyHdr := [("Vary", fetchMetadataVary)]
    if !cfg.googleOneTapEnabled then return some (jsonResp 404 "{\"error\":\"Google One Tap not enabled\"}" varyHdr)
    runRoute (errExtra := varyHdr) do
      let signKey ← requireSignKey
      let nonceB64 ← readEnvCookie "ot1" otCkName "missing One Tap nonce cookie" "invalid or expired One Tap nonce cookie"
      let expectedNonce ← reqOpt 400 "corrupt One Tap nonce cookie" ((base64UrlDecode nonceB64).toOption.bind String.fromUTF8?)
      let bodyJson ← reqOpt 400 "invalid JSON body" ((String.fromUTF8? reqBody).bind fun s => (Json.parse s).toOption)
      let credential ← reqOpt 400 "missing `credential`" (bodyJson.strAt? "credential")
      return jsonResp 200 "{\"ok\":true}" (varyHdr ++ (← verifyAndIssue signKey otCkName credential expectedNonce "Google One Tap verification failed"))
  else if (req.method == "POST" || req.method == "GET") && pathOnly == cfg.logoutPath then
    let clearList := [SetCookie.clear sessCkName "/" (!cfg.devMode), SetCookie.clear txCkName "/" (!cfg.devMode), SetCookie.clear otCkName "/" (!cfg.devMode)] ++
      if cfg.devMode then [] else [SetCookie.clear "qed_session" "/" true]
    let hdrs := [("Clear-Site-Data", "\"cookies\", \"storage\", \"cache\""), ("Vary", fetchMetadataVary)] ++ setCookieHeaders clearList
    return some <| match (parseQueryParams queryStr).lookup "returnTo" with | some rawRt => redirectResp (sanitizeReturnTo (some rawRt)) hdrs | none => jsonResp 200 "{\"ok\":true}" hdrs
  else if (req.method == "GET" || isHead) && pathOnly == cfg.mePath then
    let meHdrs := [("Vary", "Cookie, Authorization")]
    return some <| resolvedUser?.elim (jsonResp 401 "{\"authenticated\":false}" meHdrs) fun uid =>
      jsonResp 200 (Json.render (Json.obj [("authenticated", .bool true), ("id", .str uid), ("claims", Json.obj (resolvedClaims.map fun (k, v) => (k, .str v)))])) meHdrs
  else return none

end Qed.Auth.Oidc

end
