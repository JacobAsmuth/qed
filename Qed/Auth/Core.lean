module
prelude
public import Qed.Prelude
public import Qed.Base64
public import Qed.Date
public import Qed.Json.Lawful
public import Qed.Router.Basic

@[expose] public section

namespace Qed.Auth

/-! ## Pure, Total, Kernel-Verified OIDC / JWT / JWKS Core (`Qed.Auth.Core`) -/

abbrev base64UrlEncode : ByteArray → String := Qed.Base64.encodeUrl
abbrev base64UrlDecode : String → Except String ByteArray := Qed.Base64.decodeUrl

def decodeBase64UrlJson (b64 what : String) : Except String Json :=
  (base64UrlDecode b64).mapError (s!"{what}: invalid base64url: {·}") |>.bind fun bs =>
    (String.fromUTF8? bs).elim (.error s!"{what}: invalid UTF-8") fun raw => (Json.parse raw).mapError (s!"{what}: invalid JSON: {·}")

inductive JwtAlg where | rs256 | es256 deriving Inhabited, DecidableEq
def parseJwtAlg : String → Option JwtAlg | "RS256" => some .rs256 | "ES256" => some .es256 | _ => none
theorem parseJwtAlg_rejects_none : parseJwtAlg "none" = none := rfl
theorem parseJwtAlg_rejects_hs256 : parseJwtAlg "HS256" = none := rfl

inductive JwkKey where | rsa (kid : String) (nBytes eBytes : ByteArray) | ecP256 (kid : String) (xBytes yBytes : ByteArray) deriving Inhabited
def JwkKey.kid : JwkKey → String | .rsa k _ _ | .ecP256 k _ _ => k
def JwkKey.alg : JwkKey → JwtAlg | .rsa _ _ _ => .rs256 | .ecP256 _ _ _ => .es256

def parseJwk (j : Json) : Option JwkKey := do
  let kty ← j.strAt? "kty"; if let some u := j.strAt? "use" then guard (u == "sig")
  if let some ops := j.get? "key_ops" then
    match ops with | .arr xs => guard (xs.any (·.str? == some "verify")) | _ => failure
  let kid := j.strAtD "kid"; let b64 (k : String) := (j.strAt? k).bind fun s => (base64UrlDecode s).toOption
  match kty with
  | "RSA" =>
      if let some a := j.strAt? "alg" then guard (a == "RS256")
      let n ← b64 "n"; let e ← b64 "e"
      guard (n.size >= 256 && !e.isEmpty && !(e.size == 1 && e[0]! < 3) && (e[e.size - 1]! &&& 1) == 1)
      some (.rsa kid n e)
  | "EC"  =>
      if let some a := j.strAt? "alg" then guard (a == "ES256")
      guard (j.strAt? "crv" == some "P-256"); let x ← b64 "x"; let y ← b64 "y"; guard (x.size == 32 && y.size == 32); some (.ecP256 kid x y)
  | _ => none
def parseJwks (j : Json) : Array JwkKey := ((j.arrAt "keys").filterMap parseJwk).toArray
def findMatchingJwk (keys : Array JwkKey) (alg : JwtAlg) (kid? : Option String) : Option JwkKey :=
  match kid? with
  | some kid => keys.find? fun k => k.alg == alg && k.kid == kid
  | none => let compat := keys.filter (·.alg == alg); if compat.size == 1 then compat[0]? else none

structure JwtHeader where (alg : JwtAlg) (kid? typ? : Option String := none) deriving Inhabited
structure CompactJwt where (signingInput : String) (signature : ByteArray) (header : JwtHeader) (payloadJson : Json)

def splitCompactJwt (token : String) : Except String (String × String × String) :=
  match token.splitOn "." with
  | [h, p, s] =>
      if h.isEmpty || p.isEmpty || s.isEmpty then .error "jwt: empty segment"
      else if h.contains '=' || p.contains '=' || s.contains '=' then .error "jwt: padded base64url segment disallowed"
      else .ok (h, p, s)
  | _ => .error "jwt: expected 3 dot-separated segments"
def parseJwtHeader (j : Json) : Except String JwtHeader := do
  if (j.get? "crit").isSome then .error "jwt: unsupported critical header extension (`crit`)"
  let some algStr := j.strAt? "alg" | .error "jwt: missing `alg` header"
  let some alg := parseJwtAlg algStr | .error s!"jwt: disallowed algorithm `{algStr}` (only RS256 and ES256 are accepted)"
  let optStr (k : String) : Except String (Option String) := match j.get? k with
    | none | some .null => .ok none | some (.str s) => .ok (some s) | _ => .error s!"jwt: invalid `{k}` header"
  .ok { alg, kid? := ← optStr "kid", typ? := ← optStr "typ" }
def parseCompactJwt (token : String) : Except String CompactJwt := do
  let (hB64, pB64, sB64) ← splitCompactJwt token; let header ← parseJwtHeader (← decodeBase64UrlJson hB64 "jwt header")
  .ok { signingInput := hB64 ++ "." ++ pB64, signature := ← base64UrlDecode sB64, header, payloadJson := ← decodeBase64UrlJson pB64 "jwt payload" }

def jsonToClaimString : Json → Option String
  | .str s => some s | .bool b => some (if b then "true" else "false") | .num n => some (if n.exponent == 0 then toString n.mantissa else Json.render (.num n)) | _ => none

structure JwtClaims where
  (iss sub : String) (aud : List String) (exp : Nat) (nbf? iat? : Option Nat := none)
  (azp? nonce? email? : Option String := none) (emailVerified : Bool := false) (flatClaims : List (String × String) := [])
deriving Inhabited
def JwtClaims.claim (c : JwtClaims) (key : String) : Option String := Qed.lookupClaim c.flatClaims key
def parseJwtClaims (j : Json) : Except String JwtClaims := do
  let some iss := j.strAt? "iss" | .error "jwt: missing `iss` claim"
  let some sub := j.strAt? "sub" | .error "jwt: missing `sub` claim"
  if sub.contains '\x00' then .error "jwt: invalid `sub` claim"
  let aud ← match j.get? "aud" with
    | some (.str s) => .ok [s]
    | some (.arr xs) => xs.mapM fun | .str s => .ok s | _ => .error "jwt: invalid `aud` claim"
    | none => .ok []
    | _ => .error "jwt: invalid `aud` claim"
  let some exp := j.natAt? "exp" | .error "jwt: missing or invalid `exp` claim"
  let optNat (k : String) : Except String (Option Nat) := match j.get? k with
    | none | some .null => .ok none | _ => (j.natAt? k).elim (.error s!"jwt: invalid `{k}` claim") (fun n => .ok (some n))
  let optStr (k : String) : Except String (Option String) := match j.get? k with
    | none | some .null => .ok none | some (.str s) => .ok (some s) | _ => .error s!"jwt: invalid `{k}` claim"
  let nbf? ← optNat "nbf"; let iat? ← optNat "iat"; let azp? ← optStr "azp"; let nonce? ← optStr "nonce"
  let emailVerified := (j.boolAt? "email_verified").getD false
  let rawFlat := match j with | .obj fs => fs.filterMap fun (k, v) => if k == "email_verified" then none else (jsonToClaimString v).map (k, ·) | _ => []
  .ok { iss, sub, aud, exp, nbf?, iat?, azp?, nonce?, email? := j.strAt? "email", emailVerified, flatClaims := rawFlat ++ [("email_verified", if emailVerified then "true" else "false")] }

structure OidcValidationCfg where
  (issuer audience : String) (clockSkewSec : Nat := 60) (expectedNonce? : Option String := none)
  (clientId? : Option String := none) (maxIatAgeSec : Nat := 3600) (allowSingleAudAzp : Bool := false)
deriving Inhabited
def OidcValidationCfg.expectedClientId (cfg : OidcValidationCfg) : String := cfg.clientId?.getD cfg.audience
structure VerifiedClaims (cfg : OidcValidationCfg) (nowSec : Nat) where
  (claims : JwtClaims) (alg : JwtAlg) (hIss : claims.iss = cfg.issuer) (hAud : cfg.audience ∈ claims.aud)
  (hAzpMulti : claims.aud.length > 1 → claims.azp?.isSome)
  (hAzpMatch : (cfg.allowSingleAudAzp = false ∨ claims.aud.length > 1) → ∀ a, claims.azp? = some a → a = cfg.expectedClientId)
  (hNotExpired : nowSec < claims.exp + cfg.clockSkewSec)
  (hIat : ∃ iat, claims.iat? = some iat ∧ iat ≤ nowSec + cfg.clockSkewSec ∧ nowSec ≤ iat + cfg.maxIatAgeSec + cfg.clockSkewSec ∧ iat ≤ claims.exp)
  (hNbf : ∀ n, claims.nbf? = some n → n ≤ nowSec + cfg.clockSkewSec) (hSub : claims.sub ≠ "") (hNonce : ∀ en, cfg.expectedNonce? = some en → claims.nonce? = some en)

section JwtValidation
variable (cfg : OidcValidationCfg) (nowSec : Nat) (alg : JwtAlg) (c : JwtClaims)
def validateJwtClaims : Except String (VerifiedClaims cfg nowSec) :=
  if hIss : c.iss = cfg.issuer then
    if hAud : cfg.audience ∈ c.aud then
      if hAzpM : c.aud.length ≤ 1 ∨ c.azp?.isSome then
        if hAzpEq : (cfg.allowSingleAudAzp && decide (c.aud.length ≤ 1)) || c.azp?.all (· == cfg.expectedClientId) then
          if hExp : nowSec < c.exp + cfg.clockSkewSec then
            match hIatCase : c.iat? with
            | none => .error "jwt: missing `iat` claim"
            | some iat =>
                if hIatFut : iat ≤ nowSec + cfg.clockSkewSec then
                  if hIatAge : nowSec ≤ iat + cfg.maxIatAgeSec + cfg.clockSkewSec then
                    if hIatExp : iat ≤ c.exp then
                      if hSub : c.sub ≠ "" then
                        if hNbf : c.nbf?.all (· ≤ nowSec + cfg.clockSkewSec) then
                          let hAzpMulti : c.aud.length > 1 → c.azp?.isSome := fun hgt => hAzpM.elim (fun hle => absurd hgt (Nat.not_lt.mpr hle)) id
                          let hAzpMatch : (cfg.allowSingleAudAzp = false ∨ c.aud.length > 1) → ∀ a, c.azp? = some a → a = cfg.expectedClientId := fun hMode a ha => by
                            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ha, Option.all_some, beq_iff_eq] at hAzpEq
                            exact hAzpEq.elim (fun ⟨hT, hLe⟩ => hMode.elim (fun hF => by rw [hF] at hT; cases hT) (fun hGt => absurd hGt (Nat.not_lt.mpr hLe))) id
                          let hIatPf : ∃ i, c.iat? = some i ∧ i ≤ nowSec + cfg.clockSkewSec ∧ nowSec ≤ i + cfg.maxIatAgeSec + cfg.clockSkewSec ∧ i ≤ c.exp := ⟨iat, hIatCase, hIatFut, hIatAge, hIatExp⟩
                          let hNbfPf : ∀ n, c.nbf? = some n → n ≤ nowSec + cfg.clockSkewSec := fun n hn => by simp [hn] at hNbf; exact hNbf
                          match hNonceCase : cfg.expectedNonce? with
                          | none => .ok ⟨c, alg, hIss, hAud, hAzpMulti, hAzpMatch, hExp, hIatPf, hNbfPf, hSub, fun _ h => by rw [hNonceCase] at h; cases h⟩
                          | some en => if hNm : c.nonce? = some en then .ok ⟨c, alg, hIss, hAud, hAzpMulti, hAzpMatch, hExp, hIatPf, hNbfPf, hSub, fun _ h => by rw [hNonceCase] at h; cases h; exact hNm⟩ else .error "jwt: nonce mismatch"
                        else .error "jwt: token not yet valid (`nbf`)"
                      else .error "jwt: empty `sub` claim"
                    else .error "jwt: `iat` exceeds `exp`"
                  else .error "jwt: `iat` claim is too old"
                else .error "jwt: `iat` claim is in the future"
          else .error "jwt: token expired"
        else .error "jwt: `azp` claim mismatch"
      else .error "jwt: multi-audience token missing `azp` claim"
    else .error "jwt: audience mismatch"
  else .error "jwt: issuer mismatch"

private theorem validateJwtClaims_err_of (hf : ∀ vc : VerifiedClaims cfg nowSec, vc.claims = c → False) : (validateJwtClaims cfg nowSec alg c).isOk = false := by
  cases h : validateJwtClaims cfg nowSec alg c with | error _ => rfl | ok vc => exfalso; apply hf vc; unfold validateJwtClaims at h; (repeat' ((try dsimp only at h); split at h <;> try cases h)); all_goals rfl

theorem validateJwtClaims_rejects_expired (h : ¬ (nowSec < c.exp + cfg.clockSkewSec)) : (validateJwtClaims cfg nowSec alg c).isOk = false := validateJwtClaims_err_of cfg nowSec alg c fun vc hc => h (hc ▸ vc.hNotExpired)
theorem validateJwtClaims_rejects_wrong_issuer (h : c.iss ≠ cfg.issuer) : (validateJwtClaims cfg nowSec alg c).isOk = false := validateJwtClaims_err_of cfg nowSec alg c fun vc hc => h (hc ▸ vc.hIss)
theorem validateJwtClaims_rejects_wrong_audience (h : cfg.audience ∉ c.aud) : (validateJwtClaims cfg nowSec alg c).isOk = false := validateJwtClaims_err_of cfg nowSec alg c fun vc hc => h (hc ▸ vc.hAud)
theorem validateJwtClaims_rejects_empty_sub (h : c.sub = "") : (validateJwtClaims cfg nowSec alg c).isOk = false := validateJwtClaims_err_of cfg nowSec alg c fun vc hc => vc.hSub (hc ▸ h)
theorem validateJwtClaims_rejects_multi_aud_missing_azp (hLen : c.aud.length > 1) (hAzp : c.azp? = none) : (validateJwtClaims cfg nowSec alg c).isOk = false :=
  validateJwtClaims_err_of cfg nowSec alg c fun vc hc => by have h := vc.hAzpMulti (hc ▸ hLen); rw [hc, hAzp] at h; cases h
theorem validateJwtClaims_rejects_wrong_azp (a : String) (hAzp : c.azp? = some a) (hne : a ≠ cfg.expectedClientId) (hMode : cfg.allowSingleAudAzp = false ∨ c.aud.length > 1) : (validateJwtClaims cfg nowSec alg c).isOk = false :=
  validateJwtClaims_err_of cfg nowSec alg c fun vc hc => hne (vc.hAzpMatch (hc ▸ hMode) a (hc ▸ hAzp))
theorem validateJwtClaims_rejects_multi_aud_wrong_azp (a : String) (hLen : c.aud.length > 1) (hAzp : c.azp? = some a) (hne : a ≠ cfg.expectedClientId) : (validateJwtClaims cfg nowSec alg c).isOk = false :=
  validateJwtClaims_rejects_wrong_azp cfg nowSec alg c a hAzp hne (Or.inr hLen)
theorem validateJwtClaims_rejects_missing_iat (h : c.iat? = none) : (validateJwtClaims cfg nowSec alg c).isOk = false :=
  validateJwtClaims_err_of cfg nowSec alg c fun vc hc => by rcases vc.hIat with ⟨_, hi, _⟩; rw [hc, h] at hi; cases hi
theorem validateJwtClaims_rejects_future_iat (iat : Nat) (h : c.iat? = some iat) (hf : ¬ (iat ≤ nowSec + cfg.clockSkewSec)) : (validateJwtClaims cfg nowSec alg c).isOk = false :=
  validateJwtClaims_err_of cfg nowSec alg c fun vc hc => by rcases vc.hIat with ⟨i, hi, hle, _⟩; rw [hc, h] at hi; cases hi; exact hf hle
theorem validateJwtClaims_rejects_stale_iat (iat : Nat) (h : c.iat? = some iat) (hs : ¬ (nowSec ≤ iat + cfg.maxIatAgeSec + cfg.clockSkewSec)) : (validateJwtClaims cfg nowSec alg c).isOk = false :=
  validateJwtClaims_err_of cfg nowSec alg c fun vc hc => by rcases vc.hIat with ⟨i, hi, _, hage, _⟩; rw [hc, h] at hi; cases hi; exact hs hage
theorem validateJwtClaims_rejects_nbf (n : Nat) (h : c.nbf? = some n) (hn : ¬ (n ≤ nowSec + cfg.clockSkewSec)) : (validateJwtClaims cfg nowSec alg c).isOk = false :=
  validateJwtClaims_err_of cfg nowSec alg c fun vc hc => hn (vc.hNbf n (hc ▸ h))
theorem validateJwtClaims_rejects_wrong_nonce (en : String) (hExp : cfg.expectedNonce? = some en) (hne : c.nonce? ≠ some en) : (validateJwtClaims cfg nowSec alg c).isOk = false :=
  validateJwtClaims_err_of cfg nowSec alg c fun vc hc => hne (hc ▸ vc.hNonce en hExp)
end JwtValidation

def isSafeReturnTo (s : String) : Bool :=
  match Str.toChars s with
  | '/' :: '/' :: _ | '/' :: '\\' :: _ => false
  | '/' :: rest => rest.all fun c => c != '\\' && c != '\r' && c != '\n' && c != '\x00' && decide (32 ≤ c.toNat ∧ c.toNat ≠ 127)
  | _ => false
def sanitizeReturnTo (raw? : Option String) : String := match raw? with | some s => if isSafeReturnTo s then s else "/" | none => "/"
theorem isSafeReturnTo_root : isSafeReturnTo "/" = true := by decide
theorem isSafeReturnTo_rejects_protocol_relative : isSafeReturnTo "//evil.com" = false := by decide
theorem isSafeReturnTo_rejects_javascript : isSafeReturnTo "javascript:alert(1)" = false := by decide
theorem sanitizeReturnTo_safe (raw? : Option String) : isSafeReturnTo (sanitizeReturnTo raw?) = true := by
  unfold sanitizeReturnTo; cases raw? with | none => exact isSafeReturnTo_root | some s => dsimp only; split <;> simp_all [isSafeReturnTo_root]

structure SessionPayloadV2 where (userId : String) (claims : List (String × String) := []) deriving Inhabited, BEq
instance : Repr SessionPayloadV2 where reprPrec p _ := s!"\{ userId := {repr p.userId}, claims := {repr p.claims} }"

abbrev isSessionStrStop : UInt8 → Bool := Qed.Json.needsJsonEscapeByte

def parseSessionClaimsFast (s : @& String) (pos : Nat) (acc : List (String × String)) : Option (List (String × String)) :=
  if nextByte s pos != 34 then none
  else let kEnd := scanByteUntil s isSessionStrStop (pos + 1)
    if nextByte s kEnd == 34 && nextByte s (kEnd + 1) == 58 && nextByte s (kEnd + 2) == 34 then
      let vEnd := scanByteUntil s isSessionStrStop (kEnd + 3)
      if h : vEnd + 1 < s.utf8ByteSize then
        if strByteAt s vEnd (by omega) != 34 then none
        else let kv := (String.Pos.Raw.extract s ⟨pos + 1⟩ ⟨kEnd⟩, String.Pos.Raw.extract s ⟨kEnd + 3⟩ ⟨vEnd⟩); let sep := strByteAt s (vEnd + 1) h
          if sep == 44 then parseSessionClaimsFast s (vEnd + 2) (kv :: acc)
          else if sep == 125 && vEnd + 3 == s.utf8ByteSize && nextByte s (vEnd + 2) == 125 then some (kv :: acc).reverse else none
      else none
    else none
termination_by s.utf8ByteSize - pos
decreasing_by have := scanByteUntil_ge s isSessionStrStop (pos + 1); have := scanByteUntil_ge s isSessionStrStop (scanByteUntil s isSessionStrStop (pos + 1) + 3); have : scanByteUntil s isSessionStrStop (scanByteUntil s isSessionStrStop (pos + 1) + 3) + 1 < s.utf8ByteSize := h; omega

/-- Zero-AST fast path for canonical `encodeSessionPayloadV2` JSON (`{"sub":"...","claims":{...}}`). -/
def parseSessionJsonFast (s : @& String) : Option SessionPayloadV2 :=
  if !strEqBytesAt s "{\"sub\":\"" 0 then none
  else let subEnd := scanByteUntil s isSessionStrStop 8
    if subEnd > 8 && strEqBytesAt s "\",\"claims\":{" subEnd then
      let uid := String.Pos.Raw.extract s ⟨8⟩ ⟨subEnd⟩; let cPos := subEnd + 12
      if nextByte s cPos == 125 then if cPos + 2 == s.utf8ByteSize && nextByte s (cPos + 1) == 125 then some { userId := uid, claims := [] } else none
      else (parseSessionClaimsFast s cPos []).map ({ userId := uid, claims := · })
    else none

def decodeSessionPayloadV2Raw (raw : String) : Except String SessionPayloadV2 :=
  match parseSessionJsonFast raw with
  | some p => .ok p
  | none => (Json.parse raw).mapError (s!"session: invalid JSON: {·}") |>.bind fun j =>
      match j.strAt? "sub" with
      | none => .error "session: missing `sub`"
      | some uid => if uid.isEmpty || uid.contains '\x00' then .error "session: empty or invalid `sub`"
          else .ok { userId := uid, claims := match j.get? "claims" with | some (.obj kvs) => kvs.filterMap fun (k, v) => v.str?.map (k, ·) | _ => [] }

def decodeSessionPayloadV2Bytes (bs : ByteArray) : Option SessionPayloadV2 := (String.fromUTF8? bs).bind fun raw => (decodeSessionPayloadV2Raw raw).toOption
def encodeSessionPayloadV2 (p : SessionPayloadV2) : String := base64UrlEncode (Json.render (Json.obj [("sub", .str p.userId), ("claims", Json.obj (p.claims.map fun (k, v) => (k, .str v)))])).toUTF8
def decodeSessionPayloadV2 (b64 : String) : Except String SessionPayloadV2 :=
  (base64UrlDecode b64).mapError (s!"session: invalid base64url: {·}") |>.bind fun bs => (String.fromUTF8? bs).elim (.error "session: invalid UTF-8") decodeSessionPayloadV2Raw

abbrev parseQueryParams : String → List (String × String) := Qed.parseQueryParams
abbrev encodeFormBody : List (String × String) → String := Qed.encodeFormBody
def mkAuthActionUrl (pfx : String) (returnTo : Qed.HrefTarget := Qed.HrefTarget.root) : Qed.Url :=
  (Qed.Url.parse? (pfx ++ Qed.encodeSeg (sanitizeReturnTo (some returnTo.raw)))).getD Qed.Url.root

structure AuthClaimSpec where (name typeName : String) (defaultValue : String := "") deriving Inhabited
structure OidcAuthSpec where
  (name : String) (isManaged : Bool := false)
  (issuerEnv : String := "QED_AUTH_ISSUER") (issuerDefault? : Option String := none)
  (audienceEnv : String := "QED_AUTH_AUDIENCE") (audienceDefault? : Option String := none)
  (clientIdEnv? : Option String := some "QED_AUTH_CLIENT_ID") (clientIdDefault? clientSecretEnv? : Option String := none)
  (providers : List String := []) (sessionTtlSec : Nat := 86400)
  (loginPath : String := "/_qed/auth/login") (callbackPath : String := "/_qed/auth/callback")
  (logoutPath : String := "/_qed/auth/logout") (mePath : String := "/_qed/auth/me") (claims : List AuthClaimSpec := [])
  (originDev? originPreview? originStaging? originProd? : Option String := none)
deriving Inhabited

abbrev OidcAuthSpec.sessionTtl (s : OidcAuthSpec) : Qed.Duration := Qed.Duration.ofSec s.sessionTtlSec

def parseBoolClaim (raw? : Option String) (defaultVal : Bool := false) : Bool := match raw? with | some "true" | some "1" => true | some "false" | some "0" => false | _ => defaultVal
def parseNatClaim (raw? : Option String) (defaultVal : Nat := 0) : Nat := (raw?.bind String.toNat?).getD defaultVal
def parseIntClaim (raw? : Option String) (defaultVal : Int := 0) : Int := (raw?.bind String.toInt?).getD defaultVal
theorem option_map_eq_some_elim {α β : Type} {o : Option α} {f : α → β} {b : β} {P : Prop} (h : o.map f = some b) (k : ∀ a, o = some a → f a = b → P) : P := by
  cases o with | none => cases h | some a => cases h; exact k a rfl rfl

end Qed.Auth

end
