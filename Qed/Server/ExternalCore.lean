module
prelude
public import Qed.Prelude
public import Qed.Server.Core

@[expose] public section

namespace Qed.Server

/-! ## Runtime Wire Execution Helpers for `external` & `Webhook` -/

def mergeHeaders (defaults custom : List (String × String)) : List (String × String) :=
  let sc := custom.map fun (k, v) => (sanitizeHeader k, sanitizeHeader v); let cl := sc.map (fun p => Qed.Str.toLower p.1)
  defaults.filter (fun (k, _) => !cl.contains (Qed.Str.toLower k)) ++ sc

def checkHttpOk (okStatuses : List UInt32 := []) (resp : OutboundResp) : Except ApiError OutboundResp :=
  if (if okStatuses.isEmpty then 200 ≤ resp.status && resp.status < 300 else okStatuses.contains resp.status) then .ok resp
  else let msg := (Qed.Str.fromUtf8? resp.body).getD "external HTTP error"
       .error { code := resp.status.toNat, message := if msg.isEmpty then s!"HTTP {resp.status}" else msg }

@[noinline, nospecialize] def execExternalRaw {m : Type → Type} [Monad m] [MonadServer m] (serviceName baseOrigin method : String)
    (parts : List PathPart) (query : List (String × QueryVal)) (defaultHeaders customHeaders : List (String × String))
    (body : ByteArray) (auth : AuthSpec) (ssrfGuard : Bool := true) (okStatuses : List UInt32 := []) : m (Except ApiError OutboundResp) := do
  match buildExternalSuffix parts query with
  | .error e => return .error e
  | .ok sfx => return (← MonadServer.httpCall { serviceName, baseOrigin, method, pathAndQuery := "/" ++ sfx, headers := mergeHeaders defaultHeaders customHeaders, body, auth, ssrfGuard }).bind (checkHttpOk okStatuses)

section ExternalSpecs
variable {σ β : Type} {Inv : σ → Prop} {A : Prop} {Step : σ → σ → Prop} {EffOk : ServerEffect → Prop}
  (svc base method : String) (parts : List PathPart) (query : List (String × QueryVal))
  (defHdrs custHdrs : List (String × String)) (body : ByteArray) (auth : AuthSpec) (ssrfGuard : Bool) (okStatuses : List UInt32)

theorem progEffSpec_execExternalRaw {Post : Except ApiError OutboundResp → Prop} (hEff : ∀ req, EffOk (.httpCall req)) (hPost : ∀ r, Post r) :
    ProgEffSpec Inv A Step EffOk Post (execExternalRaw (m := ThreadProg σ) svc base method parts query defHdrs custHdrs body auth ssrfGuard okStatuses) := by
  unfold execExternalRaw; cases buildExternalSuffix parts query with
  | error _ => exact .pure _ (hPost _) | ok _ => exact .io (.httpCall _) _ (hEff _) fun _ => .pure _ (hPost _)

theorem progEffSpec_execExternalRaw_bind {Post : β → Prop} {k : Except ApiError OutboundResp → ThreadProg σ β}
    (hEff : ∀ req, EffOk (.httpCall req)) (hk : ∀ r, ProgEffSpec Inv A Step EffOk Post (k r)) :
    ProgEffSpec Inv A Step EffOk Post (execExternalRaw (m := ThreadProg σ) svc base method parts query defHdrs custHdrs body auth ssrfGuard okStatuses >>= k) :=
  (progEffSpec_execExternalRaw svc base method parts query defHdrs custHdrs body auth ssrfGuard okStatuses hEff fun _ => trivial).bind fun r _ => hk r

instance : SafeIO (execExternalRaw (m := ThreadProg σ) svc base method parts query defHdrs custHdrs body auth ssrfGuard okStatuses) :=
  ⟨progEffSpec_execExternalRaw svc base method parts query defHdrs custHdrs body auth ssrfGuard okStatuses (fun _ => trivial) (fun _ => trivial)⟩
end ExternalSpecs

def decodeRespBytes (res : Except ApiError OutboundResp) : Except ApiError Bytes := res.map (·.body)
def decodeRespUnit (res : Except ApiError OutboundResp) : Except ApiError Unit := res.map fun _ => ()
def decodeRespString (res : Except ApiError OutboundResp) : Except ApiError String :=
  res.bind fun r => (Qed.Str.fromUtf8? r.body).elim (.error (ApiError.internal "external API returned invalid UTF-8")) .ok
@[noinline, nospecialize] def decodeRespProto {α : Type} [FromProto α] (res : Except ApiError OutboundResp) : Except ApiError α :=
  res.bind fun r => (Proto.decode (α := α) r.body).mapError fun e => ApiError.internal s!"external protobuf decode failed: {e}"
@[noinline, nospecialize] def decodeRespJson {α : Type} [FromJson α] (res : Except ApiError OutboundResp) : Except ApiError α :=
  (decodeRespString res).bind fun raw =>
    ((Json.parse (if (Qed.Str.toChars raw).all Char.isWhitespace then "{}" else raw) 128).bind (FromJson.fromJson (α := α))).mapError fun e => ApiError.internal s!"external JSON decode failed: {e}"

theorem validOrigin_of_ok {s orig : String} (hs : isValidBaseOrigin s = true) (h : (Except.ok s : Except ApiError String) = .ok orig) : isValidBaseOrigin orig = true := by
  cases h; exact hs
theorem validOrigin_of_ite {P : Prop} [Decidable P] {a b : Except ApiError String} {orig : String}
    (ha : a = .ok orig → isValidBaseOrigin orig = true) (hb : b = .ok orig → isValidBaseOrigin orig = true) (h : (if P then a else b) = .ok orig) : isValidBaseOrigin orig = true := by
  by_cases hp : P <;> (simp only [hp, ↓reduceIte] at h; first | exact ha h | exact hb h)

namespace Webhook

def splitAuthTail : List Char → List Char → List Char × List Char
  | hostRev, [] | hostRev, '#' :: _ => (hostRev.reverse, ['/'])
  | hostRev, '/' :: rest => (hostRev.reverse, '/' :: rest.takeWhile (· != '#'))
  | hostRev, '?' :: rest => (hostRev.reverse, '/' :: '?' :: rest.takeWhile (· != '#'))
  | hostRev, c :: rest => splitAuthTail (c :: hostRev) rest

def splitHttpsOriginAndPath (raw : String) : String × String :=
  let (hostCs, pathCs) := splitAuthTail [] (Qed.Str.toChars (Qed.Str.drop raw 8))
  ("https://" ++ Qed.Str.ofListFast hostCs, Qed.Str.ofListFast pathCs)

theorem splitHttpsOriginAndPath_query_fragment :
    splitHttpsOriginAndPath "https://svc.run.app?x=1" = ("https://svc.run.app", "/?x=1") ∧
    splitHttpsOriginAndPath "https://svc.run.app#frag" = ("https://svc.run.app", "/") ∧
    splitHttpsOriginAndPath "https://svc.run.app/a?b=2#c" = ("https://svc.run.app", "/a?b=2") := by cbv; exact ⟨rfl, rfl, rfl⟩

@[noinline, nospecialize] def postRaw {m : Type → Type} [Monad m] [MonadServer m] (url : WebhookUrl) (headers : List (String × String)) (body : Bytes) : m (Except ApiError OutboundResp) := do
  let (origin, path) := splitHttpsOriginAndPath url.raw
  return (← MonadServer.httpCall { serviceName := "Webhook", baseOrigin := origin, method := "POST", pathAndQuery := path, headers, body, auth := .none, ssrfGuard := true }).bind checkHttpOk

section WebhookSpecs
variable {σ β : Type} {Inv : σ → Prop} {A : Prop} {Step : σ → σ → Prop} {EffOk : ServerEffect → Prop}
  (url : WebhookUrl) (headers : List (String × String)) (body : Bytes)

theorem progEffSpec_postRaw {Post : Except ApiError OutboundResp → Prop} (hEff : ∀ req, EffOk (.httpCall req)) (hPost : ∀ r, Post r) :
    ProgEffSpec Inv A Step EffOk Post (postRaw (m := ThreadProg σ) url headers body) := .io (.httpCall _) _ (hEff _) fun _ => .pure _ (hPost _)

theorem progEffSpec_postRaw_bind {Post : β → Prop} {k : Except ApiError OutboundResp → ThreadProg σ β}
    (hEff : ∀ req, EffOk (.httpCall req)) (hk : ∀ r, ProgEffSpec Inv A Step EffOk Post (k r)) :
    ProgEffSpec Inv A Step EffOk Post (postRaw (m := ThreadProg σ) url headers body >>= k) :=
  (progEffSpec_postRaw url headers body hEff fun _ => trivial).bind fun r _ => hk r
end WebhookSpecs

@[noinline, nospecialize] def postJson {Payload Resp : Type} {m : Type → Type} [Monad m] [MonadServer m] [ToJson Payload] [FromJson Resp] (url : WebhookUrl) (payload : Payload) : m (Except ApiError Resp) :=
  decodeRespJson <$> postRaw url [("Content-Type", "application/json"), ("Accept", "application/json")] (Json.render (toJson payload)).toUTF8
@[noinline, nospecialize] def postBytes {m : Type → Type} [Monad m] [MonadServer m] (url : WebhookUrl) (mime : String) (body : Bytes) : m (Except ApiError Bytes) :=
  decodeRespBytes <$> postRaw url [("Content-Type", sanitizeHeader mime)] body

instance {σ Payload Resp : Type} [ToJson Payload] [FromJson Resp] (url : WebhookUrl) (payload : Payload) :
    SafeIO (postJson (Payload := Payload) (Resp := Resp) (m := ThreadProg σ) url payload) :=
  ⟨progEffSpec_postRaw_bind url _ _ (fun _ => trivial) fun _ => .pure _ trivial⟩
instance {σ : Type} (url : WebhookUrl) (mime : String) (body : Bytes) : SafeIO (postBytes (m := ThreadProg σ) url mime body) :=
  ⟨progEffSpec_postRaw_bind url _ _ (fun _ => trivial) fun _ => .pure _ trivial⟩

end Webhook

end Qed.Server

namespace Qed.Http
open Qed.Server

/-- Send an SSRF-guarded dynamic-origin HTTPS request authenticated with a GCP metadata OIDC token
    whose audience defaults to the validated `https://<host>` origin of `url`. -/
@[noinline, nospecialize] def requestOidcRaw {m : Type → Type} [Monad m] [MonadServer m]
    (method : String) (url : WebhookUrl) (headers : List (String × String) := [])
    (body : Bytes := ByteArray.empty) (audience? : Option String := none) : m (Except ApiError OutboundResp) :=
  let (origin, path) := Webhook.splitHttpsOriginAndPath url.raw
  MonadServer.httpCall {
    serviceName := "Http", baseOrigin := origin, method, pathAndQuery := path, headers, body,
    auth := .gcpMetadata (some (audience?.getD origin)), ssrfGuard := true
  }

section HttpSpecs
variable {σ β : Type} {Inv : σ → Prop} {A : Prop} {Step : σ → σ → Prop} {EffOk : ServerEffect → Prop}
  (method : String) (url : WebhookUrl) (headers : List (String × String)) (body : Bytes) (audience? : Option String)

theorem progEffSpec_requestOidcRaw {Post : Except ApiError OutboundResp → Prop}
    (hEff : ∀ req, EffOk (.httpCall req)) (hPost : ∀ r, Post r) :
    ProgEffSpec Inv A Step EffOk Post (requestOidcRaw (m := ThreadProg σ) method url headers body audience?) :=
  .io (.httpCall _) _ (hEff _) fun _ => .pure _ (hPost _)

theorem progEffSpec_requestOidcRaw_bind {Post : β → Prop} {k : Except ApiError OutboundResp → ThreadProg σ β}
    (hEff : ∀ req, EffOk (.httpCall req)) (hk : ∀ r, ProgEffSpec Inv A Step EffOk Post (k r)) :
    ProgEffSpec Inv A Step EffOk Post (requestOidcRaw (m := ThreadProg σ) method url headers body audience? >>= k) :=
  (progEffSpec_requestOidcRaw method url headers body audience? hEff fun _ => trivial).bind fun r _ => hk r
end HttpSpecs

@[noinline, nospecialize] def getOidc {m : Type → Type} [Monad m] [MonadServer m]
    (url : WebhookUrl) (headers : List (String × String) := []) (audience? : Option String := none) :
    m (Except ApiError OutboundResp) :=
  requestOidcRaw "GET" url headers ByteArray.empty audience?

@[noinline, nospecialize] def getOidcString {m : Type → Type} [Monad m] [MonadServer m]
    (url : WebhookUrl) (headers : List (String × String) := []) (audience? : Option String := none) :
    m (Except ApiError String) :=
  (fun r => decodeRespString (r.bind checkHttpOk)) <$> requestOidcRaw "GET" url headers ByteArray.empty audience?

@[noinline, nospecialize] def getOidcJson {Resp : Type} {m : Type → Type} [Monad m] [MonadServer m] [FromJson Resp]
    (url : WebhookUrl) (headers : List (String × String) := []) (audience? : Option String := none) :
    m (Except ApiError Resp) :=
  (fun r => decodeRespJson (r.bind checkHttpOk)) <$> requestOidcRaw "GET" url (("Accept", "application/json") :: headers) ByteArray.empty audience?

@[noinline, nospecialize] def postOidcJson {Payload Resp : Type} {m : Type → Type} [Monad m] [MonadServer m] [ToJson Payload] [FromJson Resp]
    (url : WebhookUrl) (payload : Payload) (audience? : Option String := none) :
    m (Except ApiError Resp) :=
  (fun r => decodeRespJson (r.bind checkHttpOk)) <$>
    requestOidcRaw "POST" url [("Content-Type", "application/json"), ("Accept", "application/json")] (Json.render (toJson payload)).toUTF8 audience?

section HttpSafeIO
variable {σ : Type}
instance (method : String) (url : WebhookUrl) (headers : List (String × String)) (body : Bytes) (aud? : Option String) :
    SafeIO (requestOidcRaw (m := ThreadProg σ) method url headers body aud?) :=
  ⟨progEffSpec_requestOidcRaw method url headers body aud? (fun _ => trivial) fun _ => trivial⟩
instance (url : WebhookUrl) (headers : List (String × String)) (aud? : Option String) :
    SafeIO (getOidc (m := ThreadProg σ) url headers aud?) :=
  ⟨progEffSpec_requestOidcRaw "GET" url headers ByteArray.empty aud? (fun _ => trivial) fun _ => trivial⟩
instance (url : WebhookUrl) (headers : List (String × String)) (aud? : Option String) :
    SafeIO (getOidcString (m := ThreadProg σ) url headers aud?) :=
  ⟨progEffSpec_requestOidcRaw_bind "GET" url headers ByteArray.empty aud? (fun _ => trivial) fun _ => .pure _ trivial⟩
instance {Resp : Type} [FromJson Resp] (url : WebhookUrl) (headers : List (String × String)) (aud? : Option String) :
    SafeIO (getOidcJson (Resp := Resp) (m := ThreadProg σ) url headers aud?) :=
  ⟨progEffSpec_requestOidcRaw_bind "GET" url _ ByteArray.empty aud? (fun _ => trivial) fun _ => .pure _ trivial⟩
instance {Payload Resp : Type} [ToJson Payload] [FromJson Resp] (url : WebhookUrl) (payload : Payload) (aud? : Option String) :
    SafeIO (postOidcJson (Payload := Payload) (Resp := Resp) (m := ThreadProg σ) url payload aud?) :=
  ⟨progEffSpec_requestOidcRaw_bind "POST" url _ _ aud? (fun _ => trivial) fun _ => .pure _ trivial⟩
end HttpSafeIO

end Qed.Http

end
