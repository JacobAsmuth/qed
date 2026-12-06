module
prelude
public import Qed.Prelude
public import Qed.Html
import Init.Data.String.Lemmas

@[expose] public section

/-! ## Qed Cloud Environment & Target Primitives (`Qed.Cloud.Env`) -/

namespace Qed.Cloud

/-! ### 1. Deployment Environments & `EnvMap` -/

inductive DeployEnv where | dev | preview | staging | prod
deriving Inhabited, DecidableEq

def DeployEnv.all : List DeployEnv := [.dev, .preview, .staging, .prod]
theorem DeployEnv.mem_all (e : DeployEnv) : e ∈ DeployEnv.all := by cases e <;> simp [DeployEnv.all]
def DeployEnv.toString : DeployEnv → String | .dev => "dev" | .preview => "preview" | .staging => "staging" | .prod => "prod"
instance : ToString DeployEnv := ⟨DeployEnv.toString⟩
def DeployEnv.parse? : String → Option DeployEnv | "dev" => some .dev | "preview" => some .preview | "staging" => some .staging | "prod" => some .prod | _ => none
theorem DeployEnv.parse_toString (e : DeployEnv) : DeployEnv.parse? e.toString = some e := by cases e <;> rfl
theorem DeployEnv.parse_rejects_unknown (s : String) (h1 : s ≠ "dev") (h2 : s ≠ "preview") (h3 : s ≠ "staging") (h4 : s ≠ "prod") :
    DeployEnv.parse? s = none := by unfold DeployEnv.parse?; split <;> simp_all

structure EnvMap (α : Type) where
  dev : α
  preview : α
  staging : α
  prod : α
deriving Inhabited, DecidableEq

def EnvMap.get {α : Type} (m : EnvMap α) : DeployEnv → α | .dev => m.dev | .preview => m.preview | .staging => m.staging | .prod => m.prod
def EnvMap.ofDefault {α : Type} (x : α) : EnvMap α := { dev := x, preview := x, staging := x, prod := x }
def EnvMap.set {α : Type} (m : EnvMap α) (e : DeployEnv) (v : α) : EnvMap α :=
  match e with | .dev => { m with dev := v } | .preview => { m with preview := v } | .staging => { m with staging := v } | .prod => { m with prod := v }
def EnvMap.mapM {m : Type → Type} [Monad m] {α β : Type} (f : DeployEnv → α → m β) (mp : EnvMap α) : m (EnvMap β) := do
  return { dev := ← f .dev mp.dev, preview := ← f .preview mp.preview, staging := ← f .staging mp.staging, prod := ← f .prod mp.prod }
def EnvMap.resolveActive {α : Type} (m : EnvMap α) (devMode : Bool) (activeEnv? : Option DeployEnv) : α :=
  if devMode then m.dev
  else match activeEnv? with
    | some .preview => m.preview
    | some .staging => m.staging
    | _ => m.prod

theorem EnvMap.get_set_eq {α : Type} (m : EnvMap α) (e : DeployEnv) (v : α) : (m.set e v).get e = v := by cases e <;> rfl
theorem EnvMap.get_set_ne {α : Type} (m : EnvMap α) {e₁ e₂ : DeployEnv} (v : α) (hne : e₁ ≠ e₂) :
    (m.set e₁ v).get e₂ = m.get e₂ := by cases e₁ <;> cases e₂ <;> simp_all [EnvMap.set, EnvMap.get]

/-! ### 2. Scoped Secrets -/

inductive SecretScope where | envScoped | pinned (env : DeployEnv)
deriving Inhabited, DecidableEq

structure SecretRef where
  envVar : String
  scope  : SecretScope := .envScoped
deriving Inhabited, DecidableEq

def SecretRef.allowedIn (s : SecretRef) (e : DeployEnv) : Bool := match s.scope with | .envScoped => true | .pinned pe => pe == e
theorem SecretRef.pinned_rejects_other (k : String) {e₁ e₂ : DeployEnv} (hne : e₁ ≠ e₂) :
    ({ envVar := k, scope := .pinned e₁ } : SecretRef).allowedIn e₂ = false := by simp [SecretRef.allowedIn, hne]

/-! ### 3. Typed Database Targets (`DbEnvSpec`) & `managed postgres` Expansion -/

inductive DbCluster where | prodCluster | nonProdCluster
deriving Inhabited, DecidableEq

def managedPostgresSecretVar (dbName : String) : String :=
  "QED_MANAGED_DB_" ++ Qed.Str.ofListFast ((Qed.Str.toChars dbName).map fun c =>
    let u := if 'a' ≤ c && c ≤ 'z' then Char.ofNat (c.toNat - 32) else c
    if ('A' ≤ u && u ≤ 'Z') || ('0' ≤ u && u ≤ '9') || u == '_' then u else '_')

inductive DbEnvSpec where
  | managedPostgres (dbName : String) (env : DeployEnv)
  | localPostgres   (dbName : String)
  | byoPostgres     (secret : SecretRef)
  | byoUrl          (secret : SecretRef)
deriving Inhabited, DecidableEq

def DbEnvSpec.isEphemeral : DbEnvSpec → Bool | .localPostgres _ => true | _ => false
def DbEnvSpec.cluster? : DbEnvSpec → Option DbCluster | .managedPostgres _ .prod => some .prodCluster | .managedPostgres _ _ => some .nonProdCluster | _ => none
def DbEnvSpec.secrets : DbEnvSpec → List SecretRef
  | .managedPostgres dbName env => [{ envVar := managedPostgresSecretVar dbName, scope := .pinned env }]
  | .byoPostgres s | .byoUrl s => [s] | .localPostgres _ => []
def DbEnvSpec.egressOrigins : DbEnvSpec → List String | _ => []

def managedPostgresTargets (dbName : String) (previewEphemeral : Bool := false) (devOverride? : Option DbEnvSpec := none) : EnvMap DbEnvSpec :=
  { dev     := devOverride?.getD (.localPostgres dbName)
    preview := if previewEphemeral then .localPostgres ("preview_" ++ dbName) else .managedPostgres dbName .preview
    staging := .managedPostgres dbName .staging, prod := .managedPostgres dbName .prod }

theorem managedPostgresTargets_prod_durable (dbName : String) (ephem : Bool) (devOv? : Option DbEnvSpec) :
    (managedPostgresTargets dbName ephem devOv?).prod.isEphemeral = false := rfl
theorem managedPostgresTargets_staging_durable (dbName : String) (ephem : Bool) (devOv? : Option DbEnvSpec) :
    (managedPostgresTargets dbName ephem devOv?).staging.isEphemeral = false := rfl
theorem managedPostgresTargets_prod_cluster (dbName : String) (ephem : Bool) (devOv? : Option DbEnvSpec) :
    (managedPostgresTargets dbName ephem devOv?).prod.cluster? = some .prodCluster := rfl
theorem managedPostgresTargets_nonprod_never_prod_cluster (dbName : String) (ephem : Bool) (e : DeployEnv) (hne : e ≠ .prod) :
    ((managedPostgresTargets dbName ephem none).get e).cluster? ≠ some .prodCluster := by
  cases e <;> cases ephem <;> simp_all [managedPostgresTargets, EnvMap.get, DbEnvSpec.cluster?]
theorem managedPostgresTargets_env_disjoint (dbName : String) (ephem : Bool) {e₁ e₂ : DeployEnv} (hne : e₁ ≠ e₂) :
    (managedPostgresTargets dbName ephem none).get e₁ ≠ (managedPostgresTargets dbName ephem none).get e₂ := by
  cases e₁ <;> cases e₂ <;> cases ephem <;> simp_all [managedPostgresTargets, EnvMap.get] <;>
    (intro h; have hl := congrArg String.length h; simp [String.length_append] at hl)
theorem managedPostgresTargets_secrets_scoped (dbName : String) (ephem : Bool) (e : DeployEnv) (s : SecretRef)
    (hs : s ∈ ((managedPostgresTargets dbName ephem none).get e).secrets) : s.allowedIn e = true := by
  cases e <;> cases ephem <;> simp_all [managedPostgresTargets, EnvMap.get, DbEnvSpec.secrets, SecretRef.allowedIn]

/-! ### 4. Managed Auth Targets -/

inductive AuthEnvTarget where | localDev | previewIdp | managedOidc (providers : List String) | customOidc
deriving Inhabited, DecidableEq

def managedAuthTargets (providers : List String) : EnvMap AuthEnvTarget :=
  { dev := .localDev, preview := .previewIdp, staging := .managedOidc providers, prod := .managedOidc providers }
theorem managedAuthTargets_prod_never_previewIdp (providers : List String) : (managedAuthTargets providers).prod ≠ .previewIdp := by simp [managedAuthTargets]
theorem managedAuthTargets_prod_never_localDev (providers : List String) : (managedAuthTargets providers).prod ≠ .localDev := by simp [managedAuthTargets]

/-! ### 5. RFC 1123 Hostname, Wildcard, IPv4/IPv6 & Loopback Validation -/

def isDnsAlpha (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isDnsAlnum (c : Char) : Bool := isDnsAlpha c || ('0' ≤ c && c ≤ '9')
def isDnsLabelChar (c : Char) : Bool := isDnsAlnum c || c == '-'
def isAsciiAlpha (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')
def isAsciiAlnum (c : Char) : Bool := isAsciiAlpha c || ('0' ≤ c && c ≤ '9')
abbrev asciiToLower : Char → Char := Qed.asciiLowerChar
def isAsciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Validate a bounded ASCII identifier with head/body character predicates and optional tail guard. -/
def checkAsciiIdent (minLen maxLen : Nat) (headOk bodyOk : Char → Bool)
    (tailOk : Char → Bool := fun _ => true) (s : String) : Bool :=
  match Qed.Str.toChars s with
  | [] => false
  | c :: rest =>
      let cs := c :: rest
      minLen ≤ cs.length && cs.length ≤ maxLen && headOk c && cs.all bodyOk &&
      match cs.getLast? with | some last => tailOk last | none => false

/-- True if `s` contains ASCII control chars (`< 0x20` or `0x7F`), whitespace (when `forbidWs`), or any char in `extra`. -/
def Env.hasCtrlOrWs (s : String) (extra : String := "") (forbidWs : Bool := true) : Bool :=
  let extraCs := Qed.Str.toChars extra
  (Qed.Str.toChars s).any fun c =>
    c.toNat < 0x20 || c.toNat == 0x7F || (forbidWs && (c.toNat == 0x20 || c.isWhitespace)) || extraCs.contains c

/-- Strip a single trailing `'/'` if present. -/
def trimTrailingSlash (s : String) : String :=
  match (Qed.Str.toChars s).reverse with
  | '/' :: rest => Qed.Str.ofListFast rest.reverse
  | _ => s

/-- Pure, kernel-reducible character splitter on `List Char`. -/
def splitCharAux (sep : Char) : List Char → List Char → List (List Char)
  | [],      cur => [cur.reverse]
  | c :: cs, cur => if c == sep then cur.reverse :: splitCharAux sep cs [] else splitCharAux sep cs (c :: cur)

def parseBaseAux (base maxVal acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
      let ok := if base == 8 then '0' ≤ c && c ≤ '7' else if base == 10 then isAsciiDigit c else isAsciiDigit c || ('a' ≤ c && c ≤ 'f')
      if !ok then none else
        let next := acc * base + (if isAsciiDigit c then c.toNat - 48 else c.toNat - 87)
        if next > maxVal then none else parseBaseAux base maxVal next cs

def parsePort? (cs : List Char) : Option Nat :=
  if cs.isEmpty || cs.length > 5 then none else (parseBaseAux 10 65535 0 cs).bind fun p => if p ≥ 1 then some p else none

def parseIpv4Strict4 (cs : List Char) : Option Nat :=
  let oct (x : List Char) := if x.isEmpty || x.length > 3 then none else parseBaseAux 10 255 0 x
  match splitCharAux '.' cs [] with
  | [a, b, c, d] => do return ((← oct a) <<< 24) ||| ((← oct b) <<< 16) ||| ((← oct c) <<< 8) ||| (← oct d)
  | _ => none

def parseIpv4Part (maxVal : Nat) : List Char → Option Nat
  | [] => none
  | '0' :: 'x' :: rest => if rest.isEmpty then none else parseBaseAux 16 maxVal 0 rest
  | '0' :: rest        => if rest.isEmpty then some 0 else parseBaseAux 8 maxVal 0 rest
  | cs                 => parseBaseAux 10 maxVal 0 cs

/-- Parses IPv4 in standard 4-octet or shorthand 1/2/3-part decimal/hex/octal notation into a 32-bit `Nat`. -/
def parseIpv4UInt32 (host : String) : Option Nat :=
  let p := parseIpv4Part
  match splitCharAux '.' ((Qed.Str.toChars host).map asciiToLower) [] with
  | [a]          => p 0xFFFFFFFF a
  | [a, b]       => do return ((← p 0xFF a) <<< 24) ||| (← p 0xFFFFFF b)
  | [a, b, c]    => do return ((← p 0xFF a) <<< 24) ||| ((← p 0xFF b) <<< 16) ||| (← p 0xFFFF c)
  | [a, b, c, d] => do return ((← p 0xFF a) <<< 24) ||| ((← p 0xFF b) <<< 16) ||| ((← p 0xFF c) <<< 8) ||| (← p 0xFF d)
  | _            => none

def isValidDnsLabelChars (cs : List Char) : Bool :=
  1 ≤ cs.length && cs.length ≤ 63 && cs.all isDnsLabelChar &&
  match cs.head?, cs.getLast? with | some h, some t => isDnsAlnum h && isDnsAlnum t | _, _ => false

def isValidDnsLabel (s : String) : Bool := isValidDnsLabelChars (Qed.Str.toChars s)

def isValidHostname (s : String) : Bool :=
  let cs := Qed.Str.toChars s; let labels := splitCharAux '.' cs []
  cs.length ≤ 253 && labels.length ≥ 2 && labels.all isValidDnsLabelChars &&
  (labels.getLast?.map (·.any isDnsAlpha)).getD false && (parseIpv4UInt32 s).isNone

def isReservedLocalDomain (s : String) : Bool :=
  match (splitCharAux '.' ((Qed.Str.toChars s).map asciiToLower) []).getLast? with
  | some tld => tld == Qed.Str.toChars "localhost" || tld == Qed.Str.toChars "local" | none => false

def isDomainAncestor (anc child : String) : Bool :=
  let (acs, ccs) := ((Qed.Str.toChars anc).map asciiToLower, (Qed.Str.toChars child).map asciiToLower)
  acs == ccs || (let dotAnc := '.' :: acs; ccs.length > dotAnc.length && ccs.drop (ccs.length - dotAnc.length) == dotAnc)

inductive HostPattern where | exact (host : String) | wildcard (suffix : String)
deriving Inhabited, DecidableEq

def HostPattern.baseHost : HostPattern → String | .exact h | .wildcard h => h
def HostPattern.render : HostPattern → String | .exact h => h | .wildcard s => "*." ++ s
def HostPattern.isValid : HostPattern → Bool | .exact s | .wildcard s => isValidHostname s
def HostPattern.parse? (raw : String) : Option HostPattern :=
  match Qed.Str.toChars raw with
  | '*' :: '.' :: rest => let suf := Qed.Str.ofListFast rest; if isValidHostname suf then some (.wildcard suf) else none
  | _ => if isValidHostname raw then some (.exact raw) else none

def HostPattern.matches (pat : HostPattern) (h : String) : Bool :=
  let hcs := (Qed.Str.toChars h).map asciiToLower
  match pat with
  | .exact target => hcs == (Qed.Str.toChars target).map asciiToLower
  | .wildcard suf =>
      let scs := '.' :: (Qed.Str.toChars suf).map asciiToLower
      if hcs.length ≤ scs.length then false
      else let n := hcs.length - scs.length; isValidDnsLabelChars (hcs.take n) && (hcs.drop n == scs)

def derivePreviewHost (prodHost subdomain : String) : HostPattern := .wildcard (subdomain ++ "." ++ prodHost)

theorem derivePreviewHost_disjoint (prodHost subLabel : String) : (derivePreviewHost prodHost subLabel).matches prodHost = false := by
  unfold derivePreviewHost HostPattern.matches
  exact ite_eq_left (by simp [Qed.Str.toChars_append]; omega)

def findAfterScheme : List Char → Option (List Char)
  | ':' :: '/' :: '/' :: rest => some rest
  | c :: cs => if c == '/' || c == '?' || c == '#' || c == '\\' then none else findAfterScheme cs
  | [] => none

def extractUrlHost (raw : String) : String :=
  let low := ((((Qed.Str.toChars raw).dropWhile (·.toNat ≤ 32)).reverse.dropWhile (·.toNat ≤ 32)).reverse).map asciiToLower
  let auth := ((findAfterScheme low).getD low).takeWhile fun c => c != '/' && c != '?' && c != '#' && c != '\\'
  let hostChars := match (splitCharAux '@' auth []).getLast?.getD [] with
    | '[' :: rest => if rest.contains ']' then (rest.takeWhile (· != ']')).takeWhile (· != '%') else []
    | cs => cs.takeWhile (· != ':')
  Qed.Str.ofListFast (hostChars.reverse.dropWhile (· == '.')).reverse

def parseIpv6HexGroup (cs : List Char) : Option Nat := if cs.isEmpty || cs.length > 4 then none else parseBaseAux 16 0xFFFF 0 cs

def parseIpv6Side (allowIpv4Tail : Bool) : List (List Char) → Option (List Nat)
  | [] => some []
  | [last] => if allowIpv4Tail && last.contains '.' then (parseIpv4Strict4 last).map fun ip => [ip >>> 16, ip &&& 0xFFFF]
              else (parseIpv6HexGroup last).map (· :: [])
  | g :: gs => do return (← parseIpv6HexGroup g) :: (← parseIpv6Side allowIpv4Tail gs)

def splitDoubleColonAux (acc : List Char) : List Char → Option (Option (List Char × List Char))
  | [] => some none
  | ':' :: ':' :: rest => if rest.head? == some ':' then none else match splitDoubleColonAux [] rest with | some none => some (some (acc.reverse, rest)) | _ => none
  | c :: cs => splitDoubleColonAux (c :: acc) cs

def parseIpv6Groups (host : String) : Option (List Nat) := do
  let cs := (Qed.Str.toChars host).map asciiToLower; guard (!cs.isEmpty && cs.contains ':')
  match ← splitDoubleColonAux [] cs with
  | none => let gs ← parseIpv6Side true (splitCharAux ':' cs []); guard (gs.length == 8); some gs
  | some (lhs, rhs) =>
      let lg ← if lhs.isEmpty then some [] else parseIpv6Side false (splitCharAux ':' lhs [])
      let rg ← if rhs.isEmpty then some [] else parseIpv6Side true (splitCharAux ':' rhs [])
      guard (lg.length + rg.length < 8); some (lg ++ List.replicate (8 - lg.length - rg.length) 0 ++ rg)

def isLoopbackIpv4 (ip : Nat) : Bool := (ip >>> 24) == 127 || ip == 0

def isLoopbackIpv6 (host : String) : Bool :=
  match parseIpv6Groups host with
  | some [0, 0, 0, 0, 0, 0, 0, 1] | some [0, 0, 0, 0, 0, 0, 0, 0] => true
  | some [0, 0, 0, 0, 0, 0, hi, lo] | some [0, 0, 0, 0, 0, 0xFFFF, hi, lo] => isLoopbackIpv4 ((hi <<< 16) ||| lo)
  | _ => false

def isLocalhostUrl (s : String) : Bool :=
  let host := extractUrlHost s
  if host.isEmpty then false
  else if host == "localhost" || (let hcs := Qed.Str.toChars host; hcs.head? != some '.' && hcs.length > 10 && hcs.drop (hcs.length - 10) == Qed.Str.toChars ".localhost") then true
  else match parseIpv4UInt32 host with | some ip => isLoopbackIpv4 ip | none => isLoopbackIpv6 host

def isLoopbackAuthChars (strictPort : Bool) (cs : List Char) : Bool :=
  ["127.0.0.1", "localhost", "[::1]"].any fun exp =>
    let ecs := Qed.Str.toChars exp
    cs == ecs || (cs.take ecs.length == ecs && match cs.drop ecs.length with
      | ':' :: pc => (!strictPort || pc.head? != some '0') && (parsePort? pc).isSome
      | _ => false)

def isStrictLoopbackUrl (u : String) : Bool :=
  match Qed.Str.toChars u with
  | 'h' :: 't' :: 't' :: 'p' :: ':' :: '/' :: '/' :: rest =>
      isLoopbackAuthChars false (match rest.reverse with | '/' :: r => r.reverse | _ => rest)
  | _ => false

/-- Parse an `https://<host>[:<port>]` authority (rejecting paths, credentials, queries, fragments,
    wildcards, control chars, whitespace, and non-canonical ports). Returns `(host, port?)`. -/
def parseHttpsHostPort? (raw : String) (allowTrailingSlash : Bool := false)
    (lowercaseHost : Bool := true) : Option (String × Option Nat) :=
  match Qed.Str.toChars raw with
  | 'h' :: 't' :: 't' :: 'p' :: 's' :: ':' :: '/' :: '/' :: rest =>
      let auth := if allowTrailingSlash then match rest.reverse with | '/' :: r => r.reverse | _ => rest else rest
      if auth.isEmpty || auth.any (fun c => c == '/' || c == '?' || c == '#' || c == '@' || c == '\\' || c == '*' ||
          c.toNat ≤ 32 || c.toNat == 127 || c.isWhitespace) then none
      else
        let checkHost (hc : List Char) : Option String :=
          let h := Qed.Str.ofListFast (if lowercaseHost then hc.map asciiToLower else hc)
          if isValidHostname h then some h else none
        match splitCharAux ':' auth [] with
        | [hc] => (checkHost hc).map (·, none)
        | [hc, pc] =>
            if pc.head? == some '0' then none
            else match checkHost hc, parsePort? pc with
              | some h, some p => some (h, some p)
              | _, _ => none
        | _ => none
  | _ => none

/-- True iff `raw` is a strict loopback origin (`http(s)://localhost|127.0.0.1|[::1][:<port>]`, no path/trailing slash). -/
def isLoopbackOrigin (raw : String) : Bool :=
  match Qed.Str.toChars raw with
  | 'h' :: 't' :: 't' :: 'p' :: ':' :: '/' :: '/' :: rest
  | 'h' :: 't' :: 't' :: 'p' :: 's' :: ':' :: '/' :: '/' :: rest => isLoopbackAuthChars true rest
  | _ => false

/-- Validate a declarative CORS origin for `env`. Wildcards, paths, trailing slashes, credentials,
    and control chars are rejected in all environments; non-`dev` environments require non-loopback `https://`. -/
def isValidCorsOrigin (env : DeployEnv) (raw : String) : Bool :=
  match env with
  | .dev =>
      isLoopbackOrigin raw || (parseHttpsHostPort? raw (allowTrailingSlash := false)).isSome
  | .preview | .staging | .prod =>
      match parseHttpsHostPort? raw (allowTrailingSlash := false) with
      | some (host, _) => !isLocalhostUrl raw && !isReservedLocalDomain host
      | none => false

/-- Validate a declarative Content-Security-Policy header value: non-empty, bounded length, no control chars,
    forbids `'unsafe-eval'`, plaintext `http:` sources, and wildcard `*` in `default-src`/`script-src`/`object-src`/`base-uri`. -/
def splitWsTokensAux : List Char → List Char → List (List Char)
  | [], [] => []
  | [], cur => [cur.reverse]
  | c :: cs, cur =>
      if c == ' ' || c == '\t' then
        if cur.isEmpty then splitWsTokensAux cs [] else cur.reverse :: splitWsTokensAux cs []
      else splitWsTokensAux cs (c :: cur)

def isValidCsp (raw : String) : Bool :=
  let cs := Qed.Str.toChars raw
  if cs.isEmpty || cs.length > 4096 || cs.any (fun c => c.toNat < 0x20 || c.toNat == 0x7F) then false
  else
    let dirs := (splitCharAux ';' cs []).filterMap fun seg =>
      match splitWsTokensAux seg [] with
      | [] => none
      | name :: toks => some (name.map asciiToLower, toks.map (·.map asciiToLower))
    !dirs.isEmpty && dirs.all fun (name, toks) =>
      let strictDir := [Qed.Str.toChars "default-src", Qed.Str.toChars "script-src",
        Qed.Str.toChars "object-src", Qed.Str.toChars "base-uri"].contains name
      !toks.isEmpty && toks.all fun tok =>
        tok != Qed.Str.toChars "'unsafe-eval'" &&
        tok != Qed.Str.toChars "http:" &&
        tok.take 7 != Qed.Str.toChars "http://" &&
        (!strictDir || tok != ['*'])

structure RateLimitSpec where
  (requests : Nat)
  (windowMs : Nat := 1000)
  (burst : Nat)
deriving Inhabited, DecidableEq

def maxRateLimitWindowMs : Nat := 86400000 * 30
def maxRateLimitRules : Nat := 8
def maxTrustedProxyHops : Nat := 8
def isValidRateLimit (rl : RateLimitSpec) : Bool :=
  1 ≤ rl.requests && rl.requests ≤ 1000000 &&
  1 ≤ rl.windowMs && rl.windowMs ≤ maxRateLimitWindowMs &&
  1 ≤ rl.burst && rl.burst ≤ 10000000
def noDupNats : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupNats xs
def isValidRateLimits (rls : List RateLimitSpec) : Bool :=
  rls.length ≤ maxRateLimitRules && rls.all isValidRateLimit && noDupNats (rls.map (·.windowMs))
def isValidProxyHops (h : Nat) : Bool := h ≤ maxTrustedProxyHops

/-- Resolve the active compiled-in auth public origin for the current execution mode and environment.
    In production binaries, `origins.dev` is compiled as `none`, so even `--dev` cannot enable dev origins. -/
def resolveAuthOrigin (origins : EnvMap (Option String)) (devMode : Bool) (activeEnv? : Option DeployEnv) : Option String :=
  origins.resolveActive devMode activeEnv?

/-- Validate a safe project-relative path (no leading `/`/`-`, no `..`/`.`/`~` segments, no trailing `/`, no control/query/backslash chars). -/
def isValidRelProjectPath (raw : String) : Bool :=
  let cs := Qed.Str.toChars raw
  if cs.isEmpty || Env.hasCtrlOrWs raw "\\?#" (forbidWs := false) then false
  else match cs with
    | '/' :: _ | '-' :: _ => false
    | _ =>
        let segs := splitCharAux '/' cs []
        !segs.isEmpty && segs.all fun seg =>
          !seg.isEmpty && seg != ['.'] && seg != ['.', '.'] && seg != ['~']

def isValidTsClientPath (raw : String) : Bool :=
  isValidRelProjectPath raw &&
  match (splitCharAux '/' (Qed.Str.toChars raw) []).getLast? with
  | some last => last.length > 3 && last.drop (last.length - 3) == ['.', 't', 's']
  | none => false

/-- Resolve the active compiled-in CORS allowlist for the current execution mode and environment.
    In production binaries, `origins.dev` is compiled as `#[]`, so even `--dev` cannot enable dev origins. -/
def resolveCorsOrigins (origins : EnvMap (Array String)) (devMode : Bool) (activeEnv? : Option DeployEnv) : Option String :=
  let arr := origins.resolveActive devMode activeEnv?
  if arr.isEmpty then none else some (Qed.Str.intercalate "," arr.toList)

theorem isValidCorsOrigin_rejects_wildcard (e : DeployEnv) : isValidCorsOrigin e "*" = false := by
  cases e <;> decide

theorem isValidCorsOrigin_prod_rejects_http_localhost :
    isValidCorsOrigin .prod "http://localhost:5173" = false ∧
    isValidCorsOrigin .prod "https://localhost:5173" = false ∧
    isValidCorsOrigin .dev "http://localhost:5173" = true := by decide

theorem isValidRelProjectPath_rejects_traversal :
    isValidRelProjectPath "../escape.ts" = false ∧
    isValidRelProjectPath "/etc/passwd" = false ∧
    isValidTsClientPath ".ts" = false ∧
    isValidTsClientPath "web/src/api.ts" = true := by decide

theorem resolveCorsOrigins_dev_stripped_even_with_devFlag (m : EnvMap (Array String)) (e? : Option DeployEnv)
    (hdev : m.dev = #[]) : resolveCorsOrigins m true e? = none := by
  simp [resolveCorsOrigins, EnvMap.resolveActive, hdev]

theorem resolveCorsOrigins_nondev_ignores_dev_env (m : EnvMap (Array String)) :
    resolveCorsOrigins m false (some .dev) = resolveCorsOrigins m false (some .prod) := rfl

theorem isValidCsp_rejects_unsafe_eval_and_wildcards :
    isValidCsp "default-src 'self'; script-src 'unsafe-eval'" = false ∧
    isValidCsp "script-src *" = false ∧
    isValidCsp "default-src http://example.com" = false ∧
    isValidCsp "default-src 'self'\r\nX-Bad: 1" = false ∧
    isValidCsp "default-src 'none'" = true := by decide

theorem resolveAuthOrigin_dev_stripped (m : EnvMap (Option String)) (e? : Option DeployEnv)
    (hdev : m.dev = none) : resolveAuthOrigin m true e? = none := by
  simp [resolveAuthOrigin, EnvMap.resolveActive, hdev]

theorem resolveAuthOrigin_nondev_ignores_dev_env (m : EnvMap (Option String)) :
    resolveAuthOrigin m false (some .dev) = resolveAuthOrigin m false (some .prod) := rfl

theorem isValidRateLimits_rejects_dup_window_and_zero :
    isValidRateLimits [{ requests := 10, windowMs := 1000, burst := 10 }, { requests := 20, windowMs := 1000, burst := 20 }] = false ∧
    isValidRateLimits [{ requests := 0, windowMs := 1000, burst := 1 }] = false ∧
    isValidRateLimits [{ requests := 10, windowMs := 0, burst := 10 }] = false ∧
    isValidRateLimits [{ requests := 10, windowMs := 1000, burst := 10 }, { requests := 100, windowMs := 60000, burst := 100 }] = true := by cbv

end Qed.Cloud

end
