module
prelude
public import Qed.Prelude
public import Qed.Field
public import Qed.Json.Lawful
public import Qed.Proto.Lawful
public import Qed.Dict
public import Qed.Router.Basic
public import Qed.Collection
public import Qed.Server.Db.Core
import Init.Data.UInt.Lemmas
import Init.Data.String.Lemmas
import Init.Data.List.Sublist

@[expose] public section

namespace Qed.Server.Net

/-! ## Shared Byte, ASCII Case-Insensitive & Big-Endian Helpers -/

@[inline] def isOwsByte (b : UInt8) : Bool := b == 32 || b == 9
@[inline] def isAsciiWsByte (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13
@[inline] def asciiLowerByte (b : UInt8) : UInt8 := if b >= 65 && b <= 90 then b ||| 32 else b

@[specialize 1] def rtrimPosGo (p : UInt8 → Bool) (s : String) (lo j : Nat) (hj : j ≤ s.utf8ByteSize) : Nat → Nat
  | 0 => j
  | rem + 1 => if _ : lo < j then if p (s.getUTF8Byte ⟨j - 1⟩ (show j - 1 < s.utf8ByteSize by omega)) then rtrimPosGo p s lo (j - 1) (by omega) rem else j else j

@[inline] def rtrimPos (p : UInt8 → Bool) (s : String) (lo j : Nat) (hj : j ≤ s.utf8ByteSize) : Nat :=
  rtrimPosGo p s lo j hj (j - lo)

@[specialize 1] def ltrimPosGo (p : UInt8 → Bool) (s : String) (i hiCap : Nat) (hhi : hiCap ≤ s.utf8ByteSize) : Nat → Nat
  | 0 => i
  | rem + 1 => if h : i < hiCap then if p (s.getUTF8Byte ⟨i⟩ (Nat.lt_of_lt_of_le h hhi)) then ltrimPosGo p s (i + 1) hiCap hhi rem else i else i

@[inline] def ltrimPos (p : UInt8 → Bool) (s : String) (i hiCap : Nat) (hhi : hiCap ≤ s.utf8ByteSize) : Nat :=
  ltrimPosGo p s i hiCap hhi (hiCap - i)

@[inline] def trimRangeBytes (p : UInt8 → Bool) (s : String) (lo0 hi0 : Nat) : Nat × Nat :=
  let hiCap := min hi0 s.utf8ByteSize
  let lo := ltrimPos p s lo0 hiCap (Nat.min_le_right _ _)
  (lo, rtrimPos p s lo hiCap (Nat.min_le_right _ _))

@[inline] def trimWsRange (s : String) (lo hi : Nat) : Nat × Nat := trimRangeBytes isAsciiWsByte s lo hi
@[inline] def trimOwsRange (s : String) (lo hi : Nat) : Nat × Nat := trimRangeBytes isOwsByte s lo hi

@[inline] def trimBy (p : UInt8 → Bool) (s : String) : String :=
  let (lo, hi) := trimRangeBytes p s 0 s.utf8ByteSize
  Qed.Str.sliceBytes s lo hi
def trimWs  (s : String) : String := trimBy isAsciiWsByte s
def trimOws (s : String) : String := trimBy isOwsByte s

def findByteInRangeGo (s : String) (hiCap : Nat) (hhi : hiCap ≤ s.utf8ByteSize) (target : UInt8) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 => if h : i < hiCap then if s.getUTF8Byte ⟨i⟩ (Nat.lt_of_lt_of_le h hhi) == target then some i else findByteInRangeGo s hiCap hhi target (i + 1) rem else none

@[inline] def findByteInRange (s : String) (start hi : Nat) (target : UInt8) : Option Nat :=
  let hiCap := min hi s.utf8ByteSize
  findByteInRangeGo s hiCap (Nat.min_le_right _ _) target start (hiCap - start)
@[inline] def findByte (s : String) (start : Nat) (target : UInt8) : Option Nat := findByteInRange s start s.utf8ByteSize target

@[specialize 1] def allBytesInRangeGo (p : UInt8 → Bool) (s : String) (i : Nat) : Nat → Bool
  | 0 => true | rem + 1 => if h : i < s.utf8ByteSize then if p (s.getUTF8Byte ⟨i⟩ h) then allBytesInRangeGo p s (i + 1) rem else false else false
@[inline] def allBytesInRange (p : UInt8 → Bool) (s : String) (lo hi : Nat) : Bool := allBytesInRangeGo p s lo (min hi s.utf8ByteSize - lo)

def eqRangeGo (ci : Bool) (a : String) (aLo : Nat) (b : String) (bLo : Nat) (k : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
      if h : aLo + k < a.utf8ByteSize ∧ bLo + k < b.utf8ByteSize then
        let ba := a.getUTF8Byte ⟨aLo + k⟩ h.1; let bb := b.getUTF8Byte ⟨bLo + k⟩ h.2
        if (if ci then asciiLowerByte ba == asciiLowerByte bb else ba == bb) then eqRangeGo ci a aLo b bLo (k + 1) rem else false
      else false

@[inline] def eqRange (ci : Bool) (a : String) (aLo aHi : Nat) (b : String) (bLo bHi : Nat) : Bool :=
  aLo ≤ aHi && bLo ≤ bHi && aHi - aLo == bHi - bLo && aHi ≤ a.utf8ByteSize && bHi ≤ b.utf8ByteSize && eqRangeGo ci a aLo b bLo 0 (aHi - aLo)
@[inline] def eqCIRange (a : String) (aLo aHi : Nat) (b : String) (bLo bHi : Nat) : Bool := eqRange true a aLo aHi b bLo bHi
@[inline] def eqCI (a b : String) : Bool := a.utf8ByteSize == b.utf8ByteSize && eqCIRange a 0 a.utf8ByteSize b 0 b.utf8ByteSize
@[inline] def eqBytesRange (a : String) (aLo aHi : Nat) (b : String) (bLo bHi : Nat) : Bool := eqRange false a aLo aHi b bLo bHi
@[inline] def eqBytesAt (s : String) (off : Nat) (lit : String) : Bool := eqBytesRange s off (off + lit.utf8ByteSize) lit 0 lit.utf8ByteSize

@[inline] def appendByteSlice (dst src : ByteArray) : ByteArray := if src.size == 0 then dst else src.copySlice 0 dst dst.size src.size false
@[inline] def pushStr (dst : ByteArray) (s : String) : ByteArray := appendByteSlice dst s.toByteArray
@[inline] def pushU16BE (ba : ByteArray) (n : Nat) : ByteArray := (ba.push (UInt8.ofNat ((n >>> 8) &&& 0xFF))).push (UInt8.ofNat (n &&& 0xFF))
@[inline] def pushU32BE (ba : ByteArray) (n : Nat) : ByteArray := pushU16BE (pushU16BE ba (n >>> 16)) n
@[inline] def readU16BE (ba : ByteArray) (off : Nat) : Option Nat :=
  if h : off + 1 < ba.size then some (((ba[off]'(by omega)).toNat <<< 8) ||| (ba[off + 1]'h).toNat) else none
@[inline] def readU32BE (ba : ByteArray) (off : Nat) : Option Nat :=
  if h : off + 3 < ba.size then some (((ba[off]'(by omega)).toNat <<< 24) ||| ((ba[off + 1]'(by omega)).toNat <<< 16) ||| ((ba[off + 2]'(by omega)).toNat <<< 8) ||| (ba[off + 3]'h).toNat) else none
def merklePad64 (msg : ByteArray) : ByteArray :=
  let (bitLen, rem) : UInt64 × Nat := ((UInt64.ofNat msg.size) * 8, (msg.size + 1) % 64)
  pushU32BE (pushU32BE (ByteArray.mk (msg.data.push 0x80 ++ Array.replicate (if rem ≤ 56 then 56 - rem else 120 - rem) 0)) (bitLen >>> 32).toNat) bitLen.toNat
def parseStrictU64RangeGo (s : String) (hi : Nat) (hhi : hi ≤ s.utf8ByteSize) (maxVal : UInt64) (i : Nat) (acc : UInt64) : Nat → Option Nat
  | 0 => some acc.toNat
  | rem + 1 =>
      if h : i < hi then
        let b := s.getUTF8Byte ⟨i⟩ (Nat.lt_of_lt_of_le h hhi)
        if b >= 48 && b <= 57 then let d : UInt64 := (b - 48).toUInt64; if d > maxVal || acc > (maxVal - d) / 10 then none else parseStrictU64RangeGo s hi hhi maxVal (i + 1) (acc * 10 + d) rem else none
      else some acc.toNat

def parseStrictU64Range (s : String) (lo0 hi0 : Nat) (maxVal : UInt64) : Option Nat :=
  let (lo, hi0') := trimRangeBytes isOwsByte s lo0 hi0; let hi := min hi0' s.utf8ByteSize
  if lo >= hi then none
  else parseStrictU64RangeGo s hi (Nat.min_le_right _ _) maxVal lo 0 (hi - lo)
def extractBearer (authHdr : String) : Option String :=
  let (lo, hi) := trimWsRange authHdr 0 authHdr.utf8ByteSize
  if hi - lo >= 7 && eqCIRange authHdr lo (lo + 7) "bearer " 0 7 then
    let (tLo, tHi) := trimWsRange authHdr (lo + 7) hi; if tLo >= tHi then none else some (Qed.Str.sliceBytes authHdr tLo tHi)
  else none

end Qed.Server.Net

namespace Qed.Server
open Qed.Server.Net

/-! ## Structured Server Errors (`ApiError`) & Request Context (`RequestCtx`) -/

structure ApiError where (code : Nat := 400) (message : String) deriving Inhabited, DecidableEq, Repr

namespace ApiError
def badRequest   (msg : String) : ApiError := ⟨400, msg⟩
def unauthorized (msg : String := "unauthorized") : ApiError := ⟨401, msg⟩
def forbidden    (msg : String := "forbidden") : ApiError := ⟨403, msg⟩
def notFound     (msg : String := "not found") : ApiError := ⟨404, msg⟩
def internal     (msg : String) : ApiError := ⟨500, msg⟩
def httpStatus   (e : ApiError) : UInt32 := if 400 ≤ e.code && e.code < 600 then e.code.toUInt32 else 400
def wireMessage  (e : ApiError) (devMode : Bool) : String :=
  if !devMode && 500 ≤ e.httpStatus.toNat then "internal server error" else e.message
theorem wireMessage_prod_5xx (e : ApiError) (h : 500 ≤ e.httpStatus.toNat) :
    e.wireMessage false = "internal server error" := by simp [wireMessage, h]
instance : ToString ApiError := ⟨(·.message)⟩
instance : LawfulJson ApiError := .ofEquiv (fun e => (e.code, e.message)) (fun p => ⟨p.1, p.2⟩) (fun ⟨_, _⟩ => rfl)
instance : NonNullJson ApiError := ⟨nofun⟩
instance : LawfulProto ApiError := .ofEquiv (fun e => (e.code, e.message)) (fun p => ⟨p.1, p.2⟩) (fun ⟨_, _⟩ => rfl)
end ApiError

inductive AuthMethod where | none | session | bearer | oidcJwt deriving Inhabited, DecidableEq, Repr

/-- Typed caller identity carried inside `RequestCtx`. Only minted by framework
    authenticators (session/JWT/OIDC, verified `requires system(...)` HTTP routes, or `every` jobs). -/
inductive Principal where | anonymous | user (id : String) | system (name : String) deriving Inhabited, DecidableEq, Repr
def Principal.toSqlTag : Principal → String | .anonymous => "" | .user id => "user:" ++ id | .system name => "system:" ++ name

end Qed.Server
end
public section
namespace Qed.Server

structure AuthToken where
  private mk ::
  (principal : Principal := .anonymous) (claims : List (String × String) := []) (authMethod : AuthMethod := .none)
deriving Inhabited, DecidableEq, Repr

namespace AuthToken
def anonymous : AuthToken := {}
@[reducible] def ofRaw (principal : Principal := .anonymous) (claims : List (String × String) := []) (authMethod : AuthMethod := .none) : AuthToken := { principal, claims, authMethod }
@[reducible] def ofUser (id : String) (claims : List (String × String) := []) (method : AuthMethod := .bearer) : AuthToken := { principal := .user id, claims, authMethod := method }
@[reducible] def ofPrincipal (p : Principal) : AuthToken := { principal := p }
@[simp, cbv_eval] theorem anonymous_principal : AuthToken.anonymous.principal = .anonymous := by rfl
@[simp, cbv_eval] theorem anonymous_claims : AuthToken.anonymous.claims = [] := by rfl
@[simp, cbv_eval] theorem anonymous_authMethod : AuthToken.anonymous.authMethod = .none := by rfl
@[simp, cbv_eval] theorem ofRaw_principal (p : Principal) (c : List (String × String)) (m : AuthMethod) : (AuthToken.ofRaw p c m).principal = p := by rfl
@[simp, cbv_eval] theorem ofRaw_claims (p : Principal) (c : List (String × String)) (m : AuthMethod) : (AuthToken.ofRaw p c m).claims = c := by rfl
@[simp, cbv_eval] theorem ofRaw_authMethod (p : Principal) (c : List (String × String)) (m : AuthMethod) : (AuthToken.ofRaw p c m).authMethod = m := by rfl
@[simp, cbv_eval] theorem ofUser_principal (id : String) (c : List (String × String)) (m : AuthMethod) : (AuthToken.ofUser id c m).principal = .user id := by rfl
@[simp, cbv_eval] theorem ofUser_claims (id : String) (c : List (String × String)) (m : AuthMethod) : (AuthToken.ofUser id c m).claims = c := by rfl
@[simp, cbv_eval] theorem ofUser_authMethod (id : String) (c : List (String × String)) (m : AuthMethod) : (AuthToken.ofUser id c m).authMethod = m := by rfl
@[simp, cbv_eval] theorem ofPrincipal_principal (p : Principal) : (AuthToken.ofPrincipal p).principal = p := by rfl
@[simp, cbv_eval] theorem ofPrincipal_claims (p : Principal) : (AuthToken.ofPrincipal p).claims = [] := by rfl
@[simp, cbv_eval] theorem ofPrincipal_authMethod (p : Principal) : (AuthToken.ofPrincipal p).authMethod = .none := by rfl
private def dedupClaimsFirst : List (String × String) → List String → List (String × String)
  | [], _ => []
  | (k, v) :: rest, seen => if seen.contains k then dedupClaimsFirst rest seen else (k, v) :: dedupClaimsFirst rest (k :: seen)
def rlsClaimsJson (tok : AuthToken) : String :=
  if tok.claims.isEmpty then "{}" else Json.render (.obj ((dedupClaimsFirst tok.claims []).map fun (k, v) => (k, .str v)))
def rlsSessionTriple (tok : AuthToken) : Option String × String × String :=
  (match tok.principal with | .user id => if id.isEmpty then none else some id | _ => none, tok.principal.toSqlTag, tok.rlsClaimsJson)
theorem rlsClaimsJson_anonymous : AuthToken.anonymous.rlsClaimsJson = "{}" := by unfold anonymous rlsClaimsJson; rfl
theorem rlsSessionTriple_nonUser_none (name : String) :
    AuthToken.anonymous.rlsSessionTriple.1 = none ∧ (AuthToken.ofPrincipal (.system name)).rlsSessionTriple.1 = none ∧ (AuthToken.ofUser "").rlsSessionTriple.1 = none := ⟨rfl, rfl, rfl⟩
end AuthToken

end Qed.Server
end
@[expose] public section
namespace Qed.Server
open Qed.Server.Net

structure RequestCtx where
  (headers cookies : List (String × String) := []) (bearerToken : Option String := none)
  (auth : AuthToken := AuthToken.anonymous) (clientIp : String := "127.0.0.1") (connId query body : String := "")
deriving Inhabited, BEq

namespace RequestCtx
def principal (ctx : RequestCtx) : Principal := ctx.auth.principal
def userId (ctx : RequestCtx) : Option String := match ctx.auth.principal with | .user id => some id | _ => none
def claims (ctx : RequestCtx) : List (String × String) := ctx.auth.claims
def authMethod (ctx : RequestCtx) : AuthMethod := ctx.auth.authMethod
def withAuth (ctx : RequestCtx) (tok : AuthToken) : RequestCtx := { ctx with auth := tok }
def forPrincipal (p : Principal) : RequestCtx := { auth := AuthToken.ofPrincipal p }
def forUser (id : String) (claims : List (String × String) := []) (method : AuthMethod := .bearer) : RequestCtx := { auth := AuthToken.ofUser id claims method }
@[simp, cbv_eval] theorem principal_withAuth (ctx : RequestCtx) (tok : AuthToken) : (ctx.withAuth tok).principal = tok.principal := by rfl
@[simp, cbv_eval] theorem principal_forPrincipal (p : Principal) : (forPrincipal p).principal = p := by unfold forPrincipal principal AuthToken.ofPrincipal; rfl
@[simp, cbv_eval] theorem principal_forUser (id : String) (cs : List (String × String)) (m : AuthMethod) : (forUser id cs m).principal = .user id := by unfold forUser principal AuthToken.ofUser; rfl
@[simp, cbv_eval] theorem userId_forUser (id : String) (cs : List (String × String)) (m : AuthMethod) : (forUser id cs m).userId = some id := by unfold forUser userId AuthToken.ofUser; rfl
@[simp, cbv_eval] theorem userId_forPrincipal_system (name : String) : (forPrincipal (.system name)).userId = none := by unfold forPrincipal userId AuthToken.ofPrincipal; rfl
@[simp, cbv_eval] theorem userId_forPrincipal_anonymous : (forPrincipal .anonymous).userId = none := by unfold forPrincipal userId AuthToken.ofPrincipal; rfl
def header (ctx : RequestCtx) (name : String) : Option String := (ctx.headers.find? fun (k, _) => eqCI k name).map Prod.snd
def cookie (ctx : RequestCtx) (name : String) : Option String := ctx.cookies.lookup name
def claim (ctx : RequestCtx) (name : String) : Option String := Qed.lookupClaim ctx.claims name
def hasClaim (ctx : RequestCtx) (name expected : String) : Bool := ctx.claim name == some expected
def isAuthenticated (ctx : RequestCtx) : Bool := ctx.userId.isSome
def isSession (ctx : RequestCtx) : Bool := ctx.userId.isSome && ctx.authMethod == .session
def emailVerified (ctx : RequestCtx) : Bool := ctx.claim "email_verified" == some "true"
def queryParams (ctx : RequestCtx) : List (String × String) := Qed.parseQueryParams ctx.query
def queryParam (ctx : RequestCtx) (key : String) : Option String := ctx.queryParams.lookup key
def parseJson (ctx : RequestCtx) (α : Type) [FromJson α] (maxDepth : Nat := 64) : Except ApiError α :=
  ((Json.parse ctx.body maxDepth).bind FromJson.fromJson).mapError fun e => ApiError.badRequest s!"invalid JSON body: {e}"
end RequestCtx

/-! ## Validated HTTPS Webhook URLs & CRLF Header / Cookie Injection Closure -/

abbrev isValidWebhookUrl (s : String) : Bool :=
  Qed.Str.startsWith s "https://" && Qed.isSafeUrl s && (Qed.Str.toChars s).all fun c => c != '\\'
abbrev WebhookUrl := Qed.Field (fun s : String => isValidWebhookUrl s = true)
@[match_pattern] abbrev WebhookUrl.make (raw : String) (valid : isValidWebhookUrl raw = true := by decide) : WebhookUrl := Qed.Field.mk raw valid
@[inline] def WebhookUrl.parse? (raw : String) : Option WebhookUrl := Qed.Field.parse? (fun s => isValidWebhookUrl s = true) raw
@[inline] def WebhookUrl.parse (raw : String) : Except String WebhookUrl := Qed.Field.parse (fun s => isValidWebhookUrl s = true) "invalid WebhookUrl: expected safe https:// URL" raw
abbrev WebhookUrl.raw (u : WebhookUrl) : String := u.val
abbrev WebhookUrl.valid (u : WebhookUrl) : isValidWebhookUrl u.raw = true := u.ok

theorem WebhookUrl.isSafeUrl (u : WebhookUrl) : Qed.isSafeUrl u.raw = true := by
  have h := u.valid; simp only [isValidWebhookUrl, Bool.and_eq_true] at h; exact h.1.2

instance : Qed.ToHref WebhookUrl := ⟨fun u => ⟨u.raw, u.isSafeUrl⟩⟩

@[inline] def isSafeHeaderByte (b : UInt8) : Bool := b >= 32 && b != 127
@[inline] def isSafeCookieAtomByte (b : UInt8) : Bool := b >= 33 && b != 127 && b != 59 && b != 61 && b != 44 && b != 34
@[inline] def isSafeCookieValByte (b : UInt8) : Bool := b >= 32 && b != 127 && b != 59
@[specialize 1] def findUnsafeAsciiByte (p : UInt8 → Bool) (s : String) (i : Nat) : Option Nat :=
  if h : i < s.utf8ByteSize then if p (s.getUTF8Byte ⟨i⟩ h) then findUnsafeAsciiByte p s (i + 1) else some i else none
termination_by s.utf8ByteSize - i
@[specialize 1] def filterAsciiCopy (p : UInt8 → Bool) (src : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i < src.size then let b := src[i]; filterAsciiCopy p src (i + 1) (if p b then out.push b else out) else out
termination_by src.size - i
def filterAsciiChars (p : UInt8 → Bool) (s : String) : String :=
  String.ofList ((Qed.Str.toChars s).filter fun c => decide (c.toNat ≥ 128) || p (UInt8.ofNat c.toNat))
@[inline] def filterAsciiBytesFast (p : UInt8 → Bool) (s : String) : String :=
  match findUnsafeAsciiByte p s 0 with
  | none => s
  | some _ => let src := s.toByteArray; (String.fromUTF8? (filterAsciiCopy p src 0 (ByteArray.emptyWithCapacity src.size))).getD ""
@[inline] def pushFilteredAscii (p : UInt8 → Bool) (dst : ByteArray) (s : String) : ByteArray :=
  match findUnsafeAsciiByte p s 0 with
  | none => appendByteSlice dst s.toByteArray
  | some _ => filterAsciiCopy p s.toByteArray 0 dst

private theorem filter_flatMap_utf8 (p : UInt8 → Bool) (hpHi : ∀ b : UInt8, b.toNat ≥ 128 → p b = true) :
    ∀ cs : List Char, (cs.flatMap String.utf8EncodeChar).filter p =
      (cs.filter fun c => decide (c.toNat ≥ 128) || p (UInt8.ofNat c.toNat)).flatMap String.utf8EncodeChar
  | [] => rfl
  | c :: cs => by
      simp only [List.flatMap_cons, List.filter_append, List.filter_cons, filter_flatMap_utf8 p hpHi cs]
      by_cases hc : c.toNat ≤ 127
      · have hge : ¬ c.toNat ≥ 128 := by omega
        rw [utf8EncodeChar_le_127 c hc]; simp only [hge, decide_false, Bool.false_or, List.filter_cons, List.filter_nil]
        cases p (UInt8.ofNat c.toNat) <;> simp [utf8EncodeChar_le_127 c hc]
      · have hge : c.toNat ≥ 128 := by omega
        have hall : (String.utf8EncodeChar c).filter p = String.utf8EncodeChar c :=
          List.filter_eq_self.2 fun b hb => hpHi b (utf8EncodeChar_gt_127 c (by omega) b hb)
        simp [hge, hall]

private theorem findUnsafeAsciiByte_none (p : UInt8 → Bool) (s : String) (i : Nat) (h : findUnsafeAsciiByte p s i = none) :
    ∀ k, i ≤ k → (hk : k < s.toByteArray.size) → p s.toByteArray[k] = true := by
  fun_induction findUnsafeAsciiByte p s i with
  | case1 i hi hpi ih => intro k hle hk; exact if heq : k = i then heq ▸ hpi else ih h k (by omega) hk
  | case2 => cases h
  | case3 i hge => intro k hle hk; exact absurd (Nat.lt_of_le_of_lt hle hk) hge

private theorem filterAsciiCopy_eq (p : UInt8 → Bool) (src : ByteArray) (i : Nat) (out : ByteArray) :
    (filterAsciiCopy p src i out).data.toList = out.data.toList ++ (src.data.toList.drop i).filter p := by
  fun_induction filterAsciiCopy p src i out with
  | case1 i out hi b ih =>
      rw [List.drop_eq_getElem_cons (show i < src.data.toList.length from hi), List.filter_cons]
      have hget : src.data.toList[i]'(show i < src.data.toList.length from hi) = b := rfl
      rw [hget]
      cases hp : p b
      · simpa [hp] using ih
      · simpa [hp, ByteArray.data_push, List.append_assoc] using ih
  | case2 i out hge => rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)]; simp

private theorem filterAsciiBytesFast_eq_chars (p : UInt8 → Bool) (hpHi : ∀ b : UInt8, b.toNat ≥ 128 → p b = true) (s : String) :
    filterAsciiBytesFast p s = filterAsciiChars p s := by
  unfold filterAsciiBytesFast filterAsciiChars; rw [Qed.Str.toChars_eq_toList]
  cases h : findUnsafeAsciiByte p s 0 with
  | none =>
      have hallB : ∀ b ∈ s.toByteArray.data.toList, p b = true := fun b hb =>
        let ⟨k, hk, heq⟩ := Array.mem_iff_getElem.1 (Array.mem_def.2 hb)
        heq ▸ findUnsafeAsciiByte_none p s 0 h k (Nat.zero_le _) hk
      have hallC : ∀ c ∈ s.toList, (decide (c.toNat ≥ 128) || p (UInt8.ofNat c.toNat)) = true := fun c hc => by
        by_cases hle : c.toNat ≤ 127
        · have hbMem : UInt8.ofNat c.toNat ∈ s.toByteArray.data.toList := by
            rw [string_toByteArray_data, List.mem_flatMap]; exact ⟨c, hc, by rw [utf8EncodeChar_le_127 c hle]; exact .head _⟩
          simp [hallB _ hbMem]
        · simp [show c.toNat ≥ 128 by omega]
      rw [List.filter_eq_self.2 hallC, String.ofList_toList]
  | some _ =>
      dsimp only
      let filt := s.toList.filter fun c => decide (c.toNat ≥ 128) || p (UInt8.ofNat c.toNat)
      have hba : filterAsciiCopy p s.toByteArray 0 (ByteArray.emptyWithCapacity s.toByteArray.size) = (String.ofList filt).toByteArray := by
        apply ByteArray.ext; apply Array.ext'
        rw [filterAsciiCopy_eq, ByteArray.emptyWithCapacity, List.drop_zero,
          string_toByteArray_data, filter_flatMap_utf8 p hpHi, string_toByteArray_data, String.toList_ofList]
        rfl
      rw [hba]; unfold String.fromUTF8?; rw [dite_eq_left (String.ofList filt).isValidUTF8]; rfl

private theorem u8_ne_of_ge128 {b : UInt8} (hb : b.toNat ≥ 128) (k : UInt8) (hk : k.toNat < 128 := by decide) : b ≠ k :=
  fun h => by subst h; omega

def sanitizeHeader (s : String) : String := filterAsciiChars isSafeHeaderByte s
def sanitizeHeaderFast (s : String) : String := filterAsciiBytesFast isSafeHeaderByte s
@[csimp] theorem sanitizeHeader_eq_fast : @sanitizeHeader = @sanitizeHeaderFast := by
  funext s; exact (filterAsciiBytesFast_eq_chars isSafeHeaderByte (fun b hb => by
    simp only [isSafeHeaderByte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨UInt8.le_iff_toNat_le.2 (by change 32 ≤ b.toNat; omega), u8_ne_of_ge128 hb 127⟩) s).symm

def defaultCsp : String := "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; object-src 'none'; base-uri 'none'; form-action 'self'; frame-ancestors 'none'; require-trusted-types-for 'script'"

def reservedEnvNames : List String :=
  ["QED_DEPLOY_ENV", "PORT", "HOST", "PATH", "GOOGLE_APPLICATION_CREDENTIALS", "QED_INSECURE_SKIP_TLS_VERIFY", "QED_CA_CERT_FILE", "QED_GCP_TOKEN_URL", "QED_GCP_METADATA_URL",
   "QED_GCP_TOKEN", "QED_CSP", "QED_PUBLIC_ORIGIN", "QED_ALLOWED_ORIGINS", "QED_RPC_ALLOWED_ORIGINS", "QED_WS_ALLOWED_ORIGINS", "QED_AUTH_SECRET", "QED_AUTH_SECRET_PREV",
   "QED_AUTH_REQUIRE_EXP", "QED_HOST", "QED_WORKERS", "QED_BLOCKING_THREADS", "QED_RATE_LIMIT_RPS", "QED_RATE_LIMIT_BURST", "QED_AUTO_MIGRATE", "QED_PG_BIN_DIR", "QED_LOCAL_PG_URL"]
def isValidEnvVarName (s : String) : Bool :=
  let isA (c : Char) := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_'
  let u := Qed.Str.toUpper s
  match Qed.Str.toChars s with
  | [] => false
  | first :: rest => rest.length < 128 && isA first && rest.all (fun c => isA c || ('0' ≤ c && c ≤ '9')) &&
      !(reservedEnvNames.contains u || ["K_", "LD_", "DYLD_", "SSL_CERT_", "CLOUD_RUN_", "QED_EXT_"].any (Qed.Str.startsWith u ·))

def NoCrlf (s : String) : Prop := ∀ c ∈ s.toList, c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '\x00'
private theorem noCrlf_of_bytePred (p : UInt8 → Bool) (hp : p 13 = false ∧ p 10 = false ∧ p 0 = false) (s : String) (hall : ∀ b ∈ s.toByteArray.data.toList, p b = true) : NoCrlf s :=
  let ofB (b : UInt8) (hb : b.toNat < 128) (hpb : p b = false) := Db.noAsciiChar_of_bytes b hb s (List.all_eq_true.2 fun x hx => bne_iff_ne.2 fun heq => by subst heq; have := hall x hx; rw [hpb] at this; cases this)
  fun c hc => ⟨ofB 13 (by decide) hp.1 c hc, ofB 10 (by decide) hp.2.1 c hc, ofB 0 (by decide) hp.2.2 c hc⟩
private theorem filterAsciiChars_no_crlf (p : UInt8 → Bool) (hp : p 13 = false ∧ p 10 = false ∧ p 0 = false) (s : String) : NoCrlf (filterAsciiChars p s) := by
  intro c hc; unfold filterAsciiChars at hc; rw [String.toList_ofList, List.mem_filter] at hc
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp [hp.1, hp.2.1, hp.2.2] at hc)
theorem header_no_crlf (s : String) : ∀ c ∈ (sanitizeHeader s).toList, c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '\x00' := filterAsciiChars_no_crlf isSafeHeaderByte (by decide) s

inductive SameSite where | lax | strict | none deriving Inhabited, DecidableEq
def SameSite.render : SameSite → String | .lax => "Lax" | .strict => "Strict" | .none => "None"
def sanitizeCookieName (s : String) : String := filterAsciiChars isSafeCookieAtomByte s
def sanitizeCookieNameFast (s : String) : String := filterAsciiBytesFast isSafeCookieAtomByte s
@[csimp] theorem sanitizeCookieName_eq_fast : @sanitizeCookieName = @sanitizeCookieNameFast := by
  funext s; exact (filterAsciiBytesFast_eq_chars isSafeCookieAtomByte (fun b hb => by
    simp only [isSafeCookieAtomByte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨UInt8.le_iff_toNat_le.2 (by change 33 ≤ b.toNat; omega), u8_ne_of_ge128 hb 127⟩,
      u8_ne_of_ge128 hb 59⟩, u8_ne_of_ge128 hb 61⟩, u8_ne_of_ge128 hb 44⟩, u8_ne_of_ge128 hb 34⟩) s).symm
def sanitizeCookieVal (s : String) : String := filterAsciiChars isSafeCookieValByte s
def sanitizeCookieValFast (s : String) : String := filterAsciiBytesFast isSafeCookieValByte s
@[csimp] theorem sanitizeCookieVal_eq_fast : @sanitizeCookieVal = @sanitizeCookieValFast := by
  funext s; exact (filterAsciiBytesFast_eq_chars isSafeCookieValByte (fun b hb => by
    simp only [isSafeCookieValByte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨⟨UInt8.le_iff_toNat_le.2 (by change 32 ≤ b.toNat; omega), u8_ne_of_ge128 hb 127⟩, u8_ne_of_ge128 hb 59⟩) s).symm
@[inline] def pushSanitizedCookieName (dst : ByteArray) (s : String) : ByteArray := pushFilteredAscii isSafeCookieAtomByte dst s
@[inline] def pushSanitizedCookieVal  (dst : ByteArray) (s : String) : ByteArray := pushFilteredAscii isSafeCookieValByte dst s

def isHostCookieName (s : String) : Bool := s.utf8ByteSize >= 7 && eqCIRange s 0 7 "__host-" 0 7
def isSecureCookieName (s : String) : Bool := s.utf8ByteSize >= 9 && eqCIRange s 0 9 "__secure-" 0 9
def isValidCookieDomain (d : String) : Bool :=
  let raw := match Qed.Str.toChars d with | '.' :: rest => rest | xs => xs
  let rec splitDot (cur : List Char) : List Char → List (List Char)
    | [] => [cur.reverse] | '.' :: rest => cur.reverse :: splitDot [] rest | c :: rest => splitDot (c :: cur) rest
  let okLbl (ls : List Char) : Bool := !ls.isEmpty && ls.length ≤ 63 && ls.head? != some '-' && ls.getLast? != some '-' &&
    ls.all fun c => ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-'
  !raw.isEmpty && raw.length ≤ 253 &&
    let lbls := splitDot [] raw
    lbls.length ≥ 2 && lbls.all okLbl && (lbls.getLast?.map fun ts => ts.length ≥ 2 && !ts.all fun c => '0' ≤ c && c ≤ '9').getD false

structure SetCookie where
  (name value : String) (path : String := "/") (httpOnly : Bool := true)
  (sameSite : SameSite := .lax) (secure : Bool := false) (maxAge? : Option Nat := none) (domain? : Option String := none)
deriving Inhabited

namespace SetCookie
def mkSafe (name value : String) (maxAge? : Option Nat := none) (secure : Bool := false) (httpOnly : Bool := true) (sameSite : SameSite := .lax) (path : String := "/") : SetCookie :=
  { name, value, path, httpOnly, sameSite, secure, maxAge? }
def clear (name : String) (path : String := "/") (secure : Bool := true) : SetCookie :=
  let sName := sanitizeCookieName name; let isHost := isHostCookieName sName
  { name, value := "", path := if isHost then "/" else path, httpOnly := true, sameSite := .lax, secure := secure || isHost || isSecureCookieName sName, maxAge? := some 0, domain? := none }
def effectiveDomain? (c : SetCookie) : Option String :=
  if isHostCookieName (sanitizeCookieName c.name) then none else c.domain?.bind fun d => let sd := sanitizeCookieVal d; if isValidCookieDomain sd then some sd else none
def effectiveSecure (c : SetCookie) : Bool :=
  let sName := sanitizeCookieName c.name; c.secure || isHostCookieName sName || isSecureCookieName sName || c.sameSite == .none
def effectivePath (c : SetCookie) : String :=
  if isHostCookieName (sanitizeCookieName c.name) || c.path.isEmpty || c.path == "/" then "/" else let sp := sanitizeCookieVal c.path; if sp.isEmpty then "/" else sp
def isValid (c : SetCookie) : Bool :=
  let sName := sanitizeCookieName c.name
  !sName.isEmpty && (!isHostCookieName sName || (c.secure && c.domain?.isNone && (c.path.isEmpty || c.path == "/"))) &&
    (!isSecureCookieName sName || c.secure) && (c.sameSite != .none || c.secure) && c.domain?.all fun d => isValidCookieDomain (sanitizeCookieVal d)
abbrev defaultCookieTail : String := "; Path=/; HttpOnly; SameSite=Lax"

def render (c : SetCookie) : String :=
  let (sName, sVal, effSec, effDom, effPath) := (sanitizeCookieName c.name, sanitizeCookieVal c.value, c.effectiveSecure, c.effectiveDomain?, c.effectivePath)
  let tail :=
    if effPath == "/" && effDom.isNone && c.maxAge?.isNone && !effSec && c.httpOnly && c.sameSite == .lax then defaultCookieTail
    else "; Path=" ++ effPath ++ effDom.elim "" ("; Domain=" ++ ·) ++ c.maxAge?.elim "" ("; Max-Age=" ++ toString ·) ++
      (if effSec then "; Secure" else "") ++ (if c.httpOnly then "; HttpOnly" else "") ++ "; SameSite=" ++ c.sameSite.render
  (sName ++ "=") ++ sVal ++ tail

private theorem noCrlfEmpty : NoCrlf "" := fun _ h => nomatch h
private theorem cat {a b : String} (ha : NoCrlf a) (hb : NoCrlf b) : NoCrlf (a ++ b) := fun c hc => (List.mem_append.1 (String.toList_append ▸ hc)).elim (ha c) (hb c)
private theorem noCrlfIte (b : Bool) {t e : String} (ht : NoCrlf t) (he : NoCrlf e) : NoCrlf (if b then t else e) := by cases b <;> assumption
private theorem noCrlfLit {s : String} (h : s.toByteArray.data.toList.all (fun b => b != 13 && b != 10 && b != 0) = true := by decide +kernel) : NoCrlf s :=
  noCrlf_of_bytePred (fun b => b != 13 && b != 10 && b != 0) (by decide) s (List.all_eq_true.1 h)

theorem render_no_crlf (c : SetCookie) : ∀ ch ∈ c.render.toList, ch ≠ '\r' ∧ ch ≠ '\n' ∧ ch ≠ '\x00' := by
  have hVal (s : String) : NoCrlf (sanitizeCookieVal s) := filterAsciiChars_no_crlf isSafeCookieValByte (by decide) s
  have hPath : NoCrlf c.effectivePath := by unfold effectivePath; split; exact noCrlfLit; dsimp only; split; exact noCrlfLit; exact hVal c.path
  have hDom : NoCrlf (c.effectiveDomain?.elim "" ("; Domain=" ++ ·)) := by
    unfold effectiveDomain?; split; exact noCrlfEmpty
    cases c.domain? with | none => exact noCrlfEmpty | some d => dsimp only [Option.bind]; split; exact cat noCrlfLit (hVal d); exact noCrlfEmpty
  have hAge : NoCrlf (c.maxAge?.elim "" ("; Max-Age=" ++ toString ·)) := by
    cases c.maxAge? with | none => exact noCrlfEmpty | some n =>
      exact cat noCrlfLit fun ch hc => let hb := Qed.Server.Db.nat_toString_digits n ch hc; ⟨fun h => absurd (h ▸ hb) (by decide), fun h => absurd (h ▸ hb) (by decide), fun h => absurd (h ▸ hb) (by decide)⟩
  unfold SetCookie.render
  exact cat (cat (cat (filterAsciiChars_no_crlf isSafeCookieAtomByte (by decide) c.name) noCrlfLit) (hVal c.value))
    (noCrlfIte _ noCrlfLit (cat (cat (cat (cat (cat (cat (cat noCrlfLit hPath) hDom) hAge) (noCrlfIte _ noCrlfLit noCrlfEmpty)) (noCrlfIte c.httpOnly noCrlfLit noCrlfEmpty)) noCrlfLit) (show NoCrlf c.sameSite.render by cases c.sameSite <;> exact noCrlfLit)))
theorem effective_host_invariants (c : SetCookie) (h : isHostCookieName (sanitizeCookieName c.name) = true) :
    c.effectiveDomain? = none ∧ c.effectivePath = "/" ∧ c.effectiveSecure = true := by simp [effectiveDomain?, effectivePath, effectiveSecure, h]
theorem effectiveSecure_secure_prefix (c : SetCookie) (h : isSecureCookieName (sanitizeCookieName c.name) = true) : c.effectiveSecure = true := by simp [effectiveSecure, h]
theorem clear_invariants (name path : String) : (clear name path).secure = true ∧ (clear name path).maxAge? = some 0 ∧ (clear name path).domain? = none := by simp [clear]
theorem clear_host_invariants (name path : String) (sec : Bool) (h : isHostCookieName (sanitizeCookieName name) = true) :
    (clear name path sec).secure = true ∧ (clear name path sec).path = "/" ∧ (clear name path sec).domain? = none := by simp [clear, h]
end SetCookie

/-! ## SSE Events & Custom HTTP Responses -/

structure SseEvent where (data : String) (event id : Option String := none) (retry : Option Nat := none) deriving Inhabited

namespace SseEvent
def msg (data : String) (event : Option String := none) (id : Option String := none) (retry : Option Nat := none) : SseEvent := { data, event, id, retry }
@[inline] def isNotCrOrLf (b : UInt8) : Bool := b != 10 && b != 13
def pushSseEvent (dst : ByteArray) (ev : SseEvent) : ByteArray :=
  let pushOpt (d : ByteArray) (pfx : String) (v? : Option String) := v?.elim d fun v => (pushStr (pushStr d pfx) v).push 10
  let dst := pushOpt (pushOpt (pushOpt dst "event: " (ev.event.map sanitizeHeader)) "id: " (ev.id.map sanitizeHeader)) "retry: " (ev.retry.map toString)
  if (findUnsafeAsciiByte isNotCrOrLf ev.data 0).isNone then pushStr (pushStr (pushStr dst "data: ") ev.data) "\n\n"
  else ((Qed.Str.splitChar (Qed.Str.replace (Qed.Str.replace ev.data "\r\n" "\n") "\r" "\n") '\n').foldl (init := dst) fun acc ln => (pushStr (pushStr acc "data: ") ln).push 10).push 10
def render (ev : SseEvent) : String := (Qed.Str.fromUtf8? (pushSseEvent (ByteArray.emptyWithCapacity (ev.data.utf8ByteSize + 32)) ev)).getD ""
def formatStream (events : List SseEvent) : ByteArray := events.foldl pushSseEvent (ByteArray.emptyWithCapacity (events.foldl (init := 0) fun acc ev => acc + ev.data.utf8ByteSize + 32))
def formatStreamArray (events : Array SseEvent) : ByteArray := events.foldl pushSseEvent (ByteArray.emptyWithCapacity (events.foldl (init := 0) fun acc ev => acc + ev.data.utf8ByteSize + 32))
end SseEvent

structure HttpResponse where
  (status : Nat := 200) (contentType : String := "text/plain; charset=utf-8") (body : ByteArray := ByteArray.empty)
  (headers : List (String × String) := []) (cookies : List SetCookie := [])
deriving Inhabited

namespace HttpResponse
def bytes (contentType : String) (body : ByteArray) (status : Nat := 200) (headers : List (String × String) := []) (cookies : List SetCookie := []) : HttpResponse :=
  { status, contentType, body, headers, cookies }
def text (body : String) (status : Nat := 200) (headers : List (String × String) := []) (cookies : List SetCookie := []) : HttpResponse := bytes "text/plain; charset=utf-8" body.toUTF8 status headers cookies
def json (body : String) (status : Nat := 200) (headers : List (String × String) := []) (cookies : List SetCookie := []) : HttpResponse := bytes "application/json; charset=utf-8" body.toUTF8 status headers cookies
def html (body : String) (status : Nat := 200) (headers : List (String × String) := []) (cookies : List SetCookie := []) : HttpResponse := bytes "text/html; charset=utf-8" body.toUTF8 status headers cookies
def jsonOf {α : Type} [ToJson α] (val : α) (status : Nat := 200) (headers : List (String × String) := []) (cookies : List SetCookie := []) : HttpResponse := json (Json.render (toJson val)) status headers cookies
def redirect (location : Qed.HrefTarget) (status : Nat := 302) (cookies : List SetCookie := []) : HttpResponse := bytes "text/plain; charset=utf-8" ByteArray.empty status [("Location", sanitizeHeader location.raw)] cookies
def sse (events : List SseEvent) (headers : List (String × String) := []) (cookies : List SetCookie := []) : HttpResponse :=
  bytes "text/event-stream; charset=utf-8" (SseEvent.formatStream events) 200 ([("Cache-Control", "no-cache"), ("X-Accel-Buffering", "no")] ++ headers) cookies
end HttpResponse

/-! ## SSRF Origin-Pinning & Path-Traversal Closure (`external_url_preserves_origin`) -/

abbrev isSafeSegChar : Char → Bool := Qed.isPctEncodedChar
@[inline] def isSafeLitSegChar (c : Char) : Bool := isSafeSegChar c || c == ':'
@[inline] def isSafeExtSuffixChar (c : Char) : Bool :=
  isSafeSegChar c || c == '/' || c == '?' || c == '&' || c == '=' || c == ':' || c == '+' || c == ','
abbrev pctEncode : String → String := Qed.encodeSeg
theorem pctEncode_safe (s : String) : (pctEncode s).toList.all isSafeSegChar = true := Qed.encodeSeg_pct s
theorem isSafeExtSuffixChar_no_smuggle {c : Char} (h : isSafeExtSuffixChar c = true) :
    c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '\x00' ∧ c ≠ '@' := by
  unfold isSafeExtSuffixChar isSafeSegChar Qed.isPctEncodedChar at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro heq; subst heq; simp at h)
private theorem safeSeg_implies_extSuffix {s : String} (h : s.toList.all isSafeSegChar = true) : s.toList.all isSafeExtSuffixChar = true :=
  List.all_eq_true.2 fun c hc => by simp [isSafeExtSuffixChar, List.all_eq_true.1 h c hc]
private theorem safeLitSeg_implies_extSuffix {s : String} (h : s.toList.all isSafeLitSegChar = true) : s.toList.all isSafeExtSuffixChar = true :=
  List.all_eq_true.2 fun c hc => by
    have h' := List.all_eq_true.1 h c hc; simp only [isSafeLitSegChar, isSafeExtSuffixChar, Bool.or_eq_true] at h' ⊢; rcases h' with h1 | h2 <;> simp [*]

def rawSingleSeg (s : String) : String := if s == "." then "%2E" else if s == ".." then "%2E%2E" else pctEncode s
def encodeSingleSeg (s : String) : Except ApiError String :=
  let enc := rawSingleSeg s
  if enc.isEmpty || enc == "." || enc == ".." then .error (ApiError.badRequest "URL path segment cannot be empty or dot-traversal") else .ok enc
theorem encodeSingleSeg_safe {s out : String} (h : encodeSingleSeg s = .ok out) : out ≠ "" ∧ out ≠ "." ∧ out ≠ ".." ∧ out.toList.all isSafeSegChar = true := by
  unfold encodeSingleSeg at h; dsimp only at h; split at h
  · contradiction
  · rename_i hbad; cases h; simp only [Bool.or_eq_true, String.isEmpty_iff, beq_iff_eq, not_or] at hbad
    exact ⟨hbad.1.1, hbad.1.2, hbad.2, by unfold rawSingleSeg; split <;> first | decide | (split <;> first | decide | exact pctEncode_safe s)⟩

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩
private theorem list_mapM_except_all {α β ε : Type} {f : α → Except ε β} {P : β → Prop}
    (hf : ∀ a b, f a = .ok b → P b) {xs : List α} {ys : List β} (h : xs.mapM f = .ok ys) : ∀ y ∈ ys, P y := by
  let rec go : ∀ (l : List α) (acc r : List β), (∀ y ∈ acc, P y) → List.mapM.loop f l acc = .ok r → ∀ y ∈ r, P y
    | [], acc, _, hacc, h => by injection h with h; subst h; exact fun y hy => hacc y (List.mem_reverse.1 hy)
    | x :: l, acc, r, hacc, h => let ⟨b, hx, hrest⟩ := except_bind_ok h; go l (b :: acc) r (fun y hy => (List.mem_cons.1 hy).elim (· ▸ hf x b hx) (hacc y)) hrest
  exact go xs [] ys (fun _ hm => nomatch hm) h
def joinDelim (sep : Char) : List String → String
  | [] => ""
  | s :: ss => match ss with | [] => s | _ :: _ => s ++ String.singleton sep ++ joinDelim sep ss
private theorem joinDelim_safe {sep : Char} (hsep : isSafeExtSuffixChar sep = true) :
    ∀ (ss : List String), (∀ s ∈ ss, s.toList.all isSafeExtSuffixChar = true) → (joinDelim sep ss).toList.all isSafeExtSuffixChar = true
  | [], _ => rfl | [s], hs => hs s (by simp)
  | s₁ :: s₂ :: rest, hs => by rw [joinDelim.eq_3]; simp [String.toList_append, hs s₁ (by simp), hsep, joinDelim_safe hsep (s₂ :: rest) (fun x hx => hs x (by simp [hx]))]

def encodeMultiSegElem (seg : String) : Except ApiError String :=
  if seg.isEmpty || seg == "." || seg == ".." then .error (ApiError.badRequest "invalid multi-segment URL path component") else encodeSingleSeg seg
def encodeMultiSeg (s : String) : Except ApiError String := do
  let trimmed := match Qed.Str.toChars s with | '/' :: cs => String.ofList cs | _ => s
  let segs ← match Qed.Str.splitChar trimmed '/' with | [] => .error (ApiError.badRequest "multi-segment URL path cannot be empty") | xs => xs.mapM encodeMultiSegElem
  return joinDelim '/' segs
theorem encodeMultiSeg_safe {s out : String} (h : encodeMultiSeg s = .ok out) : out.toList.all isSafeExtSuffixChar = true := by
  unfold encodeMultiSeg at h; dsimp only at h; split at h
  · cases h
  · rcases except_bind_ok h with ⟨segs, hm, hret⟩; cases hret
    refine joinDelim_safe (sep := '/') rfl segs (list_mapM_except_all (fun _ _ hab => ?_) hm)
    unfold encodeMultiSegElem at hab; split at hab <;> first | cases hab | exact safeSeg_implies_extSuffix (encodeSingleSeg_safe hab).2.2.2

inductive SegPiece where | lit (s : String) | param (val : String) deriving Inhabited
inductive PathPart where | lit (seg : String) | seg (val : String) | multiSeg (val : String) | compound (pieces : List SegPiece) deriving Inhabited
inductive QueryVal where | lit (val : String) | param (val : String) | omit deriving Inhabited

class ToQueryVal (α : Type) where toQueryVal : α → QueryVal
instance (priority := low) {α : Type} [RouteParam α] : ToQueryVal α := ⟨fun a => .param (RouteParam.toSeg a)⟩
instance : ToQueryVal Bool := ⟨fun b => .param (if b then "true" else "false")⟩
instance {α : Type} [ToQueryVal α] : ToQueryVal (Option α) := ⟨fun | some a => ToQueryVal.toQueryVal a | none => .omit⟩

class ToHeaderVal (α : Type) where toHeaderVal? : α → Option String
instance (priority := low) {α : Type} [RouteParam α] : ToHeaderVal α := ⟨fun a => some (RouteParam.toSeg a)⟩
instance : ToHeaderVal Bool := ⟨fun b => some (if b then "true" else "false")⟩
instance {α : Type} [ToHeaderVal α] : ToHeaderVal (Option α) := ⟨fun | some a => ToHeaderVal.toHeaderVal? a | none => none⟩

mutual
  def jsonToFormFields (pfx : String) : Json → List (String × String)
    | .null => [] | .bool b => if pfx.isEmpty then [] else [(pfx, if b then "true" else "false")]
    | .num n => if pfx.isEmpty then [] else [(pfx, String.ofList (Json.renderNumL n))]
    | .str s => if pfx.isEmpty then [] else [(pfx, s)] | .arr es => jsonArrToFormFields pfx 0 es | .obj ms => jsonObjToFormFields pfx ms
  def jsonArrToFormFields (pfx : String) (idx : Nat) : List Json → List (String × String)
    | [] => [] | e :: es => jsonToFormFields (if pfx.isEmpty then toString idx else pfx ++ "[" ++ toString idx ++ "]") e ++ jsonArrToFormFields pfx (idx + 1) es
  def jsonObjToFormFields (pfx : String) : List (String × Json) → List (String × String)
    | [] => [] | (k, v) :: ms => jsonToFormFields (if pfx.isEmpty then k else pfx ++ "[" ++ k ++ "]") v ++ jsonObjToFormFields pfx ms
end

class ToFormFields (α : Type) where toFormFields : α → List (String × String)
instance : ToFormFields (List (String × String)) := ⟨id⟩
instance : ToFormFields (Array (String × String)) := ⟨Array.toList⟩
instance : ToFormFields (Qed.Dict String String) := ⟨fun d => d.entriesList⟩
instance (priority := low) {α : Type} [ToJson α] : ToFormFields α := ⟨fun a => jsonToFormFields "" (toJson a)⟩
def encodeFormBodyOf {α : Type} [ToFormFields α] (val : α) : ByteArray := (Qed.encodeFormBody (ToFormFields.toFormFields val)).toUTF8

def hasValidOriginBody (base : String) : Bool :=
  let cs := Qed.Str.toChars base
  cs.getLast? != some '/' && cs.all fun c => isSafeUrlChar c && c != '?' && c != '#' && c != '\\' && c != '@' && decide (32 < c.toNat ∧ c.toNat ≠ 127)
def isValidBaseOrigin (base : String) : Bool := (Qed.Str.startsWith base "https://" || Qed.Str.startsWith base "http://") && hasValidOriginBody base
def isValidWsBaseOrigin (base : String) : Bool :=
  (Qed.Str.startsWith base "wss://" || Qed.Str.startsWith base "ws://" || Qed.Str.startsWith base "https://" || Qed.Str.startsWith base "http://") && hasValidOriginBody base
def toWsOrigin (base : String) : String :=
  if Qed.Str.startsWith base "https://" then "wss://" ++ Qed.Str.sliceBytes base 8 base.utf8ByteSize
  else if Qed.Str.startsWith base "http://" then "ws://" ++ Qed.Str.sliceBytes base 7 base.utf8ByteSize else base

def concatStrings : List String → String
  | [] => "" | s :: ss => s ++ concatStrings ss
private theorem concatStrings_safe {ss : List String} (hs : ∀ s ∈ ss, s.toList.all isSafeExtSuffixChar = true) :
    (concatStrings ss).toList.all isSafeExtSuffixChar = true := by
  induction ss with
  | nil => rfl
  | cons s rest ih => simp [concatStrings, String.toList_append, hs s (by simp), ih (fun x hx => hs x (by simp [hx]))]
def renderSegPiece : SegPiece → Except ApiError String
  | .lit s => if (Qed.Str.toChars s).all isSafeLitSegChar then .ok s else .error (ApiError.internal "invalid static path literal in external endpoint")
  | .param v => encodeSingleSeg v
def renderPathPart : PathPart → Except ApiError String
  | .lit s => if !s.isEmpty && s != "." && s != ".." && (Qed.Str.toChars s).all isSafeLitSegChar then .ok s else .error (ApiError.internal "invalid static path literal in external endpoint")
  | .seg v => encodeSingleSeg v | .multiSeg v => encodeMultiSeg v
  | .compound ps => do
      let joined := concatStrings (← ps.mapM renderSegPiece)
      if joined.isEmpty || joined == "." || joined == ".." then .error (ApiError.badRequest "URL path segment cannot be empty or dot-traversal") else .ok joined
def renderQueryPairs : List (String × QueryVal) → List String
  | [] => []
  | (_, .omit) :: rest => renderQueryPairs rest
  | (k, .lit r) :: rest | (k, .param r) :: rest => (pctEncode k ++ "=" ++ pctEncode r) :: renderQueryPairs rest
private theorem renderQueryPairs_safe : ∀ (qs : List (String × QueryVal)) (p : String), p ∈ renderQueryPairs qs → p.toList.all isSafeExtSuffixChar = true
  | [], _, hm => nomatch hm
  | (_, .omit) :: rest, p, hm => renderQueryPairs_safe rest p hm
  | (k, .lit r) :: rest, p, hm | (k, .param r) :: rest, p, hm => (List.mem_cons.1 hm).elim
      (fun heq => by subst heq; have hk := safeSeg_implies_extSuffix (pctEncode_safe k); have heq' : isSafeExtSuffixChar '=' = true := rfl
                     simp [String.toList_append, hk, heq', safeSeg_implies_extSuffix (pctEncode_safe r)])
      (renderQueryPairs_safe rest p)

def buildExternalSuffix (parts : List PathPart) (query : List (String × QueryVal)) : Except ApiError String := do
  let pathStr := joinDelim '/' (← parts.mapM renderPathPart)
  let qPairs := renderQueryPairs query
  return if qPairs.isEmpty then pathStr else pathStr ++ "?" ++ joinDelim '&' qPairs
theorem buildExternalSuffix_safe {parts : List PathPart} {query : List (String × QueryVal)} {sfx : String}
    (h : buildExternalSuffix parts query = .ok sfx) : sfx.toList.all isSafeExtSuffixChar = true := by
  unfold buildExternalSuffix at h; rcases except_bind_ok h with ⟨segs, hr, hret⟩
  have hpath := joinDelim_safe (sep := '/') rfl segs <| list_mapM_except_all (fun p _ hp => by
    cases p with
    | lit s => dsimp only [renderPathPart] at hp; split at hp <;> first | (rename_i hok; cases hp; simp only [Bool.and_eq_true, Qed.Str.toChars_eq_toList] at hok; exact safeLitSeg_implies_extSuffix hok.2) | cases hp
    | seg _ => exact safeSeg_implies_extSuffix (encodeSingleSeg_safe hp).2.2.2
    | multiSeg _ => exact encodeMultiSeg_safe hp
    | compound ps =>
        dsimp only [renderPathPart] at hp; rcases except_bind_ok hp with ⟨pcs, hpcs, hj⟩; split at hj <;> first | contradiction | (cases hj; exact concatStrings_safe (list_mapM_except_all (fun pc _ hpc => by
          cases pc with
          | lit s => dsimp only [renderSegPiece] at hpc; split at hpc <;> first | (rename_i hok; cases hpc; rw [Qed.Str.toChars_eq_toList] at hok; exact safeLitSeg_implies_extSuffix hok) | contradiction
          | param _ => exact safeSeg_implies_extSuffix (encodeSingleSeg_safe hpc).2.2.2) hpcs))) hr
  by_cases hq : (renderQueryPairs query).isEmpty <;> (simp [hq, pure, Except.pure] at hret; subst hret)
  · exact hpath
  · exact by have hqc : isSafeExtSuffixChar '?' = true := rfl; simp [String.toList_append, hpath, hqc, joinDelim_safe (sep := '&') rfl _ (renderQueryPairs_safe query)]

def buildExternalUrl (base : String) (parts : List PathPart) (query : List (String × QueryVal)) : Except ApiError String := do
  return (base ++ "/") ++ (← buildExternalSuffix parts query)
theorem external_url_preserves_origin (base : String) (parts : List PathPart) (query : List (String × QueryVal)) (url : String) (h : buildExternalUrl base parts query = .ok url) :
    url.startsWith (base ++ "/") = true ∧ ∃ sfx : String, url = (base ++ "/") ++ sfx ∧ (∀ c ∈ sfx.toList, c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '\x00' ∧ c ≠ '@') := by
  rcases except_bind_ok h with ⟨sfx, hs, hret⟩; cases hret
  exact ⟨by simp, sfx, rfl, fun c hc => isSafeExtSuffixChar_no_smuggle (List.all_eq_true.1 (buildExternalSuffix_safe hs) c hc)⟩
def buildExternalWsUrl (base : String) (parts : List PathPart) (query : List (String × QueryVal)) : Except ApiError String := buildExternalUrl (toWsOrigin base) parts query
theorem external_ws_url_preserves_origin (base : String) (parts : List PathPart) (query : List (String × QueryVal)) (url : String) (h : buildExternalWsUrl base parts query = .ok url) :
    url.startsWith (toWsOrigin base ++ "/") = true ∧ ∃ sfx : String, url = (toWsOrigin base ++ "/") ++ sfx ∧ (∀ c ∈ sfx.toList, c ≠ '#' ∧ c ≠ '\\' ∧ c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ '\x00' ∧ c ≠ '@') :=
  external_url_preserves_origin (toWsOrigin base) parts query url h

/-! ## External Auth Specs, Outbound HTTP & `MonadServer` / `MonadAtomic` -/

inductive AuthSpec where
  | none | bearerSecret (envVar : String) | headerSecret (headerName envVar : String)
  | gcpServiceAccount (envVar scope : String) | gcpMetadata (audience? : Option String := none)
deriving Inhabited
def AuthSpec.requiredSecrets : AuthSpec → List String
  | .none | .gcpMetadata _ => [] | .bearerSecret v | .headerSecret _ v | .gcpServiceAccount v _ => [v]

structure OutboundReq where
  (serviceName baseOrigin method pathAndQuery : String) (headers : List (String × String))
  (body : ByteArray) (auth : AuthSpec := .none) (ssrfGuard : Bool := true)
deriving Inhabited

def OutboundReq.url (r : OutboundReq) : String := r.baseOrigin ++ r.pathAndQuery
def OutboundReq.bodyStr (r : OutboundReq) : String := (Qed.Str.fromUtf8? r.body).getD ""

structure OutboundResp where
  (status : UInt32) (body : ByteArray) (headers : List (String × String) := [])
deriving Inhabited

/-- Output of a direct subprocess invocation (`Proc.exec`, without shell interpolation). -/
structure ProcOutput where (exitCode : UInt32) (stdout stderr : String) deriving Inhabited, DecidableEq, Repr

/-- Opaque handle to a running child process returned by `Proc.spawn` (reaped by `Proc.wait` or `Proc.kill`). -/
structure ProcHandle where (id : UInt64) deriving Inhabited, DecidableEq, Repr

/-- Outcome of `Proc.execWithHeartbeat`: natural exit, cancellation via heartbeat returning `false`, or max-tick timeout. -/
inductive ProcRunResult where
  | exited (output : ProcOutput)
  | cancelled (output : ProcOutput)
  | timedOut (output : ProcOutput)
deriving Inhabited, DecidableEq, Repr

def ProcRunResult.output : ProcRunResult → ProcOutput
  | .exited o | .cancelled o | .timedOut o => o

instance : ToJson ProcOutput := ⟨fun o => .obj [("exitCode", toJson o.exitCode.toNat), ("stdout", .str o.stdout), ("stderr", .str o.stderr)]⟩
instance : FromJson ProcOutput := ⟨fun j => do
  let code : Nat ← j.field "exitCode" >>= fromJson
  return { exitCode := code.toUInt32, stdout := ← j.field "stdout" >>= fromJson, stderr := ← j.field "stderr" >>= fromJson }⟩
qed_equiv_codec% proto [] (ProcOutput,
  fun o => (o.exitCode, o.stdout, o.stderr), fun p : UInt32 × String × String => ⟨p.1, p.2.1, p.2.2⟩, fun ⟨_, _, _⟩ => rfl)

instance : ToJson ProcRunResult := ⟨fun r =>
  let (tag, o) := match r with | .exited o => ("exited", o) | .cancelled o => ("cancelled", o) | .timedOut o => ("timedOut", o)
  .obj [("status", .str tag), ("output", toJson o)]⟩
instance : FromJson ProcRunResult := ⟨fun j => do
  let tag : String ← j.field "status" >>= fromJson; let o : ProcOutput ← j.field "output" >>= fromJson
  match tag with | "exited" => pure (.exited o) | "cancelled" => pure (.cancelled o) | "timedOut" => pure (.timedOut o) | s => throw s!"unknown ProcRunResult status `{s}`"⟩

/-- Compile-time RPC/service method metadata exposed for `invariant` checks. -/
structure RpcMeta where (name : String) (requiresAuth isReadOnly : Bool) deriving Inhabited, DecidableEq, Repr

def isMutatingHttpMethod (method : String) : Bool := method != "GET" && method != "HEAD" && method != "OPTIONS"

/-- Compile-time HTTP route metadata exposed for `invariant` checks. -/
structure RouteMeta where
  (method path : String) (requiresAuth : Bool)
  (acceptsCookieSession : Bool := true) (csrfProtected : Bool := false)
deriving Inhabited, DecidableEq, Repr

end Qed.Server

namespace Qed.Crypto
def rotrN (x p2 p2c : Nat) : Nat := Nat.add (Nat.div x p2) (Nat.mul (Nat.mod x p2) p2c)
def sha256KList : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
def sha256Rounds16 : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | [], a, b, c, d, e, f, g, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => (a, b, c, d, e, f, g, h)
  | k :: ks, a, b, c, d, e, f, g, h, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15 =>
      let s1 := Nat.xor (Nat.xor (rotrN e 64 67108864) (rotrN e 2048 2097152)) (rotrN e 33554432 128)
      let ch := Nat.xor (Nat.land e f) (Nat.land (Nat.sub 4294967295 e) g)
      let t1 := Nat.mod (Nat.add (Nat.add (Nat.add (Nat.add h s1) ch) k) w0) 4294967296
      let s0 := Nat.xor (Nat.xor (rotrN a 4 1073741824) (rotrN a 8192 524288)) (rotrN a 4194304 1024)
      let maj := Nat.xor (Nat.xor (Nat.land a b) (Nat.land a c)) (Nat.land b c)
      let t2 := Nat.mod (Nat.add s0 maj) 4294967296
      let ws0 := Nat.xor (Nat.xor (rotrN w1 128 33554432) (rotrN w1 262144 16384)) (Nat.div w1 8)
      let ws1 := Nat.xor (Nat.xor (rotrN w14 131072 32768) (rotrN w14 524288 8192)) (Nat.div w14 1024)
      let wNext := Nat.mod (Nat.add (Nat.add (Nat.add w0 ws0) w9) ws1) 4294967296
      sha256Rounds16 ks (Nat.mod (Nat.add t1 t2) 4294967296) a b c (Nat.mod (Nat.add d t1) 4294967296) e f g
        w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 wNext
def sha256ReadU32 : List UInt8 → Nat × List UInt8
  | b0 :: b1 :: b2 :: b3 :: rest =>
      (Nat.add (Nat.add (Nat.add (Nat.mul b0.toNat 16777216) (Nat.mul b1.toNat 65536)) (Nat.mul b2.toNat 256)) b3.toNat, rest)
  | _ => (0, [])
def sha256PadList (msg : List UInt8) : List UInt8 :=
  let len := msg.length
  let bitLen := Nat.mul len 8
  let rem := Nat.mod (Nat.add len 1) 64
  let zeros := if rem ≤ 56 then Nat.sub 56 rem else Nat.sub 120 rem
  msg ++ (0x80 :: List.replicate zeros 0) ++
    [UInt8.ofNat (Nat.mod (Nat.div bitLen 0x100000000000000) 256), UInt8.ofNat (Nat.mod (Nat.div bitLen 0x1000000000000) 256),
     UInt8.ofNat (Nat.mod (Nat.div bitLen 0x10000000000) 256), UInt8.ofNat (Nat.mod (Nat.div bitLen 0x100000000) 256),
     UInt8.ofNat (Nat.mod (Nat.div bitLen 0x1000000) 256), UInt8.ofNat (Nat.mod (Nat.div bitLen 0x10000) 256),
     UInt8.ofNat (Nat.mod (Nat.div bitLen 0x100) 256), UInt8.ofNat (Nat.mod bitLen 256)]
def sha256BlocksList (h0 h1 h2 h3 h4 h5 h6 h7 : Nat) : Nat → List UInt8 → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | 0, _ => (h0, h1, h2, h3, h4, h5, h6, h7)
  | k + 1, bs =>
      let (w0, bs) := sha256ReadU32 bs; let (w1, bs) := sha256ReadU32 bs; let (w2, bs) := sha256ReadU32 bs; let (w3, bs) := sha256ReadU32 bs
      let (w4, bs) := sha256ReadU32 bs; let (w5, bs) := sha256ReadU32 bs; let (w6, bs) := sha256ReadU32 bs; let (w7, bs) := sha256ReadU32 bs
      let (w8, bs) := sha256ReadU32 bs; let (w9, bs) := sha256ReadU32 bs; let (w10, bs) := sha256ReadU32 bs; let (w11, bs) := sha256ReadU32 bs
      let (w12, bs) := sha256ReadU32 bs; let (w13, bs) := sha256ReadU32 bs; let (w14, bs) := sha256ReadU32 bs; let (w15, bs) := sha256ReadU32 bs
      let (a, b, c, d, e, f, g, h) := sha256Rounds16 sha256KList h0 h1 h2 h3 h4 h5 h6 h7 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      sha256BlocksList (Nat.mod (Nat.add h0 a) 4294967296) (Nat.mod (Nat.add h1 b) 4294967296) (Nat.mod (Nat.add h2 c) 4294967296) (Nat.mod (Nat.add h3 d) 4294967296)
        (Nat.mod (Nat.add h4 e) 4294967296) (Nat.mod (Nat.add h5 f) 4294967296) (Nat.mod (Nat.add h6 g) 4294967296) (Nat.mod (Nat.add h7 h) 4294967296) k bs
def u32BytesBE (n : Nat) : List UInt8 :=
  [UInt8.ofNat (Nat.mod (Nat.div n 16777216) 256), UInt8.ofNat (Nat.mod (Nat.div n 65536) 256),
   UInt8.ofNat (Nat.mod (Nat.div n 256) 256), UInt8.ofNat (Nat.mod n 256)]
def sha256PureList (msg : List UInt8) : List UInt8 :=
  let padded := sha256PadList msg
  let (h0, h1, h2, h3, h4, h5, h6, h7) := sha256BlocksList 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a 0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19 (Nat.div padded.length 64) padded
  u32BytesBE h0 ++ u32BytesBE h1 ++ u32BytesBE h2 ++ u32BytesBE h3 ++ u32BytesBE h4 ++ u32BytesBE h5 ++ u32BytesBE h6 ++ u32BytesBE h7
def sha256Pure (msg : ByteArray) : ByteArray := ByteArray.mk (sha256PureList msg.data.toList).toArray
def hmacSha256Pure (key msg : ByteArray) : ByteArray :=
  let kRaw := key.data.toList
  let k0 := if kRaw.length > 64 then sha256PureList kRaw else kRaw
  let kPad := k0 ++ List.replicate (Nat.sub 64 k0.length) 0
  let inner := sha256PureList (kPad.map (fun b => UInt8.ofNat (Nat.xor b.toNat 0x36)) ++ msg.data.toList)
  ByteArray.mk (sha256PureList (kPad.map (fun b => UInt8.ofNat (Nat.xor b.toNat 0x5c)) ++ inner)).toArray

/-- Pure RFC 6234 SHA-256 backed by native Rust `ring` at runtime and kernel-reducible in proofs/`example`s. -/
@[extern "qed_server_sha256_pure"] def sha256Bytes (data : @& ByteArray) : ByteArray := sha256Pure data
/-- Pure RFC 4231 HMAC-SHA256 backed by native Rust `ring` at runtime and kernel-reducible in proofs/`example`s. -/
@[extern "qed_server_hmac_sha256_pure"] def hmacSha256Bytes (key msg : @& ByteArray) : ByteArray := hmacSha256Pure key msg
/-- Pure constant-time byte-slice equality backed by native Rust `ct_eq` at runtime and `a == b` in proofs/`example`s. -/
@[extern "qed_server_const_eq_pure"] def constEqBytes (a b : @& ByteArray) : Bool := Qed.bytesEqSpec a b
theorem sha256Bytes_size (data : ByteArray) : (sha256Bytes data).size = 32 := by
  unfold sha256Bytes sha256Pure sha256PureList; simp only [ByteArray.size, List.size_toArray, u32BytesBE]; rfl
theorem constEqBytes_eq_beq (a b : ByteArray) : constEqBytes a b = (a == b) := Qed.bytesEqSpec_eq_beq a b
end Qed.Crypto

namespace Qed.Server

structure OidcTokenClaims where (iss sub : String) (aud : List String) (exp : Nat) (email? : Option String := none) (emailVerified : Bool := false) deriving Inhabited, DecidableEq, Repr

inductive ServerEffect : Type where
  | httpCall (req : OutboundReq) | dbExec (cfg : Db.DbConfig) (q : Db.SqlQuery) (auth : AuthToken := AuthToken.anonymous) | dbExecDdl (cfg : Db.DbConfig)
  | dbTxBegin (cfg : Db.DbConfig) (auth : AuthToken := AuthToken.anonymous) | dbTxExec (cfg : Db.DbConfig) (txId : UInt64) (q : Db.SqlQuery)
  | dbTxCommit (cfg : Db.DbConfig) (txId : UInt64) | dbTxRollback (cfg : Db.DbConfig) (txId : UInt64)
  | setCookie (cookie : SetCookie) | sendSse (ev : SseEvent) | readEnv (v : String) | nowMs | sleep (ms : Nat)
  | randomHex (n : UInt32) | randomBytes (n : UInt32) | wsBroadcast (t : String) (p : ByteArray)
  | aeadEncrypt (keyEnv : String) (fallback? : Option String) (aad pt : ByteArray)
  | aeadDecrypt (keyEnv : String) (fallback? : Option String) (aad ct : ByteArray)
  | procExec (cmd : String) (args : Array String) (cwd? : Option String) (env : List (String × Option String))
  | procSpawn (cmd : String) (args : Array String) (cwd? : Option String) (env : List (String × Option String))
  | procWait (handle : ProcHandle) (timeoutMs : Nat)
  | procKill (handle : ProcHandle)
  | fsRead (path : String) | fsWrite (path : String) (data : ByteArray)
  | fsMkdirAll (path : String) | fsRemoveAll (path : String) | fsExists (path : String) | fsMktempDir (prefixStr : String)
  | verifyOidcJwt (issuer audience token : String)

@[reducible] def ServerEffect.Resp : ServerEffect → Type
  | .httpCall _ => Except ApiError OutboundResp | .dbExec _ _ _ | .dbTxExec _ _ _ => Except ApiError Db.DbResult
  | .dbExecDdl _ | .dbTxCommit _ _ => Except ApiError Unit | .dbTxBegin _ _ => Except ApiError UInt64
  | .dbTxRollback _ _ | .setCookie _ | .sendSse _ | .wsBroadcast _ _ | .sleep _ => Unit
  | .readEnv _ => Option String | .nowMs => UInt64 | .randomHex _ => String | .randomBytes _ => ByteArray
  | .aeadEncrypt _ _ _ _ | .aeadDecrypt _ _ _ _ => Except ApiError ByteArray
  | .procExec _ _ _ _ | .procKill _ => Except ApiError ProcOutput
  | .procSpawn _ _ _ _ => Except ApiError ProcHandle
  | .procWait _ _ => Except ApiError (Option ProcOutput)
  | .fsRead _ => Except ApiError ByteArray
  | .fsWrite _ _ | .fsMkdirAll _ | .fsRemoveAll _ => Except ApiError Unit
  | .fsExists _ => Bool | .fsMktempDir _ => Except ApiError String
  | .verifyOidcJwt _ _ _ => Except ApiError OidcTokenClaims

class MonadServer (m : Type → Type) where exec : (eff : ServerEffect) → m eff.Resp

namespace MonadServer
section
variable {m : Type → Type} [MonadServer m]
@[reducible, inline] def httpCall (req : OutboundReq) : m (Except ApiError OutboundResp) := exec (.httpCall req)
@[reducible, inline] def dbExec (cfg : Db.DbConfig) (q : Db.SqlQuery) (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError Db.DbResult) := exec (.dbExec cfg q auth)
@[reducible, inline] def dbExecDdl (cfg : Db.DbConfig) : m (Except ApiError Unit) := exec (.dbExecDdl cfg)
@[reducible, inline] def dbTxBegin (cfg : Db.DbConfig) (auth : AuthToken := AuthToken.anonymous) : m (Except ApiError UInt64) := exec (.dbTxBegin cfg auth)
@[reducible, inline] def dbTxExec (cfg : Db.DbConfig) (txId : UInt64) (q : Db.SqlQuery) : m (Except ApiError Db.DbResult) := exec (.dbTxExec cfg txId q)
@[reducible, inline] def dbTxCommit (cfg : Db.DbConfig) (txId : UInt64) : m (Except ApiError Unit) := exec (.dbTxCommit cfg txId)
@[reducible, inline] def dbTxRollback (cfg : Db.DbConfig) (txId : UInt64) : m Unit := exec (.dbTxRollback cfg txId)
@[reducible, inline] def setCookie (c : SetCookie) : m Unit := exec (.setCookie c)
@[reducible, inline] def sendSse (ev : SseEvent) : m Unit := exec (.sendSse ev)
@[reducible, inline] def readEnv (v : String) : m (Option String) := exec (.readEnv v)
@[reducible, inline] def nowMs : m UInt64 := exec .nowMs
@[reducible, inline] def sleep (ms : Nat) : m Unit := exec (.sleep ms)
@[reducible, inline] def randomHex (n : UInt32) : m String := exec (.randomHex n)
@[reducible, inline] def randomBytes (n : UInt32) : m ByteArray := exec (.randomBytes n)
@[reducible, inline] def wsBroadcast (t : String) (p : ByteArray) : m Unit := exec (.wsBroadcast t p)
@[reducible, inline] def aeadEncrypt (keyEnv : String) (fallback? : Option String) (aad pt : ByteArray) : m (Except ApiError ByteArray) := exec (.aeadEncrypt keyEnv fallback? aad pt)
@[reducible, inline] def aeadDecrypt (keyEnv : String) (fallback? : Option String) (aad ct : ByteArray) : m (Except ApiError ByteArray) := exec (.aeadDecrypt keyEnv fallback? aad ct)
@[reducible, inline] def procExec (cmd : String) (args : Array String) (cwd? : Option String := none) (env : List (String × Option String) := []) : m (Except ApiError ProcOutput) := exec (.procExec cmd args cwd? env)
@[reducible, inline] def procSpawn (cmd : String) (args : Array String) (cwd? : Option String := none) (env : List (String × Option String) := []) : m (Except ApiError ProcHandle) := exec (.procSpawn cmd args cwd? env)
@[reducible, inline] def procWait (handle : ProcHandle) (timeoutMs : Nat := 0) : m (Except ApiError (Option ProcOutput)) := exec (.procWait handle timeoutMs)
@[reducible, inline] def procKill (handle : ProcHandle) : m (Except ApiError ProcOutput) := exec (.procKill handle)
@[reducible, inline] def fsRead (path : String) : m (Except ApiError ByteArray) := exec (.fsRead path)
@[reducible, inline] def fsWrite (path : String) (data : ByteArray) : m (Except ApiError Unit) := exec (.fsWrite path data)
@[reducible, inline] def fsMkdirAll (path : String) : m (Except ApiError Unit) := exec (.fsMkdirAll path)
@[reducible, inline] def fsRemoveAll (path : String) : m (Except ApiError Unit) := exec (.fsRemoveAll path)
@[reducible, inline] def fsExists (path : String) : m Bool := exec (.fsExists path)
@[reducible, inline] def fsMktempDir (prefixStr : String) : m (Except ApiError String) := exec (.fsMktempDir prefixStr)
@[reducible, inline] def verifyOidcJwt (issuer audience token : String) : m (Except ApiError OidcTokenClaims) := exec (.verifyOidcJwt issuer audience token)
end
end MonadServer

structure WsEmit where (topic : String) (payload : ByteArray) deriving Inhabited

/-- Per-subscriber WebSocket broadcast projection result (`Option (Option ByteArray)` ABI for FFI):
    `none` = passthrough raw payload, `some (some bytes)` = send projected bytes, `some none` = drop. -/
abbrev WsProjectOut := Option (Option ByteArray)
namespace WsProjectOut
@[inline] def passthrough : WsProjectOut := none
@[inline] def send (payload : ByteArray) : WsProjectOut := some (some payload)
@[inline] def drop : WsProjectOut := some none
end WsProjectOut

@[specialize] def flushWsEmits {m : Type → Type} [Monad m] [MonadServer m] : List WsEmit → m Unit
  | [] => pure () | e :: es => MonadServer.wsBroadcast e.topic e.payload >>= fun _ => flushWsEmits es

class MonadAtomic (σ : Type) (m : Type → Type) where
  runAtomic     : {α : Type} → (σ → σ × α) → m α
  runAtomicRead : {α : Type} → (σ → α) → m α := fun f => runAtomic (fun s => (s, f s))

@[simp] theorem readOnly_preserves_state {σ α β : Type} (f : σ → RequestCtx → α → β) (s : σ) (ctx : RequestCtx) (a : α) : (s, f s ctx a).1 = s := rfl

/-! ## Multi-Core Interleaved Linearizability Model & Unified `ProgSpec` Algebra -/

inductive ThreadProg (σ α : Type) : Type where
  | pure   : α → ThreadProg σ α
  | io     : (eff : ServerEffect) → (eff.Resp → ThreadProg σ α) → ThreadProg σ α
  | atomic : (σ → σ) → (σ → ThreadProg σ α) → ThreadProg σ α

namespace ThreadProg
def bind {σ α β : Type} : ThreadProg σ α → (α → ThreadProg σ β) → ThreadProg σ β
  | .pure a, k => k a | .io eff f, k => .io eff (fun r => bind (f r) k) | .atomic st next, k => .atomic st (fun s => bind (next s) k)
instance {σ : Type} : Monad (ThreadProg σ) where pure := .pure; bind := ThreadProg.bind
instance {σ : Type} : MonadServer (ThreadProg σ) := ⟨fun eff => .io eff .pure⟩
instance {σ : Type} : MonadAtomic σ (ThreadProg σ) where
  runAtomic f := .atomic (fun s => (f s).1) (fun s => .pure (f s).2)
  runAtomicRead f := .atomic id (fun s => .pure (f s))
end ThreadProg

section ThreadProgSpecs
variable {σ α β γ : Type} {Inv Inv₁ Inv₂ : σ → Prop} {A A₁ A₂ : Prop} {Step Rel S₁ S₂ : σ → σ → Prop} {Q : α → Prop} {Post : β → Prop}

@[simp] theorem threadProg_pure_bind  (a : α) (k : α → ThreadProg σ β) : ((Pure.pure a : ThreadProg σ α) >>= k) = k a := rfl
@[simp] theorem threadProg_pure_bind' (a : α) (k : α → ThreadProg σ β) : (ThreadProg.pure a >>= k) = k a := rfl
@[simp] theorem threadProg_bind_pure_left  (a : α) (k : α → ThreadProg σ β) : ThreadProg.bind (Pure.pure a) k = k a := rfl
@[simp] theorem threadProg_bind_pure_left' (a : α) (k : α → ThreadProg σ β) : ThreadProg.bind (ThreadProg.pure a) k = k a := rfl
@[simp] theorem threadProg_bind_assoc (p : ThreadProg σ α) (f : α → ThreadProg σ β) (g : β → ThreadProg σ γ) :
    ((p >>= f) >>= g) = (p >>= fun x => f x >>= g) := by
  change ThreadProg.bind (ThreadProg.bind p f) g = ThreadProg.bind p (fun x => ThreadProg.bind (f x) g)
  induction p with | pure _ => rfl | io _ _ ih | atomic _ _ ih => exact congrArg _ (funext ih)
@[simp] theorem threadProg_bind_assoc_inner (p : ThreadProg σ α) (f : α → ThreadProg σ β) (g : β → ThreadProg σ γ) :
    (ThreadProg.bind p f >>= g) = (p >>= fun x => f x >>= g) := threadProg_bind_assoc p f g
@[simp] theorem threadProg_bind_assoc' (p : ThreadProg σ α) (f : α → ThreadProg σ β) (g : β → ThreadProg σ γ) :
    ThreadProg.bind (ThreadProg.bind p f) g = ThreadProg.bind p (fun x => ThreadProg.bind (f x) g) := threadProg_bind_assoc p f g

@[reducible, simp] def ServerEffect.isHttp : ServerEffect → Bool
  | .httpCall _ => true
  | .dbExec .. | .dbExecDdl _ | .dbTxBegin .. | .dbTxExec .. | .dbTxCommit .. | .dbTxRollback ..
  | .setCookie _ | .sendSse _ | .readEnv _ | .nowMs | .sleep _ | .randomHex _ | .randomBytes _ | .wsBroadcast ..
  | .aeadEncrypt .. | .aeadDecrypt .. | .procExec .. | .procSpawn .. | .procWait .. | .procKill _
  | .fsRead _ | .fsWrite .. | .fsMkdirAll _ | .fsRemoveAll _ | .fsExists _ | .fsMktempDir _ | .verifyOidcJwt .. => false
@[reducible, simp] def ServerEffect.isDecrypt : ServerEffect → Bool
  | .aeadDecrypt .. => true
  | .httpCall _ | .dbExec .. | .dbExecDdl _ | .dbTxBegin .. | .dbTxExec .. | .dbTxCommit .. | .dbTxRollback ..
  | .setCookie _ | .sendSse _ | .readEnv _ | .nowMs | .sleep _ | .randomHex _ | .randomBytes _ | .wsBroadcast ..
  | .aeadEncrypt .. | .procExec .. | .procSpawn .. | .procWait .. | .procKill _
  | .fsRead _ | .fsWrite .. | .fsMkdirAll _ | .fsRemoveAll _ | .fsExists _ | .fsMktempDir _ | .verifyOidcJwt .. => false
@[reducible, simp] def ServerEffect.isCrypto : ServerEffect → Bool
  | .aeadEncrypt .. | .aeadDecrypt .. => true
  | .httpCall _ | .dbExec .. | .dbExecDdl _ | .dbTxBegin .. | .dbTxExec .. | .dbTxCommit .. | .dbTxRollback ..
  | .setCookie _ | .sendSse _ | .readEnv _ | .nowMs | .sleep _ | .randomHex _ | .randomBytes _ | .wsBroadcast ..
  | .procExec .. | .procSpawn .. | .procWait .. | .procKill _
  | .fsRead _ | .fsWrite .. | .fsMkdirAll _ | .fsRemoveAll _ | .fsExists _ | .fsMktempDir _ | .verifyOidcJwt .. => false
@[reducible, simp] def ServerEffect.isDbWrite : ServerEffect → Bool
  | .dbExec _ q _ | .dbTxExec _ _ q => q.isWrite
  | .dbExecDdl _ => true
  | .httpCall _ | .dbTxBegin .. | .dbTxCommit .. | .dbTxRollback ..
  | .setCookie _ | .sendSse _ | .readEnv _ | .nowMs | .sleep _ | .randomHex _ | .randomBytes _ | .wsBroadcast ..
  | .aeadEncrypt .. | .aeadDecrypt .. | .procExec .. | .procSpawn .. | .procWait .. | .procKill _
  | .fsRead _ | .fsWrite .. | .fsMkdirAll _ | .fsRemoveAll _ | .fsExists _ | .fsMktempDir _ | .verifyOidcJwt .. => false
@[reducible, simp] def ServerEffect.isProc : ServerEffect → Bool
  | .procExec .. | .procSpawn .. | .procWait .. | .procKill _ => true
  | .httpCall _ | .dbExec .. | .dbExecDdl _ | .dbTxBegin .. | .dbTxExec .. | .dbTxCommit .. | .dbTxRollback ..
  | .setCookie _ | .sendSse _ | .readEnv _ | .nowMs | .sleep _ | .randomHex _ | .randomBytes _ | .wsBroadcast ..
  | .aeadEncrypt .. | .aeadDecrypt ..
  | .fsRead _ | .fsWrite .. | .fsMkdirAll _ | .fsRemoveAll _ | .fsExists _ | .fsMktempDir _ | .verifyOidcJwt .. => false
@[reducible, simp] def ServerEffect.isFs : ServerEffect → Bool
  | .fsRead _ | .fsWrite .. | .fsMkdirAll _ | .fsRemoveAll _ | .fsExists _ | .fsMktempDir _ => true
  | .httpCall _ | .dbExec .. | .dbExecDdl _ | .dbTxBegin .. | .dbTxExec .. | .dbTxCommit .. | .dbTxRollback ..
  | .setCookie _ | .sendSse _ | .readEnv _ | .nowMs | .sleep _ | .randomHex _ | .randomBytes _ | .wsBroadcast ..
  | .aeadEncrypt .. | .aeadDecrypt .. | .procExec .. | .procSpawn .. | .procWait .. | .procKill _ | .verifyOidcJwt .. => false

inductive ProgEffSpec {σ α : Type} (Inv : σ → Prop) (AllowAtomic : Prop) (Step : σ → σ → Prop) (EffOk : ServerEffect → Prop) (Post : α → Prop) : ThreadProg σ α → Prop where
  | pure (a : α) : Post a → ProgEffSpec Inv AllowAtomic Step EffOk Post (.pure a)
  | io (eff : ServerEffect) (k : eff.Resp → ThreadProg σ α) : EffOk eff → (∀ r, ProgEffSpec Inv AllowAtomic Step EffOk Post (k r)) → ProgEffSpec Inv AllowAtomic Step EffOk Post (.io eff k)
  | atomic (st : σ → σ) (next : σ → ThreadProg σ α) : AllowAtomic → (∀ s, Inv s → Step s (st s)) → (∀ s, Inv s → ProgEffSpec Inv AllowAtomic Step EffOk Post (next s)) → ProgEffSpec Inv AllowAtomic Step EffOk Post (.atomic st next)

theorem ProgEffSpec.bind {EffOk : ServerEffect → Prop} {p : ThreadProg σ α} {k : α → ThreadProg σ β}
    (hp : ProgEffSpec Inv A Step EffOk Q p) (hk : ∀ a, Q a → ProgEffSpec Inv A Step EffOk Post (k a)) : ProgEffSpec Inv A Step EffOk Post (p >>= k) := by
  change ProgEffSpec Inv A Step EffOk Post (ThreadProg.bind p k)
  induction hp with | pure a ha => exact hk a ha | io eff _ heff _ ih => exact .io eff _ heff ih | atomic st _ ha hst _ ih => exact .atomic st _ ha hst ih
theorem ProgEffSpec.mono {Eff₁ Eff₂ : ServerEffect → Prop} {P₁ P₂ : α → Prop} {p : ThreadProg σ α} (hp : ProgEffSpec Inv₁ A₁ S₁ Eff₁ P₁ p)
    (hA : A₁ → A₂) (hInv : ∀ s, Inv₂ s → Inv₁ s) (hS : A₁ → ∀ s s', Inv₂ s → S₁ s s' → S₂ s s') (hEff : ∀ e, Eff₁ e → Eff₂ e) (hP : ∀ a, P₁ a → P₂ a) : ProgEffSpec Inv₂ A₂ S₂ Eff₂ P₂ p := by
  induction hp with | pure a ha => exact .pure a (hP a ha) | io eff _ heff _ ih => exact .io eff _ (hEff eff heff) ih | atomic st _ ha hst _ ih => exact .atomic st _ (hA ha) (fun s hs => hS ha s _ hs (hst s (hInv s hs))) (fun s hs => ih s (hInv s hs))
theorem ProgEffSpec.pure_class {EffOk : ServerEffect → Prop} (a : α) (ha : Q a) : ProgEffSpec Inv A Step EffOk Q (Pure.pure a) := .pure a ha
theorem ProgEffSpec.exec {EffOk : ServerEffect → Prop} (eff : ServerEffect) {R : eff.Resp → Prop} (heff : EffOk eff) (hpost : ∀ r, R r) : ProgEffSpec Inv A Step EffOk R (MonadServer.exec (m := ThreadProg σ) eff) := .io eff _ heff fun r => .pure r (hpost r)
theorem ProgEffSpec.exec_bind {EffOk : ServerEffect → Prop} (eff : ServerEffect) {k : eff.Resp → ThreadProg σ β} (heff : EffOk eff) (hk : ∀ r, ProgEffSpec Inv A Step EffOk Post (k r)) : ProgEffSpec Inv A Step EffOk Post (MonadServer.exec (m := ThreadProg σ) eff >>= k) := .io eff k heff hk
theorem ProgEffSpec.runAtomic {EffOk : ServerEffect → Prop} (step : σ → σ × α) (hstep : ∀ s, Inv s → Step s (step s).1) (hpost : ∀ s, Inv s → Q (step s).2) : ProgEffSpec Inv True Step EffOk Q (MonadAtomic.runAtomic (m := ThreadProg σ) step) := .atomic _ _ trivial hstep (fun s hs => .pure _ (hpost s hs))
theorem ProgEffSpec.runAtomicRead {EffOk : ServerEffect → Prop} (f : σ → α) (hrefl : ∀ s, Inv s → Step s s) (hpost : ∀ s, Inv s → Q (f s)) : ProgEffSpec Inv True Step EffOk Q (MonadAtomic.runAtomicRead (m := ThreadProg σ) f) := .atomic id _ trivial hrefl (fun s hs => .pure _ (hpost s hs))
theorem ProgEffSpec.runAtomic_bind {EffOk : ServerEffect → Prop} (step : σ → σ × α) {k : α → ThreadProg σ β} (hk : ∀ s, Inv s → ProgEffSpec Inv True Step EffOk Post (k (step s).2)) (hstep : ∀ s, Inv s → Step s (step s).1) : ProgEffSpec Inv True Step EffOk Post (MonadAtomic.runAtomic (m := ThreadProg σ) step >>= k) := .atomic (fun s => (step s).1) (fun s => k (step s).2) trivial hstep hk
theorem ProgEffSpec.runAtomicRead_bind {EffOk : ServerEffect → Prop} (f : σ → α) {k : α → ThreadProg σ β} (hk : ∀ s, Inv s → ProgEffSpec Inv True Step EffOk Post (k (f s))) (hrefl : ∀ s, Inv s → Step s s) : ProgEffSpec Inv True Step EffOk Post (MonadAtomic.runAtomicRead (m := ThreadProg σ) f >>= k) := .atomic id (fun s => k (f s)) trivial hrefl hk
theorem ProgEffSpec.runAtomic_bind_val {EffOk : ServerEffect → Prop} (step : σ → σ × α) {k : α → ThreadProg σ β} (hk : ∀ a, ProgEffSpec Inv True Step EffOk Post (k a)) (hstep : ∀ s, Inv s → Step s (step s).1) : ProgEffSpec Inv True Step EffOk Post (MonadAtomic.runAtomic (m := ThreadProg σ) step >>= k) := ProgEffSpec.runAtomic_bind step (fun s _ => hk (step s).2) hstep
theorem ProgEffSpec.runAtomicRead_bind_val {EffOk : ServerEffect → Prop} (f : σ → α) {k : α → ThreadProg σ β} (hk : ∀ a, ProgEffSpec Inv True Step EffOk Post (k a)) (hrefl : ∀ s, Inv s → Step s s) : ProgEffSpec Inv True Step EffOk Post (MonadAtomic.runAtomicRead (m := ThreadProg σ) f >>= k) := ProgEffSpec.runAtomicRead_bind f (fun s _ => hk (f s)) hrefl

abbrev ProgSpec {σ α : Type} (Inv : σ → Prop) (AllowAtomic : Prop) (Step : σ → σ → Prop) (Post : α → Prop) : ThreadProg σ α → Prop := ProgEffSpec Inv AllowAtomic Step (fun _ => True) Post
abbrev ProgPreservesStepRel (Inv : σ → Prop) (Rel : σ → σ → Prop) (p : ThreadProg σ α) : Prop := ProgSpec Inv True Rel (fun _ => True) p
abbrev ProgPreservesInv (Inv : σ → Prop) (p : ThreadProg σ α) : Prop := ProgPreservesStepRel Inv (fun _ s' => Inv s') p
abbrev ProgEnsures (Inv : σ → Prop) (Post : α → Prop) (p : ThreadProg σ α) : Prop := ProgSpec Inv True (fun _ _ => True) Post p
abbrev NoAtomic (p : ThreadProg σ α) : Prop := ProgSpec (fun _ : σ => True) False (fun _ _ => True) (fun _ => True) p
theorem NoAtomic.pure (a : α) : NoAtomic (σ := σ) (.pure a) := ProgEffSpec.pure a trivial
theorem NoAtomic.io (eff : ServerEffect) (k : eff.Resp → ThreadProg σ α) (hk : ∀ r, NoAtomic (k r)) : NoAtomic (.io eff k) := ProgEffSpec.io eff k trivial hk
theorem ProgSpec.of_noAtomic {p : ThreadProg σ α} (h : NoAtomic p) : ProgSpec Inv A Step (fun _ => True) p := ProgEffSpec.mono h False.elim (fun _ _ => trivial) (fun h => h.elim) (fun _ _ => trivial) (fun _ _ => trivial)
theorem progPreservesStepRel_of_const (p : ThreadProg σ α) (h : ∀ s s', Rel s s') : ProgPreservesStepRel Inv Rel p := by
  induction p with | pure a => exact .pure a trivial | io _ _ ih => exact ProgEffSpec.io _ _ trivial ih | atomic _ _ ih => exact .atomic _ _ trivial (fun s _ => h s _) (fun s _ => ih s)

class SafeIO {σ α : Type} (p : ThreadProg σ α) : Prop where noAtomic : NoAtomic p
instance (a : α) : SafeIO (Pure.pure (f := ThreadProg σ) a) := ⟨.pure a⟩
instance (a : α) : SafeIO (ThreadProg.pure (σ := σ) a) := ⟨.pure a⟩
instance (eff : ServerEffect) : @SafeIO σ (no_index eff.Resp) (MonadServer.exec (m := ThreadProg σ) eff) := ⟨NoAtomic.io eff _ .pure⟩
theorem noAtomic_bind {p : ThreadProg σ α} {k : α → ThreadProg σ β} (hp : NoAtomic p) (hk : ∀ a, NoAtomic (k a)) : NoAtomic (p >>= k) := hp.bind fun a _ => hk a
theorem noAtomic_exec_map (eff : ServerEffect) (f : eff.Resp → α) : NoAtomic (σ := σ) (MonadServer.exec (m := ThreadProg σ) eff >>= fun r => Pure.pure (f r)) := NoAtomic.io eff _ fun r => .pure (f r)
instance (p : ThreadProg σ α) (k : α → ThreadProg σ β) [hp : SafeIO p] [hk : ∀ a, SafeIO (k a)] : SafeIO (p >>= k) := ⟨noAtomic_bind hp.noAtomic fun a => (hk a).noAtomic⟩
theorem noAtomic_flushWsEmits : ∀ es : List WsEmit, NoAtomic (flushWsEmits (m := ThreadProg σ) es) | [] => .pure () | e :: es => noAtomic_bind (NoAtomic.io (.wsBroadcast e.topic e.payload) _ .pure) fun _ => noAtomic_flushWsEmits es
instance (es : List WsEmit) : SafeIO (flushWsEmits (m := ThreadProg σ) es) := ⟨noAtomic_flushWsEmits es⟩

/-! ### Verified Server Helpers (`newId`, `mintBearerToken`, `hashBearerToken`) -/

abbrev BoundedId := Qed.Field (fun s : String => 1 ≤ s.length ∧ s.length ≤ 128)
def newId {m : Type → Type} [Monad m] [MonadServer m] (pfx : String := "") (bytes : UInt32 := 12) : m (Except ApiError BoundedId) :=
  MonadServer.randomHex bytes >>= fun rnd =>
    let raw := if pfx.isEmpty then rnd else pfx ++ "_" ++ rnd
    Pure.pure (if h : 1 ≤ raw.length ∧ raw.length ≤ 128 then .ok ⟨raw, h⟩ else .error (ApiError.internal "generated identifier length out of bounds (1..128)"))
instance (pfx : String) (bytes : UInt32) : SafeIO (newId (m := ThreadProg σ) pfx bytes) := ⟨noAtomic_exec_map _ _⟩

def mintBearerToken {m : Type → Type} [Monad m] [MonadServer m] (userId : String) (ttlSec : Nat := 86400 * 30) (secretEnv : String := "QED_AUTH_SECRET") : m (Except ApiError String) :=
  if userId.isEmpty || userId.contains '\x00' then Pure.pure (.error (ApiError.badRequest "invalid user id for bearer token"))
  else MonadServer.readEnv secretEnv >>= fun
    | none => Pure.pure (.error (ApiError.internal s!"missing required secret `{secretEnv}`"))
    | some sec => if sec.isEmpty then Pure.pure (.error (ApiError.internal s!"secret `{secretEnv}` is empty"))
        else MonadServer.nowMs >>= fun now => MonadServer.randomHex 16 >>= fun jti =>
          let payload := "v3." ++ toString (now.toNat / 1000 + ttlSec) ++ "." ++ jti ++ "." ++ userId
          Pure.pure (.ok (payload ++ "." ++ Proto.encodeHex (Qed.Crypto.hmacSha256Bytes sec.toUTF8 payload.toUTF8)))
instance (userId : String) (ttlSec : Nat) (secretEnv : String) : SafeIO (mintBearerToken (m := ThreadProg σ) userId ttlSec secretEnv) := ⟨by
  unfold mintBearerToken; split
  · exact .pure _
  · refine noAtomic_bind (NoAtomic.io (.readEnv secretEnv) _ .pure) fun | none => .pure _ | some sec => ?_
    dsimp only; split <;> first | exact .pure _ | exact noAtomic_bind (NoAtomic.io .nowMs _ .pure) fun _ => noAtomic_exec_map _ _⟩

def hashBearerToken (token : String) : String := Proto.encodeHex (Qed.Crypto.hmacSha256Bytes "qed-token-fingerprint-v1".toUTF8 token.toUTF8)
theorem ProgSpec.safeIO_bind (p : ThreadProg σ α) [hp : SafeIO p] {k : α → ThreadProg σ β} (hk : ∀ a, ProgSpec Inv A Step Post (k a)) : ProgSpec Inv A Step Post (p >>= k) := (ProgSpec.of_noAtomic hp.noAtomic).bind fun a _ => hk a
theorem ProgSpec.of_safeIO (p : ThreadProg σ α) [hp : SafeIO p] : ProgSpec Inv A Step (fun _ => True) p := ProgSpec.of_noAtomic hp.noAtomic
theorem safeIO_bind_preservesStepRel (p : ThreadProg σ α) [SafeIO p] {k : α → ThreadProg σ β} (hk : ∀ a, ProgPreservesStepRel Inv Rel (k a)) : ProgPreservesStepRel Inv Rel (p >>= k) := ProgSpec.safeIO_bind p hk

class SafeIOEnsures {σ α : Type} (p : ThreadProg σ α) (Q : outParam (α → Prop)) : Prop where (noAtomic : NoAtomic p) (ensures : ∀ {Inv : σ → Prop}, ProgEnsures Inv Q p)
instance (priority := low) {p : ThreadProg σ α} [h : SafeIOEnsures p Q] : SafeIO p := ⟨h.noAtomic⟩
theorem safeIOEnsures_bind (p : ThreadProg σ α) [h : SafeIOEnsures p Q] {k : α → ThreadProg σ β} (hk : ∀ a, Q a → ProgEnsures Inv Post (k a)) : ProgEnsures Inv Post (p >>= k) := h.ensures.bind hk
theorem safeIOEnsures_final {Post : α → Prop} (p : ThreadProg σ α) [h : SafeIOEnsures p Q] (himp : ∀ a, Q a → Post a) : ProgEnsures Inv Post p := ProgEffSpec.mono h.ensures id (fun _ h => h) (fun _ _ _ _ h => h) (fun _ h => h) himp
end ThreadProgSpecs

/-! ## Multi-Core Schedule & Linearizability Proofs -/

section MultiCore
variable {σ Tgt Out : Type} {Inv : σ → Prop}
structure MultiCoreState (σ Out : Type) where (shared : σ) (threads : List (ThreadProg σ Out))
inductive MultiCoreStep {σ Out : Type} (Inv : σ → Prop) : MultiCoreState σ Out → MultiCoreState σ Out → Prop where
  | spawn (s : σ) (ts : List (ThreadProg σ Out)) (p : ThreadProg σ Out) : ProgPreservesInv Inv p → MultiCoreStep Inv ⟨s, ts⟩ ⟨s, p :: ts⟩
  | reap (s : σ) (pre post : List (ThreadProg σ Out)) (out : Out) : MultiCoreStep Inv ⟨s, pre ++ .pure out :: post⟩ ⟨s, pre ++ post⟩
  | stepIo (s : σ) (pre post : List (ThreadProg σ Out)) (eff : ServerEffect) (k : eff.Resp → ThreadProg σ Out) (resp : eff.Resp) : MultiCoreStep Inv ⟨s, pre ++ .io eff k :: post⟩ ⟨s, pre ++ k resp :: post⟩
  | stepAtomic (s : σ) (pre post : List (ThreadProg σ Out)) (st : σ → σ) (next : σ → ThreadProg σ Out) : MultiCoreStep Inv ⟨s, pre ++ .atomic st next :: post⟩ ⟨st s, pre ++ next s :: post⟩
inductive Schedule {S : Type} (Step : S → S → Prop) : S → S → Prop where
  | refl (st : S) : Schedule Step st st | step {st₁ st₂ st₃ : S} : Schedule Step st₁ st₂ → Step st₂ st₃ → Schedule Step st₁ st₃
theorem Schedule.preserves {S : Type} {Step : S → S → Prop} {P : S → Prop} {st₁ st₂ : S} (h : Schedule Step st₁ st₂) (hinit : P st₁) (hstep : ∀ {a b}, Step a b → P a → P b) : P st₂ := by
  induction h with | refl => exact hinit | step _ hs ih => exact hstep hs ih
abbrev MultiCoreSchedule {σ Out : Type} (Inv : σ → Prop) := Schedule (@MultiCoreStep σ Out Inv)
private theorem pool_replace_mid {α : Type} {P : α → Prop} {pre post : List α} {x y : α} (hpool : ∀ q ∈ pre ++ x :: post, P q) (hy : P y) : ∀ q ∈ pre ++ y :: post, P q := fun q hq =>
  (List.mem_append.1 hq).elim (fun h => hpool q (List.mem_append_left _ h)) fun h => (List.mem_cons.1 h).elim (· ▸ hy) fun h2 => hpool q (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
private theorem step_preserves_inv_and_pool {st₁ st₂ : MultiCoreState σ Out} (hstep : MultiCoreStep Inv st₁ st₂) (hinv : Inv st₁.shared) (hpool : ∀ p ∈ st₁.threads, ProgPreservesInv Inv p) : Inv st₂.shared ∧ (∀ p ∈ st₂.threads, ProgPreservesInv Inv p) := by
  have mid {x : ThreadProg σ Out} {pre post} (hp : ∀ p ∈ pre ++ x :: post, ProgPreservesInv Inv p) : ProgPreservesInv Inv x := hp x (List.mem_append_right _ (List.mem_cons_self ..))
  cases hstep with
  | spawn _ _ _ hp => exact ⟨hinv, fun q hq => (List.mem_cons.1 hq).elim (· ▸ hp) (hpool q)⟩
  | reap _ _ _ _ => exact ⟨hinv, fun q hq => (List.mem_append.1 hq).elim (fun h => hpool q (List.mem_append_left _ h)) (fun h => hpool q (List.mem_append_right _ (List.mem_cons_of_mem _ h)))⟩
  | stepIo _ _ _ _ _ resp => cases mid hpool with | io _ _ _ hk => exact ⟨hinv, pool_replace_mid hpool (hk resp)⟩
  | stepAtomic s _ _ _ _ => cases mid hpool with | atomic _ _ _ hst hnext => exact ⟨hst s hinv, pool_replace_mid hpool (hnext s hinv)⟩
theorem concurrent_schedule_preserves_inv (Inv : σ → Prop) (s₀ : σ) (st : MultiCoreState σ Out) (hinit : Inv s₀) (hsched : MultiCoreSchedule Inv ⟨s₀, []⟩ st) : Inv st.shared :=
  (hsched.preserves (P := fun s => Inv s.shared ∧ ∀ p ∈ s.threads, ProgPreservesInv Inv p) ⟨hinit, fun _ hm => nomatch hm⟩ (fun hstep ih => step_preserves_inv_and_pool hstep ih.1 ih.2)).1

structure TrackedMultiCoreState (σ Tgt Out : Type) where (shared : σ) (target : ThreadProg σ Tgt) (others : List (ThreadProg σ Out))
inductive TrackedMultiCoreStep {σ Tgt Out : Type} (Inv : σ → Prop) : TrackedMultiCoreState σ Tgt Out → TrackedMultiCoreState σ Tgt Out → Prop where
  | stepOther {s₁ s₂ : σ} {os₁ os₂ : List (ThreadProg σ Out)} (t : ThreadProg σ Tgt) : MultiCoreStep Inv ⟨s₁, os₁⟩ ⟨s₂, os₂⟩ → TrackedMultiCoreStep Inv ⟨s₁, t, os₁⟩ ⟨s₂, t, os₂⟩
  | stepTargetIo (s : σ) (os : List (ThreadProg σ Out)) (eff : ServerEffect) (k : eff.Resp → ThreadProg σ Tgt) (resp : eff.Resp) : TrackedMultiCoreStep Inv ⟨s, .io eff k, os⟩ ⟨s, k resp, os⟩
  | stepTargetAtomic (s : σ) (os : List (ThreadProg σ Out)) (st : σ → σ) (next : σ → ThreadProg σ Tgt) : TrackedMultiCoreStep Inv ⟨s, .atomic st next, os⟩ ⟨st s, next s, os⟩
abbrev TrackedMultiCoreSchedule {σ Tgt Out : Type} (Inv : σ → Prop) := Schedule (@TrackedMultiCoreStep σ Tgt Out Inv)
theorem concurrent_schedule_ensures (Inv : σ → Prop) (Post : Tgt → Prop) (s₀ : σ) (tgt₀ : ThreadProg σ Tgt) (st : TrackedMultiCoreState σ Tgt Out)
    (hinit : Inv s₀) (htinv : ProgPreservesInv Inv tgt₀) (htens : ProgEnsures Inv Post tgt₀) (hsched : TrackedMultiCoreSchedule Inv ⟨s₀, tgt₀, []⟩ st) : Inv st.shared ∧ ∀ out, st.target = .pure out → Post out := by
  have h := hsched.preserves (P := fun s => Inv s.shared ∧ ProgPreservesInv Inv s.target ∧ ProgEnsures Inv Post s.target ∧ ∀ p ∈ s.others, ProgPreservesInv Inv p)
    ⟨hinit, htinv, htens, fun _ hm => nomatch hm⟩ fun hstep ⟨hinv, ht1, ht2, hop⟩ => by
      cases hstep with
      | stepOther _ hs => let ⟨hi', ho'⟩ := step_preserves_inv_and_pool hs hinv hop; exact ⟨hi', ht1, ht2, ho'⟩
      | stepTargetIo _ _ _ _ resp => cases ht1 with | io _ _ _ hk1 => cases ht2 with | io _ _ _ hk2 => exact ⟨hinv, hk1 resp, hk2 resp, hop⟩
      | stepTargetAtomic s _ _ _ => cases ht1 with | atomic _ _ _ hst hn1 => cases ht2 with | atomic _ _ _ _ hn2 => exact ⟨hst s hinv, hn1 s hinv, hn2 s hinv, hop⟩
  exact ⟨h.1, fun out hout => by cases hout ▸ h.2.2.1 with | pure _ hp => exact hp⟩
end MultiCore

/-! ## Verified Scheduled / Background Server Jobs -/

structure JobMeta where (name : String) (intervalMs : Nat) (intervalPos : 0 < intervalMs)
abbrev JobSysFn (σ α : Type) (srvName jobName : String) :=
  {m : Type → Type} → [Monad m] → [MonadServer m] → [MonadAtomic σ m] → (ctx : RequestCtx) → ctx.principal = .system (srvName ++ "." ++ jobName) → m (Except ApiError α)
structure ServerJob (σ : Type) extends JobMeta where
  runM      : {m : Type → Type} → [Monad m] → [MonadServer m] → [MonadAtomic σ m] → m (Except ApiError Unit)
  runWorkM? : Option ({m : Type → Type} → [Monad m] → [MonadServer m] → [MonadAtomic σ m] → m (Except ApiError Bool)) := none
structure VerifiedJob (σ : Type) (Inv : σ → Prop) extends ServerJob σ where
  preserves : ProgPreservesInv Inv (runM (m := ThreadProg σ))
structure IoJob extends JobMeta where
  runOnce     : IO (Except ApiError Unit)
  runWorkOnce : IO (Except ApiError Bool) := runOnce.map fun | .ok () => .ok false | .error e => .error e

@[noinline] def ServerJob.mkSystem {σ : Type} (srvName jobName : String) (intervalMs : Nat) (intervalPos : 0 < intervalMs)
    (run : JobSysFn σ Unit srvName jobName) (runWork? : Option (JobSysFn σ Bool srvName jobName) := none) : ServerJob σ :=
  let ctx := RequestCtx.forPrincipal (.system (srvName ++ "." ++ jobName))
  { name := jobName, intervalMs, intervalPos, runM := fun {_m} _ _ _ => run ctx (RequestCtx.principal_forPrincipal _),
    runWorkM? := runWork?.map fun rw => fun {_m} _ _ _ => rw ctx (RequestCtx.principal_forPrincipal _) }

@[noinline] def VerifiedJob.mkSystem {σ : Type} {Inv : σ → Prop} (srvName jobName : String) (intervalMs : Nat) (intervalPos : 0 < intervalMs)
    (run : JobSysFn σ Unit srvName jobName) (runWork? : Option (JobSysFn σ Bool srvName jobName) := none)
    (preserves : ∀ (ctx : RequestCtx) (h : ctx.principal = .system (srvName ++ "." ++ jobName)), ProgPreservesInv Inv (run (m := ThreadProg σ) ctx h)) : VerifiedJob σ Inv :=
  { toServerJob := ServerJob.mkSystem srvName jobName intervalMs intervalPos run runWork?,
    preserves := preserves (RequestCtx.forPrincipal (.system (srvName ++ "." ++ jobName))) (RequestCtx.principal_forPrincipal _) }

def ServerJob.toIoJob {σ : Type} (srvInst : MonadServer IO) (atomicInst : MonadAtomic σ IO) (j : ServerJob σ) : IoJob :=
  let run := @j.runM IO _ srvInst atomicInst
  { j.toJobMeta with runOnce := run, runWorkOnce := j.runWorkM?.elim (run.map fun | .ok () => .ok false | .error e => .error e) (@· IO _ srvInst atomicInst) }
theorem verifiedJob_spawn_step {σ : Type} {Inv : σ → Prop} (j : VerifiedJob σ Inv) (s : σ) (ts : List (ThreadProg σ (Except ApiError Unit))) :
    MultiCoreStep Inv ⟨s, ts⟩ ⟨s, j.runM (m := ThreadProg σ) :: ts⟩ := .spawn s ts (j.runM (m := ThreadProg σ)) j.preserves

def runWorkJobLoop (name : String) (intervalMs : UInt32) (runWorkOnce : IO (Except ApiError Bool))
    (stopFlag? : Option (IO.Ref Bool) := none) (sleepFirst : Bool := true) : Nat → IO Unit
  | 0 => pure ()
  | fuel + 1 => do
      let stopped := stopFlag?.elim (pure false) (·.get)
      if ← stopped then return ()
      if sleepFirst then IO.sleep intervalMs; if ← stopped then return ()
      let nextSleep ← match ← runWorkOnce with
        | .ok more => pure (!more) | .error e => IO.eprintln s!"[qed job `{name}`] error: {e.message}"; pure true
      runWorkJobLoop name intervalMs runWorkOnce stopFlag? nextSleep fuel
def spawnServerJobs (jobs : Array IoJob) (stopFlag? : Option (IO.Ref Bool) := none) (maxTicks : Nat := 1000000000000) :
    IO (Array (Task (Except IO.Error Unit))) :=
  jobs.mapM fun job => IO.asTask (prio := .dedicated) (runWorkJobLoop job.name (min job.intervalMs 2147483647).toUInt32 job.runWorkOnce stopFlag? true maxTicks)
abbrev runServerJobs := @spawnServerJobs

/-! ## Inferred Domain Errors, Control-Flow Combinators & Opaque SSA Stepping (`srvLetEq`) -/

inductive SrvFailure (ε : Type) where
  | api (err : ApiError) | domain (tag : ε) (message : String)
deriving Inhabited, BEq
def SrvFailure.toWire {ε α : Type} : Except (SrvFailure ε) α → Except ApiError (Except (RpcDomainError ε) α)
  | .ok a => .ok (.ok a) | .error (.domain t msg) => .ok (.error ⟨t, msg⟩) | .error (.api err) => .error err

class SrvIdx (ι : Type) where toNat : ι → Nat
@[inline] instance : SrvIdx Nat := ⟨id⟩
@[inline] instance {n : Nat} : SrvIdx (Fin n) := ⟨Fin.val⟩
@[simp] theorem SrvIdx.toNat_nat (i : Nat) : SrvIdx.toNat i = i := rfl
@[simp] theorem SrvIdx.toNat_fin {n : Nat} (i : Fin n) : SrvIdx.toNat i = i.val := rfl

class SrvLiftOpt (α Inner : Type) where liftOpt : α → Option Inner
@[inline] instance {Inner : Type} : SrvLiftOpt (Option Inner) Inner := ⟨id⟩
@[inline] instance {Inner : Type} {p : Inner → Prop} : SrvLiftOpt (Qed.Field p) Inner := ⟨fun f => some f.val⟩
@[inline] instance {Inner : Type} {p : Inner → Prop} : SrvLiftOpt (Option (Qed.Field p)) Inner := ⟨Option.map Qed.Field.val⟩
@[inline] instance (priority := low) {Inner : Type} : SrvLiftOpt Inner Inner := ⟨Option.some⟩
@[simp] theorem SrvLiftOpt.liftOpt_opt {Inner : Type} (x : Option Inner) : SrvLiftOpt.liftOpt x = x := rfl
@[simp] theorem SrvLiftOpt.liftOpt_val {Inner : Type} (x : Inner) : SrvLiftOpt.liftOpt (Inner := Inner) x = some x := rfl

def mkFail1 (msg : String) : ApiError := ApiError.badRequest msg
def mkFail2 (code : Nat) (msg : String) : ApiError := ⟨code, msg⟩
def mkFailDom {ε : Type} (tag : ε) (msg : String) : SrvFailure ε := .domain tag msg

class SrvErr (E : Type) where ofApi : ApiError → E
@[reducible] instance : SrvErr ApiError := ⟨id⟩
@[reducible] instance {ε : Type} : SrvErr (SrvFailure ε) := ⟨SrvFailure.api⟩

class SrvUnwrap (E W : Type) (Val : outParam Type) where unwrap : W → Except E Val
@[reducible] instance {E α : Type} : SrvUnwrap E (Except E α) α := ⟨id⟩
@[reducible] instance {ε α : Type} : SrvUnwrap (SrvFailure ε) (Except ApiError α) α := ⟨fun | .ok a => .ok a | .error e => .error (.api e)⟩
@[reducible] instance {E α : Type} [SrvErr E] : SrvUnwrap E (Except String α) α := ⟨fun | .ok a => .ok a | .error e => .error (SrvErr.ofApi (ApiError.badRequest e))⟩
@[reducible] instance {E α : Type} [SrvErr E] : SrvUnwrap E (Option α) α := ⟨fun | some a => .ok a | none => .error (SrvErr.ofApi (ApiError.notFound "optional value was empty"))⟩

class SrvCatchArms (W : Type) (Err : outParam Type) (Val : outParam Type) where unwrap : W → Except Err Val
@[reducible] instance {E α : Type} : SrvCatchArms (Except E α) E α := ⟨id⟩
@[reducible] instance {α : Type} : SrvCatchArms (Option α) ApiError α := ⟨fun | some a => .ok a | none => .error (ApiError.notFound "optional value was empty")⟩

class SrvUnwrapOpt (W Inner : Type) (Val : outParam Type) where unwrapOpt : W → Except (Except ApiError (Option Inner)) Val
@[reducible] instance {Inner α : Type} : SrvUnwrapOpt (Option α) Inner α := ⟨fun | some a => .ok a | none => .error (.ok none)⟩
@[reducible] instance {Inner α : Type} : SrvUnwrapOpt (Except ApiError α) Inner α := ⟨fun | .ok a => .ok a | .error e => .error (.error e)⟩

class SrvRetAwait (E W : Type) (Val : outParam Type) where liftRet : W → Except E Val
@[reducible] instance {E W Val : Type} [SrvUnwrap E W Val] : SrvRetAwait E W Val := ⟨SrvUnwrap.unwrap⟩
@[reducible] instance (priority := low) {E α : Type} : SrvRetAwait E α α := ⟨Except.ok⟩

@[simp] theorem srvUnwrap_srvFailure_ok_iff {ε α : Type} (x : Except ApiError α) (a : α) : (SrvUnwrap.unwrap (E := SrvFailure ε) x = Except.ok a) = (x = Except.ok a) := propext (by cases x <;> simp [SrvUnwrap.unwrap])
@[simp] theorem srvUnwrap_str_ok_iff {E α : Type} [SrvErr E] (x : Except String α) (a : α) : (SrvUnwrap.unwrap (E := E) x = Except.ok a) = (x = Except.ok a) := propext (by cases x <;> simp [SrvUnwrap.unwrap])
@[simp] theorem srvUnwrap_opt_ok_iff {E α : Type} [SrvErr E] (x : Option α) (a : α) : (SrvUnwrap.unwrap (E := E) x = Except.ok a) = (x = some a) := propext (by cases x <;> simp [SrvUnwrap.unwrap])
@[inline] def srvLetEq {α β : Type} (val : α) (k : (x : α) → x = val → β) : β := k val rfl
theorem srvLetEq_elim {α β : Type} (P : β → Prop) (val : α) (k : (x : α) → x = val → β) (hk : ∀ (x : α) (hx : x = val), P (k x hx)) : P (srvLetEq val k) := hk val rfl
@[inline] def matchOptEq {α β : Type} : (x : Option α) → β → ((a : α) → x = some a → β) → β
  | none, onNone, _ => onNone
  | some a, _, onSome => onSome a rfl
@[simp, cbv_eval] theorem matchOptEq_none {α β : Type} (onNone : β) (onSome : (a : α) → (none : Option α) = some a → β) :
    matchOptEq none onNone onSome = onNone := rfl
@[simp, cbv_eval] theorem matchOptEq_some {α β : Type} (a : α) (onNone : β) (onSome : (x : α) → some a = some x → β) :
    matchOptEq (some a) onNone onSome = onSome a rfl := rfl
theorem matchOptEq_of_eq_none {α β : Type} {x : Option α} (h : x = none) (onNone : β) (onSome : (a : α) → x = some a → β) :
    matchOptEq x onNone onSome = onNone := by subst h; rfl
theorem matchOptEq_of_eq_some {α β : Type} {x : Option α} {a : α} (h : x = some a) (onNone : β) (onSome : (a' : α) → x = some a' → β) :
    matchOptEq x onNone onSome = onSome a h := by subst h; rfl

@[inline] def srvEmitSeq {σ ρ : Type} (first : σ × List WsEmit × Option ρ) (next : σ → List WsEmit → σ × List WsEmit × Option ρ) : σ × List WsEmit × Option ρ := match first with | (s', es, none) => next s' es | r => r
@[inline] def srvSeq {σ ρ : Type} (first : σ × Option ρ) (next : σ → σ × Option ρ) : σ × Option ρ := match first with | (s', none) => next s' | r => r
@[inline] def srvFinishEmit {E σ α : Type} [SrvErr E] (s₀ : σ) (res : σ × List WsEmit × Option (Except E α)) : σ × (Except E α × List WsEmit) :=
  match res with | (s', es, some (.ok v)) => (s', .ok v, es) | (_, _, some (.error e)) => (s₀, .error e, []) | (_, _, none) => (s₀, .error (SrvErr.ofApi (ApiError.internal "unreachable missing return")), [])
@[inline] def srvFinish {E σ α : Type} [SrvErr E] (s₀ : σ) (res : σ × Option (Except E α)) : σ × Except E α := let p := srvFinishEmit s₀ (res.1, [], res.2); (p.1, p.2.1)
@[inline] def srvAtomicCommitEmit {E σ α : Type} (s₀ : σ) (res : σ × List WsEmit × Option (Except E α)) : σ × (Option (Except E α) × List WsEmit) :=
  match res with | (s', es, none) => (s', none, es) | (s', es, some (.ok v)) => (s', some (.ok v), es) | (_, _, some (.error e)) => (s₀, some (.error e), [])
@[inline] def srvAtomicCommit {E σ α : Type} (s₀ : σ) (res : σ × Option (Except E α)) : σ × Option (Except E α) := let p := srvAtomicCommitEmit s₀ (res.1, [], res.2); (p.1, p.2.1)
@[inline, specialize] def srvSeqM {m : Type → Type} [Monad m] {ρ : Type} (first : m (Option ρ)) (next : Unit → m (Option ρ)) : m (Option ρ) := do match ← first with | some r => return some r | none => next ()
@[inline, specialize] def srvFinishM {E : Type} [SrvErr E] {m : Type → Type} [Monad m] {α : Type} (res : m (Option (Except E α))) : m (Except E α) := do match ← res with | some r => return r | none => return .error (SrvErr.ofApi (ApiError.internal "unreachable missing return"))
@[inline, specialize] def srvMapOk {m : Type → Type} [Monad m] {E α β : Type} (act : m (Except E α)) (f : α → β) : m (Except E β) := act >>= fun r => pure (r.map f)
@[inline, specialize] def srvMapWire {m : Type → Type} [Monad m] {D α β : Type} (act : m (Except (SrvFailure D) α)) (f : Except (RpcDomainError D) α → β) : m (Except ApiError β) := act >>= fun r => pure ((SrvFailure.toWire r).map f)

section StructuralProgLemmas
variable {σ σS E α β γ ρ : Type} {Inv : σ → Prop} {A : Prop} {Step : σ → σ → Prop} {EffOk : ServerEffect → Prop}
theorem progEffSpec_srvFinishM [SrvErr E] {Post : Except E α → Prop} {res : ThreadProg σ (Option (Except E α))} (hRes : ProgEffSpec Inv A Step EffOk (fun | some r => Post r | none => Post (.error (SrvErr.ofApi (ApiError.internal "unreachable missing return")))) res) : ProgEffSpec Inv A Step EffOk Post (srvFinishM (E := E) (m := ThreadProg σ) res) := hRes.bind fun | some r, hr => .pure r hr | none, hn => .pure _ hn
theorem progEffSpec_srvFinishM_bind [SrvErr E] {Post : β → Prop} {res : ThreadProg σ (Option (Except E α))} {k : Except E α → ThreadProg σ β} (hRes : ProgEffSpec Inv A Step EffOk (fun | some r => ProgEffSpec Inv A Step EffOk Post (k r) | none => ProgEffSpec Inv A Step EffOk Post (k (.error (SrvErr.ofApi (ApiError.internal "unreachable missing return"))))) res) : ProgEffSpec Inv A Step EffOk Post (srvFinishM (E := E) (m := ThreadProg σ) res >>= k) := (progEffSpec_srvFinishM (Post := fun r => ProgEffSpec Inv A Step EffOk Post (k r)) hRes).bind fun _ h => h
theorem progEffSpec_srvFinishM_triv [SrvErr E] {res : ThreadProg σ (Option (Except E α))} (hRes : ProgEffSpec Inv A Step EffOk (fun _ => True) res) : ProgEffSpec Inv A Step EffOk (fun _ => True) (srvFinishM (E := E) (m := ThreadProg σ) res) := hRes.bind fun | some r, _ => .pure r trivial | none, _ => .pure _ trivial
theorem noAtomic_srvFinishM [SrvErr E] {res : ThreadProg σ (Option (Except E α))} (h : NoAtomic res) : NoAtomic (srvFinishM (E := E) (m := ThreadProg σ) res) := progEffSpec_srvFinishM_triv h
theorem progEffSpec_srvSeqM {Post : Option ρ → Prop} {first : ThreadProg σ (Option ρ)} {next : Unit → ThreadProg σ (Option ρ)} (hNext : ProgEffSpec Inv A Step EffOk Post (next ())) (hFirst : ProgEffSpec Inv A Step EffOk (fun | some r => Post (some r) | none => True) first) : ProgEffSpec Inv A Step EffOk Post (srvSeqM (m := ThreadProg σ) first next) := hFirst.bind fun | some r, hr => .pure (some r) hr | none, _ => hNext
theorem progEffSpec_srvSeqM_bind {Post : β → Prop} {first : ThreadProg σ (Option ρ)} {next : Unit → ThreadProg σ (Option ρ)} {k : Option ρ → ThreadProg σ β} (hNext : ProgEffSpec Inv A Step EffOk Post (next () >>= k)) (hFirst : ProgEffSpec Inv A Step EffOk (fun | some r => ProgEffSpec Inv A Step EffOk Post (k (some r)) | none => True) first) : ProgEffSpec Inv A Step EffOk Post (srvSeqM (m := ThreadProg σ) first next >>= k) := by
  change ProgEffSpec Inv A Step EffOk Post ((first >>= fun | some r => pure (some r) | none => next ()) >>= k); rw [threadProg_bind_assoc]; exact hFirst.bind fun | some r, hr => hr | none, _ => hNext
theorem progEffSpec_srvSeqM_triv {first : ThreadProg σ (Option ρ)} {next : Unit → ThreadProg σ (Option ρ)} (hNext : ProgEffSpec Inv A Step EffOk (fun _ => True) (next ())) (hFirst : ProgEffSpec Inv A Step EffOk (fun _ => True) first) : ProgEffSpec Inv A Step EffOk (fun _ => True) (srvSeqM (m := ThreadProg σ) first next) := hFirst.bind fun | some r, _ => .pure (some r) trivial | none, _ => hNext
theorem noAtomic_srvSeqM {first : ThreadProg σ (Option ρ)} {next : Unit → ThreadProg σ (Option ρ)} (hFirst : NoAtomic first) (hNext : NoAtomic (next ())) : NoAtomic (srvSeqM (m := ThreadProg σ) first next) := progEffSpec_srvSeqM_triv hNext hFirst
theorem progEffSpec_matchOptEq {Post : β → Prop} {x : Option α} {onNone : ThreadProg σ β} {onSome : (a : α) → x = some a → ThreadProg σ β}
    (hNone : x = none → ProgEffSpec Inv A Step EffOk Post onNone)
    (hSome : ∀ (a : α) (h : x = some a), ProgEffSpec Inv A Step EffOk Post (onSome a h)) :
    ProgEffSpec Inv A Step EffOk Post (matchOptEq x onNone onSome) := by
  cases x with | none => exact hNone rfl | some a => exact hSome a rfl
theorem progEffSpec_matchOptEq_bind {Post : γ → Prop} {x : Option α} {onNone : ThreadProg σ β} {onSome : (a : α) → x = some a → ThreadProg σ β}
    {k : β → ThreadProg σ γ}
    (hNone : x = none → ProgEffSpec Inv A Step EffOk Post (onNone >>= k))
    (hSome : ∀ (a : α) (h : x = some a), ProgEffSpec Inv A Step EffOk Post (onSome a h >>= k)) :
    ProgEffSpec Inv A Step EffOk Post (matchOptEq x onNone onSome >>= k) := by
  cases x with | none => exact hNone rfl | some a => exact hSome a rfl
theorem noAtomic_matchOptEq {x : Option α} {onNone : ThreadProg σ β} {onSome : (a : α) → x = some a → ThreadProg σ β}
    (hNone : x = none → NoAtomic onNone) (hSome : ∀ (a : α) (h : x = some a), NoAtomic (onSome a h)) :
    NoAtomic (matchOptEq x onNone onSome) := progEffSpec_matchOptEq hNone hSome
instance {x : Option α} {onNone : ThreadProg σ β} {onSome : (a : α) → x = some a → ThreadProg σ β}
    [hNone : SafeIO onNone] [hSome : ∀ (a : α) (h : x = some a), SafeIO (onSome a h)] :
    SafeIO (matchOptEq x onNone onSome) := ⟨noAtomic_matchOptEq (fun _ => hNone.noAtomic) (fun a h => (hSome a h).noAtomic)⟩

def srvForFoldM {m : Type → Type} [Monad m] (xs : List α) (st : σS) (body : σS → α → m (Qed.QedLoopStep σS ρ)) : m (σS × Option ρ) :=
  match xs with | [] => pure (st, none) | x :: rest => body st x >>= fun | .next st' => srvForFoldM rest st' body | .breakLoop st' => pure (st', none) | .ret st' r => pure (st', some r)
def srvForRangeAuxM {m : Type → Type} [Monad m] (cur step : Nat) : Nat → σS → (σS → Nat → m (Qed.QedLoopStep σS ρ)) → m (σS × Option ρ)
  | 0, st, _ => pure (st, none) | k + 1, st, body => body st cur >>= fun | .next st' => srvForRangeAuxM (cur + step) step k st' body | .breakLoop st' => pure (st', none) | .ret st' r => pure (st', some r)
def srvForRangeM {m : Type → Type} [Monad m] (r : Qed.QedRange) (st : σS) (body : σS → Nat → m (Qed.QedLoopStep σS ρ)) : m (σS × Option ρ) := srvForRangeAuxM r.start r.step r.count st body
theorem srvForRangeAuxM_eq_srvForFoldM {m : Type → Type} [Monad m] (step : Nat) (body : σS → Nat → m (Qed.QedLoopStep σS ρ)) : ∀ (k cur : Nat) (st : σS), srvForRangeAuxM cur step k st body = srvForFoldM (Qed.QedRange.toListAux cur step k) st body
  | 0, _, _ => rfl | k + 1, cur, st => by simp only [srvForRangeAuxM, Qed.QedRange.toListAux, srvForFoldM]; congr 1; funext res; cases res with | next st' => exact srvForRangeAuxM_eq_srvForFoldM step body k (cur + step) st' | breakLoop _ | ret _ _ => rfl
theorem srvForRangeM_eq_srvForFoldM {m : Type → Type} [Monad m] (r : Qed.QedRange) (st : σS) (body : σS → Nat → m (Qed.QedLoopStep σS ρ)) : srvForRangeM r st body = srvForFoldM r.toList st body := srvForRangeAuxM_eq_srvForFoldM r.step body r.count r.start st
theorem progEffSpec_srvForFoldM {Post : σS × Option ρ → Prop} (body : σS → α → ThreadProg σ (Qed.QedLoopStep σS ρ)) (hDone : ∀ st, Post (st, none)) (xs : List α) (st : σS) (hb : ∀ st' x, x ∈ xs → ProgEffSpec Inv A Step EffOk (fun | .next _ | .breakLoop _ => True | .ret s' v => Post (s', some v)) (body st' x)) : ProgEffSpec Inv A Step EffOk Post (srvForFoldM xs st body) := by
  induction xs generalizing st with | nil => exact .pure (st, none) (hDone st) | cons x rest ih => exact (hb st x (List.mem_cons_self ..)).bind fun | .next st', _ => ih st' (fun s' y hy => hb s' y (List.mem_cons_of_mem x hy)) | .breakLoop st', _ => .pure (st', none) (hDone st') | .ret st' v, hv => .pure (st', some v) hv
theorem progEffSpec_srvForFoldM_bind {Post : γ → Prop} (xs : List α) (st : σS) (body : σS → α → ThreadProg σ (Qed.QedLoopStep σS ρ)) {k : σS × Option ρ → ThreadProg σ γ} (hDone : ∀ st', ProgEffSpec Inv A Step EffOk Post (k (st', none))) (hb : ∀ st' x, x ∈ xs → ProgEffSpec Inv A Step EffOk (fun | .next _ | .breakLoop _ => True | .ret s' v => ProgEffSpec Inv A Step EffOk Post (k (s', some v))) (body st' x)) : ProgEffSpec Inv A Step EffOk Post (srvForFoldM xs st body >>= k) := (progEffSpec_srvForFoldM body (Post := fun p => ProgEffSpec Inv A Step EffOk Post (k p)) hDone xs st hb).bind fun _ h => h
theorem progEffSpec_srvForRangeM {Post : σS × Option ρ → Prop} (body : σS → Nat → ThreadProg σ (Qed.QedLoopStep σS ρ)) (hDone : ∀ st, Post (st, none)) (r : Qed.QedRange) (st : σS) (hb : ∀ st' i, r.start ≤ i → i < r.stop → ProgEffSpec Inv A Step EffOk (fun | .next _ | .breakLoop _ => True | .ret s' v => Post (s', some v)) (body st' i)) : ProgEffSpec Inv A Step EffOk Post (srvForRangeM r st body) := by rw [srvForRangeM_eq_srvForFoldM]; exact progEffSpec_srvForFoldM body hDone r.toList st fun st' i hi => let b := r.mem_toList_bounds hi; hb st' i b.1 b.2
theorem progEffSpec_srvForRangeM_bind {Post : γ → Prop} (r : Qed.QedRange) (st : σS) (body : σS → Nat → ThreadProg σ (Qed.QedLoopStep σS ρ)) {k : σS × Option ρ → ThreadProg σ γ} (hDone : ∀ st', ProgEffSpec Inv A Step EffOk Post (k (st', none))) (hb : ∀ st' i, r.start ≤ i → i < r.stop → ProgEffSpec Inv A Step EffOk (fun | .next _ | .breakLoop _ => True | .ret s' v => ProgEffSpec Inv A Step EffOk Post (k (s', some v))) (body st' i)) : ProgEffSpec Inv A Step EffOk Post (srvForRangeM r st body >>= k) := by rw [srvForRangeM_eq_srvForFoldM]; exact progEffSpec_srvForFoldM_bind r.toList st body hDone fun st' i hi => let b := r.mem_toList_bounds hi; hb st' i b.1 b.2
theorem noAtomic_srvForFoldM (body : σS → α → ThreadProg σ (Qed.QedLoopStep σS ρ)) (hb : ∀ s x, NoAtomic (body s x)) (xs : List α) (st : σS) : NoAtomic (srvForFoldM xs st body) :=
  progEffSpec_srvForFoldM body (fun _ => trivial) xs st fun s x _ => ProgEffSpec.mono (hb s x) id (fun _ h => h) (fun _ _ _ _ h => h) (fun _ h => h) fun | .next _, _ | .breakLoop _, _ | .ret _ _, _ => trivial
instance (xs : List α) (st : σS) (body : σS → α → ThreadProg σ (Qed.QedLoopStep σS ρ)) [hb : ∀ s x, SafeIO (body s x)] : SafeIO (srvForFoldM xs st body) := ⟨noAtomic_srvForFoldM body (fun s x => (hb s x).noAtomic) xs st⟩
theorem noAtomic_srvForRangeM (r : Qed.QedRange) (st : σS) (body : σS → Nat → ThreadProg σ (Qed.QedLoopStep σS ρ)) (hb : ∀ s i, NoAtomic (body s i)) : NoAtomic (srvForRangeM r st body) := by rw [srvForRangeM_eq_srvForFoldM]; exact noAtomic_srvForFoldM body hb r.toList st
instance (r : Qed.QedRange) (st : σS) (body : σS → Nat → ThreadProg σ (Qed.QedLoopStep σS ρ)) [hb : ∀ s i, SafeIO (body s i)] : SafeIO (srvForRangeM r st body) := ⟨noAtomic_srvForRangeM r st body (fun s i => (hb s i).noAtomic)⟩

@[noinline, nospecialize] def dbRunTx [SrvErr E] {m : Type → Type} [Monad m] [MonadServer m] (cfg : Db.DbConfig) (body : UInt64 → m (Option (Except E α))) (auth : AuthToken := AuthToken.anonymous) : m (Option (Except E α)) := do
  match ← MonadServer.dbTxBegin cfg auth with
  | .error e => return some (.error (SrvErr.ofApi e))
  | .ok txId => match ← body txId with
      | some (.error e) => MonadServer.dbTxRollback cfg txId; return some (.error e)
      | res => match ← MonadServer.dbTxCommit cfg txId with | .ok () => return res | .error e => MonadServer.dbTxRollback cfg txId; return some (.error (SrvErr.ofApi e))
theorem progEffSpec_dbRunTx [SrvErr E] {Post : Option (Except E α) → Prop} (cfg : Db.DbConfig) (body : UInt64 → ThreadProg σ (Option (Except E α))) (auth : AuthToken) (hBegin : EffOk (.dbTxBegin cfg auth)) (hCommit : ∀ tid, EffOk (.dbTxCommit cfg tid)) (hRollback : ∀ tid, EffOk (.dbTxRollback cfg tid)) (hErr : ∀ e : ApiError, Post (some (.error (SrvErr.ofApi e)))) (hBody : ∀ txId, ProgEffSpec Inv A Step EffOk Post (body txId)) : ProgEffSpec Inv A Step EffOk Post (dbRunTx (E := E) (m := ThreadProg σ) cfg body auth) :=
  .io (.dbTxBegin cfg auth) _ hBegin fun | .error e => .pure _ (hErr e) | .ok tid => (hBody tid).bind fun | some (.error _), he => .io (.dbTxRollback cfg tid) _ (hRollback tid) fun _ => .pure _ he | some (.ok _), hr | none, hr => .io (.dbTxCommit cfg tid) _ (hCommit tid) fun | .ok () => .pure _ hr | .error e => .io (.dbTxRollback cfg tid) _ (hRollback tid) fun _ => .pure _ (hErr e)
theorem noAtomic_dbRunTx [SrvErr E] (cfg : Db.DbConfig) (body : UInt64 → ThreadProg σ (Option (Except E α))) (auth : AuthToken) (hBody : ∀ txId, NoAtomic (body txId)) : NoAtomic (dbRunTx (E := E) (m := ThreadProg σ) cfg body auth) := progEffSpec_dbRunTx cfg body auth trivial (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) hBody
theorem progEffSpec_dbRunTx_bind [SrvErr E] {Post : β → Prop} (cfg : Db.DbConfig) (body : UInt64 → ThreadProg σ (Option (Except E α))) (auth : AuthToken) {k : Option (Except E α) → ThreadProg σ β} (hBegin : EffOk (.dbTxBegin cfg auth)) (hCommit : ∀ tid, EffOk (.dbTxCommit cfg tid)) (hRollback : ∀ tid, EffOk (.dbTxRollback cfg tid)) (hErr : ∀ e : ApiError, ProgEffSpec Inv A Step EffOk Post (k (some (.error (SrvErr.ofApi e))))) (hNone : ProgEffSpec Inv A Step EffOk Post (k none)) (hBody : ∀ txId, ProgEffSpec Inv A Step EffOk (fun | some r => ProgEffSpec Inv A Step EffOk Post (k (some r)) | none => True) (body txId)) : ProgEffSpec Inv A Step EffOk Post (dbRunTx (E := E) (m := ThreadProg σ) cfg body auth >>= k) :=
  (progEffSpec_dbRunTx cfg body auth hBegin hCommit hRollback hErr fun tid => (hBody tid).mono id (fun _ h => h) (fun _ _ _ _ h => h) (fun _ h => h) fun | some _, hr => hr | none, _ => hNone).bind fun _ h => h
end StructuralProgLemmas

@[reducible, inline] def srvGetAt {α : Type} (xs : Array α) (i : Nat) (h : i < xs.size) : α := xs[i]'h
@[inline] def srvWithNewState {σ : Type} (sNew : σ) (P : σ → Prop) : Prop := P sNew
@[inline] def srvEnsPost {ε α : Type} (P : α → Prop) : Except ε α → Prop | .ok r => P r | .error _ => True
@[inline] def srvEnsPostOpt {ε α : Type} (P : α → Prop) : Except ε (Option α) → Prop | .ok (some r) => P r | _ => True
@[inline] def srvEnsFails {ε α : Type} : Except ε α → Prop | .ok _ => False | .error _ => True
@[inline] def srvEnsFailsCode {α : Type} (code : Nat) : Except ApiError α → Prop | .ok _ => False | .error e => e.code = code

section SrvStepSimps
variable {E ε σ α β γ ρ : Type}

@[simp] theorem srvSeq_none (s : σ) (next : σ → σ × Option ρ) : srvSeq (s, none) next = next s := rfl
@[simp] theorem srvSeq_some (s : σ) (r : ρ) (next : σ → σ × Option ρ) : srvSeq (s, some r) next = (s, some r) := rfl
@[simp] theorem srvEmitSeq_none (s : σ) (es : List WsEmit) (next : σ → List WsEmit → σ × List WsEmit × Option ρ) : srvEmitSeq (s, es, none) next = next s es := rfl
@[simp] theorem srvEmitSeq_some (s : σ) (es : List WsEmit) (r : ρ) (next : σ → List WsEmit → σ × List WsEmit × Option ρ) : srvEmitSeq (s, es, some r) next = (s, es, some r) := rfl
@[simp] theorem srvFinish_ok [SrvErr E] (s₀ s' : σ) (v : α) : srvFinish (E := E) s₀ (s', some (.ok v)) = (s', .ok v) := rfl
@[simp] theorem srvFinish_err [SrvErr E] (s₀ s' : σ) (e : E) : srvFinish (E := E) (α := α) s₀ (s', some (.error e)) = (s₀, .error e) := rfl
@[simp] theorem srvFinish_none [SrvErr E] (s₀ s' : σ) : srvFinish (E := E) s₀ (s', (none : Option (Except E α))) = (s₀, .error (SrvErr.ofApi (ApiError.internal "unreachable missing return"))) := rfl
@[simp] theorem srvAtomicCommit_none (s₀ s' : σ) : srvAtomicCommit (E := E) (α := α) s₀ (s', none) = (s', none) := rfl
@[simp] theorem srvAtomicCommit_ok (s₀ s' : σ) (v : α) : srvAtomicCommit (E := E) s₀ (s', some (.ok v)) = (s', some (.ok v)) := rfl
@[simp] theorem srvAtomicCommit_err (s₀ s' : σ) (e : E) : srvAtomicCommit (E := E) (α := α) s₀ (s', some (.error e)) = (s₀, some (.error e)) := rfl
@[simp] theorem srvFinishEmit_ok [SrvErr E] (s₀ s' : σ) (es : List WsEmit) (v : α) : srvFinishEmit (E := E) s₀ (s', es, some (.ok v)) = (s', .ok v, es) := rfl
@[simp] theorem srvFinishEmit_err [SrvErr E] (s₀ s' : σ) (es : List WsEmit) (e : E) : srvFinishEmit (E := E) (α := α) s₀ (s', es, some (.error e)) = (s₀, .error e, []) := rfl
@[simp] theorem srvFinishEmit_none [SrvErr E] (s₀ s' : σ) (es : List WsEmit) : srvFinishEmit (E := E) s₀ (s', es, (none : Option (Except E α))) = (s₀, .error (SrvErr.ofApi (ApiError.internal "unreachable missing return")), []) := rfl
@[simp] theorem srvAtomicCommitEmit_none (s₀ s' : σ) (es : List WsEmit) : srvAtomicCommitEmit (E := E) (α := α) s₀ (s', es, none) = (s', none, es) := rfl
@[simp] theorem srvAtomicCommitEmit_ok (s₀ s' : σ) (es : List WsEmit) (v : α) : srvAtomicCommitEmit (E := E) s₀ (s', es, some (.ok v)) = (s', some (.ok v), es) := rfl
@[simp] theorem srvAtomicCommitEmit_err (s₀ s' : σ) (es : List WsEmit) (e : E) : srvAtomicCommitEmit (E := E) (α := α) s₀ (s', es, some (.error e)) = (s₀, some (.error e), []) := rfl
@[simp] theorem srvGetAt_eq (xs : Array α) (i : Nat) (h : i < xs.size) : srvGetAt xs i h = xs[i]'h := rfl
@[simp] theorem srvEnsPost_ok (P : α → Prop) (r : α) : srvEnsPost (ε := ε) P (.ok r) = P r := rfl
@[simp] theorem srvEnsPost_err (P : α → Prop) (e : ε) : srvEnsPost P (.error e) = True := rfl
@[simp] theorem srvEnsPostOpt_some (P : α → Prop) (r : α) : srvEnsPostOpt (ε := ε) P (.ok (some r)) = P r := rfl
@[simp] theorem srvEnsPostOpt_none (P : α → Prop) : srvEnsPostOpt (ε := ε) P (.ok none) = True := rfl
@[simp] theorem srvEnsPostOpt_err (P : α → Prop) (e : ε) : srvEnsPostOpt P (.error e) = True := rfl
@[simp] theorem srvEnsFails_ok (r : α) : srvEnsFails (ε := ε) (.ok r) = False := rfl
@[simp] theorem srvEnsFails_err (e : ε) : srvEnsFails (α := α) (.error e) = True := rfl
@[simp] theorem srvEnsFailsCode_ok (c : Nat) (r : α) : srvEnsFailsCode c (.ok r) = False := rfl
@[simp] theorem srvEnsFailsCode_err (c : Nat) (e : ApiError) : srvEnsFailsCode (α := α) c (.error e) = (e.code = c) := rfl
theorem srvFinishEmit_err_no_emits [SrvErr E] (s₀ s' : σ) (es : List WsEmit) (e : E) : (srvFinishEmit (E := E) (α := α) s₀ (s', es, some (.error e))).2.2 = [] := rfl
theorem srvAtomicCommitEmit_err_no_emits (s₀ s' : σ) (es : List WsEmit) (e : E) : (srvAtomicCommitEmit (E := E) (α := α) s₀ (s', es, some (.error e))).2.2 = [] := rfl
theorem srvWithNewState_apply (s : σ) (P : σ → Prop) : srvWithNewState s P = P s := rfl

@[simp] theorem srvFinish_srvLetEq [SrvErr E] (s₀ : σ) (val : γ) (k : (x : γ) → x = val → σ × Option (Except E α)) : srvFinish s₀ (srvLetEq val k) = srvLetEq val (fun x hx => srvFinish s₀ (k x hx)) := rfl
@[simp] theorem srvAtomicCommit_srvLetEq (s₀ : σ) (val : γ) (k : (x : γ) → x = val → σ × Option (Except E α)) : srvAtomicCommit s₀ (srvLetEq val k) = srvLetEq val (fun x hx => srvAtomicCommit s₀ (k x hx)) := rfl
@[simp] theorem srvFinishEmit_srvLetEq [SrvErr E] (s₀ : σ) (val : γ) (k : (x : γ) → x = val → σ × List WsEmit × Option (Except E α)) : srvFinishEmit s₀ (srvLetEq val k) = srvLetEq val (fun x hx => srvFinishEmit s₀ (k x hx)) := rfl
@[simp] theorem srvAtomicCommitEmit_srvLetEq (s₀ : σ) (val : γ) (k : (x : γ) → x = val → σ × List WsEmit × Option (Except E α)) : srvAtomicCommitEmit s₀ (srvLetEq val k) = srvLetEq val (fun x hx => srvAtomicCommitEmit s₀ (k x hx)) := rfl
@[simp] theorem prod_fst_srvLetEq (val : γ) (k : (x : γ) → x = val → α × β) : (srvLetEq val k).1 = srvLetEq val (fun x hx => (k x hx).1) := rfl
@[simp] theorem prod_snd_srvLetEq (val : γ) (k : (x : γ) → x = val → α × β) : (srvLetEq val k).2 = srvLetEq val (fun x hx => (k x hx).2) := rfl
@[simp] theorem srvEnsPost_srvLetEq (P : α → Prop) (val : γ) (k : (x : γ) → x = val → Except ε α) : srvEnsPost P (srvLetEq val k) = srvLetEq val (fun x hx => srvEnsPost P (k x hx)) := rfl
@[simp] theorem srvEnsPostOpt_srvLetEq (P : α → Prop) (val : γ) (k : (x : γ) → x = val → Except ε (Option α)) : srvEnsPostOpt P (srvLetEq val k) = srvLetEq val (fun x hx => srvEnsPostOpt P (k x hx)) := rfl
@[simp] theorem srvEnsFails_srvLetEq (val : γ) (k : (x : γ) → x = val → Except ε α) : srvEnsFails (srvLetEq val k) = srvLetEq val (fun x hx => srvEnsFails (k x hx)) := rfl
@[simp] theorem srvEnsFailsCode_srvLetEq (c : Nat) (val : γ) (k : (x : γ) → x = val → Except ApiError α) : srvEnsFailsCode c (srvLetEq val k) = srvLetEq val (fun x hx => srvEnsFailsCode c (k x hx)) := rfl
@[simp] theorem srvSeq_srvLetEq (val : γ) (k : (x : γ) → x = val → σ × Option ρ) (next : σ → σ × Option ρ) : srvSeq (srvLetEq val k) next = srvLetEq val (fun x hx => srvSeq (k x hx) next) := rfl
@[simp] theorem srvEmitSeq_srvLetEq (val : γ) (k : (x : γ) → x = val → σ × List WsEmit × Option ρ) (next : σ → List WsEmit → σ × List WsEmit × Option ρ) : srvEmitSeq (srvLetEq val k) next = srvLetEq val (fun x hx => srvEmitSeq (k x hx) next) := rfl
@[simp] theorem srvWithNewState_srvLetEq (val : γ) (k : (x : γ) → x = val → σ) (P : σ → Prop) : srvWithNewState (srvLetEq val k) P = srvLetEq val (fun x hx => srvWithNewState (k x hx) P) := rfl

@[simp] theorem srvEnsPostOpt_ok_iff (P : α → Prop) (o : Option α) : srvEnsPostOpt (ε := ε) P (.ok o) = (∀ r, o = some r → P r) := propext (by cases o <;> simp [srvEnsPostOpt])
theorem getElem_congr_arr {xs ys : Array α} {j : Nat} (heq : ys = xs) (hj : j < ys.size) : ys[j]'hj = xs[j]'(heq ▸ hj) := by cases heq; rfl
theorem srvGetAt_congr_arr {xs ys : Array α} {j : Nat} (heq : ys = xs) (hj : j < ys.size) : srvGetAt ys j hj = xs[j]'(heq ▸ hj) := getElem_congr_arr heq hj
end SrvStepSimps

end Qed.Server

/-! ## Server-Safe Standard Intrinsics (`Qed.Secret`, `Qed.Crypto`, `Qed.Time`, `Qed.Random`) -/

namespace Qed

end Qed
end
public section
namespace Qed

/-- Redacted secret string wrapper. Intentionally omits `ToJson`, `ToProto`, `ToSql`, and `ToQueryVal`
    instances so secrets cannot accidentally leak into wire responses, SQL queries, or logs. -/
structure Secret where private mk :: private raw : String deriving DecidableEq
namespace Secret
@[inline] def ofString (s : String) : Secret := ⟨s⟩
@[inline] def expose (s : Secret) : String := s.raw
@[inline] def toUTF8 (s : Secret) : ByteArray := s.raw.toUTF8
@[inline] def isEmpty (s : Secret) : Bool := s.raw.isEmpty
@[simp, cbv_eval] theorem expose_ofString (s : String) : (ofString s).expose = s := by unfold ofString expose; rfl
@[simp, cbv_eval] theorem toUTF8_ofString (s : String) : (ofString s).toUTF8 = s.toUTF8 := by unfold ofString toUTF8; rfl
@[simp, cbv_eval] theorem isEmpty_ofString (s : String) : (ofString s).isEmpty = s.isEmpty := by unfold ofString isEmpty; rfl
instance : ToString Secret := ⟨fun _ => "<redacted>"⟩
instance : Repr Secret := ⟨fun _ _ => "<redacted>"⟩
end Secret

end Qed
end
@[expose] public section
namespace Qed

class ToBytes (α : Type) where toBytes : α → ByteArray
@[inline] instance : ToBytes ByteArray := ⟨id⟩
@[inline] instance : ToBytes String := ⟨String.toUTF8⟩
@[inline] instance : ToBytes Secret := ⟨Secret.toUTF8⟩

namespace Crypto
def hmacSha256    {α β : Type} [ToBytes α] [ToBytes β] (key : α) (msg : β) : ByteArray := hmacSha256Bytes (ToBytes.toBytes key) (ToBytes.toBytes msg)
def hmacSha256Hex {α β : Type} [ToBytes α] [ToBytes β] (key : α) (msg : β) : String := Proto.encodeHex (hmacSha256 key msg)
def constEq       {α β : Type} [ToBytes α] [ToBytes β] (a : α) (b : β) : Bool := constEqBytes (ToBytes.toBytes a) (ToBytes.toBytes b)
def sha256        {α : Type} [ToBytes α] (data : α) : ByteArray := sha256Bytes (ToBytes.toBytes data)
def sha256Hex     {α : Type} [ToBytes α] (data : α) : String := Proto.encodeHex (sha256 data)
@[simp, cbv_eval] theorem hmacSha256_secret {β : Type} [ToBytes β] (s : String) (msg : β) :
    hmacSha256 (Secret.ofString s) msg = hmacSha256 s msg := by
  unfold hmacSha256; change hmacSha256Bytes (Secret.ofString s).toUTF8 _ = hmacSha256Bytes s.toUTF8 _; rw [Secret.toUTF8_ofString]
@[simp, cbv_eval] theorem hmacSha256Hex_secret {β : Type} [ToBytes β] (s : String) (msg : β) :
    hmacSha256Hex (Secret.ofString s) msg = hmacSha256Hex s msg := by
  unfold hmacSha256Hex; rw [hmacSha256_secret]
@[simp, cbv_eval] theorem sha256_secret (s : String) : sha256 (Secret.ofString s) = sha256 s := by
  unfold sha256; change sha256Bytes (Secret.ofString s).toUTF8 = sha256Bytes s.toUTF8; rw [Secret.toUTF8_ofString]
@[simp, cbv_eval] theorem sha256Hex_secret (s : String) : sha256Hex (Secret.ofString s) = sha256Hex s := by
  unfold sha256Hex; rw [sha256_secret]
@[simp, cbv_eval] theorem constEq_secret_left {β : Type} [ToBytes β] (s : String) (b : β) :
    constEq (Secret.ofString s) b = constEq s b := by
  unfold constEq; change constEqBytes (Secret.ofString s).toUTF8 _ = constEqBytes s.toUTF8 _; rw [Secret.toUTF8_ofString]
@[simp, cbv_eval] theorem constEq_secret_right {α : Type} [ToBytes α] (a : α) (s : String) :
    constEq a (Secret.ofString s) = constEq a s := by
  unfold constEq; change constEqBytes _ (Secret.ofString s).toUTF8 = constEqBytes _ s.toUTF8; rw [Secret.toUTF8_ofString]
end Crypto

section SafeIntrinsics
open Qed.Server
variable {σ : Type} {m : Type → Type}
namespace Time
def nowMs [Monad m] [MonadServer m] : m Nat := MonadServer.nowMs >>= fun ms => Pure.pure ms.toNat
def nowSec [Monad m] [MonadServer m] : m Nat := MonadServer.nowMs >>= fun ms => Pure.pure (ms.toNat / 1000)
@[reducible] def sleep [MonadServer m] (d : Duration) : m Unit := MonadServer.sleep d.ms
instance : SafeIO (nowMs (m := ThreadProg σ)) := ⟨noAtomic_exec_map _ _⟩
instance : SafeIO (nowSec (m := ThreadProg σ)) := ⟨noAtomic_exec_map _ _⟩
end Time
namespace Proc
@[reducible] def exec [MonadServer m] (cmd : String) (args : Array String := #[]) (cwd? : Option String := none) (env : List (String × Option String) := []) : m (Except ApiError ProcOutput) := MonadServer.procExec cmd args cwd? env
def execOk [Monad m] [MonadServer m] (cmd : String) (args : Array String := #[]) (cwd? : Option String := none) (env : List (String × Option String) := []) : m (Except ApiError String) :=
  MonadServer.procExec cmd args cwd? env >>= fun r => Pure.pure <| r.bind fun out => if out.exitCode == 0 then .ok out.stdout else .error (ApiError.internal s!"`{cmd}` exited with status {out.exitCode}: {out.stderr}")
instance (cmd : String) (args : Array String) (cwd? : Option String) (env : List (String × Option String)) : SafeIO (execOk (m := ThreadProg σ) cmd args cwd? env) := ⟨noAtomic_exec_map _ _⟩
@[reducible] def spawn [MonadServer m] (cmd : String) (args : Array String := #[]) (cwd? : Option String := none) (env : List (String × Option String) := []) : m (Except ApiError ProcHandle) := MonadServer.procSpawn cmd args cwd? env
@[reducible] def wait [MonadServer m] (handle : ProcHandle) (timeout : Duration := 0) : m (Except ApiError (Option ProcOutput)) := MonadServer.procWait handle timeout.ms
@[reducible] def kill [MonadServer m] (handle : ProcHandle) : m (Except ApiError ProcOutput) := MonadServer.procKill handle

def execWithHeartbeatLoop [Monad m] [MonadServer m] (h : ProcHandle) (intervalMs : Nat)
    (onTick : m (Except ApiError Bool)) : Nat → m (Except ApiError ProcRunResult)
  | 0 => MonadServer.procKill h >>= fun r => Pure.pure (r.map .timedOut)
  | rem + 1 =>
      MonadServer.procWait h intervalMs >>= fun
        | .error e => Pure.pure (.error e)
        | .ok (some out) => Pure.pure (.ok (.exited out))
        | .ok none =>
            onTick >>= fun
              | .error e => MonadServer.procKill h >>= fun _ => Pure.pure (.error e)
              | .ok false => MonadServer.procKill h >>= fun r => Pure.pure (r.map .cancelled)
              | .ok true => execWithHeartbeatLoop h intervalMs onTick rem

/-- Spawn a direct subprocess and poll it every `interval` for up to `maxTicks` ticks, running
    `onTick` while it is still running. Returning `.ok false` from `onTick` kills and reaps the
    child (`.cancelled`), returning `.error e` kills the child and propagates `e`, and exhausting
    `maxTicks` kills and reaps the child (`.timedOut`). -/
def execWithHeartbeat [Monad m] [MonadServer m] (cmd : String) (args : Array String := #[])
    (interval : Duration := Duration.ofSec 5) (maxTicks : Nat := 120)
    (onTick : m (Except ApiError Bool) := Pure.pure (.ok true))
    (cwd? : Option String := none) (env : List (String × Option String) := []) :
    m (Except ApiError ProcRunResult) :=
  MonadServer.procSpawn cmd args cwd? env >>= fun
    | .error e => Pure.pure (.error e)
    | .ok h => execWithHeartbeatLoop h interval.ms onTick maxTicks

private theorem progEffSpec_execWithHeartbeatLoop {Inv : σ → Prop} {A : Prop} {Step : σ → σ → Prop}
    {EffOk : ServerEffect → Prop} {h : ProcHandle} {intervalMs : Nat}
    {onTick : ThreadProg σ (Except ApiError Bool)}
    (hWait : EffOk (.procWait h intervalMs)) (hKill : EffOk (.procKill h))
    (hTick : ProgEffSpec Inv A Step EffOk (fun _ => True) onTick) :
    ∀ n : Nat, ProgEffSpec Inv A Step EffOk (fun _ => True) (execWithHeartbeatLoop (m := ThreadProg σ) h intervalMs onTick n)
  | 0 => ProgEffSpec.exec_bind (.procKill h) hKill fun _ => .pure _ trivial
  | rem + 1 =>
      ProgEffSpec.exec_bind (.procWait h intervalMs) hWait fun
        | .error _ | .ok (some _) => .pure _ trivial
        | .ok none => hTick.bind fun
            | .error _, _ | .ok false, _ => ProgEffSpec.exec_bind (.procKill h) hKill fun _ => .pure _ trivial
            | .ok true, _ => progEffSpec_execWithHeartbeatLoop hWait hKill hTick rem

theorem progEffSpec_execWithHeartbeat {Inv : σ → Prop} {A : Prop} {Step : σ → σ → Prop}
    {EffOk : ServerEffect → Prop} {Post : Except ApiError ProcRunResult → Prop}
    {cmd : String} {args : Array String} {interval : Duration} {maxTicks : Nat}
    {onTick : ThreadProg σ (Except ApiError Bool)} {cwd? : Option String} {env : List (String × Option String)}
    (hSpawn : EffOk (.procSpawn cmd args cwd? env))
    (hWait : ∀ h, EffOk (.procWait h interval.ms)) (hKill : ∀ h, EffOk (.procKill h))
    (hTick : ProgEffSpec Inv A Step EffOk (fun _ => True) onTick) (hPost : ∀ r, Post r) :
    ProgEffSpec Inv A Step EffOk Post (execWithHeartbeat (m := ThreadProg σ) cmd args interval maxTicks onTick cwd? env) :=
  ProgEffSpec.mono
    (ProgEffSpec.exec_bind (.procSpawn cmd args cwd? env) hSpawn fun
      | .error _ => .pure _ trivial
      | .ok h => progEffSpec_execWithHeartbeatLoop (hWait h) (hKill h) hTick maxTicks)
    id (fun _ h => h) (fun _ _ _ _ h => h) (fun _ h => h) (fun r _ => hPost r)

theorem progEffSpec_execWithHeartbeat_bind {Inv : σ → Prop} {A : Prop} {Step : σ → σ → Prop}
    {EffOk : ServerEffect → Prop} {β : Type} {Post : β → Prop}
    {cmd : String} {args : Array String} {interval : Duration} {maxTicks : Nat}
    {onTick : ThreadProg σ (Except ApiError Bool)} {cwd? : Option String} {env : List (String × Option String)}
    {k : Except ApiError ProcRunResult → ThreadProg σ β}
    (hSpawn : EffOk (.procSpawn cmd args cwd? env))
    (hWait : ∀ h, EffOk (.procWait h interval.ms)) (hKill : ∀ h, EffOk (.procKill h))
    (hTick : ProgEffSpec Inv A Step EffOk (fun _ => True) onTick)
    (hk : ∀ r, ProgEffSpec Inv A Step EffOk Post (k r)) :
    ProgEffSpec Inv A Step EffOk Post (execWithHeartbeat (m := ThreadProg σ) cmd args interval maxTicks onTick cwd? env >>= k) :=
  (progEffSpec_execWithHeartbeat hSpawn hWait hKill hTick fun _ => trivial).bind fun r _ => hk r

instance (cmd : String) (args : Array String) (interval : Duration) (maxTicks : Nat)
    (onTick : ThreadProg σ (Except ApiError Bool)) [ht : SafeIO onTick]
    (cwd? : Option String) (env : List (String × Option String)) :
    SafeIO (execWithHeartbeat (m := ThreadProg σ) cmd args interval maxTicks onTick cwd? env) :=
  ⟨progEffSpec_execWithHeartbeat trivial (fun _ => trivial) (fun _ => trivial) ht.noAtomic (fun _ => trivial)⟩
end Proc
namespace Fs
@[reducible] def readBytes [MonadServer m] (path : String) : m (Except ApiError ByteArray) := MonadServer.fsRead path
def readText [Monad m] [MonadServer m] (path : String) : m (Except ApiError String) :=
  MonadServer.fsRead path >>= fun r => Pure.pure <| r.bind fun bs => (Qed.Str.fromUtf8? bs).elim (.error (ApiError.internal s!"file `{path}` is not valid UTF-8")) .ok
@[reducible] def writeBytes [MonadServer m] (path : String) (data : ByteArray) : m (Except ApiError Unit) := MonadServer.fsWrite path data
@[reducible] def writeText [MonadServer m] (path : String) (text : String) : m (Except ApiError Unit) := MonadServer.fsWrite path text.toUTF8
@[reducible] def mkdirAll [MonadServer m] (path : String) : m (Except ApiError Unit) := MonadServer.fsMkdirAll path
@[reducible] def removeAll [MonadServer m] (path : String) : m (Except ApiError Unit) := MonadServer.fsRemoveAll path
@[reducible] def pathExists [MonadServer m] (path : String) : m Bool := MonadServer.fsExists path
@[reducible] def mktempDir [MonadServer m] (prefixStr : String := "qed-") : m (Except ApiError String) := MonadServer.fsMktempDir prefixStr
instance (p : String) : SafeIO (readText (m := ThreadProg σ) p) := ⟨noAtomic_exec_map _ _⟩
end Fs
namespace Random
@[reducible] def hex [MonadServer m] (numBytes : Nat) : m String := MonadServer.randomHex numBytes.toUInt32
@[reducible] def bytes [MonadServer m] (numBytes : Nat) : m ByteArray := MonadServer.randomBytes numBytes.toUInt32
def formatUuidV4 (bs : ByteArray) : String := (Uuid.fromBytesV4 bs).raw
def uuid [Monad m] [MonadServer m] : m String := MonadServer.randomBytes 16 >>= fun bs => Pure.pure (formatUuidV4 bs)
instance : SafeIO (uuid (m := ThreadProg σ)) := ⟨noAtomic_exec_map _ _⟩
end Random
namespace Timestamp
def now [Monad m] [MonadServer m] : m Timestamp := MonadServer.nowMs >>= fun ms => Pure.pure (Timestamp.fromEpochMillis (Int.ofNat ms.toNat))
instance : SafeIO (now (m := ThreadProg σ)) := ⟨noAtomic_exec_map _ _⟩
end Timestamp
namespace Uuid
def v4 [Monad m] [MonadServer m] : m Uuid := MonadServer.randomBytes 16 >>= fun bs => Pure.pure (Uuid.fromBytesV4 bs)
def v7 [Monad m] [MonadServer m] : m Uuid := MonadServer.nowMs >>= fun ms => MonadServer.randomBytes 10 >>= fun bs => Pure.pure (Uuid.fromTimeAndBytesV7 ms bs)
instance : SafeIO (v4 (m := ThreadProg σ)) := ⟨noAtomic_exec_map _ _⟩
instance : SafeIO (v7 (m := ThreadProg σ)) := ⟨noAtomic_bind (NoAtomic.io .nowMs _ .pure) fun _ => noAtomic_exec_map _ _⟩
end Uuid
end SafeIntrinsics

end Qed

namespace Qed.Server
open Qed.Server.Net

class ToSecretStr (α : Type) where toSecretStr : α → String
@[inline] instance : ToSecretStr String := ⟨id⟩
@[inline] instance : ToSecretStr Qed.Secret := ⟨Qed.Secret.expose⟩
@[simp, cbv_eval] theorem ToSecretStr.toSecretStr_ofString (s : String) :
    ToSecretStr.toSecretStr (Qed.Secret.ofString s) = s := by
  change (Qed.Secret.ofString s).expose = s; exact Qed.Secret.expose_ofString s

inductive RouteAuthSpec where
  | hmacSha256 (headerName sigPrefix secretVal : String) | stripe (headerName : String) (toleranceSec : Nat) (secretVal : String)
  | headerSecret (headerName secretVal : String) | bearerSecret (secretVal : String)
  | oidc (headerName issuer audience : String) (email? sub? : Option String)
deriving Inhabited

@[inline] def isHexSigByte (b : UInt8) : Bool := (b >= 48 && b <= 57) || (b >= 97 && b <= 102) || (b >= 65 && b <= 70)
def trimBytesBy (p : UInt8 → Bool) (bs : List UInt8) : List UInt8 := ((bs.dropWhile p).reverse.dropWhile p).reverse
def stripPrefixBytes : List UInt8 → List UInt8 → Option (List UInt8)
  | [], rest => some rest | p :: ps, b :: bs => if p == b then stripPrefixBytes ps bs else none | _ :: _, [] => none
def splitFirstByteGo (sep : UInt8) (acc : List UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none | b :: bs => if b == sep then some (acc.reverse, bs) else splitFirstByteGo sep (b :: acc) bs
def lowerHexBytesGo (acc : List UInt8) : List UInt8 → Option (List UInt8)
  | [] => some acc.reverse | b :: bs => if isHexSigByte b then lowerHexBytesGo (asciiLowerByte b :: acc) bs else none
def lowerHexBytes? : List UInt8 → Option (List UInt8)
  | [] => none | bs => lowerHexBytesGo [] bs
def parseStrictU64BytesGo (maxVal : UInt64) (acc : UInt64) : List UInt8 → Option Nat
  | [] => some acc.toNat
  | b :: bs =>
      if b >= 48 && b <= 57 then
        let d : UInt64 := (b - 48).toUInt64
        if d > maxVal || acc > (maxVal - d) / 10 then none else parseStrictU64BytesGo maxVal (acc * 10 + d) bs
      else none
def parseStrictU64Bytes (bs : List UInt8) (maxVal : UInt64) : Option Nat :=
  match trimBytesBy isOwsByte bs with | [] => none | digits => parseStrictU64BytesGo maxVal 0 digits
def splitBytesGo (sep : UInt8) (cur : List UInt8) (acc : List (List UInt8)) : List UInt8 → List (List UInt8)
  | [] => (cur.reverse :: acc).reverse
  | b :: bs => if b == sep then splitBytesGo sep [] (cur.reverse :: acc) bs else splitBytesGo sep (b :: cur) acc bs

def parseStripeSegs (ts? : Option Nat) (v1s : List ByteArray) : List (List UInt8) → Option (Nat × List ByteArray)
  | [] => match ts?, v1s with | some ts, v1 :: rest => some (ts, (v1 :: rest).reverse) | _, _ => none
  | seg :: rest =>
      let trimmed := trimBytesBy isAsciiWsByte seg
      if trimmed.isEmpty then parseStripeSegs ts? v1s rest
      else match splitFirstByteGo 61 [] trimmed with
        | none => none
        | some (kRaw, vRaw) =>
            let (k, v) := (trimBytesBy isAsciiWsByte kRaw, trimBytesBy isAsciiWsByte vRaw)
            if k == [116] then
              match ts?, parseStrictU64Bytes v 18446744073709551615 with
              | none, some ts => parseStripeSegs (some ts) v1s rest
              | _, _ => none
            else if k == [118, 49] then
              match lowerHexBytes? v with
              | some hb => parseStripeSegs ts? (ByteArray.mk hb.toArray :: v1s) rest
              | none => none
            else parseStripeSegs ts? v1s rest

/-- Parses a Stripe `Stripe-Signature` header (`t=<unix_sec>,v1=<hex>,...`) into `(tsSec, v1HexBytesList)`. -/
def parseStripeSigHdr (hdr : String) : Option (Nat × List ByteArray) :=
  parseStripeSegs none [] (splitBytesGo 44 [] [] hdr.toByteArray.data.toList)

def anyConstEqHex (sigs : List ByteArray) (expBytes : ByteArray) (acc : Bool := false) : Bool :=
  match sigs with | [] => acc | s :: rest => anyConstEqHex rest expBytes (acc || Qed.Crypto.constEqBytes s expBytes)

@[noinline, nospecialize] def verifyRouteAuthCheck {m : Type → Type} [Monad m] [MonadServer m] (spec : RouteAuthSpec) (ctx : RequestCtx) :
    m (Except ApiError Unit) :=
  match spec with
  | .oidc hdrName issRaw audRaw emailRaw? subRaw? =>
      let (iss, aud, email?, sub?) := (trimWs issRaw, trimWs audRaw, emailRaw?.map trimWs, subRaw?.map trimWs)
      if iss.isEmpty || aud.isEmpty || (email?.isNone && sub?.isNone) || email?.any String.isEmpty || sub?.any String.isEmpty then
        Pure.pure (.error (ApiError.internal "missing required OIDC authentication configuration"))
      else
        let tok? := match ctx.header hdrName with | some h => extractBearer h | none => if eqCI hdrName "authorization" then ctx.bearerToken else none
        match tok? with
        | none => Pure.pure (.error (ApiError.unauthorized "unauthorized"))
        | some tok => MonadServer.verifyOidcJwt iss aud tok >>= fun r => Pure.pure <| r.bind fun c =>
            if c.iss == iss && c.aud.contains aud && !c.sub.isEmpty &&
               email?.all (fun em => c.emailVerified && c.email? == some em) && sub?.all (· == c.sub) then .ok ()
            else .error (ApiError.unauthorized "unauthorized")
  | other =>
      let keyBytes := trimBytesBy isAsciiWsByte (match other with | .hmacSha256 _ _ s | .stripe _ _ s | .headerSecret _ s | .bearerSecret s => s | .oidc .. => "").toByteArray.data.toList
      let checkEqBytes (msg : String) (got exp : ByteArray) : Except ApiError Unit :=
        if Qed.Crypto.constEqBytes got exp then .ok () else .error (ApiError.unauthorized msg)
      if keyBytes.isEmpty then Pure.pure (.error (ApiError.internal "missing required authentication secret"))
      else
        let keyBa : ByteArray := ⟨keyBytes.toArray⟩
        match other with
        | .headerSecret hdrName _ => Pure.pure <| (ctx.header hdrName).elim (.error (ApiError.unauthorized "unauthorized")) fun got =>
            checkEqBytes "unauthorized" ⟨(trimBytesBy isAsciiWsByte got.toByteArray.data.toList).toArray⟩ keyBa
        | .bearerSecret _ => Pure.pure <| (ctx.bearerToken.orElse fun _ => (ctx.header "authorization").bind extractBearer).elim (.error (ApiError.unauthorized "unauthorized")) fun tok =>
            checkEqBytes "unauthorized" tok.toUTF8 keyBa
        | .hmacSha256 hdrName sigPfx _ => Pure.pure <| (ctx.header hdrName).elim (.error (ApiError.unauthorized "invalid webhook signature")) fun hdr =>
            match stripPrefixBytes sigPfx.toByteArray.data.toList (trimBytesBy isAsciiWsByte hdr.toByteArray.data.toList) with
            | none => .error (ApiError.unauthorized "invalid webhook signature")
            | some sigRaw => match lowerHexBytes? sigRaw with
                | some hb => if hb.length != 64 then .error (ApiError.unauthorized "invalid webhook signature")
                    else checkEqBytes "invalid webhook signature" ⟨hb.toArray⟩ (Qed.Proto.encodeHex (Qed.Crypto.hmacSha256Bytes keyBa ctx.body.toUTF8)).toUTF8
                | none => .error (ApiError.unauthorized "invalid webhook signature")
        | .stripe hdrName toleranceSec _ =>
            match (ctx.header hdrName).bind parseStripeSigHdr with
            | none => Pure.pure (.error (ApiError.unauthorized "invalid Stripe signature"))
            | some (ts, v1s) => MonadServer.nowMs >>= fun nowMs => Pure.pure <|
                let nowSec := nowMs.toNat / 1000
                if (if nowSec >= ts then nowSec - ts else ts - nowSec) > toleranceSec then .error (ApiError.unauthorized "expired Stripe signature")
                else if anyConstEqHex v1s (Qed.Proto.encodeHex (Qed.Crypto.hmacSha256Bytes keyBa ⟨(Qed.Str.natDigitsBytesAux (ts + 1) ts (46 :: ctx.body.toByteArray.data.toList)).toArray⟩)).toUTF8 then .ok ()
                else .error (ApiError.unauthorized "invalid Stripe signature")
        | .oidc .. => Pure.pure (.error (ApiError.internal "missing required OIDC authentication configuration"))

@[noinline, nospecialize] def verifyRouteAuth {m : Type → Type} [Monad m] [MonadServer m] (p : Principal) (spec : RouteAuthSpec) (ctx : RequestCtx) :
    m (Except ApiError { c : RequestCtx // c.principal = p }) :=
  verifyRouteAuthCheck spec ctx >>= fun r => Pure.pure (match r with
    | .error e => .error e
    | .ok () => .ok ⟨ctx.withAuth (AuthToken.ofPrincipal p), by simp [RequestCtx.principal_withAuth, AuthToken.ofPrincipal]⟩)

theorem verifyRouteAuth_bind {σ β : Type} (p : Principal) (spec : RouteAuthSpec) (ctx : RequestCtx)
    (k : Except ApiError { c : RequestCtx // c.principal = p } → ThreadProg σ β) :
    (verifyRouteAuth p spec ctx >>= k) =
      (verifyRouteAuthCheck spec ctx >>= fun r => match r with
        | .error e => k (.error e)
        | .ok () => k (.ok ⟨ctx.withAuth (AuthToken.ofPrincipal p), by simp [RequestCtx.principal_withAuth, AuthToken.ofPrincipal]⟩)) := by
  unfold verifyRouteAuth; rw [threadProg_bind_assoc]
  exact congrArg (ThreadProg.bind (verifyRouteAuthCheck spec ctx)) (funext fun r => by cases r <;> rfl)

theorem verifyRouteAuth_bind_auth {σ β : Type} (p : Principal) (spec : RouteAuthSpec) (ctx : RequestCtx)
    (k : Except ApiError { c : RequestCtx // c.auth.principal = p } → ThreadProg σ β) :
    (verifyRouteAuth p spec ctx >>= k) =
      (verifyRouteAuthCheck spec ctx >>= fun r => match r with
        | .error e => k (.error e)
        | .ok () => k (.ok ⟨ctx.withAuth (AuthToken.ofPrincipal p), by simp [RequestCtx.withAuth, AuthToken.ofPrincipal]⟩)) :=
  verifyRouteAuth_bind p spec ctx k

private theorem progEffSpec_verifyRouteAuthCheck {σ : Type} {Inv : σ → Prop} {A : Prop} {Step : σ → σ → Prop} {EffOk : ServerEffect → Prop}
    (spec : RouteAuthSpec) (ctx : RequestCtx) (hNow : EffOk .nowMs) (hOidc : ∀ i a t, EffOk (.verifyOidcJwt i a t)) :
    ProgEffSpec Inv A Step EffOk (fun _ => True) (verifyRouteAuthCheck (m := ThreadProg σ) spec ctx) := by
  unfold verifyRouteAuthCheck; cases spec with
  | oidc _ _ _ _ _ => dsimp only; split <;> first | exact .pure _ trivial | (split <;> first | exact .pure _ trivial | exact .io _ _ (hOidc _ _ _) fun _ => .pure _ trivial)
  | headerSecret _ _ | bearerSecret _ | hmacSha256 _ _ _ => dsimp only; split <;> exact .pure _ trivial
  | stripe _ _ _ => dsimp only; split <;> first | exact .pure _ trivial | (split <;> first | exact .pure _ trivial | exact .io _ _ hNow fun _ => .pure _ trivial)

theorem progEffSpec_verifyRouteAuth_bind {σ α : Type} {Inv : σ → Prop} {A : Prop} {Step : σ → σ → Prop} {EffOk : ServerEffect → Prop} {Post : α → Prop}
    (p : Principal) (spec : RouteAuthSpec) (ctx : RequestCtx) (k : Except ApiError { c : RequestCtx // c.principal = p } → ThreadProg σ α)
    (hNow : EffOk .nowMs) (hOidc : ∀ i a t, EffOk (.verifyOidcJwt i a t)) (hk : ∀ r, ProgEffSpec Inv A Step EffOk Post (k r)) :
    ProgEffSpec Inv A Step EffOk Post (verifyRouteAuth p spec ctx >>= k) := by
  rw [verifyRouteAuth_bind]; exact (progEffSpec_verifyRouteAuthCheck spec ctx hNow hOidc).bind fun r _ => by cases r <;> exact hk _

instance {σ : Type} (p : Principal) (spec : RouteAuthSpec) (ctx : RequestCtx) : SafeIO (verifyRouteAuth (m := ThreadProg σ) p spec ctx) :=
  ⟨noAtomic_bind (progEffSpec_verifyRouteAuthCheck spec ctx trivial fun _ _ _ => trivial) fun _ => .pure _⟩

theorem verifyRouteAuth_nonUser_userId_system (ctx : RequestCtx) (name : String) :
    (ctx.withAuth (AuthToken.ofPrincipal (.system name))).userId = none := by
  unfold RequestCtx.withAuth RequestCtx.userId AuthToken.ofPrincipal; rfl

theorem srvDiteFalse_eq_true {P : Prop} [Decidable P] (t : P → Bool) : ((if h : P then t h else false) = true) ↔ ∃ h : P, t h = true := by by_cases hP : P <;> simp [hP]
theorem srvDiteFalse_eq_false {P : Prop} [Decidable P] (t : P → Bool) : ((if h : P then t h else false) = false) ↔ ∀ h : P, t h = false := by by_cases hP : P <;> simp [hP]
theorem srv_forall_push {α : Type} {P : α → Prop} {xs : Array α} {v : α}
    (hxs : ∀ x ∈ xs, P x) (hv : P v) : ∀ x ∈ xs.push v, P x := (Array.forall_push (P := P) (xs := xs) (v := v)).2 ⟨hxs, hv⟩

end Qed.Server

namespace Qed.Crypto
theorem sha256Bytes_rfc6234_abc : Qed.Proto.encodeHex (sha256Bytes "abc".toUTF8) = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by decide +kernel
theorem hmacSha256Bytes_rfc4231_tc2 : Qed.Proto.encodeHex (hmacSha256Bytes "Jefe".toUTF8 "what do ya want for nothing?".toUTF8) = "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843" := by decide +kernel
end Qed.Crypto

end
