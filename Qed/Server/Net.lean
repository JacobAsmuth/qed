module
prelude
public import Qed.Prelude
public import Qed.Base64
public import Qed.Server.Core
import Init.Data.String.Lemmas
import Init.Data.UInt.Lemmas

public section

namespace Qed.Server.Net

/-! ## Shared Byte, ASCII & HTTP/1.1 Framing Primitives -/

def stripTrailingSlashes (s : String) : String :=
  let hi := rtrimPos (· == 47) s 0 s.utf8ByteSize (Nat.le_refl _)
  if hi == s.utf8ByteSize then s else String.Pos.Raw.extract s ⟨0⟩ ⟨hi⟩
@[inline] def startsWithCI (s pfx : String) : Bool := s.utf8ByteSize ≥ pfx.utf8ByteSize && eqCIRange s 0 pfx.utf8ByteSize pfx 0 pfx.utf8ByteSize
@[inline] def hasByteInRange (s : String) (lo hi : Nat) (target : UInt8) : Bool := (findByteInRange s lo hi target).isSome
def containsCIRange (haystack : String) (lo hi : Nat) (needle : String) : Bool :=
  let (hiCap, nLen) := (min hi haystack.utf8ByteSize, needle.utf8ByteSize)
  if nLen == 0 || hiCap < lo + nLen then false
  else
    let rec go (i : Nat) : Bool := if _ : i + nLen ≤ hiCap ∧ i < hiCap then if eqCIRange haystack i (i + nLen) needle 0 nLen then true else go (i + 1) else false
    termination_by hiCap - i; go lo
def containsCI (haystack needle : String) : Bool := containsCIRange haystack 0 haystack.utf8ByteSize needle

/-! ## Zero-Copy ByteArray & Token Helpers -/

private def pushNatDigitsRec (dst : ByteArray) (n : Nat) : ByteArray :=
  if _ : n < 10 then dst.push (UInt8.ofNat (48 + n)) else (pushNatDigitsRec dst (n / 10)).push (UInt8.ofNat (48 + n % 10))
termination_by n
@[inline] def pushNatAscii (dst : ByteArray) (n : Nat) : ByteArray :=
  if n < 10 then dst.push (UInt8.ofNat (48 + n))
  else if n < 100 then (dst.push (UInt8.ofNat (48 + n / 10))).push (UInt8.ofNat (48 + n % 10))
  else if n < 1000 then ((dst.push (UInt8.ofNat (48 + n / 100))).push (UInt8.ofNat (48 + (n / 10) % 10))).push (UInt8.ofNat (48 + n % 10))
  else if n < 10000 then (((dst.push (UInt8.ofNat (48 + n / 1000))).push (UInt8.ofNat (48 + (n / 100) % 10))).push (UInt8.ofNat (48 + (n / 10) % 10))).push (UInt8.ofNat (48 + n % 10))
  else pushNatDigitsRec dst n

def byteArrayContains (ba : ByteArray) (target : UInt8) : Bool :=
  let rec go (i : Nat) : Bool := if h : i < ba.size then if ba[i] == target then true else go (i + 1) else false
  termination_by ba.size - i; go 0
def findCrlf (ba : ByteArray) (start : Nat) : Option Nat :=
  let rec go (i : Nat) : Option Nat := if h : i + 1 < ba.size then if ba[i] == 13 && ba[i + 1] == 10 then some i else go (i + 1) else none
  termination_by ba.size - i; go start
def findCrlfCrlf (ba : ByteArray) (start : Nat := 0) : Option Nat :=
  let rec go (i : Nat) : Option Nat := if h : i + 3 < ba.size then if ba[i] == 13 && ba[i + 1] == 10 && ba[i + 2] == 13 && ba[i + 3] == 10 then some i else go (i + 1) else none
  termination_by ba.size - i; go start

@[specialize 2] private def anyUtf8ByteLoop (s : String) (p : UInt8 → Bool) (i : Nat) : Nat → Bool
  | 0 => false | fuel + 1 => if h : i < s.utf8ByteSize then if p (s.getUTF8Byte ⟨i⟩ h) then true else anyUtf8ByteLoop s p (i + 1) fuel else false
@[inline] private def anyUtf8Byte (s : String) (p : UInt8 → Bool) : Bool := anyUtf8ByteLoop s p 0 s.utf8ByteSize
@[inline] private def isCtlNoTabByte (b : UInt8) : Bool := b == 13 || b == 10 || b == 127 || (b < 32 && b != 9)
@[inline] private def isCtlOrTabByte (b : UInt8) : Bool := b < 32 || b == 127
def hasCtlOrCrlf (s : String) (allowTab : Bool) : Bool := if allowTab then anyUtf8Byte s isCtlNoTabByte else anyUtf8Byte s isCtlOrTabByte

@[inline] private def isTokenByte (b : UInt8) : Bool :=
  (b >= 97 && b <= 122) || (b >= 65 && b <= 90) || b == 45 || (b >= 48 && b <= 57) ||
  (b > 32 && b < 127 && !(b == 40 || b == 41 || b == 60 || b == 62 || b == 64 || b == 44 || b == 59 || b == 58 ||
      b == 92 || b == 34 || b == 47 || b == 91 || b == 93 || b == 63 || b == 61 || b == 123 || b == 125))
@[inline] private def isNonTokenByte (b : UInt8) : Bool := !isTokenByte b
def isValidHttpToken (s : String) : Bool := s.utf8ByteSize > 0 && !anyUtf8Byte s isNonTokenByte

def parseStrictU64 (s : String) (maxVal : UInt64) : Option Nat := parseStrictU64Range s 0 s.utf8ByteSize maxVal

@[inline] def hexByteVal (b : UInt8) : Option Nat :=
  if b >= 48 && b <= 57 then some (b - 48).toNat else if b >= 97 && b <= 102 then some (b - 87).toNat
  else if b >= 65 && b <= 70 then some (b - 55).toNat else none

def parseHexSize (s : String) (maxVal : Nat := 268435456) : Option Nat :=
  let (lo, hi0) := trimRangeBytes isOwsByte s 0 ((findByte s 0 59).getD s.utf8ByteSize); let hi := min hi0 s.utf8ByteSize
  if lo >= hi then none
  else
    let rec go (i acc : Nat) : Option Nat :=
      if h : i < hi then (hexByteVal (s.getUTF8Byte ⟨i⟩ (Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)))).bind fun d =>
        if acc > (maxVal - d) / 16 then none else go (i + 1) (acc * 16 + d)
      else some acc
    termination_by min hi0 s.utf8ByteSize - i; go lo 0

/-! ## Single-Pass Zero-Alloc CRLF Line Scanner -/

def scanCrlfLineEnd (s : String) (i : Nat) : Except String (Nat × Nat) :=
  if h : i < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨i⟩ h
    if b == 0 then .error "invalid NUL byte in headers" else if b == 10 then .error "bare LF in headers"
    else if b == 13 then
      if h2 : i + 1 < s.utf8ByteSize then if s.getUTF8Byte ⟨i + 1⟩ h2 == 10 then .ok (i, i + 2) else .error "bare CR in headers"
      else .error "bare CR in headers"
    else scanCrlfLineEnd s (i + 1)
  else .ok (s.utf8ByteSize, s.utf8ByteSize)
termination_by s.utf8ByteSize - i

theorem scanCrlfLineEnd_bounds (s : String) (i lineHi nextPos : Nat) (hok : scanCrlfLineEnd s i = .ok (lineHi, nextPos)) :
    lineHi ≤ nextPos ∧ nextPos ≤ s.utf8ByteSize ∧ (i < s.utf8ByteSize → i ≤ lineHi ∧ i < nextPos) := by
  fun_induction scanCrlfLineEnd s i with
  | case1 | case2 | case4 | case5 => cases hok
  | case3 i hi _ _ _ _ h2 _ => cases hok; exact ⟨by omega, by omega, fun _ => ⟨Nat.le_refl _, by omega⟩⟩
  | case6 i hi _ _ _ _ ih =>
      have ⟨h1, h2, h3⟩ := ih hok; refine ⟨h1, h2, fun _ => ?_⟩
      by_cases hlt : i + 1 < s.utf8ByteSize
      · have ⟨ha, hb⟩ := h3 hlt; exact ⟨by omega, by omega⟩
      · have heq : i + 1 = s.utf8ByteSize := by omega
        rw [heq] at hok; unfold scanCrlfLineEnd at hok; simp only [Nat.lt_irrefl, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hok; exact ⟨by omega, by omega⟩
  | case7 i hge => cases hok; exact ⟨Nat.le_refl _, Nat.le_refl _, fun hlt => absurd hlt hge⟩

theorem scanCrlfLineEnd_nul (s : String) (i k : Nat) (hle : i ≤ k) (hk : k < s.utf8ByteSize) (hz : s.getUTF8Byte ⟨k⟩ hk = 0) :
    match scanCrlfLineEnd s i with | .error _ => True | .ok (_, nextPos) => nextPos ≤ k := by
  fun_induction scanCrlfLineEnd s i with
  | case1 | case2 | case4 | case5 => trivial
  | case3 i hi b hb0 _ _ h2 hb10' =>
      have hne0 : k ≠ i := fun heq => hb0 (by subst heq; simp [b, hz])
      have hne1 : k ≠ i + 1 := fun heq => by subst heq; exact absurd ((beq_iff_eq.1 hb10').symm.trans hz) (by decide)
      omega
  | case6 i hi b hb0 _ _ ih => have hne0 : k ≠ i := fun heq => hb0 (by subst heq; simp [b, hz]); exact ih (by omega)
  | case7 i hge => exact absurd (Nat.lt_of_le_of_lt hle hk) hge

private theorem byteArrayContains_go_eq (ba : ByteArray) (target : UInt8) (i : Nat) :
    byteArrayContains.go ba target i = true → ∃ k, i ≤ k ∧ ∃ (hk : k < ba.size), ba[k]'hk = target := by
  fun_induction byteArrayContains.go ba target i with
  | case1 i h hhit => exact fun _ => ⟨i, Nat.le_refl _, h, beq_iff_eq.1 hhit⟩
  | case2 i _ _ ih => exact fun ht => let ⟨k, hle, hk, heq⟩ := ih ht; ⟨k, by omega, hk, heq⟩
  | case3 _ _ => intro h; cases h

def splitHeaderKv (line : String) : Option (String × String) :=
  (findByte line 0 58).map fun cIdx =>
    let (lo, hi) := trimRangeBytes isOwsByte line (cIdx + 1) line.utf8ByteSize
    (String.Pos.Raw.extract line ⟨0⟩ ⟨cIdx⟩, String.Pos.Raw.extract line ⟨lo⟩ ⟨hi⟩)

/-! ## Formally Verified SSRF IP CIDR Policy (`isBlockedIpBytes`) -/

def isBlockedIpv4 (b0 b1 b2 _b3 : UInt8) : Bool :=
  b0 == 0 || b0 == 10 || (b0 == 100 && (b1 &&& 0xC0) == 64) || b0 == 127 || (b0 == 169 && b1 == 254) ||
  (b0 == 172 && (b1 &&& 0xF0) == 16) || (b0 == 192 && b1 == 0 && (b2 == 0 || b2 == 2)) || (b0 == 192 && b1 == 168) ||
  (b0 == 198 && (b1 &&& 0xFE) == 18) || (b0 == 198 && b1 == 51 && b2 == 100) || (b0 == 203 && b1 == 0 && b2 == 113) || b0 >= 224
private def allZeroRange (addr : ByteArray) (lo : Nat) : Nat → Bool
  | 0 => true | k + 1 => if h : lo < addr.size then addr[lo] == 0 && allZeroRange addr (lo + 1) k else false
def isBlockedIpBytes (addr : ByteArray) : Bool :=
  if h4 : addr.size = 4 then isBlockedIpv4 (addr[0]'(by omega)) (addr[1]'(by omega)) (addr[2]'(by omega)) (addr[3]'(by omega))
  else if h16 : addr.size = 16 then
    let b (i : Fin 16) : UInt8 := addr[i.val]'(by omega)
    let (b0, b1, b2, b3, b12, b13, b14, b15) := (b 0, b 1, b 2, b 3, b 12, b 13, b 14, b 15)
    let isNat64Pfx := b0 == 0x00 && b1 == 0x64 && b2 == 0xFF && b3 == 0x9B
    if allZeroRange addr 0 12 then (b12 == 0 && b13 == 0 && b14 == 0 && b15 <= 1) || isBlockedIpv4 b12 b13 b14 b15
    else if (b0 &&& 0xFE) == 0xFC || (b0 == 0xFE && ((b1 &&& 0xC0) == 0x80 || (b1 &&& 0xC0) == 0xC0)) ||
            b0 == 0xFF || (b0 == 0x01 && b1 == 0x00 && allZeroRange addr 2 6) || (b0 == 0x20 && b1 == 0x02) ||
            (b0 == 0x20 && b1 == 0x01 && ((b2 == 0x0D && b3 == 0xB8) || (b2 == 0x00 && b3 == 0x00))) ||
            (isNat64Pfx && b 4 == 0x00 && b 5 == 0x01) then true
    else if (allZeroRange addr 0 10 && b 10 == 0xFF && b 11 == 0xFF) || (isNat64Pfx && allZeroRange addr 4 8) then isBlockedIpv4 b12 b13 b14 b15
    else false
  else true
private theorem isBlockedIpBytes_v4 (b0 b1 b2 b3 : UInt8) : isBlockedIpBytes (ByteArray.mk #[b0, b1, b2, b3]) = isBlockedIpv4 b0 b1 b2 b3 := by
  simp only [isBlockedIpBytes, ByteArray.getElem_eq_getElem_data]; simp [ByteArray.size, -ByteArray.size_data]
theorem isBlockedIpBytes_loopback_v4 (b1 b2 b3 : UInt8) : isBlockedIpBytes (ByteArray.mk #[127, b1, b2, b3]) = true := by rw [isBlockedIpBytes_v4]; simp [isBlockedIpv4]
theorem isBlockedIpBytes_metadata_v4 (b2 b3 : UInt8) : isBlockedIpBytes (ByteArray.mk #[169, 254, b2, b3]) = true := by rw [isBlockedIpBytes_v4]; simp [isBlockedIpv4]
theorem isBlockedIpBytes_rfc1918_10 (b1 b2 b3 : UInt8) : isBlockedIpBytes (ByteArray.mk #[10, b1, b2, b3]) = true := by rw [isBlockedIpBytes_v4]; simp [isBlockedIpv4]
theorem isBlockedIpBytes_testnet_v4 (b3 : UInt8) : isBlockedIpBytes (ByteArray.mk #[192, 0, 2, b3]) = true := by rw [isBlockedIpBytes_v4]; simp [isBlockedIpv4]
theorem isBlockedIpBytes_benchmark_v4 (b2 b3 : UInt8) : isBlockedIpBytes (ByteArray.mk #[198, 18, b2, b3]) = true := by rw [isBlockedIpBytes_v4]; simp [isBlockedIpv4]
theorem isBlockedIpBytes_loopback_v6 : isBlockedIpBytes (ByteArray.mk #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) = true := by decide
theorem isBlockedIpBytes_v4mapped_metadata : isBlockedIpBytes (ByteArray.mk #[0,0,0,0,0,0,0,0,0,0,0xFF,0xFF,169,254,169,254]) = true := by decide
theorem isBlockedIpBytes_nat64_metadata : isBlockedIpBytes (ByteArray.mk #[0,0x64,0xFF,0x9B,0,0,0,0,0,0,0,0,169,254,169,254]) = true := by decide
theorem isBlockedIpBytes_nat64_local_v6 : isBlockedIpBytes (ByteArray.mk #[0,0x64,0xFF,0x9B,0,1,0,0,0,0,0,0,10,0,0,1]) = true := by decide
theorem isBlockedIpBytes_6to4_v6 : isBlockedIpBytes (ByteArray.mk #[0x20,0x02,169,254,169,254,0,0,0,0,0,0,0,0,0,1]) = true := by decide
theorem isBlockedIpBytes_teredo_v6 : isBlockedIpBytes (ByteArray.mk #[0x20,0x01,0,0,0,0,0,0,0,0,0,0,0,0,0,1]) = true := by decide
theorem isBlockedIpBytes_badLen (addr : ByteArray) (h4 : addr.size ≠ 4) (h16 : addr.size ≠ 16) : isBlockedIpBytes addr = true := by simp [isBlockedIpBytes, h4, h16]

abbrev base64Encode : ByteArray → String := Qed.Base64.encode
theorem base64UrlEncode_safe (bs : ByteArray) : (Qed.Base64.encodeUrl bs).toList.all Qed.Base64.isUrlChar = true := Qed.Base64.encodeUrl_safe bs

/-! ## Outbound HTTP/1.1 URL Parser, Request Serializer & Response Head Parser -/

structure ParsedUrl where (isTls : Bool) (host : String) (isIpv6 : Bool) (port : UInt16) (pathAndQuery : String)

private def parsePortU16 (s : String) : Option UInt16 := do let n ← parseStrictU64 s 65535; if n == 0 then none else some (UInt16.ofNat n)
def isLoopbackHost (host : String) : Bool :=
  let h := trimWs host
  eqCI h "127.0.0.1" || startsWithCI h "127.0.0.1:" || eqCI h "localhost" || startsWithCI h "localhost:" || eqCI h "[::1]" || startsWithCI h "[::1]:"
theorem isLoopbackHost_rejects_spoofed :
    isLoopbackHost "localhost.evil.com" = false ∧ isLoopbackHost "127.0.0.1.evil.com" = false ∧
    isLoopbackHost "localhost:3000" = true ∧ isLoopbackHost "[::1]:8080" = true := by decide

@[inline] private def isHostByte (b : UInt8) : Bool :=
  b > 32 && b < 127 && b != 47 && b != 63 && b != 35 && b != 64 && b != 92
@[inline] private def isIpv6HostByte (b : UInt8) : Bool :=
  (b >= 48 && b <= 57) || (b >= 65 && b <= 70) || (b >= 97 && b <= 102) || b == 58 || b == 46
def isValidHostHeader (v : String) : Bool :=
  let n := v.utf8ByteSize
  if n == 0 || n > 255 || !allBytesInRange isHostByte v 0 n then false
  else if eqBytesAt v 0 "[" then
    match findByteInRange v 1 n 93 with
    | none => false
    | some rb =>
        rb > 1 && allBytesInRange isIpv6HostByte v 1 rb &&
          if rb + 1 == n then true
          else rb + 2 < n && eqBytesAt v (rb + 1) ":" && (parseStrictU64Range v (rb + 2) n 65535).any (· > 0)
  else
    match findByteInRange v 0 n 58 with
    | none => true
    | some col => col > 0 && col + 1 < n && (findByteInRange v (col + 1) n 58).isNone && (parseStrictU64Range v (col + 1) n 65535).any (· > 0)
private def splitAuthorityAndPathGo (authRev : List Char) : List Char → Option (String × String)
  | [] => some (String.ofList authRev.reverse, "/") | '#' :: _ => none
  | '?' :: tail => some (String.ofList authRev.reverse, String.ofList ('/' :: '?' :: tail.takeWhile (· != '#')))
  | '/' :: tail => some (String.ofList authRev.reverse, String.ofList ('/' :: tail.takeWhile (· != '#')))
  | c :: tail => splitAuthorityAndPathGo (c :: authRev) tail
private theorem not_mem_takeWhile_ne_hash : ∀ cs : List Char, '#' ∉ cs.takeWhile (· != '#')
  | [] => by simp
  | c :: rest => by
      simp only [List.takeWhile]; split
      · rename_i h; simp only [List.mem_cons, not_or]; exact ⟨fun heq => by subst heq; simp at h, not_mem_takeWhile_ne_hash rest⟩
      · simp
private theorem splitAuthorityAndPathGo_no_hash (authRev cs : List Char) (auth path : String)
    (h : splitAuthorityAndPathGo authRev cs = some (auth, path)) : '#' ∉ path.toList := by
  fun_induction splitAuthorityAndPathGo authRev cs with
  | case1 => cases h; decide | case2 => cases h | case3 | case4 => cases h; simp [not_mem_takeWhile_ne_hash] | case5 _ _ _ _ _ _ ih => exact ih h

def isIdempotentHttpMethod (method : String) : Bool := method == "GET" || method == "HEAD" || method == "PUT" || method == "DELETE" || method == "OPTIONS"

def parseHostPort (url auth : String) (defaultPort : UInt16) : Except String (String × Bool × UInt16) := do
  if auth.isEmpty || auth.utf8ByteSize >= 256 || auth.contains '@' || auth.contains '\\' then throw s!"invalid URL authority: {url}"
  let (host, isIpv6, portStr?) ←
    if auth.startsWith "[" then match auth.splitOn "]" with
      | [left, right] =>
          let h := String.Pos.Raw.extract left ⟨1⟩ ⟨left.utf8ByteSize⟩
          if right.isEmpty then pure (h, true, none) else if right.startsWith ":" then pure (h, true, some (String.Pos.Raw.extract right ⟨1⟩ ⟨right.utf8ByteSize⟩))
          else throw s!"invalid IPv6 authority: {url}"
      | _ => throw s!"malformed IPv6 authority: {url}"
    else match auth.splitOn ":" with | [h] => pure (h, false, none) | [h, p] => pure (h, false, some p) | _ => throw s!"invalid URL authority: {url}"
  if host.isEmpty then throw s!"empty URL host: {url}"
  return (host, isIpv6, ← portStr?.elim (pure defaultPort) fun ps => (parsePortU16 ps).elim (.error s!"invalid URL port: {url}") .ok)

def parseHttpUrl (url : String) : Except String ParsedUrl :=
  if hasCtlOrCrlf url false || url.contains ' ' then .error s!"invalid outbound HTTP URL: {url}"
  else match (if url.startsWith "https://" then some (true, (443 : UInt16), 8) else if url.startsWith "http://" then some (false, (80 : UInt16), 7) else none) with
    | none => .error s!"unsupported URL scheme: {url}"
    | some (isTls, defPort, dropLen) => match splitAuthorityAndPathGo [] (url.toList.drop dropLen) with
        | some (auth, path) => (parseHostPort url auth defPort).map fun (host, isIpv6, port) => { isTls, host, isIpv6, port, pathAndQuery := path }
        | none => .error s!"invalid URL authority: {url}"

theorem parseHttpUrl_no_fragment (url : String) (u : ParsedUrl) (h : parseHttpUrl url = .ok u) : '#' ∉ u.pathAndQuery.toList := by
  unfold parseHttpUrl at h; split at h <;> try cases h
  dsimp only at h; split at h <;> try cases h
  split at h <;> try cases h
  rename_i hsp; dsimp only [Except.map] at h; split at h <;> try cases h
  exact splitAuthorityAndPathGo_no_hash [] _ _ _ hsp

def formatOutboundRequest (method : String) (u : ParsedUrl) (headers : Array (String × String)) (body : ByteArray) : Except String ByteArray := do
  if !isValidHttpToken method then throw "invalid outbound HTTP method"
  if u.host.isEmpty || hasCtlOrCrlf u.host false || u.host.contains ' ' || u.port == 0 || !u.pathAndQuery.startsWith "/" || hasCtlOrCrlf u.pathAndQuery false || u.pathAndQuery.contains ' ' then
    throw "invalid outbound HTTP URL fields"
  if headers.any fun (k, v) => !isValidHttpToken k || hasCtlOrCrlf v true then throw "invalid outbound HTTP header (CRLF/control chars)"
  let defaultPort := (u.isTls && u.port == 443) || (!u.isTls && u.port == 80)
  let cap := method.utf8ByteSize + u.pathAndQuery.utf8ByteSize + u.host.utf8ByteSize + 96 + headers.size * 48 + body.size
  let out := pushStr (pushStr (ByteArray.emptyWithCapacity cap) method |>.push 32) u.pathAndQuery |> (pushStr · " HTTP/1.1\r\nHost: ")
  let out := if u.isIpv6 then (pushStr (out.push 91) u.host).push 93 else pushStr out u.host
  let out := if defaultPort then out else pushNatAscii (out.push 58) u.port.toNat
  let out := pushStr (pushNatAscii (pushStr out "\r\nConnection: keep-alive\r\nContent-Length: ") body.size) "\r\n"
  let out := headers.foldl (init := out) fun acc (k, v) =>
    if eqCI k "host" || eqCI k "content-length" || eqCI k "connection" || eqCI k "transfer-encoding" then acc else pushStr (pushStr (pushStr (pushStr acc k) ": ") v) "\r\n"
  return appendByteSlice (pushStr out "\r\n") body

structure ParsedRespHead where (status : Nat) (headers : Array (String × String)) (isChunked connClose : Bool) (contentLen : Option Nat)
private def parseStatusCodeRange (s : String) (lo hi : Nat) : Option Nat :=
  let hiCap := min hi s.utf8ByteSize
  if h3 : lo + 3 ≤ hiCap then
    let b0 := s.getUTF8Byte ⟨lo⟩ (show lo < s.utf8ByteSize by have := Nat.min_le_right hi s.utf8ByteSize; omega)
    let b1 := s.getUTF8Byte ⟨lo + 1⟩ (show lo + 1 < s.utf8ByteSize by have := Nat.min_le_right hi s.utf8ByteSize; omega)
    let b2 := s.getUTF8Byte ⟨lo + 2⟩ (show lo + 2 < s.utf8ByteSize by have := Nat.min_le_right hi s.utf8ByteSize; omega)
    let okAfter := if h4 : lo + 3 < hiCap then let b3 := s.getUTF8Byte ⟨lo + 3⟩ (Nat.lt_of_lt_of_le h4 (Nat.min_le_right _ _)); b3 == 32 || b3 == 9 else true
    if okAfter && b0 >= 49 && b0 <= 57 && b1 >= 48 && b1 <= 57 && b2 >= 48 && b2 <= 57 then some ((b0 - 48).toNat * 100 + (b1 - 48).toNat * 10 + (b2 - 48).toNat) else none
  else none

private def parseRespHdrScan (s : String) (pos status : Nat) (hdrs : Array (String × String)) (isChunked connClose : Bool) (contentLen? : Option Nat) : Except String ParsedRespHead :=
  if hpos : pos < s.utf8ByteSize then
    match hsc : scanCrlfLineEnd s pos with
    | .error e => .error e
    | .ok (lineHi, nextPos) =>
        have _ : pos < nextPos := ((scanCrlfLineEnd_bounds s pos lineHi nextPos hsc).2.2 hpos).2
        match findByteInRange s pos lineHi 58 with
        | none => parseRespHdrScan s nextPos status hdrs isChunked connClose contentLen?
        | some cIdx =>
            let (vLo, vHi) := trimRangeBytes isOwsByte s (cIdx + 1) lineHi
            let (k, v) := (String.Pos.Raw.extract s ⟨pos⟩ ⟨cIdx⟩, String.Pos.Raw.extract s ⟨vLo⟩ ⟨vHi⟩)
            if hdrs.size >= 128 then .error "too many HTTP response headers"
            else if eqCIRange s pos cIdx "content-length" 0 14 then
              match parseStrictU64Range s vLo vHi (256 * 1024 * 1024) with
              | none => .error "invalid Content-Length in HTTP response"
              | some cl => if contentLen?.any (· != cl) then .error "conflicting Content-Length in HTTP response" else parseRespHdrScan s nextPos status (hdrs.push (k, v)) isChunked connClose (some cl)
            else
              let isTe := eqCIRange s pos cIdx "transfer-encoding" 0 17
              let ch := isChunked || (isTe && containsCIRange s vLo vHi "chunked")
              let cc := connClose || (isTe && !containsCIRange s vLo vHi "chunked") || (eqCIRange s pos cIdx "connection" 0 10 && containsCIRange s vLo vHi "close")
              parseRespHdrScan s nextPos status (hdrs.push (k, v)) ch cc contentLen?
  else .ok { status, headers := hdrs, isChunked, connClose := connClose || (isChunked && contentLen?.isSome), contentLen := contentLen? }
termination_by s.utf8ByteSize - pos

def parseHttpResponseHead (headBytes : ByteArray) : Except String ParsedRespHead := do
  let some s := String.fromUTF8? headBytes | throw "invalid UTF-8 in headers"
  if s.utf8ByteSize == 0 then throw "empty HTTP response status line"
  let (lineHi, nextPos) ← scanCrlfLineEnd s 0
  if lineHi < 5 || !s.startsWith "HTTP/" then throw "invalid HTTP status line"
  let some sp1 := findByteInRange s 0 lineHi 32 | throw "invalid HTTP status line"
  let some status := parseStatusCodeRange s (sp1 + 1) lineHi | throw "invalid HTTP status code"
  parseRespHdrScan s nextPos status (Array.mkEmpty 12) false false none
@[inline] def liftE  {ε α : Type} (x : IO (Except ε α)) : ExceptT ε IO α := ExceptT.mk x
@[inline] def liftP  {ε α : Type} (x : Except ε α)      : ExceptT ε IO α := ExceptT.mk (pure x)
@[inline] def liftIO {ε α : Type} (x : IO α)            : ExceptT ε IO α := liftM x
end Qed.Server.Net

end
