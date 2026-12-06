module
prelude
public import Qed.Prelude
public import Qed.Server.Net
import all Qed.Server.Net
import Init.Data.String.Lemmas
import Init.Data.UInt.Lemmas

public section

namespace Qed.Server.Http
open Qed.Server.Net

def maxReqHdrBytes  : Nat := 65536
def maxReqBodyBytes : Nat := 32 * 1024 * 1024
def maxReqHeaders   : Nat := 96
def maxWsMsgBytes   : Nat := 4 * 1024 * 1024

structure ReqHdrMeta where
  (keepAlive : Bool) (headers : Array (String × String))
  (upgrade? conn? wsKey? wsVer? host? origin? : Option String := none) (dupOrigin : Bool := false)
  (secFetchSite? : Option String := none) (dupSfs : Bool := false) (contentType? : Option String := none)
  (dupCt hasCookie : Bool := false) (auth? : Option String := none) (hasIfNoneMatch acceptsGzip : Bool := false)

structure ParsedReqHead extends ReqHdrMeta where
  (method target : String) (isHttp11 : Bool) (contentLen : Nat) (pathOnly : String := target) (query : String := "")
structure HdrFoldState extends ReqHdrMeta where (contentLen? : Option Nat) (hostCount : Nat)

@[inline] private def isHostHeader (k : String) : Bool := k.utf8ByteSize == 4 && (k == "Host" || k == "host" || k.toLower == "host")
private theorem isHostHeader_imp_toLower (k : String) (h : isHostHeader k = true) : (k.toLower == "host") = true := by
  unfold isHostHeader at h; simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with (h1 | h2) | h3
  · rw [beq_iff_eq.1 h1]; exact beq_iff_eq.2 (by unfold String.toLower; apply String.ext; simp [Char.toLower]; decide)
  · rw [beq_iff_eq.1 h2]; exact beq_iff_eq.2 (by unfold String.toLower; apply String.ext; simp [Char.toLower])
  · exact h3

private def hasQZeroParam (s : String) (pos hi : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 => if pos >= hi then false else
      let pEnd := (findByteInRange s pos hi 59).getD hi
      let isQZero := match findByteInRange s pos pEnd 61 with
        | none => false
        | some eqPos => (findByteInRange s (eqPos + 1) pEnd 61).isNone &&
            let ((kLo, kHi), (qLo, qHi)) := (trimWsRange s pos eqPos, trimWsRange s (eqPos + 1) pEnd)
            eqCIRange s kLo kHi "q" 0 1 && (eqBytesRange s qLo qHi "0" 0 1 || eqBytesRange s qLo qHi "0.0" 0 3 || eqBytesRange s qLo qHi "0.00" 0 4 || eqBytesRange s qLo qHi "0.000" 0 5)
      if isQZero then true else hasQZeroParam s (pEnd + 1) hi fuel

private def acceptEncodingHasGzipLoop (s : String) (pos hi : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 => if pos >= hi then false else
      let itemEnd := (findByteInRange s pos hi 44).getD hi
      let tokEnd := (findByteInRange s pos itemEnd 59).getD itemEnd
      let (tLo, tHi) := trimWsRange s pos tokEnd
      if eqCIRange s tLo tHi "gzip" 0 4 && !(tokEnd < itemEnd && hasQZeroParam s (tokEnd + 1) itemEnd (itemEnd - tokEnd)) then true
      else acceptEncodingHasGzipLoop s (itemEnd + 1) hi fuel

private def acceptEncodingHasGzipRange (s : String) (lo hi : Nat) : Bool :=
  let hiCap := min hi s.utf8ByteSize; eqCIRange s lo hiCap "gzip" 0 4 || acceptEncodingHasGzipLoop s lo hiCap (hiCap - lo + 1)

private def setOnce (cur : Option String) (dup : Bool) (v : String) : Option String × Bool := if cur.isSome then (cur, true) else (some v, dup)
private def parseOtherHeader (k v : String) (st : HdrFoldState) : HdrFoldState :=
  let st := { st with headers := st.headers.push (k, v) }
  match k.utf8ByteSize with
  | 6  => if eqCI k "origin" then let (origin?, dupOrigin) := setOnce st.origin? st.dupOrigin v; { st with origin?, dupOrigin } else if eqCI k "cookie" then { st with hasCookie := true } else st
  | 7  => if eqCI k "upgrade" then { st with upgrade? := some v } else st
  | 10 => if eqCI k "connection" then
      let ka := if eqCI v "keep-alive" then true else if eqCI v "close" then false else if containsCI v "close" then false else if containsCI v "keep-alive" then true else st.keepAlive
      { st with keepAlive := ka, conn? := some v } else st
  | 12 => if eqCI k "content-type" then let (contentType?, dupCt) := setOnce st.contentType? st.dupCt v; { st with contentType?, dupCt } else st
  | 13 => if eqCI k "authorization" then (if st.auth?.isNone then { st with auth? := some v } else st) else if eqCI k "if-none-match" then { st with hasIfNoneMatch := true } else st
  | 14 => if eqCI k "sec-fetch-site" then let (secFetchSite?, dupSfs) := setOnce st.secFetchSite? st.dupSfs v; { st with secFetchSite?, dupSfs } else st
  | 15 => if eqCI k "accept-encoding" && acceptEncodingHasGzipRange v 0 v.utf8ByteSize then { st with acceptsGzip := true } else st
  | 17 => if eqCI k "sec-websocket-key" then { st with wsKey? := some v } else st
  | 21 => if eqCI k "sec-websocket-version" then { st with wsVer? := some v } else st
  | _  => st
private theorem parseOtherHeader_invariants (k v : String) (st : HdrFoldState) :
    (parseOtherHeader k v st).contentLen? = st.contentLen? ∧ (parseOtherHeader k v st).hostCount = st.hostCount ∧
    (parseOtherHeader k v st).headers = st.headers.push (k, v) := by
  unfold parseOtherHeader; dsimp only; (split <;> repeat' split); all_goals exact ⟨rfl, rfl, rfl⟩

private def parseHeaderKv (k v : String) (st : HdrFoldState) : Except (Nat × String) HdrFoldState :=
  if !isValidHttpToken k then .error (400, "invalid header name")
  else if eqCI k "transfer-encoding" then .error (501, "Transfer-Encoding not supported")
  else if st.headers.size >= maxReqHeaders then .error (431, "too many headers")
  else if isHostHeader k then
    if !isValidHostHeader v then .error (400, "invalid Host header")
    else if st.hostCount >= 1 then .error (400, "duplicate Host header")
    else .ok { st with hostCount := st.hostCount + 1, host? := some v, headers := st.headers.push (k, v) }
  else if hasCtlOrCrlf v true then .error (400, "invalid control character in header value")
  else if eqCI k "authorization" && st.auth?.isSome then .error (400, "duplicate Authorization header")
  else if eqCI k "content-length" then match parseStrictU64 v 18446744073709551615 with
    | none => .error (400, "invalid Content-Length")
    | some cl => if st.contentLen?.any (· != cl) then .error (400, "conflicting Content-Length headers")
        else if cl > maxReqBodyBytes then .error (413, "payload too large")
        else .ok { st with contentLen? := some cl, headers := st.headers.push (k, v) }
  else .ok (parseOtherHeader k v st)

def parseOneHeaderLine (line : String) (st : HdrFoldState) : Except (Nat × String) HdrFoldState :=
  match splitHeaderKv line with | none => .error (400, "malformed header") | some (k, v) => parseHeaderKv k v st

private def parseOneHeaderRange (s : String) (lo hi : Nat) (st : HdrFoldState) : Except (Nat × String) HdrFoldState :=
  match findByteInRange s lo hi 58 with
  | none => .error (400, "malformed header")
  | some cIdx => let (vLo, vHi) := trimOwsRange s (cIdx + 1) hi; parseHeaderKv (String.Pos.Raw.extract s ⟨lo⟩ ⟨cIdx⟩) (String.Pos.Raw.extract s ⟨vLo⟩ ⟨vHi⟩) st

private def parseHdrScan (s : String) (pos : Nat) (st : HdrFoldState) : Except (Nat × String) HdrFoldState :=
  if hpos : pos < s.utf8ByteSize then
    match hsc : scanCrlfLineEnd s pos with
    | .error e => .error (400, e)
    | .ok (lineHi, nextPos) =>
        have _ : pos < nextPos := ((scanCrlfLineEnd_bounds s pos lineHi nextPos hsc).2.2 hpos).2
        match parseOneHeaderRange s pos lineHi st with | .error e => .error e | .ok st' => parseHdrScan s nextPos st'
  else .ok st
termination_by s.utf8ByteSize - pos

private def parseReqLineRange (s : String) (lineHi : Nat) : Except (Nat × String) (String × String × String × String × Bool) := do
  let bad := (400, "malformed request line")
  let some sp1 := findByteInRange s 0 lineHi 32 | throw bad
  let some sp2 := findByteInRange s (sp1 + 1) lineHi 32 | throw bad
  if (findByteInRange s (sp2 + 1) lineHi 32).isSome || sp1 == 0 || sp2 <= sp1 + 1 then throw bad
  let isVer (v : String) := lineHi - (sp2 + 1) == 8 && eqBytesAt s (sp2 + 1) v
  let isHttp11 := isVer "HTTP/1.1"; if !isHttp11 && !isVer "HTTP/1.0" then throw (400, "unsupported HTTP version")
  let tLo := sp1 + 1
  let (target, pathOnly, query) :=
    if sp2 == tLo + 1 && eqBytesAt s tLo "/" then ("/", "/", "")
    else if sp2 == tLo + 12 && eqBytesAt s tLo "/_qed/health" then ("/_qed/health", "/_qed/health", "")
    else
      let tgt := String.Pos.Raw.extract s ⟨tLo⟩ ⟨sp2⟩
      match findByteInRange s tLo sp2 63 with
      | none => (tgt, tgt, "")
      | some qPos => (tgt, String.Pos.Raw.extract s ⟨tLo⟩ ⟨qPos⟩, if qPos + 1 >= sp2 then "" else String.Pos.Raw.extract s ⟨qPos + 1⟩ ⟨sp2⟩)
  if sp1 == 3 && eqBytesAt s 0 "GET" then return ("GET", target, pathOnly, query, isHttp11)
  if sp1 == 4 && eqBytesAt s 0 "POST" then return ("POST", target, pathOnly, query, isHttp11)
  if sp1 == 4 && eqBytesAt s 0 "HEAD" then return ("HEAD", target, pathOnly, query, isHttp11)
  let method := String.Pos.Raw.extract s ⟨0⟩ ⟨sp1⟩; if !isValidHttpToken method then throw bad else return (method, target, pathOnly, query, isHttp11)

def parseRequestHead (headBytes : ByteArray) : Except (Nat × String) ParsedReqHead :=
  if headBytes.size > maxReqHdrBytes then .error (431, "request headers too large")
  else match String.fromUTF8? headBytes with
    | none => .error (400, "invalid UTF-8 in headers")
    | some s => if s.utf8ByteSize == 0 then .error (400, "malformed request line")
        else match scanCrlfLineEnd s 0 with
          | .error e => .error (400, e)
          | .ok (lineHi, nextPos) => match parseReqLineRange s lineHi with
              | .error e => .error e
              | .ok (method, target, pathOnly, query, isHttp11) =>
                  match parseHdrScan s nextPos { keepAlive := isHttp11, contentLen? := none, hostCount := 0, headers := Array.mkEmpty 12 } with
                  | .error e => .error e
                  | .ok st => if isHttp11 && st.hostCount != 1 then .error (400, "missing Host header")
                      else .ok { st.toReqHdrMeta with method, target, pathOnly, query, isHttp11, contentLen := st.contentLen?.getD 0 }

private theorem parseHdrScan_rejects_nul (s : String) (pos : Nat) (st : HdrFoldState) (k : Nat) (hle : pos ≤ k) (hk : k < s.utf8ByteSize) (hz : s.getUTF8Byte ⟨k⟩ hk = 0) : ∃ e, parseHdrScan s pos st = .error e := by
  unfold parseHdrScan; have hpos : pos < s.utf8ByteSize := Nat.lt_of_le_of_lt hle hk; simp only [hpos, ↓reduceDIte]
  have hnul := scanCrlfLineEnd_nul s pos k hle hk hz
  cases hsc : scanCrlfLineEnd s pos with
  | error e => exact ⟨(400, e), rfl⟩
  | ok p => rcases p with ⟨lineHi, nextPos⟩; simp only [hsc] at hnul ⊢; cases parseOneHeaderRange s pos lineHi st with
      | error e => exact ⟨e, rfl⟩ | ok st' => have _ : pos < nextPos := ((scanCrlfLineEnd_bounds s pos lineHi nextPos hsc).2.2 hpos).2; exact parseHdrScan_rejects_nul s nextPos st' k hnul hk hz
termination_by s.utf8ByteSize - pos

theorem parseRequestHead_rejects_nul (headBytes : ByteArray) (hnul : byteArrayContains headBytes 0 = true) : ∃ e, parseRequestHead headBytes = .error e := by
  unfold parseRequestHead; by_cases hsz : headBytes.size > maxReqHdrBytes
  · exact ⟨(431, "request headers too large"), by simp [hsz]⟩
  · simp only [hsz, ↓reduceIte]; cases hf : String.fromUTF8? headBytes with
    | none => exact ⟨_, rfl⟩
    | some s =>
        have hba : s.toByteArray = headBytes := by unfold String.fromUTF8? at hf; split at hf <;> cases hf; rfl
        rcases byteArrayContains_go_eq headBytes 0 0 hnul with ⟨k, _, hk, hz⟩
        have hk' : k < s.utf8ByteSize := by rw [← String.size_toByteArray, hba]; exact hk
        have hz' : s.getUTF8Byte ⟨k⟩ hk' = 0 := by change s.toByteArray[k] = 0; subst hba; exact hz
        simp only [beq_false_of_ne (show s.utf8ByteSize ≠ 0 by omega), Bool.false_eq_true, ↓reduceIte]
        have hnul0 := scanCrlfLineEnd_nul s 0 k (Nat.zero_le _) hk' hz'
        cases hsc : scanCrlfLineEnd s 0 with
        | error e => exact ⟨(400, e), rfl⟩
        | ok p => rcases p with ⟨lineHi, nextPos⟩; simp only [hsc] at hnul0 ⊢; cases parseReqLineRange s lineHi with
            | error e => exact ⟨e, rfl⟩
            | ok r => rcases r with ⟨_, _, _, _, isHttp11⟩; rcases parseHdrScan_rejects_nul s nextPos { keepAlive := isHttp11, contentLen? := none, hostCount := 0, headers := Array.mkEmpty 12 } k hnul0 hk' hz' with ⟨e, herr⟩; exact ⟨e, by dsimp only; rw [herr]⟩

theorem parseOneHeaderLine_rejects_bad_name (line k v : String) (st : HdrFoldState) (hkv : splitHeaderKv line = some (k, v)) (hbad : isValidHttpToken k = false) : parseOneHeaderLine line st = .error (400, "invalid header name") := by simp [parseOneHeaderLine, parseHeaderKv, hkv, hbad]
private theorem parseHeaderKv_ok_spec (k v : String) (st st' : HdrFoldState) (hok : parseHeaderKv k v st = .ok st') : ((∀ cl, st.contentLen? = some cl → cl ≤ maxReqBodyBytes) → ∀ cl, st'.contentLen? = some cl → cl ≤ maxReqBodyBytes) ∧ (st'.hostCount = st.hostCount ∨ (st'.hostCount = st.hostCount + 1 ∧ ∃ k' v', (k', v') ∈ st'.headers.toList ∧ k'.toLower == "host")) ∧ (∀ p ∈ st.headers.toList, p ∈ st'.headers.toList) := by
  revert hok; fun_cases parseHeaderKv k v st <;> (intro hok; cases hok)
  · rename_i hhost _ _; exact ⟨id, Or.inr ⟨rfl, k, v, by simp [Array.toList_push], isHostHeader_imp_toLower k hhost⟩, fun p hp => by simp [Array.toList_push, hp]⟩
  · exact ⟨fun _ _ hc => by cases hc; omega, Or.inl rfl, fun p hp => by simp [Array.toList_push, hp]⟩
  · have hinv := parseOtherHeader_invariants k v st; exact ⟨fun h => hinv.1 ▸ h, Or.inl hinv.2.1, fun p hp => by rw [hinv.2.2]; simp [Array.toList_push, hp]⟩
private theorem parseOneHeaderRange_ok_spec (s : String) (lo hi : Nat) (st st' : HdrFoldState) (hok : parseOneHeaderRange s lo hi st = .ok st') : ((∀ cl, st.contentLen? = some cl → cl ≤ maxReqBodyBytes) → ∀ cl, st'.contentLen? = some cl → cl ≤ maxReqBodyBytes) ∧ (st'.hostCount = st.hostCount ∨ (st'.hostCount = st.hostCount + 1 ∧ ∃ k' v', (k', v') ∈ st'.headers.toList ∧ k'.toLower == "host")) ∧ (∀ p ∈ st.headers.toList, p ∈ st'.headers.toList) := by
  unfold parseOneHeaderRange at hok; cases hfb : findByteInRange s lo hi 58 with | none => simp [hfb] at hok | some cIdx => simp only [hfb] at hok; exact parseHeaderKv_ok_spec _ _ st st' hok
private theorem parseHdrScan_inv (P : HdrFoldState → Prop) (hstep : ∀ s lo hi st st', P st → parseOneHeaderRange s lo hi st = .ok st' → P st') (s : String) (pos : Nat) (st st' : HdrFoldState) (hinit : P st) (hok : parseHdrScan s pos st = .ok st') : P st' := by
  fun_induction parseHdrScan s pos st with | case1 | case2 => cases hok | case3 pos st hpos lineHi nextPos hsc _ stMid h1 ih => exact ih (hstep s pos lineHi st stMid hinit h1) hok | case4 => cases hok; exact hinit
private theorem parseRequestHead_ok_elim (headBytes : ByteArray) (req : ParsedReqHead) (hok : parseRequestHead headBytes = .ok req) : ∃ (s : String) (pos : Nat) (st : HdrFoldState), parseHdrScan s pos { keepAlive := req.isHttp11, contentLen? := none, hostCount := 0, headers := Array.mkEmpty 12 } = .ok st ∧ (req.isHttp11 = true → st.hostCount = 1) ∧ req.contentLen = st.contentLen?.getD 0 ∧ req.headers = st.headers := by
  revert hok; fun_cases parseRequestHead headBytes <;> (intro hok; cases hok); rename_i hmiss; refine ⟨_, _, _, ‹_›, ?_, rfl, rfl⟩; intro h11; simp at hmiss; exact hmiss h11
theorem parseRequestHead_http11_has_host (headBytes : ByteArray) (req : ParsedReqHead) (hok : parseRequestHead headBytes = .ok req) (h11 : req.isHttp11 = true) : ∃ k v, (k, v) ∈ req.headers.toList ∧ k.toLower == "host" := by
  rcases parseRequestHead_ok_elim headBytes req hok with ⟨s, pos, st, hfold, hhost, _, hhdrs⟩; rw [hhdrs]
  refine parseHdrScan_inv (fun x => x.hostCount > 0 → ∃ k v, (k, v) ∈ x.headers.toList ∧ k.toLower == "host") (fun s lo hi x x' hinv hstep hpos => ?_) s pos _ st (by intro h; simp at h) hfold (by have := hhost h11; omega)
  rcases (parseOneHeaderRange_ok_spec s lo hi x x' hstep).2 with ⟨heq | ⟨_, k, v, hmem, hk⟩, hmono⟩
  · rw [heq] at hpos; rcases hinv hpos with ⟨k, v, hmem, hk⟩; exact ⟨k, v, hmono _ hmem, hk⟩
  · exact ⟨k, v, hmem, hk⟩
theorem parseRequestHead_contentLen_le (headBytes : ByteArray) (req : ParsedReqHead) (hok : parseRequestHead headBytes = .ok req) : req.contentLen ≤ maxReqBodyBytes := by
  rcases parseRequestHead_ok_elim headBytes req hok with ⟨s, pos, st, hfold, _, hcl, _⟩; rw [hcl]
  have hb := parseHdrScan_inv (fun x => ∀ cl, x.contentLen? = some cl → cl ≤ maxReqBodyBytes) (fun s lo hi x x' hinv hstep => (parseOneHeaderRange_ok_spec s lo hi x x' hstep).1 hinv) s pos _ st (by intro _ h; cases h) hfold
  cases hc : st.contentLen? with | none => simp [maxReqBodyBytes] | some cl => simpa [hc] using hb cl hc

def statusReason : Nat → String
  | 200 => "OK" | 201 => "Created" | 204 => "No Content" | 301 => "Moved Permanently" | 302 => "Found" | 304 => "Not Modified"
  | 400 => "Bad Request" | 401 => "Unauthorized" | 403 => "Forbidden" | 404 => "Not Found" | 405 => "Method Not Allowed"
  | 413 => "Payload Too Large" | 415 => "Unsupported Media Type" | 429 => "Too Many Requests" | 431 => "Request Header Fields Too Large"
  | 500 => "Internal Server Error" | 501 => "Not Implemented" | 503 => "Service Unavailable" | _ => "OK"
def safeContentType (ct : String) : String := if hasCtlOrCrlf ct false then "application/octet-stream" else ct
theorem safeContentType_no_crlf (ct : String) : hasCtlOrCrlf (safeContentType ct) false = false := by unfold safeContentType; split <;> first | decide | (rename_i h; simpa using h)
def isCompressibleMime (mime : String) : Bool := startsWithCI mime "text/" || startsWithCI mime "application/javascript" || startsWithCI mime "application/json" || startsWithCI mime "application/manifest+json" || startsWithCI mime "application/xml" || startsWithCI mime "image/svg+xml"

def defaultReferrerPolicy    : String := "strict-origin-when-cross-origin"
def defaultPermissionsPolicy : String := "camera=(), microphone=(), geolocation=()"
def defaultXFrameOptions     : String := "DENY"
def defaultHsts              : String := "max-age=31536000; includeSubDomains"
def defaultCoop              : String := "same-origin-allow-popups"
def defaultCorp              : String := "same-origin"
def fetchMetadataVary        : String := "Sec-Fetch-Dest, Sec-Fetch-Mode, Sec-Fetch-Site"

private def defaultSecHdrLines : List (String × String) :=
  [("Referrer-Policy", defaultReferrerPolicy), ("X-Frame-Options", defaultXFrameOptions),
   ("Permissions-Policy", defaultPermissionsPolicy), ("Cross-Origin-Resource-Policy", defaultCorp)].map fun (k, v) => (k, k ++ ": " ++ v ++ "\r\n")
private def defaultBaseSecLines : String := defaultSecHdrLines.foldl (init := "X-Content-Type-Options: nosniff\r\n") fun acc (_, l) => acc ++ l
private def h200OkBA        : ByteArray := "HTTP/1.1 200 OK\r\n".toUTF8
private def hCtBA           : ByteArray := "Content-Type: ".toUTF8
private def hClBA           : ByteArray := "\r\nContent-Length: ".toUTF8
private def hNosniffBA      : ByteArray := "X-Content-Type-Options: nosniff\r\n".toUTF8
private def hBaseSecBA      : ByteArray := defaultBaseSecLines.toUTF8
private def hCrlfBaseSecBA  : ByteArray := ("\r\n" ++ defaultBaseSecLines).toUTF8
private def hSetCookieBA    : ByteArray := "Set-Cookie: ".toUTF8
private def hCookieDefBA    : ByteArray := "; Path=/; HttpOnly; SameSite=Lax\r\n".toUTF8
private def hConnKaBA       : ByteArray := "Connection: keep-alive\r\n\r\n".toUTF8
private def hConnCloseBA    : ByteArray := "Connection: close\r\n\r\n".toUTF8
private def hCrlfBA         : ByteArray := "\r\n".toUTF8

def mergeVaryHeader (hdrs : List (String × String)) (token : String) : List (String × String) :=
  let rec go : List (String × String) → Bool × List (String × String)
    | [] => (false, [])
    | (k, v) :: rest =>
        if eqCI k "vary" then
          let nv := if containsCI v token then v else if (trimWs v).isEmpty then token else v ++ ", " ++ token
          (true, (k, nv) :: rest)
        else let (found, rest') := go rest; (found, (k, v) :: rest')
  let (found, out) := go hdrs
  if found then out else ("Vary", token) :: out

private def pushDefaultSecHeaders (dst : ByteArray) (extraHeaders : List (String × String)) : ByteArray :=
  if extraHeaders.isEmpty then appendByteSlice dst hBaseSecBA
  else defaultSecHdrLines.foldl (init := appendByteSlice dst hNosniffBA) fun out (lk, line) =>
    if extraHeaders.any (fun (k, _) => eqCI k lk) then out else pushStr out line

private def cookieCap (c : SetCookie) : Nat := c.name.utf8ByteSize + c.value.utf8ByteSize + c.path.utf8ByteSize + 80
private def pushSetCookieLine (dst : ByteArray) (c : SetCookie) : ByteArray :=
  let sName := sanitizeCookieName c.name
  let isHost := isHostCookieName sName
  let out := pushSanitizedCookieVal ((pushStr (appendByteSlice dst hSetCookieBA) sName).push 61) c.value
  let effSec := c.secure || isHost || isSecureCookieName sName || c.sameSite == .none
  let effDom := if isHost then none else c.domain?.bind fun d => let sd := sanitizeCookieVal d; if isValidCookieDomain sd then some sd else none
  let effPath := if isHost || c.path.isEmpty || c.path == "/" then "/" else let sp := sanitizeCookieVal c.path; if sp.isEmpty then "/" else sp
  if effPath == "/" && effDom.isNone && c.maxAge?.isNone && !effSec && c.httpOnly && c.sameSite == .lax then appendByteSlice out hCookieDefBA
  else
    let out := pushStr (pushStr out "; Path=") effPath
    let out := match effDom with | some sd => pushStr (pushStr out "; Domain=") sd | none => out
    let out := match c.maxAge? with | some n => pushNatAscii (pushStr out "; Max-Age=") n | none => out
    let out := if effSec then pushStr out "; Secure" else out
    let out := if c.httpOnly then pushStr out "; HttpOnly" else out
    pushStr out (match c.sameSite with | .lax => "; SameSite=Lax\r\n" | .strict => "; SameSite=Strict\r\n" | .none => "; SameSite=None\r\n")

@[inline] private def pushStatusLine (dst : ByteArray) (status : Nat) : ByteArray :=
  match status with
  | 200 => appendByteSlice dst h200OkBA | 204 => pushStr dst "HTTP/1.1 204 No Content\r\n"
  | 304 => pushStr dst "HTTP/1.1 304 Not Modified\r\n" | 400 => pushStr dst "HTTP/1.1 400 Bad Request\r\n"
  | 404 => pushStr dst "HTTP/1.1 404 Not Found\r\n" | 500 => pushStr dst "HTTP/1.1 500 Internal Server Error\r\n"
  | _   => let code := if status >= 100 && status <= 599 then status else 500
           pushStr (pushStr (pushNatAscii (pushStr dst "HTTP/1.1 ") code |>.push 32) (statusReason code)) "\r\n"

private def pushExtraHeaders (dst : ByteArray) : List (String × String) → ByteArray
  | [] => dst
  | (k, v) :: rest => pushExtraHeaders (if isValidHttpToken k && !hasCtlOrCrlf v false then appendByteSlice (pushStr (pushStr (pushStr dst k) ": ") v) hCrlfBA else dst) rest

private def formatRespHead (status : Nat) (ct? : Option String) (contentLen : Nat) (keepAlive : Bool)
    (etag? cacheControl? : Option String := none) (extraHeaders : List (String × String) := [])
    (cookiesArr : Array SetCookie := #[]) (cookiesList : List SetCookie := []) (extraBodyCap : Nat := 0) : ByteArray :=
  let optCap (o : Option String) (pad : Nat) := match o with | some s => s.utf8ByteSize + pad | none => 0
  let extraCap := extraHeaders.foldl (init := 0) fun acc (k, v) => acc + k.utf8ByteSize + v.utf8ByteSize + 4
  let ckCap := cookiesArr.foldl (init := 0) (fun acc c => acc + cookieCap c) + cookiesList.foldl (init := 0) (fun acc c => acc + cookieCap c)
  let cap := 280 + optCap ct? 48 + optCap etag? 10 + optCap cacheControl? 18 + extraCap + ckCap + extraBodyCap
  let pushOptH (d : ByteArray) (pfx : String) (o : Option String) := match o with | some v => if hasCtlOrCrlf v false then d else appendByteSlice (pushStr (pushStr d pfx) v) hCrlfBA | none => d
  let out := pushStatusLine (ByteArray.emptyWithCapacity cap) status
  let out := match ct? with | none => out | some ct => appendByteSlice (pushNatAscii (appendByteSlice (pushStr (appendByteSlice out hCtBA) (safeContentType ct)) hClBA) contentLen) hCrlfBA
  let out := pushExtraHeaders (pushOptH (pushOptH (pushDefaultSecHeaders out extraHeaders) "ETag: " etag?) "Cache-Control: " cacheControl?) extraHeaders
  let out := if cookiesArr.isEmpty then out else cookiesArr.foldl pushSetCookieLine out
  let out := if cookiesList.isEmpty then out else cookiesList.foldl pushSetCookieLine out
  appendByteSlice out (if keepAlive then hConnKaBA else hConnCloseBA)

@[inline] def joinRespParts (parts : ByteArray × ByteArray) : ByteArray := if parts.2.isEmpty then parts.1 else appendByteSlice parts.1 parts.2
def formatHttpResponseHead (status : Nat) (contentType : String) (contentLen : Nat) (keepAlive noStore : Bool) (etag? cacheControl? : Option String := none) (extraHeaders : List (String × String) := []) : ByteArray :=
  formatRespHead status (some contentType) contentLen keepAlive etag? (cacheControl?.orElse fun _ => if noStore then some "no-store" else none) extraHeaders
def formatNotModifiedResponse (etag : String) (keepAlive : Bool) (extraHeaders : List (String × String) := []) : ByteArray :=
  formatRespHead 304 none 0 keepAlive (some etag) (some "public, max-age=0, must-revalidate") extraHeaders
def formatNoContentResponse (keepAlive : Bool) (cacheControl? : Option String := none) (extraHeaders : List (String × String) := []) : ByteArray :=
  formatRespHead 204 none 0 keepAlive none cacheControl? extraHeaders

@[inline] private def stripWeakRange (s : String) (lo hi : Nat) : Nat × Nat :=
  let (tLo, tHi) := trimOwsRange s lo hi; if tLo + 2 ≤ tHi && eqBytesAt s tLo "W/" then (tLo + 2, tHi) else (tLo, tHi)
private def etagListMatches (v : String) (pos : Nat) (target : String) (tLo tHi : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
      let n := v.utf8ByteSize
      if pos > n then false else
        let (itemEnd, nextPos) := match findByteInRange v pos n 44 with | some c => (c, c + 1) | none => (n, n + 1)
        let (iLo, iHi) := trimOwsRange v pos itemEnd
        if iHi - iLo == 1 && eqBytesAt v iLo "*" then true
        else
          let (sLo, sHi) := if iLo + 2 ≤ iHi && eqBytesAt v iLo "W/" then (iLo + 2, iHi) else (iLo, iHi)
          if eqBytesRange v sLo sHi target tLo tHi then true else etagListMatches v nextPos target tLo tHi fuel
def etagMatchesIfNoneMatch (headers : Array (String × String)) (etag : String) : Bool :=
  let (tLo, tHi) := stripWeakRange etag 0 etag.utf8ByteSize
  headers.any fun (k, v) => eqCI k "if-none-match" && etagListMatches v 0 etag tLo tHi (v.utf8ByteSize + 2)

private def okProtoHeadPfx   : ByteArray := "HTTP/1.1 200 OK\r\nContent-Type: application/x-protobuf\r\nContent-Length: ".toUTF8
private def okHtmlHeadPfx    : ByteArray := "HTTP/1.1 200 OK\r\nContent-Type: text/html; charset=utf-8\r\nContent-Length: ".toUTF8
private def okJsonHeadPfx    : ByteArray := "HTTP/1.1 200 OK\r\nContent-Type: application/json; charset=utf-8\r\nContent-Length: ".toUTF8
private def mkSecTail (keepAlive noStore hsts : Bool) (fetchVary : Bool := false) : ByteArray :=
  ("\r\n" ++ defaultBaseSecLines ++ (if noStore then "Cache-Control: private, no-store\r\n" else "") ++
   (if fetchVary then "Vary: " ++ fetchMetadataVary ++ "\r\n" else "") ++
   (if hsts then "Strict-Transport-Security: " ++ defaultHsts ++ "\r\n" else "") ++
   (if keepAlive then "Connection: keep-alive\r\n\r\n" else "Connection: close\r\n\r\n")).toUTF8
private def okProtoTailKA        : ByteArray := mkSecTail true true false true
private def okProtoTailClose     : ByteArray := mkSecTail false true false true
private def okProtoTailHstsKA    : ByteArray := mkSecTail true true true true
private def okProtoTailHstsClose : ByteArray := mkSecTail false true true true
private def okJsonTailKA         : ByteArray := mkSecTail true false false
private def okJsonTailClose      : ByteArray := mkSecTail false false false
def formatHtmlTail (gzip keepAlive : Bool) (extraHeaders : List (String × String)) (authPrivate : Bool := false) : ByteArray :=
  let out := pushStr (ByteArray.emptyWithCapacity 768) (if gzip then "\r\nContent-Encoding: gzip\r\n" else "\r\n")
  let out := pushDefaultSecHeaders out extraHeaders
  let out := if authPrivate then pushStr out "Cache-Control: private, no-store\r\n" else out
  let vary := if authPrivate then "Vary: Accept-Encoding, Cookie\r\n" else "Vary: Accept-Encoding\r\n"
  pushStr (pushExtraHeaders out extraHeaders) (vary ++ if keepAlive then "Connection: keep-alive\r\n\r\n" else "Connection: close\r\n\r\n")
@[inline] def formatPrebuiltParts (pfx tail body : ByteArray) (headOnly : Bool) : ByteArray × ByteArray :=
  let inlineBody := !headOnly && !body.isEmpty && body.size <= 4096
  let head := appendByteSlice (pushNatAscii (appendByteSlice (ByteArray.emptyWithCapacity (pfx.size + 10 + tail.size + if inlineBody then body.size else 0)) pfx) body.size) tail
  if headOnly || body.isEmpty then (head, ByteArray.empty) else if inlineBody then (appendByteSlice head body, ByteArray.empty) else (head, body)
def formatOkProtoParts (body : ByteArray) (headOnly keepAlive : Bool) (hsts : Bool := false) : ByteArray × ByteArray :=
  formatPrebuiltParts okProtoHeadPfx (if hsts then (if keepAlive then okProtoTailHstsKA else okProtoTailHstsClose) else if keepAlive then okProtoTailKA else okProtoTailClose) body headOnly
def formatPrebuiltHtmlParts (tail body : ByteArray) (headOnly : Bool) : ByteArray × ByteArray :=
  formatPrebuiltParts okHtmlHeadPfx tail body headOnly

private def pushCookiesArr (dst : ByteArray) (cs : Array SetCookie) (i : Nat) : ByteArray :=
  if h : i < cs.size then pushCookiesArr (pushSetCookieLine dst cs[i]) cs (i + 1) else dst
termination_by cs.size - i

def formatHttpPartsWithLen (status : Nat) (contentType : String) (body : ByteArray) (contentLen : Nat) (headOnly keepAlive noStore : Bool)
    (etag? cacheControl? : Option String := none) (extraHeaders : List (String × String) := [])
    (cookiesArr : Array SetCookie := #[]) (cookiesList : List SetCookie := []) : ByteArray × ByteArray :=
  let cc := cacheControl?.orElse fun _ => if noStore then some "no-store" else none
  if status == 200 && !noStore && etag?.isNone && cc.isNone && extraHeaders.isEmpty && cookiesList.isEmpty &&
     contentLen == body.size && contentType == "application/json; charset=utf-8" then
    if cookiesArr.isEmpty then formatPrebuiltParts okJsonHeadPfx (if keepAlive then okJsonTailKA else okJsonTailClose) body headOnly
    else
      let inlineBody := !headOnly && !body.isEmpty && body.size <= 4096
      let ckCap := cookiesArr.foldl (init := 0) fun acc c => acc + cookieCap c
      let out := ByteArray.emptyWithCapacity (okJsonHeadPfx.size + 10 + hCrlfBaseSecBA.size + ckCap + 32 + if inlineBody then body.size else 0)
      let out := appendByteSlice (pushCookiesArr (appendByteSlice (pushNatAscii (appendByteSlice out okJsonHeadPfx) body.size) hCrlfBaseSecBA) cookiesArr 0) (if keepAlive then hConnKaBA else hConnCloseBA)
      if headOnly || body.isEmpty then (out, ByteArray.empty) else if inlineBody then (appendByteSlice out body, ByteArray.empty) else (out, body)
  else if headOnly || body.isEmpty then (formatRespHead status (some contentType) contentLen keepAlive etag? cc extraHeaders cookiesArr cookiesList, ByteArray.empty)
  else if body.size <= 4096 then (appendByteSlice (formatRespHead status (some contentType) contentLen keepAlive etag? cc extraHeaders cookiesArr cookiesList body.size) body, ByteArray.empty)
  else (formatRespHead status (some contentType) contentLen keepAlive etag? cc extraHeaders cookiesArr cookiesList, body)
def formatHttpParts (status : Nat) (contentType : String) (body : ByteArray) (headOnly keepAlive noStore : Bool)
    (etag? cacheControl? : Option String := none) (extraHeaders : List (String × String) := []) (cookiesArr : Array SetCookie := #[]) (cookiesList : List SetCookie := []) : ByteArray × ByteArray :=
  formatHttpPartsWithLen status contentType body body.size headOnly keepAlive noStore etag? cacheControl? extraHeaders cookiesArr cookiesList
def formatHttpResponse (status : Nat) (contentType : String) (body : ByteArray) (headOnly keepAlive noStore : Bool)
    (etag? cacheControl? : Option String := none) (extraHeaders : List (String × String) := []) (cookiesArr : Array SetCookie := #[]) (cookiesList : List SetCookie := []) : ByteArray :=
  joinRespParts (formatHttpPartsWithLen status contentType body body.size headOnly keepAlive noStore etag? cacheControl? extraHeaders cookiesArr cookiesList)
def formatTextParts (status : Nat) (msg : String) (isHead keepAlive : Bool) (extraHeaders : List (String × String) := []) : ByteArray × ByteArray :=
  formatHttpParts status "text/plain; charset=utf-8" msg.toUTF8 isHead keepAlive false (extraHeaders := extraHeaders)
def formatTextResponse (status : Nat) (msg : String) (isHead keepAlive : Bool) (extraHeaders : List (String × String) := []) : ByteArray :=
  joinRespParts (formatTextParts status msg isHead keepAlive extraHeaders)
def formatErrorResponse (status : Nat) (msg : String) : ByteArray := formatTextResponse status msg false false
def formatWsUpgradeResponse (acceptB64 : String) : ByteArray :=
  let pfx := "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: "
  pushStr (pushStr (pushStr (ByteArray.emptyWithCapacity (pfx.utf8ByteSize + acceptB64.utf8ByteSize + 4)) pfx) acceptB64) "\r\n\r\n"
def setCookieHeaders (cookies : List SetCookie) : List (String × String) := cookies.map fun c => ("Set-Cookie", c.render)

/-! ## Formally Verified CSRF & CSWSH Origin / Fetch-Metadata Policy -/

def isOriginMatchingHost (origin host : String) (requireHttps : Bool := false) : Bool :=
  let (h, o) := (trimWs host, trimWs origin)
  let s : Nat :=
    if h.isEmpty then 0
    else if startsWithCI o "https://" then 8
    else if (!requireHttps || isLoopbackHost h) && startsWithCI o "http://" then 7
    else 0
  if s == 0 then false else
    let e := rtrimPos (· == 47) o s o.utf8ByteSize (Nat.le_refl _)
    s < e && !hasByteInRange o s e 47 && eqCIRange o s e h 0 h.utf8ByteSize

private def originAllowMatchesLoop (allowed : String) (pos : Nat) (origin : String) (oLo oHi : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
      let n := allowed.utf8ByteSize
      if pos > n then false else
        let (segEnd, nextPos) := match findByteInRange allowed pos n 44 with | some c => (c, c + 1) | none => (n, n + 1)
        let (eLo, eHi) := trimWsRange allowed pos segEnd
        if eqCIRange allowed eLo eHi origin oLo oHi then true else originAllowMatchesLoop allowed nextPos origin oLo oHi fuel

def isOriginExplicitlyAllowed (allowed origin : String) (allowWildcard : Bool := true) : Bool :=
  let (aLo, aHi) := trimWsRange allowed 0 allowed.utf8ByteSize
  if aLo >= aHi then false else if aHi - aLo == 1 && eqBytesAt allowed aLo "*" then allowWildcard
  else let (oLo, oHi) := trimWsRange origin 0 origin.utf8ByteSize; oLo < oHi && originAllowMatchesLoop allowed aLo origin oLo oHi (aHi - aLo + 2)

def isStrictLoopbackOriginFast (orig : String) : Bool :=
  let (lo, hi) := trimWsRange orig 0 orig.utf8ByteSize
  if lo >= hi || hasCtlOrCrlf orig false then false
  else
    let authLo? :=
      if hi - lo > 7 && eqCIRange orig lo (lo + 7) "http://" 0 7 then some (lo + 7)
      else if hi - lo > 8 && eqCIRange orig lo (lo + 8) "https://" 0 8 then some (lo + 8)
      else none
    match authLo? with
    | none => false
    | some aLo =>
        let checkHost (h : String) : Bool :=
          let hLen := h.utf8ByteSize
          if hi - aLo == hLen then eqCIRange orig aLo hi h 0 hLen
          else if hi - aLo > hLen + 1 && eqCIRange orig aLo (aLo + hLen) h 0 hLen && eqBytesAt orig (aLo + hLen) ":" then
            let pLo := aLo + hLen + 1
            !eqBytesAt orig pLo "0" && (parseStrictU64Range orig pLo hi 65535).any (· > 0)
          else false
        checkHost "localhost" || checkHost "127.0.0.1" || checkHost "[::1]"

def checkOriginAndFetchSite (req : ParsedReqHead) (allowedOrigins? : Option String) (allowEmptyOrigin : Bool) (label : String)
    (requireHttps : Bool := false) (allowDevLoopback : Bool := false) : Except (Nat × String) Unit :=
  if req.dupOrigin || req.dupSfs then .error (400, "duplicate origin or fetch-metadata header")
  else if req.origin?.isSome || req.secFetchSite?.isSome then
    let allowWild := !req.hasCookie && req.auth?.isNone
    let allowed? := allowedOrigins?.bind fun s => let t := trimWs s; if t.isEmpty then none else some t
    let originTrim? := req.origin?.map trimWs
    let devLoopbackOk := allowDevLoopback && originTrim?.any isStrictLoopbackOriginFast
    let originExplicitOk := devLoopbackOk || match originTrim?, allowed? with | some ot, some allow => isOriginExplicitlyAllowed allow ot allowWild | _, _ => false
    let originFail := match originTrim? with
      | some ot =>
          !(allowEmptyOrigin && ot.isEmpty) && !(originExplicitOk || (allowed?.isNone && req.host?.any (isOriginMatchingHost ot · requireHttps)))
      | none => false
    if originFail then .error (403, s!"cross-origin {label} rejected")
    else match req.secFetchSite? with
      | some sfs => let s := trimWs sfs; if !eqCI s "same-origin" && !eqCI s "none" && !originExplicitOk then .error (403, s!"cross-site {label} rejected") else .ok ()
      | none => .ok ()
  else .ok ()

theorem isOriginMatchingHost_rejects_empty_host (origin host : String) (h : (trimWs host).isEmpty = true) :
    isOriginMatchingHost origin host = false := by simp [isOriginMatchingHost, h]

theorem isOriginMatchingHost_rejects_bad_scheme (origin host : String)
    (h1 : startsWithCI (trimWs origin) "http://" = false) (h2 : startsWithCI (trimWs origin) "https://" = false) :
    isOriginMatchingHost origin host = false := by
  unfold isOriginMatchingHost; dsimp only; split <;> simp [h1, h2]

theorem isOriginMatchingHost_prod_rejects_http :
    isOriginMatchingHost "http://app.example.com" "app.example.com" true = false ∧
    isOriginMatchingHost "https://app.example.com" "app.example.com" true = true := by decide

theorem checkOriginAndFetchSite_rejects_dup (req : ParsedReqHead) (allowed? : Option String) (allowEmpty : Bool) (label : String)
    (h : req.dupOrigin = true ∨ req.dupSfs = true) :
    checkOriginAndFetchSite req allowed? allowEmpty label = .error (400, "duplicate origin or fetch-metadata header") := by
  have hb : (req.dupOrigin || req.dupSfs) = true := by rcases h with h | h <;> simp [h]
  simp [checkOriginAndFetchSite, hb]

theorem checkOriginAndFetchSite_rejects_cross_origin (req : ParsedReqHead) (orig label : String)
    (hdupO : req.dupOrigin = false) (hdupS : req.dupSfs = false) (horig : req.origin? = some orig)
    (hmatch : req.host?.any (isOriginMatchingHost (trimWs orig) ·) = false) :
    checkOriginAndFetchSite req none false label = .error (403, s!"cross-origin {label} rejected") := by
  simp [checkOriginAndFetchSite, hdupO, hdupS, horig, hmatch]

theorem checkOriginAndFetchSite_rejects_cross_site (req : ParsedReqHead) (sfs label : String)
    (hdupO : req.dupOrigin = false) (hdupS : req.dupSfs = false) (horig : req.origin? = none)
    (hsfs : req.secFetchSite? = some sfs) (h1 : eqCI (trimWs sfs) "same-origin" = false) (h2 : eqCI (trimWs sfs) "none" = false) :
    checkOriginAndFetchSite req none false label = .error (403, s!"cross-site {label} rejected") := by
  simp [checkOriginAndFetchSite, hdupO, hdupS, horig, hsfs, h1, h2]

private theorem trimWs_star : trimWs "*" = "*" := by decide
private theorem isOriginExplicitlyAllowed_star_false (orig : String) : isOriginExplicitlyAllowed "*" orig false = false := by
  have h1 : trimWsRange "*" 0 "*".utf8ByteSize = (0, 1) := by decide
  have h2 : eqBytesAt "*" 0 "*" = true := by decide
  unfold isOriginExplicitlyAllowed; rw [h1]; simp [h2]

theorem checkOriginAndFetchSite_rejects_wildcard_with_cookie (req : ParsedReqHead) (orig label : String)
    (hdupO : req.dupOrigin = false) (hdupS : req.dupSfs = false) (hck : req.hasCookie = true) (horig : req.origin? = some orig) :
    checkOriginAndFetchSite req (some "*") false label = .error (403, s!"cross-origin {label} rejected") := by
  simp [checkOriginAndFetchSite, hdupO, hdupS, hck, horig, trimWs_star, isOriginExplicitlyAllowed_star_false]

/-! ## Formally Verified CORS Preflight & Response Policy -/

def corsOriginForRequest (req : ParsedReqHead) (allowedOrigins? : Option String) (allowDevLoopback : Bool := false) : Option (String × Bool) :=
  if req.dupOrigin then none
  else match req.origin? with
    | none => none
    | some rawOrig =>
        let orig := trimWs rawOrig
        if orig.isEmpty || orig == "*" || hasCtlOrCrlf orig false then none
        else if allowDevLoopback && isStrictLoopbackOriginFast orig then some (orig, true)
        else match allowedOrigins? with
          | none => none
          | some rawAllow =>
              let allow := trimWs rawAllow
              if allow.isEmpty then none
              else if allow == "*" then
                if !req.hasCookie && req.auth?.isNone then some ("*", false) else none
              else if isOriginExplicitlyAllowed allow orig false then some (orig, true)
              else none

def corsResponseHeaders (req : ParsedReqHead) (allowedOrigins? : Option String) (allowDevLoopback : Bool := false) : List (String × String) :=
  match corsOriginForRequest req allowedOrigins? allowDevLoopback with
  | none => []
  | some (orig, creds) =>
      if creds then [("Access-Control-Allow-Origin", orig), ("Access-Control-Allow-Credentials", "true"), ("Vary", "Origin")]
      else [("Access-Control-Allow-Origin", orig)]

def applyCorsHeaders (base cors : List (String × String)) : List (String × String) :=
  if cors.isEmpty then base
  else
    let init := if base.any (fun (k, _) => eqCI k "cross-origin-resource-policy") then base
      else mergeVaryHeader (base ++ [("Cross-Origin-Resource-Policy", "cross-origin")]) "Origin"
    cors.foldl (init := init) fun acc (k, v) => if eqCI k "vary" then mergeVaryHeader acc v else acc ++ [(k, v)]

private def validHeaderTokenListLoop (s : String) (pos : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
      let n := s.utf8ByteSize
      if pos >= n then true
      else
        let segEnd := (findByteInRange s pos n 44).getD n
        let (tLo, tHi) := trimWsRange s pos segEnd
        if tLo >= tHi then false
        else if !allBytesInRange isTokenByte s tLo tHi then false
        else if segEnd >= n then true
        else validHeaderTokenListLoop s (segEnd + 1) fuel

private def safeCorsAllowHeaders (req : ParsedReqHead) : String :=
  let base := "Content-Type, Authorization, Accept, X-Requested-With"
  match req.headers.find? (fun (k, _) => eqCI k "access-control-request-headers") with
  | none => base
  | some (_, v) =>
      let tv := trimWs v
      if !tv.isEmpty && tv.utf8ByteSize ≤ 512 && !hasCtlOrCrlf tv false && validHeaderTokenListLoop tv 0 (tv.utf8ByteSize + 2) then
        base ++ ", " ++ tv
      else base

def handleCorsPreflight (req : ParsedReqHead) (allowedOrigins? : Option String) (extraSecHdrs : List (String × String) := [])
    (allowDevLoopback : Bool := false) : Option (ByteArray × ByteArray) :=
  if req.method != "OPTIONS" || req.origin?.isNone then none
  else match corsOriginForRequest req allowedOrigins? allowDevLoopback with
    | some (orig, creds) =>
        let hdrs := extraSecHdrs ++ [("Access-Control-Allow-Origin", orig)] ++
          (if creds then [("Access-Control-Allow-Credentials", "true")] else []) ++
          [("Access-Control-Allow-Methods", "GET, POST, PUT, PATCH, DELETE, OPTIONS"),
           ("Access-Control-Allow-Headers", safeCorsAllowHeaders req),
           ("Access-Control-Max-Age", "600"),
           ("Vary", "Origin, Access-Control-Request-Method, Access-Control-Request-Headers")]
        some (formatNoContentResponse req.keepAlive none hdrs, ByteArray.empty)
    | none => some (formatTextParts 403 "cross-origin preflight rejected" false req.keepAlive extraSecHdrs)

theorem corsOriginForRequest_none_without_allowlist (req : ParsedReqHead) :
    corsOriginForRequest req none false = none := by
  unfold corsOriginForRequest; split
  · rfl
  · cases req.origin?
    · rfl
    · dsimp only; split <;> rfl

theorem corsOriginForRequest_never_wildcard_with_credentials (req : ParsedReqHead) (allowed? : Option String) (devLb : Bool) :
    corsOriginForRequest req allowed? devLb ≠ some ("*", true) := by
  unfold corsOriginForRequest
  split; · decide
  cases req.origin?
  · dsimp only; decide
  · rename_i rawOrig; dsimp only
    by_cases hbad : ((trimWs rawOrig).isEmpty || (trimWs rawOrig == "*") || hasCtlOrCrlf (trimWs rawOrig) false) = true
    · rw [ite_eq_left hbad]; decide
    · rw [ite_eq_right hbad]
      have hne : trimWs rawOrig ≠ "*" := fun heq => hbad (by simp [heq])
      by_cases hlb : (devLb && isStrictLoopbackOriginFast (trimWs rawOrig)) = true
      · rw [ite_eq_left hlb]; intro heq; injection heq with hp; exact hne (congrArg Prod.fst hp)
      · rw [ite_eq_right hlb]
        cases allowed?
        · dsimp only; decide
        · rename_i rawAllow; dsimp only
          split; · decide
          · split
            · split <;> decide
            · split
              · intro heq; injection heq with hp; exact hne (congrArg Prod.fst hp)
              · decide

theorem corsOriginForRequest_rejects_wildcard_with_cookie (req : ParsedReqHead) (hck : req.hasCookie = true) :
    corsOriginForRequest req (some "*") false = none := by
  unfold corsOriginForRequest
  split; · rfl
  cases req.origin?
  · rfl
  · rename_i rawOrig; dsimp only
    split; · rfl
    · simp [trimWs_star, hck]

theorem corsOriginForRequest_rejects_crlf (req : ParsedReqHead) (allowed? : Option String) (devLb : Bool) (orig : String)
    (horig : req.origin? = some orig) (hcrlf : hasCtlOrCrlf (trimWs orig) false = true) :
    corsOriginForRequest req allowed? devLb = none := by
  unfold corsOriginForRequest
  split; · rfl
  rw [horig]; simp [hcrlf]

theorem isStrictLoopbackOriginFast_spec :
    isStrictLoopbackOriginFast "http://localhost:5173" = true ∧
    isStrictLoopbackOriginFast "http://127.0.0.1:3000" = true ∧
    isStrictLoopbackOriginFast "http://[::1]:5173" = true ∧
    isStrictLoopbackOriginFast "https://evil.example.com" = false ∧
    isStrictLoopbackOriginFast "http://localhost.evil.com:5173" = false ∧
    isStrictLoopbackOriginFast "http://localhost:5173/path" = false := by decide

structure StaticTarget where (relPath mime : String) (isHead noStore isBuildId : Bool) (isHashed : Bool := false) deriving BEq

private def rfindByteGo (s : String) (target : UInt8) (lo : Nat) : Nat → Option Nat
  | 0 => none | j + 1 => if j < lo then none else if h : j < s.utf8ByteSize then if s.getUTF8Byte ⟨j⟩ h == target then some j else rfindByteGo s target lo j else rfindByteGo s target lo j
private def rfindByteInRange (s : String) (lo hi : Nat) (target : UInt8) : Option Nat := rfindByteGo s target lo (min hi s.utf8ByteSize)

private def mimeTable3 : Array (String × String) := #[
  ("mjs", "text/javascript; charset=utf-8"), ("css", "text/css; charset=utf-8"), ("map", "application/json; charset=utf-8"),
  ("svg", "image/svg+xml"), ("png", "image/png"), ("jpg", "image/jpeg"), ("ico", "image/x-icon"),
  ("txt", "text/plain; charset=utf-8"), ("xml", "application/xml; charset=utf-8"), ("pdf", "application/pdf"),
  ("gif", "image/gif"), ("ttf", "font/ttf"), ("otf", "font/otf"), ("mp4", "video/mp4"), ("mp3", "audio/mpeg"), ("ogg", "audio/ogg")]
private def mimeTable4 : Array (String × String) := #[
  ("html", "text/html; charset=utf-8"), ("json", "application/json; charset=utf-8"), ("wasm", "application/wasm"),
  ("webp", "image/webp"), ("avif", "image/avif"), ("jpeg", "image/jpeg"), ("woff", "font/woff"), ("webm", "video/webm")]

private def findMimeIn (tbl : Array (String × String)) (path : String) (eLo hiCap i : Nat) : Option String :=
  if h : i < tbl.size then
    let (k, v) := tbl[i]
    if eqCIRange path eLo hiCap k 0 k.utf8ByteSize then some v else findMimeIn tbl path eLo hiCap (i + 1)
  else none
termination_by tbl.size - i

private def guessMimeTypeRange (path : String) (lo hi : Nat) : Option String :=
  let hiCap := min hi path.utf8ByteSize
  let segLo := match rfindByteInRange path lo hiCap 47 with | some sl => sl + 1 | none => lo
  match rfindByteInRange path segLo hiCap 46 with
  | none => none
  | some dotPos =>
      let eLo := dotPos + 1
      match hiCap - eLo with
      | 2 => if eqCIRange path eLo hiCap "js" 0 2 then some "text/javascript; charset=utf-8" else none
      | 3 => findMimeIn mimeTable3 path eLo hiCap 0 | 4 => findMimeIn mimeTable4 path eLo hiCap 0
      | 5 => if eqCIRange path eLo hiCap "woff2" 0 5 then some "font/woff2" else none
      | 11 => if eqCIRange path eLo hiCap "webmanifest" 0 11 then some "application/manifest+json; charset=utf-8" else none
      | _ => none

private def isBlockedStaticNameRange (pathOnly : String) (lo hi : Nat) : Bool :=
  let hiCap := min hi pathOnly.utf8ByteSize; let segLo := match rfindByteInRange pathOnly lo hiCap 47 with | some sl => sl + 1 | none => lo
  let bLen := hiCap - segLo
  (bLen == 15 && eqCIRange pathOnly segLo hiCap "qed_deploy.json" 0 15) || (bLen == 17 && eqCIRange pathOnly segLo hiCap "qed_manifest.json" 0 17)

def isContentHashedAssetRange (s : String) (lo hi : Nat) : Bool :=
  let hiCap := min hi s.utf8ByteSize
  let segLo := match rfindByteInRange s lo hiCap 47 with | some sl => sl + 1 | none => lo
  match rfindByteInRange s segLo hiCap 46 with
  | none => false
  | some dot2 => match rfindByteInRange s segLo dot2 46 with
      | none => false
      | some dot1 =>
          let (extLo, extLen, hashLo, hashLen) := (dot2 + 1, hiCap - (dot2 + 1), dot1 + 1, dot2 - (dot1 + 1))
          dot1 > segLo && !eqBytesAt s (dot1 - 1) "." &&
          ((extLen == 3 && (eqCIRange s extLo hiCap "mjs" 0 3 || eqCIRange s extLo hiCap "css" 0 3)) || (extLen == 2 && eqCIRange s extLo hiCap "js" 0 2)) &&
          hashLen >= 8 && hashLen <= 16 && allBytesInRange (fun b => (b >= 48 && b <= 57) || (b >= 97 && b <= 102)) s hashLo dot2
def isContentHashedAsset (relPath : String) : Bool := isContentHashedAssetRange relPath 0 relPath.utf8ByteSize

private def hasBadStaticPathBytes (pathOnly : String) : Bool :=
  let rec go (i : Nat) (prev : UInt8) : Bool :=
    if h : i < pathOnly.utf8ByteSize then
      let b := pathOnly.getUTF8Byte ⟨i⟩ h
      if b == 92 || b == 0 || (b == 46 && prev == 46) || (b == 47 && prev == 47) then true
      else if b == 46 && prev == 47 then
        if h2 : i + 1 < pathOnly.utf8ByteSize then let bNext := pathOnly.getUTF8Byte ⟨i + 1⟩ h2; if bNext == 47 || bNext == 46 then true else go (i + 1) b else true
      else go (i + 1) b
    else prev == 47
  termination_by pathOnly.utf8ByteSize - i; go 1 47

def classifyStaticPathWith (method pathOnly : String) (devMode : Bool) : Option StaticTarget :=
  let isHead := method == "HEAD"; let n := pathOnly.utf8ByteSize
  if (method != "GET" && !isHead) || n <= 1 || n >= 2048 then none
  else if (findByte pathOnly 0 46).isNone && !(devMode && (pathOnly == "/__build_id" || pathOnly == "/__dev_status")) then none
  else if !pathOnly.startsWith "/" || pathOnly.startsWith "/_qed/" || hasBadStaticPathBytes pathOnly || isBlockedStaticNameRange pathOnly 0 n then none
  else
    let relPath := String.Pos.Raw.extract pathOnly ⟨1⟩ ⟨n⟩
    if devMode && pathOnly == "/__build_id" then some { relPath, mime := "text/plain; charset=utf-8", isHead, noStore := true, isBuildId := true, isHashed := false }
    else if devMode && pathOnly == "/__dev_status" then some { relPath, mime := "application/json; charset=utf-8", isHead, noStore := true, isBuildId := true, isHashed := false }
    else match guessMimeTypeRange pathOnly 0 n with
      | some mime => some { relPath, mime, isHead, noStore := devMode, isBuildId := false, isHashed := isContentHashedAssetRange pathOnly 1 n }
      | none => none

def classifyStaticPath (method target : String) (devMode : Bool) : Option StaticTarget :=
  let pathOnly := (target.splitOn "?").headD target
  if (pathOnly.splitOn "..").length > 1 then none else classifyStaticPathWith method pathOnly devMode

theorem isContentHashedAsset_hashed : isContentHashedAsset "app.0123456789ab.mjs" = true := by decide
theorem isContentHashedAsset_plain  : isContentHashedAsset "app.mjs" = false := by decide
theorem classifyStaticPath_rejects_dotdot (method target : String) (devMode : Bool) (h : (((target.splitOn "?").headD target).splitOn "..").length > 1) : classifyStaticPath method target devMode = none := by
  simp only [classifyStaticPath, h, ↓reduceIte]

private def rotl32 (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))
private def sha1Expand (padded : ByteArray) (off : Nat) (w : Array UInt32) (i : Nat) : Nat → Array UInt32
  | 0 => w
  | k + 1 =>
      let word := if i < 16 then UInt32.ofNat ((readU32BE padded (off + i * 4)).getD 0)
        else let g idx := w.getD idx 0; rotl32 (g (i - 3) ^^^ g (i - 8) ^^^ g (i - 14) ^^^ g (i - 16)) 1
      sha1Expand padded off (w.push word) (i + 1) k
private def sha1Rounds (w : Array UInt32) (i : Nat) (a b c d e : UInt32) : Nat → UInt32 × UInt32 × UInt32 × UInt32 × UInt32
  | 0 => (a, b, c, d, e)
  | k + 1 =>
      let (f, kc) : UInt32 × UInt32 := if i < 20 then ((b &&& c) ||| ((~~~b) &&& d), 0x5A827999) else if i < 40 then (b ^^^ c ^^^ d, 0x6ED9EBA1)
        else if i < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDC) else (b ^^^ c ^^^ d, 0xCA62C1D6)
      sha1Rounds w (i + 1) (rotl32 a 5 + f + e + kc + w.getD i 0) a (rotl32 b 30) c d k
private def sha1Blocks (padded : ByteArray) (off : Nat) (h0 h1 h2 h3 h4 : UInt32) : Nat → UInt32 × UInt32 × UInt32 × UInt32 × UInt32
  | 0 => (h0, h1, h2, h3, h4)
  | k + 1 =>
      let (a, b, c, d, e) := sha1Rounds (sha1Expand padded off (Array.mkEmpty 80) 0 80) 0 h0 h1 h2 h3 h4 80
      sha1Blocks padded (off + 64) (h0 + a) (h1 + b) (h2 + c) (h3 + d) (h4 + e) k
def sha1 (msg : ByteArray) : ByteArray :=
  let padded := merklePad64 msg
  let (h0, h1, h2, h3, h4) := sha1Blocks padded 0 0x67452301 0xEFCDAB89 0x98BADCFE 0x10325476 0xC3D2E1F0 (padded.size / 64)
  pushU32BE (pushU32BE (pushU32BE (pushU32BE (pushU32BE ByteArray.empty h0.toNat) h1.toNat) h2.toNat) h3.toNat) h4.toNat
def wsComputeAccept (secKey : String) : Option String :=
  let k := trimOws secKey
  if k.isEmpty || k.utf8ByteSize > 64 || hasCtlOrCrlf k false || k.contains ' ' then none else some (base64Encode (sha1 (k ++ "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").toUTF8))
theorem sha1_size (msg : ByteArray) : (sha1 msg).size = 20 := by unfold sha1; simp only [pushU32BE, pushU16BE, ByteArray.size_push]; rfl
theorem base64Encode_rfc6455_accept : base64Encode (ByteArray.mk #[0xb3,0x7a,0x4f,0x2c,0xc0,0x62,0x4f,0x16,0x90,0xf6,0x46,0x06,0xcf,0x38,0x59,0x45,0xb2,0xbe,0xc4,0xea]) = "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=" := rfl

inductive WsFrameStep where | needMore | frame (fin : Bool) (opcode : UInt8) (payload : ByteArray) (consumed : Nat) | protocolErr (closeCode : UInt16)
private def unmaskPayload (buf : ByteArray) (dataOff plen : Nat) (hbound : dataOff + plen ≤ buf.size) (m0 m1 m2 m3 : UInt8) : ByteArray :=
  if plen == 0 then ByteArray.empty else
    let rec go (idx : Nat) (a b c d : UInt8) (out : ByteArray) : ByteArray := if _ : idx < dataOff + plen then go (idx + 1) b c d a (out.push ((buf[idx]'(by omega)) ^^^ a)) else out
    termination_by dataOff + plen - idx; go dataOff m0 m1 m2 m3 (ByteArray.emptyWithCapacity plen)
def decodeWsFrame (buf : ByteArray) (offset : Nat) (maxMsgBytes : Nat := maxWsMsgBytes) : WsFrameStep :=
  if h2 : offset + 2 ≤ buf.size then
    let (b0, b1) := (buf[offset]'(by omega), buf[offset + 1]'(by omega)); let (fin, opcode) := ((b0 &&& 0x80) != 0, b0 &&& 0x0F)
    if ((b0 >>> 4) &&& 0x07) != 0 || (b1 &&& 0x80) == 0 then .protocolErr 1002
    else
      let len7 := (b1 &&& 0x7F).toNat
      let hdr? : Option (Except UInt16 (Nat × Nat)) :=
        if len7 < 126 then some (.ok (2, len7))
        else if len7 == 126 then (readU16BE buf (offset + 2)).map fun p => .ok (4, p)
        else match readU32BE buf (offset + 2), readU32BE buf (offset + 6) with
          | some hi, some lo => if (hi &&& 0x80000000) != 0 then some (.error 1002) else some (.ok (10, (hi <<< 32) ||| lo)) | _, _ => none
      match hdr? with
      | none => .needMore | some (.error code) => .protocolErr code
      | some (.ok (hdrLen, plen)) =>
          if opcode >= 0x08 && (plen > 125 || !fin) then .protocolErr 1002 else if plen > maxMsgBytes then .protocolErr 1009
          else if htot : offset + (hdrLen + 4 + plen) ≤ buf.size then
            let m := offset + hdrLen
            .frame fin opcode (unmaskPayload buf (m + 4) plen (by omega) (buf[m]'(by omega)) (buf[m + 1]'(by omega)) (buf[m + 2]'(by omega)) (buf[m + 3]'(by omega))) (hdrLen + 4 + plen)
          else .needMore
  else .needMore
def encodeWsFrame (opcode : UInt8) (payload : ByteArray) : ByteArray :=
  let (b0, n) : UInt8 × Nat := (0x80 ||| (opcode &&& 0x0F), payload.size)
  let mk (hdr : Nat) (b1 : UInt8) := ((ByteArray.emptyWithCapacity (hdr + n)).push b0).push b1
  let out := if n < 126 then mk 2 (UInt8.ofNat n) else if n ≤ 65535 then pushU16BE (mk 4 126) n else pushU32BE (pushU32BE (mk 10 127) (n >>> 32)) n
  if n == 0 then out else appendByteSlice out payload
def encodeWsCloseFrame (code : UInt16) : ByteArray := encodeWsFrame 0x08 (pushU16BE ByteArray.empty code.toNat)
theorem decodeWsFrame_rejects_unmasked (b0 b1 : UInt8) (rest : Array UInt8) (hunmasked : (b1 &&& 0x80) = 0) :
    decodeWsFrame (ByteArray.mk (#[b0, b1] ++ rest)) 0 = .protocolErr 1002 := by simp only [decodeWsFrame, ByteArray.getElem_eq_getElem_data]; simp [ByteArray.size, -ByteArray.size_data, hunmasked]
theorem decodeWsFrame_rejects_rsv (b0 b1 : UInt8) (rest : Array UInt8) (hrsv : ((b0 >>> 4) &&& 0x07) ≠ 0) :
    decodeWsFrame (ByteArray.mk (#[b0, b1] ++ rest)) 0 = .protocolErr 1002 := by simp only [decodeWsFrame, ByteArray.getElem_eq_getElem_data]; simp [ByteArray.size, -ByteArray.size_data, hrsv]
end Qed.Server.Http

end
