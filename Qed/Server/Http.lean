import Qed.Server.Net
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
private structure HdrFoldState extends ReqHdrMeta where (contentLen? : Option Nat) (hostCount : Nat)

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
        | some eqPos => if (findByteInRange s (eqPos + 1) pEnd 61).isSome then false else
            let (kLo, kHi) := trimWsRange s pos eqPos
            if eqCIRange s kLo kHi "q" 0 1 then
              let (qLo, qHi) := trimWsRange s (eqPos + 1) pEnd
              eqBytesRange s qLo qHi "0" 0 1 || eqBytesRange s qLo qHi "0.0" 0 3 || eqBytesRange s qLo qHi "0.00" 0 4 || eqBytesRange s qLo qHi "0.000" 0 5
            else false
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
    if v.isEmpty || hasCtlOrCrlf v false then .error (400, "invalid Host header")
    else if st.hostCount >= 1 then .error (400, "duplicate Host header")
    else .ok { st with hostCount := st.hostCount + 1, host? := some v, headers := st.headers.push (k, v) }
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

private theorem parseHdrScan_rejects_nul (s : String) (pos : Nat) (st : HdrFoldState)
    (k : Nat) (hle : pos ≤ k) (hk : k < s.utf8ByteSize) (hz : s.getUTF8Byte ⟨k⟩ hk = 0) : ∃ e, parseHdrScan s pos st = .error e := by
  unfold parseHdrScan; have hpos : pos < s.utf8ByteSize := Nat.lt_of_le_of_lt hle hk; simp only [hpos, ↓reduceDIte]
  have hnul := scanCrlfLineEnd_nul s pos k hle hk hz
  cases hsc : scanCrlfLineEnd s pos with
  | error e => exact ⟨(400, e), rfl⟩
  | ok p =>
      rcases p with ⟨lineHi, nextPos⟩; simp only [hsc] at hnul ⊢
      cases parseOneHeaderRange s pos lineHi st with
      | error e => exact ⟨e, rfl⟩
      | ok st' => have _ : pos < nextPos := ((scanCrlfLineEnd_bounds s pos lineHi nextPos hsc).2.2 hpos).2; exact parseHdrScan_rejects_nul s nextPos st' k hnul hk hz
termination_by s.utf8ByteSize - pos

theorem parseRequestHead_rejects_nul (headBytes : ByteArray) (hnul : byteArrayContains headBytes 0 = true) : ∃ e, parseRequestHead headBytes = .error e := by
  unfold parseRequestHead; by_cases hsz : headBytes.size > maxReqHdrBytes
  · exact ⟨(431, "request headers too large"), by simp [hsz]⟩
  · simp only [hsz, ↓reduceIte]
    cases hf : String.fromUTF8? headBytes with
    | none => exact ⟨_, rfl⟩
    | some s =>
        have hba : s.toByteArray = headBytes := by unfold String.fromUTF8? at hf; split at hf <;> cases hf; rfl
        rcases byteArrayContains_go_eq headBytes 0 0 hnul with ⟨k, _, hk, hz⟩
        have hk' : k < s.utf8ByteSize := by rw [← String.size_toByteArray, hba]; exact hk
        have hz' : s.getUTF8Byte ⟨k⟩ hk' = 0 := by change s.toByteArray[k] = 0; subst hba; exact hz
        have hne : (s.utf8ByteSize == 0) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hnul0 := scanCrlfLineEnd_nul s 0 k (Nat.zero_le _) hk' hz'
        cases hsc : scanCrlfLineEnd s 0 with
        | error e => exact ⟨(400, e), rfl⟩
        | ok p =>
            rcases p with ⟨lineHi, nextPos⟩; simp only [hsc] at hnul0 ⊢
            cases parseReqLineRange s lineHi with
            | error e => exact ⟨e, rfl⟩
            | ok r =>
                rcases r with ⟨method, target, pathOnly, query, isHttp11⟩
                rcases parseHdrScan_rejects_nul s nextPos { keepAlive := isHttp11, contentLen? := none, hostCount := 0, headers := Array.mkEmpty 12 } k hnul0 hk' hz' with ⟨e, herr⟩
                exact ⟨e, by dsimp only; rw [herr]⟩

theorem parseOneHeaderLine_rejects_bad_name (line k v : String) (st : HdrFoldState) (hkv : splitHeaderKv line = some (k, v)) (hbad : isValidHttpToken k = false) :
    parseOneHeaderLine line st = .error (400, "invalid header name") := by simp [parseOneHeaderLine, parseHeaderKv, hkv, hbad]

private theorem parseHeaderKv_ok_spec (k v : String) (st st' : HdrFoldState) (hok : parseHeaderKv k v st = .ok st') :
    ((∀ cl, st.contentLen? = some cl → cl ≤ maxReqBodyBytes) → ∀ cl, st'.contentLen? = some cl → cl ≤ maxReqBodyBytes) ∧
    (st'.hostCount = st.hostCount ∨ (st'.hostCount = st.hostCount + 1 ∧ ∃ k' v', (k', v') ∈ st'.headers.toList ∧ k'.toLower == "host")) ∧
    (∀ p ∈ st.headers.toList, p ∈ st'.headers.toList) := by
  revert hok; fun_cases parseHeaderKv k v st <;> (intro hok; cases hok)
  · rename_i hhost _ _; exact ⟨id, Or.inr ⟨rfl, k, v, by simp [Array.toList_push], isHostHeader_imp_toLower k hhost⟩, fun p hp => by simp [Array.toList_push, hp]⟩
  · exact ⟨fun _ _ hc => by cases hc; omega, Or.inl rfl, fun p hp => by simp [Array.toList_push, hp]⟩
  · have hinv := parseOtherHeader_invariants k v st; exact ⟨fun h => hinv.1 ▸ h, Or.inl hinv.2.1, fun p hp => by rw [hinv.2.2]; simp [Array.toList_push, hp]⟩

private theorem parseOneHeaderRange_ok_spec (s : String) (lo hi : Nat) (st st' : HdrFoldState) (hok : parseOneHeaderRange s lo hi st = .ok st') :
    ((∀ cl, st.contentLen? = some cl → cl ≤ maxReqBodyBytes) → ∀ cl, st'.contentLen? = some cl → cl ≤ maxReqBodyBytes) ∧
    (st'.hostCount = st.hostCount ∨ (st'.hostCount = st.hostCount + 1 ∧ ∃ k' v', (k', v') ∈ st'.headers.toList ∧ k'.toLower == "host")) ∧
    (∀ p ∈ st.headers.toList, p ∈ st'.headers.toList) := by
  unfold parseOneHeaderRange at hok; cases hfb : findByteInRange s lo hi 58 with
  | none => simp [hfb] at hok | some cIdx => simp only [hfb] at hok; exact parseHeaderKv_ok_spec _ _ st st' hok

private theorem parseHdrScan_inv (P : HdrFoldState → Prop) (hstep : ∀ s lo hi st st', P st → parseOneHeaderRange s lo hi st = .ok st' → P st')
    (s : String) (pos : Nat) (st st' : HdrFoldState) (hinit : P st) (hok : parseHdrScan s pos st = .ok st') : P st' := by
  fun_induction parseHdrScan s pos st with
  | case1 | case2 => cases hok
  | case3 pos st hpos lineHi nextPos hsc _ stMid h1 ih => exact ih (hstep s pos lineHi st stMid hinit h1) hok
  | case4 => cases hok; exact hinit

private theorem parseRequestHead_ok_elim (headBytes : ByteArray) (req : ParsedReqHead) (hok : parseRequestHead headBytes = .ok req) :
    ∃ (s : String) (pos : Nat) (st : HdrFoldState),
      parseHdrScan s pos { keepAlive := req.isHttp11, contentLen? := none, hostCount := 0, headers := Array.mkEmpty 12 } = .ok st ∧
      (req.isHttp11 = true → st.hostCount = 1) ∧ req.contentLen = st.contentLen?.getD 0 ∧ req.headers = st.headers := by
  revert hok; fun_cases parseRequestHead headBytes <;> (intro hok; cases hok)
  rename_i hmiss; refine ⟨_, _, _, ‹_›, ?_, rfl, rfl⟩; intro h11; simp at hmiss; exact hmiss h11

theorem parseRequestHead_http11_has_host (headBytes : ByteArray) (req : ParsedReqHead) (hok : parseRequestHead headBytes = .ok req) (h11 : req.isHttp11 = true) :
    ∃ k v, (k, v) ∈ req.headers.toList ∧ k.toLower == "host" := by
  rcases parseRequestHead_ok_elim headBytes req hok with ⟨s, pos, st, hfold, hhost, _, hhdrs⟩; rw [hhdrs]
  refine parseHdrScan_inv (fun x => x.hostCount > 0 → ∃ k v, (k, v) ∈ x.headers.toList ∧ k.toLower == "host")
    (fun s lo hi x x' hinv hstep hpos => ?_) s pos _ st (by intro h; simp at h) hfold (by have := hhost h11; omega)
  have ⟨_, hhc, hmono⟩ := parseOneHeaderRange_ok_spec s lo hi x x' hstep
  rcases hhc with heq | ⟨_, k, v, hmem, hk⟩
  · rw [heq] at hpos; rcases hinv hpos with ⟨k, v, hmem, hk⟩; exact ⟨k, v, hmono _ hmem, hk⟩
  · exact ⟨k, v, hmem, hk⟩

theorem parseRequestHead_contentLen_le (headBytes : ByteArray) (req : ParsedReqHead) (hok : parseRequestHead headBytes = .ok req) : req.contentLen ≤ maxReqBodyBytes := by
  rcases parseRequestHead_ok_elim headBytes req hok with ⟨s, pos, st, hfold, _, hcl, _⟩; rw [hcl]
  have hb := parseHdrScan_inv (fun x => ∀ cl, x.contentLen? = some cl → cl ≤ maxReqBodyBytes)
    (fun s lo hi x x' hinv hstep => (parseOneHeaderRange_ok_spec s lo hi x x' hstep).1 hinv) s pos _ st (by intro _ h; cases h) hfold
  cases hc : st.contentLen? with | none => simp [maxReqBodyBytes] | some cl => simpa [hc] using hb cl hc

def statusReason : Nat → String
  | 200 => "OK" | 201 => "Created" | 204 => "No Content" | 301 => "Moved Permanently" | 302 => "Found" | 304 => "Not Modified"
  | 400 => "Bad Request" | 401 => "Unauthorized" | 403 => "Forbidden" | 404 => "Not Found" | 405 => "Method Not Allowed"
  | 413 => "Payload Too Large" | 415 => "Unsupported Media Type" | 429 => "Too Many Requests" | 431 => "Request Header Fields Too Large"
  | 500 => "Internal Server Error" | 501 => "Not Implemented" | 503 => "Service Unavailable" | _ => "OK"
def safeContentType (ct : String) : String := if hasCtlOrCrlf ct false then "application/octet-stream" else ct
theorem safeContentType_no_crlf (ct : String) : hasCtlOrCrlf (safeContentType ct) false = false := by
  unfold safeContentType; split
  · decide
  · rename_i h; simpa using h
def isCompressibleMime (mime : String) : Bool :=
  startsWithCI mime "text/" || startsWithCI mime "application/javascript" || startsWithCI mime "application/json" ||
  startsWithCI mime "application/manifest+json" || startsWithCI mime "application/xml" || startsWithCI mime "image/svg+xml"

private def cookieCap (c : SetCookie) : Nat := c.name.utf8ByteSize + c.value.utf8ByteSize + c.path.utf8ByteSize + 80
private def pushSetCookieLine (dst : ByteArray) (c : SetCookie) : ByteArray :=
  let out := pushStr (pushStr (pushStr dst "Set-Cookie: ") (sanitizeCookieName c.name) |>.push 61) (sanitizeCookieVal c.value)
  let isDefPath := c.path.isEmpty || c.path == "/"
  if isDefPath && c.domain?.isNone && c.maxAge?.isNone && !c.secure && c.httpOnly && c.sameSite == .lax then pushStr out "; Path=/; HttpOnly; SameSite=Lax\r\n"
  else
    let out := pushStr out "; Path=" |> fun d => if isDefPath then d.push 47 else pushStr d (sanitizeCookieVal c.path)
    let out := match c.domain? with | some d => let sd := sanitizeCookieVal d; if sd.isEmpty then out else pushStr (pushStr out "; Domain=") sd | none => out
    let out := match c.maxAge? with | some n => pushNatAscii (pushStr out "; Max-Age=") n | none => out
    let out := if c.secure then pushStr out "; Secure" else out
    let out := if c.httpOnly then pushStr out "; HttpOnly" else out
    pushStr out (match c.sameSite with | .lax => "; SameSite=Lax\r\n" | .strict => "; SameSite=Strict\r\n" | .none => "; SameSite=None\r\n")

@[inline] private def pushStatusLine (dst : ByteArray) (status : Nat) : ByteArray :=
  match status with
  | 200 => pushStr dst "HTTP/1.1 200 OK\r\n" | 201 => pushStr dst "HTTP/1.1 201 Created\r\n" | 204 => pushStr dst "HTTP/1.1 204 No Content\r\n"
  | 301 => pushStr dst "HTTP/1.1 301 Moved Permanently\r\n" | 302 => pushStr dst "HTTP/1.1 302 Found\r\n" | 304 => pushStr dst "HTTP/1.1 304 Not Modified\r\n"
  | 400 => pushStr dst "HTTP/1.1 400 Bad Request\r\n" | 401 => pushStr dst "HTTP/1.1 401 Unauthorized\r\n" | 403 => pushStr dst "HTTP/1.1 403 Forbidden\r\n"
  | 404 => pushStr dst "HTTP/1.1 404 Not Found\r\n" | 405 => pushStr dst "HTTP/1.1 405 Method Not Allowed\r\n" | 413 => pushStr dst "HTTP/1.1 413 Payload Too Large\r\n"
  | 415 => pushStr dst "HTTP/1.1 415 Unsupported Media Type\r\n" | 429 => pushStr dst "HTTP/1.1 429 Too Many Requests\r\n" | 431 => pushStr dst "HTTP/1.1 431 Request Header Fields Too Large\r\n"
  | 500 => pushStr dst "HTTP/1.1 500 Internal Server Error\r\n" | 501 => pushStr dst "HTTP/1.1 501 Not Implemented\r\n" | 503 => pushStr dst "HTTP/1.1 503 Service Unavailable\r\n"
  | _   => let code := if status >= 100 && status <= 599 then status else 500
           pushStr (pushStr (pushNatAscii (pushStr dst "HTTP/1.1 ") code |>.push 32) (statusReason code)) "\r\n"

private def pushExtraHeaders (dst : ByteArray) : List (String × String) → ByteArray
  | [] => dst
  | (k, v) :: rest => pushExtraHeaders (if isValidHttpToken k && !hasCtlOrCrlf v false then pushStr (pushStr (pushStr (pushStr dst k) ": ") v) "\r\n" else dst) rest

private def formatRespHead (status : Nat) (ct? : Option String) (contentLen : Nat) (keepAlive : Bool)
    (etag? cacheControl? : Option String := none) (extraHeaders : List (String × String) := [])
    (cookiesArr : Array SetCookie := #[]) (cookiesList : List SetCookie := []) (extraBodyCap : Nat := 0) : ByteArray :=
  let optCap (o : Option String) (pad : Nat) := o.elim 0 (·.utf8ByteSize + pad)
  let extraCap := extraHeaders.foldl (init := 0) fun acc (k, v) => acc + k.utf8ByteSize + v.utf8ByteSize + 4
  let ckCap := cookiesArr.foldl (init := 0) (fun acc c => acc + cookieCap c) + cookiesList.foldl (init := 0) (fun acc c => acc + cookieCap c)
  let cap := 104 + optCap ct? 48 + optCap etag? 10 + optCap cacheControl? 18 + extraCap + ckCap + extraBodyCap
  let pushOptH (d : ByteArray) (pfx : String) (o : Option String) := match o with | some v => if hasCtlOrCrlf v false then d else pushStr (pushStr (pushStr d pfx) v) "\r\n" | none => d
  let out := pushStatusLine (ByteArray.emptyWithCapacity cap) status
  let out := match ct? with | none => out | some ct => pushStr (pushNatAscii (pushStr (pushStr (pushStr out "Content-Type: ") (safeContentType ct)) "\r\nContent-Length: ") contentLen) "\r\n"
  let out := pushExtraHeaders (pushOptH (pushOptH (pushStr out "X-Content-Type-Options: nosniff\r\n") "ETag: " etag?) "Cache-Control: " cacheControl?) extraHeaders
  let out := if cookiesArr.isEmpty then out else cookiesArr.foldl pushSetCookieLine out
  let out := if cookiesList.isEmpty then out else cookiesList.foldl pushSetCookieLine out
  pushStr out (if keepAlive then "Connection: keep-alive\r\n\r\n" else "Connection: close\r\n\r\n")

@[inline] def joinRespParts (parts : ByteArray × ByteArray) : ByteArray := if parts.2.isEmpty then parts.1 else appendByteSlice parts.1 parts.2
def formatHttpResponseHead (status : Nat) (contentType : String) (contentLen : Nat) (keepAlive noStore : Bool) (etag? cacheControl? : Option String := none) (extraHeaders : List (String × String) := []) : ByteArray :=
  formatRespHead status (some contentType) contentLen keepAlive etag? (cacheControl?.orElse fun _ => if noStore then some "no-store" else none) extraHeaders
def formatNotModifiedResponse (etag : String) (keepAlive : Bool) : ByteArray := formatRespHead 304 none 0 keepAlive (some etag) (some "public, max-age=0, must-revalidate")
def formatNoContentResponse (keepAlive : Bool) (cacheControl? : Option String := none) : ByteArray := formatRespHead 204 none 0 keepAlive none cacheControl?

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

def formatHttpPartsWithLen (status : Nat) (contentType : String) (body : ByteArray) (contentLen : Nat) (headOnly keepAlive noStore : Bool)
    (etag? cacheControl? : Option String := none) (extraHeaders : List (String × String) := [])
    (cookiesArr : Array SetCookie := #[]) (cookiesList : List SetCookie := []) : ByteArray × ByteArray :=
  let cc := cacheControl?.orElse fun _ => if noStore then some "no-store" else none
  if headOnly || body.isEmpty then (formatRespHead status (some contentType) contentLen keepAlive etag? cc extraHeaders cookiesArr cookiesList, ByteArray.empty)
  else if body.size < 4096 then (appendByteSlice (formatRespHead status (some contentType) contentLen keepAlive etag? cc extraHeaders cookiesArr cookiesList body.size) body, ByteArray.empty)
  else (formatRespHead status (some contentType) contentLen keepAlive etag? cc extraHeaders cookiesArr cookiesList, body)
def formatHttpParts (status : Nat) (contentType : String) (body : ByteArray) (headOnly keepAlive noStore : Bool)
    (etag? cacheControl? : Option String := none) (extraHeaders : List (String × String) := []) (cookiesArr : Array SetCookie := #[]) (cookiesList : List SetCookie := []) : ByteArray × ByteArray :=
  formatHttpPartsWithLen status contentType body body.size headOnly keepAlive noStore etag? cacheControl? extraHeaders cookiesArr cookiesList
def formatHttpResponseWithLen (status : Nat) (contentType : String) (body : ByteArray) (contentLen : Nat) (headOnly keepAlive noStore : Bool)
    (etag? cacheControl? : Option String := none) (extraHeaders : List (String × String) := []) (cookiesArr : Array SetCookie := #[]) (cookiesList : List SetCookie := []) : ByteArray :=
  joinRespParts (formatHttpPartsWithLen status contentType body contentLen headOnly keepAlive noStore etag? cacheControl? extraHeaders cookiesArr cookiesList)
def formatHttpResponse (status : Nat) (contentType : String) (body : ByteArray) (headOnly keepAlive noStore : Bool)
    (etag? cacheControl? : Option String := none) (extraHeaders : List (String × String) := []) (cookiesArr : Array SetCookie := #[]) (cookiesList : List SetCookie := []) : ByteArray :=
  formatHttpResponseWithLen status contentType body body.size headOnly keepAlive noStore etag? cacheControl? extraHeaders cookiesArr cookiesList

def formatOkProtoParts (body : ByteArray) (headOnly keepAlive : Bool) : ByteArray × ByteArray :=
  let tail := if keepAlive then "\r\nX-Content-Type-Options: nosniff\r\nConnection: keep-alive\r\n\r\n" else "\r\nX-Content-Type-Options: nosniff\r\nConnection: close\r\n\r\n"
  let pfx := "HTTP/1.1 200 OK\r\nContent-Type: application/x-protobuf\r\nContent-Length: "
  let inlineBody := !headOnly && !body.isEmpty && body.size < 4096
  let head := pushStr (pushNatAscii (pushStr (ByteArray.emptyWithCapacity (pfx.utf8ByteSize + 12 + tail.utf8ByteSize + if inlineBody then body.size else 0)) pfx) body.size) tail
  if headOnly || body.isEmpty then (head, ByteArray.empty) else if inlineBody then (appendByteSlice head body, ByteArray.empty) else (head, body)
def formatOkProtoResponse (body : ByteArray) (headOnly keepAlive : Bool) : ByteArray := joinRespParts (formatOkProtoParts body headOnly keepAlive)
def formatTextParts (status : Nat) (msg : String) (isHead keepAlive : Bool) (extraHeaders : List (String × String) := []) : ByteArray × ByteArray :=
  formatHttpParts status "text/plain; charset=utf-8" msg.toUTF8 isHead keepAlive false (extraHeaders := extraHeaders)
def formatTextResponse (status : Nat) (msg : String) (isHead keepAlive : Bool) (extraHeaders : List (String × String) := []) : ByteArray :=
  joinRespParts (formatTextParts status msg isHead keepAlive extraHeaders)
def formatErrorResponse (status : Nat) (msg : String) : ByteArray := formatTextResponse status msg false false
def formatWsUpgradeResponse (acceptB64 : String) : ByteArray :=
  let pfx := "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: "
  pushStr (pushStr (pushStr (ByteArray.emptyWithCapacity (pfx.utf8ByteSize + acceptB64.utf8ByteSize + 4)) pfx) acceptB64) "\r\n\r\n"
def setCookieHeaders (cookies : List SetCookie) : List (String × String) := cookies.map fun c => ("Set-Cookie", c.render)

structure StaticTarget where (relPath mime : String) (isHead noStore isBuildId : Bool) (isHashed : Bool := false) deriving BEq

private def rfindByteGo (s : String) (target : UInt8) (lo : Nat) : Nat → Option Nat
  | 0 => none | j + 1 => if j < lo then none else if h : j < s.utf8ByteSize then if s.getUTF8Byte ⟨j⟩ h == target then some j else rfindByteGo s target lo j else rfindByteGo s target lo j
private def rfindByteInRange (s : String) (lo hi : Nat) (target : UInt8) : Option Nat := rfindByteGo s target lo (min hi s.utf8ByteSize)

private def guessMimeTypeRange (path : String) (lo hi : Nat) : Option String :=
  let hiCap := min hi path.utf8ByteSize; let segLo := match rfindByteInRange path lo hiCap 47 with | some sl => sl + 1 | none => lo
  match rfindByteInRange path segLo hiCap 46 with
  | none => none
  | some dotPos =>
      let eLo := dotPos + 1; let isExt (lit : String) := eqCIRange path eLo hiCap lit 0 lit.utf8ByteSize
      match hiCap - eLo with
      | 2 => if isExt "js" then some "text/javascript; charset=utf-8" else none
      | 3 => if isExt "mjs" then some "text/javascript; charset=utf-8" else if isExt "css" then some "text/css; charset=utf-8"
          else if isExt "map" then some "application/json; charset=utf-8" else if isExt "svg" then some "image/svg+xml"
          else if isExt "png" then some "image/png" else if isExt "jpg" then some "image/jpeg"
          else if isExt "ico" then some "image/x-icon" else if isExt "txt" then some "text/plain; charset=utf-8"
          else if isExt "xml" then some "application/xml; charset=utf-8" else if isExt "pdf" then some "application/pdf"
          else if isExt "gif" then some "image/gif" else if isExt "ttf" then some "font/ttf"
          else if isExt "otf" then some "font/otf" else if isExt "mp4" then some "video/mp4"
          else if isExt "mp3" then some "audio/mpeg" else if isExt "ogg" then some "audio/ogg" else none
      | 4 => if isExt "html" then some "text/html; charset=utf-8" else if isExt "json" then some "application/json; charset=utf-8"
          else if isExt "wasm" then some "application/wasm" else if isExt "webp" then some "image/webp"
          else if isExt "avif" then some "image/avif" else if isExt "jpeg" then some "image/jpeg"
          else if isExt "woff" then some "font/woff" else if isExt "webm" then some "video/webm" else none
      | 5 => if isExt "woff2" then some "font/woff2" else none
      | 11 => if isExt "webmanifest" then some "application/manifest+json; charset=utf-8" else none
      | _ => none
def guessMimeType (path : String) : Option String := guessMimeTypeRange path 0 path.utf8ByteSize

private def isBlockedStaticNameRange (pathOnly : String) (lo hi : Nat) : Bool :=
  let hiCap := min hi pathOnly.utf8ByteSize; let segLo := match rfindByteInRange pathOnly lo hiCap 47 with | some sl => sl + 1 | none => lo
  let bLen := hiCap - segLo
  (bLen == 15 && eqCIRange pathOnly segLo hiCap "qed_deploy.json" 0 15) || (bLen == 17 && eqCIRange pathOnly segLo hiCap "qed_manifest.json" 0 17)
def isBlockedStaticName (pathOnly : String) : Bool := isBlockedStaticNameRange pathOnly 0 pathOnly.utf8ByteSize

def isContentHashedAssetRange (s : String) (lo hi : Nat) : Bool :=
  let hiCap := min hi s.utf8ByteSize; let segLo := match rfindByteInRange s lo hiCap 47 with | some sl => sl + 1 | none => lo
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
    else (guessMimeTypeRange pathOnly 0 n).map fun mime => { relPath, mime, isHead, noStore := devMode, isBuildId := false, isHashed := isContentHashedAssetRange pathOnly 1 n }

def classifyStaticPath (method target : String) (devMode : Bool) : Option StaticTarget :=
  let pathOnly := (target.splitOn "?").headD target
  if (pathOnly.splitOn "..").length > 1 then none else classifyStaticPathWith method pathOnly devMode

theorem isContentHashedAsset_hashed : isContentHashedAsset "app.0123456789ab.mjs" = true := by decide
theorem isContentHashedAsset_plain  : isContentHashedAsset "app.mjs" = false := by decide
theorem classifyStaticPath_rejects_dotdot (method target : String) (devMode : Bool) (h : (((target.splitOn "?").headD target).splitOn "..").length > 1) : classifyStaticPath method target devMode = none := by
  simp only [classifyStaticPath, h, ↓reduceIte]

private def rotl32 (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))
private def sha1Expand (w : Array UInt32) (i : Nat) : Nat → Array UInt32
  | 0 => w | k + 1 => let g idx := w.getD idx 0; sha1Expand (w.push (rotl32 (g (i - 3) ^^^ g (i - 8) ^^^ g (i - 14) ^^^ g (i - 16)) 1)) (i + 1) k
private def sha1Rounds (w : Array UInt32) (i : Nat) (a b c d e : UInt32) : Nat → UInt32 × UInt32 × UInt32 × UInt32 × UInt32
  | 0 => (a, b, c, d, e)
  | k + 1 =>
      let (f, kc) : UInt32 × UInt32 := if i < 20 then ((b &&& c) ||| ((~~~b) &&& d), 0x5A827999) else if i < 40 then (b ^^^ c ^^^ d, 0x6ED9EBA1)
        else if i < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDC) else (b ^^^ c ^^^ d, 0xCA62C1D6)
      sha1Rounds w (i + 1) (rotl32 a 5 + f + e + kc + w.getD i 0) a (rotl32 b 30) c d k
private def sha1Blocks (padded : ByteArray) (off : Nat) (h0 h1 h2 h3 h4 : UInt32) : Nat → UInt32 × UInt32 × UInt32 × UInt32 × UInt32
  | 0 => (h0, h1, h2, h3, h4)
  | k + 1 =>
      let (a, b, c, d, e) := sha1Rounds (sha1Expand ((Array.range 16).map fun i => UInt32.ofNat ((readU32BE padded (off + i * 4)).getD 0)) 16 64) 0 h0 h1 h2 h3 h4 80
      sha1Blocks padded (off + 64) (h0 + a) (h1 + b) (h2 + c) (h3 + d) (h4 + e) k
def sha1 (msg : ByteArray) : ByteArray :=
  let (bitLen, rem) : UInt64 × Nat := ((UInt64.ofNat msg.size) * 8, (msg.size + 1) % 64)
  let padded := pushU32BE (pushU32BE (ByteArray.mk (msg.data.push 0x80 ++ Array.replicate (if rem <= 56 then 56 - rem else 120 - rem) 0)) (bitLen >>> 32).toNat) bitLen.toNat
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
