import Qed.Html

namespace Qed

def localKey (component key : String) : String := component ++ "@" ++ key

@[inline] def isMarkupOrQuote (c : Char) : Bool := c == '<' || c == '>' || c == '"' || c == '\''
@[inline] def isHtmlSpecial (c : Char) : Bool := c == '&' || isMarkupOrQuote c

def escapeHtmlStep (acc : String) : Char → String
  | '&' => acc ++ "&amp;" | '<' => acc ++ "&lt;" | '>' => acc ++ "&gt;" | '"' => acc ++ "&quot;" | '\'' => acc ++ "&#39;" | c => acc.push c

def escapeHtml (s : String) : String := let cs := s.toList; if !cs.any isHtmlSpecial then s else cs.foldl escapeHtmlStep ""

@[inline] private def isHtmlSpecialByte (b : UInt8) : Bool := b <= 62 && (b == 38 || b == 60 || b == 62 || b == 34 || b == 39)

private def escapeHtmlSliceLoop (s : String) (sz : Nat) (hsz : sz = s.utf8ByteSize) (segStart i : Nat) (acc : String) : String :=
  if h : i < sz then
    let b := strByteAt s i (hsz ▸ h)
    if isHtmlSpecialByte b then
      let acc1 := if segStart < i then acc ++ String.Pos.Raw.extract s ⟨segStart⟩ ⟨i⟩ else acc
      let ent := if b == 38 then "&amp;" else if b == 60 then "&lt;" else if b == 62 then "&gt;" else if b == 34 then "&quot;" else "&#39;"
      escapeHtmlSliceLoop s sz hsz (i + 1) (i + 1) (acc1 ++ ent)
    else escapeHtmlSliceLoop s sz hsz segStart (i + 1) acc
  else if segStart == 0 then acc ++ s
  else if segStart < sz then acc ++ String.Pos.Raw.extract s ⟨segStart⟩ ⟨sz⟩
  else acc
termination_by sz - i
decreasing_by all_goals exact Nat.sub_succ_lt_self sz i h

def escapeHtmlAcc (acc s : String) : String :=
  if s.utf8ByteSize == 0 then acc else escapeHtmlSliceLoop s s.utf8ByteSize rfl 0 0 acc

def escapeHtmlFast (s : String) : String := escapeHtmlAcc "" s

private theorem push_eq_append_r (a : String) (c : Char) : a.push c = a ++ String.singleton c := by ext; simp

private theorem escapeHtmlStep_append (a b : String) (c : Char) : escapeHtmlStep (a ++ b) c = a ++ escapeHtmlStep b c := by
  unfold escapeHtmlStep; split
  all_goals first | exact String.append_assoc | rw [push_eq_append_r, push_eq_append_r, String.append_assoc]

private theorem foldl_escapeHtmlStep_append : ∀ (cs : List Char) (a b : String), cs.foldl escapeHtmlStep (a ++ b) = a ++ cs.foldl escapeHtmlStep b
  | [], _, _ => rfl
  | c :: cs, a, b => by simp only [List.foldl_cons, escapeHtmlStep_append]; exact foldl_escapeHtmlStep_append cs a (escapeHtmlStep b c)

private theorem isHtmlSpecialByte_hi (b : UInt8) (h : b.toNat ≥ 128) : isHtmlSpecialByte b = false :=
  (by decide : ∀ x : BitVec 8, x.toNat ≥ 128 → isHtmlSpecialByte ⟨x⟩ = false) b.toBitVec h

private theorem isHtmlSpecialByte_lo (c : Char) (hc : c.toNat ≤ 127) : isHtmlSpecialByte (UInt8.ofNat c.toNat) = isHtmlSpecial c := by
  simpa [Char.ofNat_toNat] using (by decide : ∀ n : Fin 128, isHtmlSpecialByte (UInt8.ofNat n.val) = isHtmlSpecial (Char.ofNat n.val)) ⟨c.toNat, by omega⟩

private theorem isHtmlSpecial_hi (c : Char) (hgt : c.toNat > 127) : isHtmlSpecial c = false := by
  simp only [isHtmlSpecial, isMarkupOrQuote, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨?_, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩ <;> (rintro rfl; exact absurd hgt (by decide))

private theorem escapeHtmlStep_clean (acc : String) (c : Char) (h : isHtmlSpecial c = false) : escapeHtmlStep acc c = acc.push c := by
  simp only [isHtmlSpecial, isMarkupOrQuote, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  unfold escapeHtmlStep; split <;> first | rfl | exact absurd rfl h.1 | exact absurd rfl h.2.1.1.1 | exact absurd rfl h.2.1.1.2 | exact absurd rfl h.2.1.2 | exact absurd rfl h.2.2

private theorem foldl_escapeHtmlStep_clean : ∀ (cs : List Char) (acc : String), (∀ c ∈ cs, isHtmlSpecial c = false) →
    cs.foldl escapeHtmlStep acc = acc ++ String.ofList cs
  | [], acc, _ => by simp
  | c :: cs, acc, h => by
      simp only [List.foldl_cons, escapeHtmlStep_clean acc c (h c List.mem_cons_self)]
      rw [foldl_escapeHtmlStep_clean cs (acc.push c) (fun x hx => h x (List.mem_cons_of_mem _ hx)), push_eq_append_r, String.append_assoc]
      congr 1; ext; simp

private theorem escapeHtmlSliceLoop_skip (s : String) (segStart i : Nat) (acc : String) :
    ∀ (k : Nat) (hle : i + k ≤ s.utf8ByteSize), (∀ j (hj : j < k), isHtmlSpecialByte (strByteAt s (i + j) (by omega)) = false) →
      escapeHtmlSliceLoop s s.utf8ByteSize rfl segStart i acc = escapeHtmlSliceLoop s s.utf8ByteSize rfl segStart (i + k) acc
  | 0, _, _ => rfl
  | k + 1, hle, hne => by
      have hi : i < s.utf8ByteSize := by omega
      have h0 : isHtmlSpecialByte (strByteAt s i hi) = false := hne 0 (Nat.zero_lt_succ k)
      conv => lhs; unfold escapeHtmlSliceLoop
      rw [dite_eq_left hi]; dsimp only; rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := escapeHtmlSliceLoop_skip s segStart (i + 1) acc k (by omega) fun j hj => by
        have hstep := hne (j + 1) (Nat.succ_lt_succ hj)
        have heq : i + 1 + j = i + (j + 1) := by omega
        simpa only [heq] using hstep
      simpa only [show i + 1 + k = i + (k + 1) by omega] using hrec

private theorem escapeHtmlStep_special_byte (acc : String) (c : Char) (hc : c.toNat ≤ 127) (hsp : isHtmlSpecial c = true) :
    let b := UInt8.ofNat c.toNat
    acc ++ (if b == 38 then "&amp;" else if b == 60 then "&lt;" else if b == 62 then "&gt;" else if b == 34 then "&quot;" else "&#39;") = escapeHtmlStep acc c := by
  simp only [isHtmlSpecial, isMarkupOrQuote, Bool.or_eq_true, beq_iff_eq] at hsp
  rcases hsp with rfl | (((rfl | rfl) | rfl) | rfl) <;> rfl

private theorem escapeHtmlSliceLoop_eq (s : String) :
    ∀ (rem pre cur : List Char) (acc : String),
      s.toList = pre ++ cur ++ rem → (∀ c ∈ cur, isHtmlSpecial c = false) →
      escapeHtmlSliceLoop s s.utf8ByteSize rfl (utf8Len pre) (utf8Len pre + utf8Len cur) acc =
        (cur ++ rem).foldl escapeHtmlStep acc
  | [], pre, cur, acc, hsl, hclean => by
      have hsz : utf8Len pre + utf8Len cur = s.utf8ByteSize := by rw [← utf8Len_toList, hsl, List.append_nil, utf8Len_append]
      unfold escapeHtmlSliceLoop; rw [dite_eq_right (by omega), List.append_nil, foldl_escapeHtmlStep_clean cur acc hclean]
      by_cases h0 : (utf8Len pre == 0) = true
      · rw [ite_eq_left h0]
        have hpreNil : pre = [] := by
          have hp0 : utf8Len pre = 0 := beq_iff_eq.1 h0
          cases pre with | nil => rfl | cons c _ => simp only [utf8Len_cons] at hp0; have := Char.utf8Size_pos c; omega
        subst hpreNil; simp only [List.nil_append, List.append_nil] at hsl; rw [← hsl, String.ofList_toList]
      · rw [ite_eq_right h0]
        by_cases hlt : utf8Len pre < s.utf8ByteSize
        · rw [ite_eq_left hlt, ← hsz, extract_slice_eq hsl]
        · rw [ite_eq_right hlt]
          have hcurNil : cur = [] := by
            cases cur with | nil => rfl | cons c _ => simp only [utf8Len_cons] at hsz; have := Char.utf8Size_pos c; omega
          subst hcurNil; simp
  | c :: rem, pre, cur, acc, hsl, hclean => by
      have hsplit : s.toList = (pre ++ cur) ++ c :: rem := by simpa only [List.append_assoc] using hsl
      have hadv (hsp : isHtmlSpecial c = false) :
          escapeHtmlSliceLoop s s.utf8ByteSize rfl (utf8Len pre) (utf8Len pre + utf8Len cur + c.utf8Size) acc = (cur ++ c :: rem).foldl escapeHtmlStep acc := by
        have hcur' : utf8Len pre + utf8Len (cur ++ [c]) = utf8Len pre + utf8Len cur + c.utf8Size := by simp only [utf8Len_append, utf8Len_cons, utf8Len_nil]; omega
        have hsl' : s.toList = pre ++ (cur ++ [c]) ++ rem := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hsl
        have hclean' : ∀ x ∈ cur ++ [c], isHtmlSpecial x = false := fun x hx => (List.mem_append.1 hx).elim (hclean x) fun hm => by simp only [List.mem_singleton] at hm; exact hm ▸ hsp
        rw [← hcur', escapeHtmlSliceLoop_eq s rem pre (cur ++ [c]) acc hsl' hclean']; simp only [List.append_assoc, List.cons_append, List.nil_append]
      by_cases hc : c.toNat ≤ 127
      · have hce := utf8EncodeChar_le_127 c hc
        have hcsz : c.utf8Size = 1 := by rw [← char_utf8Size_eq, hce]; rfl
        have hlt : utf8Len pre + utf8Len cur < s.utf8ByteSize := by
          rw [← utf8Len_toList, hsl, utf8Len_append, utf8Len_append, utf8Len_cons, hcsz]; omega
        have hb : strByteAt s (utf8Len pre + utf8Len cur) hlt = UInt8.ofNat c.toNat := by
          simpa only [utf8Len_append, Nat.add_zero, hce, List.getElem_cons_zero] using strByteAt_of_toList hsplit 0 (by rw [hce]; exact Nat.zero_lt_succ 0)
        conv => lhs; unfold escapeHtmlSliceLoop
        rw [dite_eq_left hlt]; dsimp only; rw [hb, isHtmlSpecialByte_lo c hc]
        cases hsp : isHtmlSpecial c
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hcsz]; exact hadv hsp
        · simp only [↓reduceIte]
          have hacc1 : (if utf8Len pre < utf8Len pre + utf8Len cur then acc ++ String.Pos.Raw.extract s ⟨utf8Len pre⟩ ⟨utf8Len pre + utf8Len cur⟩ else acc) = cur.foldl escapeHtmlStep acc := by
            rw [foldl_escapeHtmlStep_clean cur acc hclean]
            cases cur with
            | nil => simp
            | cons c0 _ => rw [ite_eq_left (by simp only [utf8Len_cons]; have := Char.utf8Size_pos c0; omega), extract_slice_eq hsl]
          rw [hacc1, escapeHtmlStep_special_byte _ c hc hsp]
          have hpre' : utf8Len (pre ++ cur ++ [c]) = utf8Len pre + utf8Len cur + 1 := by simp only [utf8Len_append, utf8Len_cons, utf8Len_nil, hcsz]
          have hih := escapeHtmlSliceLoop_eq s rem (pre ++ cur ++ [c]) [] (escapeHtmlStep (cur.foldl escapeHtmlStep acc) c)
            (by simpa only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append] using hsl) (fun _ h => nomatch h)
          simp only [utf8Len_nil, Nat.add_zero, hpre', List.nil_append] at hih
          rw [hih]; simp only [List.foldl_append, List.foldl_cons]
      · have hgt : c.toNat > 127 := by omega
        have hlen : utf8Len pre + utf8Len cur + c.utf8Size ≤ s.utf8ByteSize := by
          rw [← utf8Len_toList, hsl, utf8Len_append, utf8Len_append, utf8Len_cons]; omega
        rw [escapeHtmlSliceLoop_skip s (utf8Len pre) (utf8Len pre + utf8Len cur) acc c.utf8Size hlen fun j hj => by
          have hj' : j < (String.utf8EncodeChar c).length := char_utf8Size_eq c ▸ hj
          have hget' : strByteAt s (utf8Len pre + utf8Len cur + j) (by omega) = (String.utf8EncodeChar c)[j] := by simpa only [utf8Len_append] using strByteAt_of_toList hsplit j hj'
          rw [hget']; exact isHtmlSpecialByte_hi _ (utf8EncodeChar_gt_127 c hgt _ (List.getElem_mem hj'))]
        exact hadv (isHtmlSpecial_hi c hgt)

private theorem escapeHtml_eq_foldl (s : String) : escapeHtml s = s.toList.foldl escapeHtmlStep "" := by
  unfold escapeHtml; dsimp only
  cases h : s.toList.any isHtmlSpecial
  · simp only [Bool.not_false, ↓reduceIte]
    rw [foldl_escapeHtmlStep_clean s.toList "" fun c hc => Bool.eq_false_iff.2 (List.any_eq_false.1 h c hc)]
    simp
  · simp

theorem escapeHtmlAcc_eq (acc s : String) : escapeHtmlAcc acc s = acc ++ escapeHtml s := by
  unfold escapeHtmlAcc
  by_cases h0 : (s.utf8ByteSize == 0) = true
  · rw [ite_eq_left h0]
    have hsz0 : s.utf8ByteSize = 0 := beq_iff_eq.1 h0
    have hnil : s.toList = [] := by
      cases hsl : s.toList with | nil => rfl | cons c _ => have := utf8Len_toList s; rw [hsl, utf8Len_cons, hsz0] at this; have := Char.utf8Size_pos c; omega
    have hs : s = "" := String.ext hnil
    subst hs; simp [escapeHtml]
  · rw [ite_eq_right h0]
    have h := escapeHtmlSliceLoop_eq s s.toList [] [] acc (by simp) (fun _ hm => nomatch hm)
    simp only [utf8Len_nil, Nat.add_zero, List.nil_append] at h
    rw [h, escapeHtml_eq_foldl]; simpa using foldl_escapeHtmlStep_append s.toList acc ""

@[csimp] theorem escapeHtml_eq_escapeHtmlFast : @escapeHtml = @escapeHtmlFast := by funext s; simpa [escapeHtmlFast] using (escapeHtmlAcc_eq "" s).symm

private theorem escapeHtmlStep_safe (acc : String) (c : Char) (hacc : acc.toList.all (!isMarkupOrQuote ·) = true) :
    (escapeHtmlStep acc c).toList.all (!isMarkupOrQuote ·) = true := by
  unfold escapeHtmlStep; split
  all_goals first
    | (rw [String.toList_append, List.all_append, hacc]; decide)
    | (rw [String.toList_push, List.all_append, hacc]; simp_all [isMarkupOrQuote])

private theorem foldl_escapeHtmlStep_safe : ∀ (cs : List Char) (acc : String), acc.toList.all (!isMarkupOrQuote ·) = true → (cs.foldl escapeHtmlStep acc).toList.all (!isMarkupOrQuote ·) = true
  | [], _, hacc => hacc | c :: cs, acc, hacc => foldl_escapeHtmlStep_safe cs (escapeHtmlStep acc c) (escapeHtmlStep_safe acc c hacc)

/-- Every character emitted by `escapeHtml` is free of `<`, `>`, `"`, and `'`. -/
theorem escapeHtml_no_markup_or_quote (s : String) : ∀ c ∈ (escapeHtml s).toList, isMarkupOrQuote c = false := by
  unfold escapeHtml; dsimp only; cases h : s.toList.any isHtmlSpecial
  · simp only [Bool.not_false, ↓reduceIte]; rw [List.any_eq_false] at h
    exact fun c hc => (Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 (h c hc))).2
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact fun c hc => by simpa using List.all_eq_true.1 (foldl_escapeHtmlStep_safe s.toList "" (by decide)) c hc

def Attr.key? : Attr msg → Option String | .attr k _ | .flag k _ => some k | _ => none

def dedupAttrs : List (Attr msg) → List (Attr msg)
  | [] => []
  | a :: rest => match a.key? with
      | none => a :: dedupAttrs rest
      | some k => if rest.any (·.key? == some k) then dedupAttrs rest else a :: dedupAttrs rest

def normalizeAttrs (attrs : List (Attr msg)) : List (Attr msg) :=
  let classes := (attrs.filterMap fun | .cls c => some c | _ => none).filter (· != "")
  (if classes.isEmpty then [] else [Attr.cls (String.intercalate " " classes)]) ++ dedupAttrs (attrs.filter fun | .cls _ => false | _ => true)

def sanitizeKey (k : String) : String := let cs := k.toList; if cs.all isKeyChar then k else String.ofList (cs.filter isKeyChar)
def sanitizeKeyFast (k : String) : String :=
  if allAsciiBytes k isKeyByte then k else k.foldl (fun acc c => if isKeyChar c then acc.push c else acc) ""

private theorem foldl_filterPush_eq (p : Char → Bool) (cs : List Char) (acc : String) :
    cs.foldl (fun a c => if p c then a.push c else a) acc = acc ++ String.ofList (cs.filter p) := by
  induction cs generalizing acc with | nil => simp | cons c _ ih => simp only [List.foldl_cons, List.filter_cons]; cases p c <;> simp [ih]; ext; simp

@[csimp] theorem sanitizeKey_eq_sanitizeKeyFast : @sanitizeKey = @sanitizeKeyFast := by
  funext k; unfold sanitizeKey sanitizeKeyFast
  have h2 : k.foldl (fun acc c => if isKeyChar c then acc.push c else acc) "" = String.ofList (k.toList.filter isKeyChar) := by
    rw [show k.foldl (fun acc c => if isKeyChar c then acc.push c else acc) "" = k.toList.foldl (fun acc c => if isKeyChar c then acc.push c else acc) "" by simp, foldl_filterPush_eq]; simp
  rw [allAsciiBytes_isKeyByte, h2]

theorem sanitizeKey_safe (k : String) : ∀ c ∈ (sanitizeKey k).toList, isKeyChar c = true := by
  unfold sanitizeKey; dsimp only; cases h : k.toList.all isKeyChar
  · intro c hc; simp only [Bool.false_eq_true, ↓reduceIte, String.toList_ofList] at hc; exact (List.mem_filter.1 hc).2
  · exact List.all_eq_true.1 h

def renderAttr (hs : Array msg) : Attr msg → String × Array msg
  | .cls c => (s!" class=\"{escapeHtml c}\"", hs)
  | .attr k v | .signalAttr _ k v =>
      let sk := sanitizeKey k; if !isSafeRenderedKey sk || (isUrlAttrName sk && !isSafeUrl v) then ("", hs) else (s!" {sk}=\"{escapeHtml v}\"", hs)
  | .flag k present => let sk := sanitizeKey k; if !present || !isSafeRenderedKey sk then ("", hs) else (s!" {sk}=\"{sk}\"", hs)
  | .key _ | .onValue _ _ => ("", hs)
  | .on event m | .signalOn _ event m => let ev := sanitizeKey event; if ev.isEmpty then ("", hs) else (s!" data-qed-on-{ev}=\"{hs.size}\"", hs.push m)
  | .localCell key comp _ _ _ => (s!" data-qed-local=\"{escapeHtml (localKey comp key)}\"", hs)
  | .signalBind name => (s!" data-qed-signal=\"{escapeHtml name}\"", hs)

theorem renderAttr_blocks_inline_handler (hs : Array msg) (k v : String) (hon : hasOnPrefix ((sanitizeKey k).toList.map asciiLowerChar) = true) :
    (renderAttr hs (.attr k v)).1 = "" := by simp [renderAttr, isSafeRenderedKey, hon]
theorem renderAttr_blocks_srcdoc (hs : Array msg) (k v : String) (hsd : asciiLower (sanitizeKey k) = "srcdoc") :
    (renderAttr hs (.attr k v)).1 = "" := by simp [renderAttr, isSafeRenderedKey, hsd]
theorem renderAttr_blocks_unsafe_url (hs : Array msg) (k v : String) (hurl : isUrlAttrName (sanitizeKey k) = true) (hbad : isSafeUrl v = false) :
    (renderAttr hs (.attr k v)).1 = "" := by simp [renderAttr, hurl, hbad]

def renderAttrs (hs : Array msg) : List (Attr msg) → String × Array msg
  | [] => ("", hs) | a :: as => let (s1, hs1) := renderAttr hs a; let (s2, hs2) := renderAttrs hs1 as; (s1 ++ s2, hs2)

def renderElement (renderKids : Array msg → String × Array msg) (hs : Array msg) (tag : String) (attrs : List (Attr msg)) (children : List (Html msg)) : String × Array msg :=
  let (attrStr, hs1) := renderAttrs hs (normalizeAttrs attrs)
  if tag == "style" || tag == "script" then (s!"<{tag}{attrStr}>{escapeRawText (String.join (children.map fun | .text s => s | _ => ""))}</{tag}>", hs1)
  else if isVoidTag tag then (s!"<{tag}{attrStr}>", hs1)
  else
    let (childStr, hs2) := renderKids hs1
    let body := if tag == "textarea" && childStr.front? == some '\n' then "\n" ++ childStr else childStr
    (s!"<{tag}{attrStr}>{body}</{tag}>", hs2)

mutual
  def renderNode (hs : Array msg) : Html msg → String × Array msg
    | .text s => (escapeHtml s, hs) | .element tag attrs children => renderElement (fun hs => renderChildren hs children) hs tag attrs children
  def renderChildren (hs : Array msg) : List (Html msg) → String × Array msg
    | [] => ("", hs) | c :: cs => let (s1, hs1) := renderNode hs c; let (s2, hs2) := renderChildren hs1 cs; (s1 ++ s2, hs2)
end

private def renderSafeAttrAcc (acc k v : String) : String :=
  let sk := sanitizeKey k
  if !isSafeRenderedKey sk || (isUrlAttrName sk && !isSafeUrl v) then acc else (escapeHtmlAcc (((acc.push ' ') ++ sk) ++ "=\"") v).push '"'

private def renderPureAttrAcc (acc : String) : Attr msg → String
  | .cls c => (escapeHtmlAcc (acc ++ " class=\"") c).push '"'
  | .attr k v | .signalAttr _ k v => renderSafeAttrAcc acc k v
  | .flag k present => let sk := sanitizeKey k; if !present || !isSafeRenderedKey sk then acc else ((((acc.push ' ') ++ sk) ++ "=\"") ++ sk).push '"'
  | .key _ | .onValue _ _ => acc
  | .localCell key comp _ _ _ => (escapeHtmlAcc (acc ++ " data-qed-local=\"") (localKey comp key)).push '"'
  | .signalBind name => (escapeHtmlAcc (acc ++ " data-qed-signal=\"") name).push '"'
  | .on .. | .signalOn .. => acc

@[inline] private def renderOnAttrAcc (acc event : String) (idx : Nat) : String × Bool :=
  let ev := sanitizeKey event
  if ev.isEmpty then (acc, false)
  else (((((acc ++ " data-qed-on-") ++ ev) ++ "=\"") ++ toString idx).push '"', true)

def renderAttrAcc (hs : Array msg) (acc : String) : Attr msg → String × Array msg
  | .on event m | .signalOn _ event m =>
      let (acc', ok) := renderOnAttrAcc acc event hs.size
      (acc', if ok then hs.push m else hs)
  | a => (renderPureAttrAcc acc a, hs)

def renderAttrStrAcc (n : Nat) (acc : String) : Attr msg → String × Nat
  | .on event _ | .signalOn _ event _ =>
      let (acc', ok) := renderOnAttrAcc acc event n
      (acc', if ok then n + 1 else n)
  | a => (renderPureAttrAcc acc a, n)

private theorem renderAttrAcc_eq (hs : Array msg) (acc : String) (a : Attr msg) : renderAttrAcc hs acc a = (acc ++ (renderAttr hs a).1, (renderAttr hs a).2) := by
  cases a <;> unfold renderAttrAcc renderAttr <;> dsimp only [renderPureAttrAcc, renderSafeAttrAcc, renderOnAttrAcc]
  all_goals (try split) <;> simp only [escapeHtmlAcc_eq, push_eq_append_r, show String.singleton '"' = "\"" from rfl, show String.singleton ' ' = " " from rfl, toString_string, String.append_assoc, String.append_empty, ↓reduceIte, Bool.false_eq_true]

private theorem renderAttrStrAcc_eq (hs : Array msg) (acc : String) (a : Attr msg) :
    renderAttrStrAcc hs.size acc a = ((renderAttrAcc hs acc a).1, (renderAttrAcc hs acc a).2.size) := by
  cases a <;> simp only [renderAttrStrAcc, renderAttrAcc, renderOnAttrAcc]
  all_goals (split <;> simp)

@[specialize 1] private def renderAttrsWith {msg σ : Type} (step : σ → String → Attr msg → String × σ)
    (st : σ) (acc : String) : List (Attr msg) → String × σ
  | [] => (acc, st)
  | a :: as => let (acc1, st1) := step st acc a; renderAttrsWith step st1 acc1 as

def renderAttrsAcc (hs : Array msg) (acc : String) (as : List (Attr msg)) : String × Array msg := renderAttrsWith renderAttrAcc hs acc as

private theorem renderAttrsAcc_eq (hs : Array msg) (acc : String) (as : List (Attr msg)) :
    renderAttrsAcc hs acc as = (acc ++ (renderAttrs hs as).1, (renderAttrs hs as).2) := by
  induction as generalizing hs acc with
  | nil => simp [renderAttrsAcc, renderAttrsWith, renderAttrs]
  | cons _ _ ih => simp only [renderAttrsAcc, renderAttrsWith, renderAttrAcc_eq, renderAttrs]; rw [← renderAttrsAcc, ih, String.append_assoc]

private theorem renderAttrsWith_str_eq (hs : Array msg) (acc : String) (as : List (Attr msg)) :
    renderAttrsWith renderAttrStrAcc hs.size acc as = ((renderAttrsWith renderAttrAcc hs acc as).1, (renderAttrsWith renderAttrAcc hs acc as).2.size) := by
  induction as generalizing hs acc with
  | nil => rfl
  | cons a rest ih => simp only [renderAttrsWith, renderAttrStrAcc_eq]; exact ih (renderAttrAcc hs acc a).2 (renderAttrAcc hs acc a).1

@[inline] private def Attr.isKey : Attr msg → Bool | .key _ => true | _ => false
@[inline] private def Attr.cls? : Attr msg → Option String | .cls c => some c | _ => none

@[specialize 1] private def renderElemAttrsWith {msg σ : Type} (step : σ → String → Attr msg → String × σ)
    (st : σ) (acc : String) : List (Attr msg) → String × σ
  | [] => (acc, st)
  | a :: rest =>
      if a.isKey then renderElemAttrsWith step st acc rest
      else match rest with
      | [] => match a.cls? with
          | some c => if c == "" then (acc, st) else step st acc (.cls c)
          | none => step st acc a
      | [b] => match a.cls?, b.cls? with
          | some c1, some c2 =>
              if c1 == "" then (if c2 == "" then (acc, st) else step st acc (.cls c2))
              else if c2 == "" then step st acc (.cls c1)
              else step st acc (.cls (c1 ++ " " ++ c2))
          | some c, none =>
              let (acc1, st1) := if c == "" then (acc, st) else step st acc (.cls c)
              step st1 acc1 b
          | none, some c =>
              let (acc1, st1) := if c == "" then (acc, st) else step st acc (.cls c)
              step st1 acc1 a
          | none, none =>
              let skipA := match a.key?, b.key? with | some ka, some kb => ka == kb | _, _ => false
              if skipA then step st acc b
              else let (acc1, st1) := step st acc a; step st1 acc1 b
      | _ :: _ :: _ => renderAttrsWith step st acc (normalizeAttrs (a :: rest))

def renderElemAttrsAcc (hs : Array msg) (acc : String) (attrs : List (Attr msg)) : String × Array msg := renderElemAttrsWith renderAttrAcc hs acc attrs
def renderElemAttrsStrAcc (n : Nat) (acc : String) (attrs : List (Attr msg)) : String × Nat := renderElemAttrsWith renderAttrStrAcc n acc attrs

private theorem renderAttrs_append (hs : Array msg) (xs ys : List (Attr msg)) :
    renderAttrs hs (xs ++ ys) = ((renderAttrs hs xs).1 ++ (renderAttrs (renderAttrs hs xs).2 ys).1, (renderAttrs (renderAttrs hs xs).2 ys).2) := by
  induction xs generalizing hs with
  | nil => simp [renderAttrs]
  | cons a xs ih => simp only [List.cons_append, renderAttrs, ih, String.append_assoc]

private theorem renderAttrs_key_cons (hs : Array msg) (a : Attr msg) (hk : a.isKey = true) (rest : List (Attr msg)) :
    renderAttrs hs (normalizeAttrs (a :: rest)) = renderAttrs hs (normalizeAttrs rest) := by
  cases a with
  | key k =>
      unfold normalizeAttrs; simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte]
      rw [renderAttrs_append, renderAttrs_append]
      simp only [dedupAttrs, Attr.key?, renderAttrs, renderAttr, String.empty_append]
      rfl
  | _ => cases hk

private theorem Attr.cls?_eq_some {a : Attr msg} {c : String} (h : a.cls? = some c) : a = .cls c := by
  cases a <;> simp [Attr.cls?] at h; subst h; rfl

private theorem Attr.cls?_eq_none {a : Attr msg} :
    a.cls? = none →
    (match a with | .cls c => some c | _ => none) = none ∧
    (match a with | .cls _ => false | _ => true) = true := by
  intro h; cases a with | cls _ => cases h | _ => exact ⟨rfl, rfl⟩

private theorem normalizeAttrs_noncls_singleton {a : Attr msg} (h : a.cls? = none) : normalizeAttrs [a] = [a] := by
  have ⟨h1, h2⟩ := Attr.cls?_eq_none h
  unfold normalizeAttrs; simp only [List.filterMap_cons, List.filterMap_nil, h1, List.filter_nil, List.isEmpty_nil, ↓reduceIte, List.nil_append, List.filter_cons, h2, dedupAttrs]
  cases a.key? <;> simp

private theorem normalizeAttrs_cls_noncls (c : String) {b : Attr msg} (hb : b.cls? = none) :
    normalizeAttrs [.cls c, b] = (if c == "" then [] else [.cls c]) ++ [b] := by
  have ⟨h1, h2⟩ := Attr.cls?_eq_none hb
  unfold normalizeAttrs; simp only [List.filterMap_cons, List.filterMap_nil, h1, List.filter_cons, List.filter_nil, h2, ↓reduceIte]
  cases hce : (c == "") <;> cases hkb : b.key? <;> simp [dedupAttrs, hce, hkb, bne]

private theorem normalizeAttrs_noncls_cls {a : Attr msg} (ha : a.cls? = none) (c : String) :
    normalizeAttrs [a, .cls c] = (if c == "" then [] else [.cls c]) ++ [a] := by
  have ⟨h1, h2⟩ := Attr.cls?_eq_none ha
  unfold normalizeAttrs; simp only [List.filterMap_cons, List.filterMap_nil, h1, List.filter_cons, List.filter_nil, h2, ↓reduceIte]
  cases hce : (c == "") <;> cases hka : a.key? <;> simp [dedupAttrs, hce, hka, bne]

private theorem normalizeAttrs_noncls_pair {a b : Attr msg} (ha : a.cls? = none) (hb : b.cls? = none) :
    normalizeAttrs [a, b] = if (match a.key?, b.key? with | some ka, some kb => ka == kb | _, _ => false) then [b] else [a, b] := by
  have ⟨h1a, h2a⟩ := Attr.cls?_eq_none ha; have ⟨h1b, h2b⟩ := Attr.cls?_eq_none hb
  unfold normalizeAttrs; simp only [List.filterMap_cons, List.filterMap_nil, h1a, h1b, List.filter_cons, List.filter_nil, h2a, h2b, List.isEmpty_nil, ↓reduceIte, List.nil_append]
  cases hka : a.key? with
  | none => cases hkb : b.key? <;> simp [dedupAttrs, hka, hkb]
  | some ka =>
      cases hkb : b.key? with
      | none => simp [dedupAttrs, hka, hkb]
      | some kb =>
          simp only [dedupAttrs, hka, hkb, List.any_cons, List.any_nil, Bool.or_false, Option.some_beq_some, Bool.false_eq_true, ↓reduceIte]
          by_cases h : ka = kb
          · subst h; simp
          · simp [h, Ne.symm h]

private theorem renderElemAttrsAcc_eq (hs : Array msg) (acc : String) (attrs : List (Attr msg)) :
    renderElemAttrsAcc hs acc attrs = (acc ++ (renderAttrs hs (normalizeAttrs attrs)).1, (renderAttrs hs (normalizeAttrs attrs)).2) := by
  induction attrs generalizing hs acc with
  | nil => exact Prod.ext String.append_empty.symm rfl
  | cons a rest ih =>
      unfold renderElemAttrsAcc renderElemAttrsWith
      cases hk : a.isKey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases rest with
        | nil =>
            cases hca : a.cls? with
            | some c =>
                obtain rfl := Attr.cls?_eq_some hca
                unfold normalizeAttrs; simp only [List.filterMap_cons, List.filterMap_nil, List.filter_cons, List.filter_nil]
                cases hce : (c == "") <;> simp [hce, bne, renderAttrAcc_eq, renderAttrs, dedupAttrs]
            | none =>
                rw [normalizeAttrs_noncls_singleton hca]; simp [renderAttrAcc_eq, renderAttrs]
        | cons b rest2 =>
            cases rest2 with
            | cons _ _ => exact renderAttrsAcc_eq hs acc (normalizeAttrs _)
            | nil =>
                cases hca : a.cls? with
                | some c1 =>
                    cases hcb : b.cls? with
                    | some c2 =>
                        simp only [hcb]; obtain rfl := Attr.cls?_eq_some hca; obtain rfl := Attr.cls?_eq_some hcb
                        unfold normalizeAttrs; simp only [List.filterMap_cons, List.filterMap_nil, List.filter_cons, List.filter_nil]
                        cases h1 : (c1 == "") <;> cases h2 : (c2 == "") <;> simp [h1, h2, bne, renderAttrAcc_eq, renderAttrs, dedupAttrs]
                    | none =>
                        simp only [hcb]; obtain rfl := Attr.cls?_eq_some hca
                        rw [normalizeAttrs_cls_noncls c1 hcb]
                        cases (c1 == "") <;> simp [renderAttrAcc_eq, renderAttrs, String.append_assoc]
                | none =>
                    cases hcb : b.cls? with
                    | some c2 =>
                        simp only [hcb]; obtain rfl := Attr.cls?_eq_some hcb
                        rw [normalizeAttrs_noncls_cls hca c2]
                        cases (c2 == "") <;> simp [renderAttrAcc_eq, renderAttrs, String.append_assoc]
                    | none =>
                        simp only [hcb]; rw [normalizeAttrs_noncls_pair hca hcb]
                        cases (match a.key?, b.key? with | some ka, some kb => ka == kb | _, _ => false) <;>
                          simp [renderAttrAcc_eq, renderAttrs, String.append_assoc]
      · simp only [↓reduceIte, renderAttrs_key_cons hs a hk rest]; exact ih hs acc

private theorem renderElemAttrsWith_str_eq (hs : Array msg) (acc : String) (attrs : List (Attr msg)) :
    renderElemAttrsWith renderAttrStrAcc hs.size acc attrs =
      ((renderElemAttrsWith renderAttrAcc hs acc attrs).1, (renderElemAttrsWith renderAttrAcc hs acc attrs).2.size) := by
  induction attrs generalizing hs acc with
  | nil => rfl
  | cons a rest ih =>
      unfold renderElemAttrsWith
      cases a.isKey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases rest with
        | nil => cases a.cls? with
            | some c => cases hce : (c == "") <;> simp only [hce, ↓reduceIte, Bool.false_eq_true, renderAttrStrAcc_eq]
            | none => exact renderAttrStrAcc_eq hs acc a
        | cons b rest2 => cases rest2 with
            | cons _ _ => exact renderAttrsWith_str_eq hs acc (normalizeAttrs _)
            | nil => cases a.cls? with
                | some c1 => cases hcb : b.cls? with
                    | some c2 => simp only [hcb]; cases (c1 == "") <;> cases (c2 == "") <;> simp only [↓reduceIte, Bool.false_eq_true, renderAttrStrAcc_eq]
                    | none => simp only [hcb]; cases (c1 == "") <;> simp only [Bool.false_eq_true, ↓reduceIte, renderAttrStrAcc_eq]
                | none => cases hcb : b.cls? with
                    | some c2 => simp only [hcb]; cases (c2 == "") <;> simp only [Bool.false_eq_true, ↓reduceIte, renderAttrStrAcc_eq]
                    | none => simp only [hcb]; cases (match a.key?, b.key? with | some ka, some kb => ka == kb | _, _ => false) <;> simp only [Bool.false_eq_true, ↓reduceIte, renderAttrStrAcc_eq]
      · simp only [↓reduceIte]; exact ih hs acc

mutual
  @[specialize 1] private def renderNodeWith {msg σ : Type} (step : σ → String → Attr msg → String × σ)
      (st : σ) (acc : String) : Html msg → String × σ
    | .text s => (escapeHtmlAcc acc s, st)
    | .element tag attrs children =>
        let (acc1, st1) := renderElemAttrsWith step st ((acc.push '<') ++ tag) attrs
        if tag == "style" || tag == "script" then (((((acc1.push '>') ++ escapeRawText (String.join (children.map fun | .text s => s | _ => ""))) ++ "</") ++ tag).push '>', st1)
        else if isVoidTag tag then (acc1.push '>', st1)
        else if tag == "textarea" then
          let (childStr, st2) := renderChildrenWith step st1 "" children
          let acc2 := if childStr.front? == some '\n' then (acc1.push '>').push '\n' else acc1.push '>'
          ((((acc2 ++ childStr) ++ "</") ++ tag).push '>', st2)
        else let (acc2, st2) := renderChildrenWith step st1 (acc1.push '>') children; (((acc2 ++ "</") ++ tag).push '>', st2)
  @[specialize 1] private def renderChildrenWith {msg σ : Type} (step : σ → String → Attr msg → String × σ)
      (st : σ) (acc : String) : List (Html msg) → String × σ
    | [] => (acc, st) | c :: cs => let (acc', st') := renderNodeWith step st acc c; renderChildrenWith step st' acc' cs
end

def renderNodeAcc (hs : Array msg) (acc : String) (h : Html msg) : String × Array msg := renderNodeWith renderAttrAcc hs acc h
def renderChildrenAcc (hs : Array msg) (acc : String) (cs : List (Html msg)) : String × Array msg := renderChildrenWith renderAttrAcc hs acc cs

mutual
  theorem renderNodeAcc_eq (hs : Array msg) (acc : String) (h : Html msg) : renderNodeAcc hs acc h = (acc ++ (renderNode hs h).1, (renderNode hs h).2) := by
    cases h with
    | text _ => simp only [renderNodeAcc, renderNodeWith, renderNode, escapeHtmlAcc_eq]
    | element tag _ _ =>
        unfold renderNodeAcc renderNodeWith renderNode renderElement
        rw [show renderElemAttrsWith renderAttrAcc hs _ _ = renderElemAttrsAcc hs _ _ from rfl, renderElemAttrsAcc_eq]
        have hlt : String.singleton '<' = "<" := rfl; have hgt : String.singleton '>' = ">" := rfl; have hnl : String.singleton '\n' = "\n" := rfl
        cases (tag == "style" || tag == "script")
        · cases isVoidTag tag
          · cases (tag == "textarea")
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, show ∀ h a cs, renderChildrenWith renderAttrAcc h a cs = renderChildrenAcc h a cs from fun _ _ _ => rfl, renderChildrenAcc_eq, push_eq_append_r, hlt, hgt, toString_string, String.append_assoc]
            · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_and, show ∀ h a cs, renderChildrenWith renderAttrAcc h a cs = renderChildrenAcc h a cs from fun _ _ _ => rfl, renderChildrenAcc_eq, String.empty_append]
              split <;> simp only [push_eq_append_r, hlt, hgt, hnl, toString_string, String.append_assoc]
          · simp only [↓reduceIte, Bool.false_eq_true, push_eq_append_r, hlt, hgt, toString_string, String.append_assoc]
        · simp only [↓reduceIte, push_eq_append_r, hlt, hgt, toString_string, String.append_assoc]
  theorem renderChildrenAcc_eq (hs : Array msg) (acc : String) (cs : List (Html msg)) : renderChildrenAcc hs acc cs = (acc ++ (renderChildren hs cs).1, (renderChildren hs cs).2) := by
    cases cs with
    | nil => simp [renderChildrenAcc, renderChildrenWith, renderChildren]
    | cons _ _ =>
        simp only [renderChildrenAcc, renderChildrenWith, renderChildren]
        rw [show renderNodeWith renderAttrAcc hs acc _ = renderNodeAcc hs acc _ from rfl, renderNodeAcc_eq,
            show renderChildrenWith renderAttrAcc _ _ _ = renderChildrenAcc _ _ _ from rfl, renderChildrenAcc_eq, String.append_assoc]
end

mutual
  private theorem renderNodeWith_str_eq (hs : Array msg) (acc : String) (h : Html msg) :
      renderNodeWith renderAttrStrAcc hs.size acc h = ((renderNodeWith renderAttrAcc hs acc h).1, (renderNodeWith renderAttrAcc hs acc h).2.size) := by
    cases h with
    | text _ => rfl
    | element tag attrs children =>
        unfold renderNodeWith; rw [renderElemAttrsWith_str_eq]
        cases (tag == "style" || tag == "script")
        · cases isVoidTag tag
          · cases (tag == "textarea")
            · simp only [Bool.false_eq_true, ↓reduceIte, renderChildrenWith_str_eq]
            · simp only [↓reduceIte, Bool.false_eq_true, renderChildrenWith_str_eq]
          · simp only [↓reduceIte, Bool.false_eq_true]
        · simp only [↓reduceIte]
  private theorem renderChildrenWith_str_eq (hs : Array msg) (acc : String) (cs : List (Html msg)) :
      renderChildrenWith renderAttrStrAcc hs.size acc cs = ((renderChildrenWith renderAttrAcc hs acc cs).1, (renderChildrenWith renderAttrAcc hs acc cs).2.size) := by
    cases cs with
    | nil => rfl
    | cons c cs => simp only [renderChildrenWith, renderNodeWith_str_eq]; exact renderChildrenWith_str_eq _ _ cs
end

def renderNodeFast (hs : Array msg) (h : Html msg) : String × Array msg := renderNodeAcc hs "" h
@[csimp] theorem renderNode_eq_renderNodeFast : @renderNode = @renderNodeFast := by funext _ hs h; simpa [renderNodeFast] using (renderNodeAcc_eq hs "" h).symm

def renderChildrenFast (hs : Array msg) (cs : List (Html msg)) : String × Array msg := renderChildrenAcc hs "" cs
@[csimp] theorem renderChildren_eq_renderChildrenFast : @renderChildren = @renderChildrenFast := by funext _ hs cs; simpa [renderChildrenFast] using (renderChildrenAcc_eq hs "" cs).symm

def Html.render (h : Html msg) : String := (renderNode #[] h).1
def Html.renderFast (h : Html msg) : String := (renderNodeWith renderAttrStrAcc 0 "" h).1

@[csimp] theorem Html.render_eq_renderFast : @Html.render = @Html.renderFast := by
  funext _ h; unfold Html.render Html.renderFast
  have h1 := renderNodeWith_str_eq (hs := (#[] : Array _)) "" h
  have h2 := renderNodeAcc_eq (#[] : Array _) "" h
  rw [renderNodeAcc] at h2
  simpa only [Array.size_empty, String.empty_append, h2] using (congrArg Prod.fst h1).symm
def Html.textOf? : Html msg → Option String | .text s => some s | _ => none

def restOfTextRun : List (Html msg) → String | [] => "" | c :: cs => match c.textOf? with | some s => s ++ restOfTextRun cs | none => ""
def hasMoreText : List (Html msg) → Bool | [] => false | c :: cs => match c.textOf? with | some "" => hasMoreText cs | some _ => true | none => false

mutual
  def coalesceTextRun : List (Html msg) → List (Html msg)
    | [] => [] | c :: cs => match c.textOf? with | some s => if s == "" then coalesceTextRun cs else .text (s ++ restOfTextRun cs) :: dropCurrentTextRun cs | none => c :: coalesceTextRun cs
  def dropCurrentTextRun : List (Html msg) → List (Html msg)
    | [] => [] | c :: cs => match c.textOf? with | some _ => dropCurrentTextRun cs | none => c :: coalesceTextRun cs
end

def hydrateChildrenSpec (inTextRun : Bool) : List (Html msg) → List (Html msg) → List (Html msg)
  | [], _ => []
  | c :: cs, dom => match c.textOf? with
      | some s => if s == "" then c :: hydrateChildrenSpec inTextRun cs dom else if inTextRun then c :: hydrateChildrenSpec true cs dom
                  else match dom with | _ :: domRest => c :: hydrateChildrenSpec true cs domRest | [] => []
      | none => match dom with | _ :: domRest => c :: hydrateChildrenSpec false cs domRest | [] => []

theorem hydrateChildrenSpec_roundtrip (cs : List (Html msg)) :
    hydrateChildrenSpec false cs (coalesceTextRun cs) = cs ∧ hydrateChildrenSpec true cs (dropCurrentTextRun cs) = cs := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c _ ih =>
      rcases ih with ⟨ihF, ihT⟩
      cases h : c.textOf? with
      | none => exact ⟨by simpa [hydrateChildrenSpec, coalesceTextRun, h] using ihF, by simpa [hydrateChildrenSpec, dropCurrentTextRun, h] using ihF⟩
      | some s => cases hs : (s == "") with
        | true  => exact ⟨by simpa [hydrateChildrenSpec, coalesceTextRun, h, hs] using ihF, by simpa [hydrateChildrenSpec, dropCurrentTextRun, h, hs] using ihT⟩
        | false => exact ⟨by simpa [hydrateChildrenSpec, coalesceTextRun, h, hs] using ihT, by simpa [hydrateChildrenSpec, dropCurrentTextRun, h, hs] using ihT⟩

theorem hydrate_coalesce (cs : List (Html msg)) : hydrateChildrenSpec false cs (coalesceTextRun cs) = cs := (hydrateChildrenSpec_roundtrip cs).1

/-! ## End-to-End Serialization & Valid-Attribute Preservation Closure -/

theorem sanitizeKey_of_safe {k : String} (hk : k.toList.all isKeyChar = true) : sanitizeKey k = k := by simp [sanitizeKey, hk]

theorem renderAttr_valid_attr (hs : Array msg) {k v : String} (hv : (Attr.attr k v : Attr msg).valid = true) :
    renderAttr hs (.attr k v) = (" " ++ k ++ "=\"" ++ escapeHtml v ++ "\"", hs) := by
  simp only [Attr.valid, Attr.validKeyValue, isSafeAttrName, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hv
  rcases hv with ⟨⟨hkc, hsafe⟩, hurl⟩
  have hnb : (!isSafeRenderedKey k || isUrlAttrName k && !isSafeUrl v) = false := by cases hu : isUrlAttrName k <;> rcases hurl with huF | hsUrl <;> simp_all
  simp [renderAttr, sanitizeKey_of_safe hkc, hnb]

theorem renderAttr_valid_flag (hs : Array msg) {k : String} (hv : (Attr.flag k true : Attr msg).valid = true) :
    renderAttr hs (.flag k true) = (" " ++ k ++ "=\"" ++ k ++ "\"", hs) := by
  simp only [Attr.valid, isSafeAttrName, Bool.and_eq_true] at hv; simp [renderAttr, sanitizeKey_of_safe hv.1, hv.2]

theorem renderAttr_valid_on (hs : Array msg) {ev : String} (m : msg) (hv : (Attr.on ev m).valid = true) (hne : ev ≠ "") :
    renderAttr hs (.on ev m) = (" data-qed-on-" ++ ev ++ "=\"" ++ toString hs.size ++ "\"", hs.push m) := by
  simp only [Attr.valid, isSafeAttrName, Bool.and_eq_true] at hv
  simp [renderAttr, sanitizeKey_of_safe hv.1, Bool.eq_false_iff.2 fun h => hne (String.isEmpty_iff.1 h)]

private abbrev NoAngle (c : Char) : Prop := c ≠ '<' ∧ c ≠ '>'

private theorem isKeyChar_no_angle {c : Char} (h : isKeyChar c = true) : NoAngle c := by
  unfold isKeyChar at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨?_, ?_⟩ <;> intro heq <;> subst heq <;> simp [Char.isAlphanum, Char.isAlpha, Char.isDigit] at h

private theorem nat_repr_no_angle (n : Nat) : ∀ c ∈ (toString n).toList, NoAngle c := fun _ hc =>
  ⟨fun h => Str.nat_toString_not_mem (by decide) n (h ▸ hc), fun h => Str.nat_toString_not_mem (by decide) n (h ▸ hc)⟩

private theorem escapeHtml_no_angle (s : String) : ∀ c ∈ (escapeHtml s).toList, NoAngle c := fun c hc => by
  have hnm := escapeHtml_no_markup_or_quote s c hc; simp only [isMarkupOrQuote, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hnm; exact ⟨hnm.1.1.1, hnm.1.1.2⟩

private theorem lit_no_angle (s : String) (h : s.toList.all (fun c => c != '<' && c != '>') = true) : ∀ c ∈ s.toList, NoAngle c :=
  fun c hc => by simpa only [Bool.and_eq_true, bne_iff_ne] using List.all_eq_true.1 h c hc

def Html.EveryElementSafe : Html msg → Prop
  | .text _ => True
  | .element tag attrs children =>
      isSafeTagName tag = true ∧ isForbiddenTag tag = false ∧ Attr.validList attrs = true ∧ (!isVoidTag tag || children.isEmpty) = true ∧
      (tag == "style" → containsCloseSeq (escapeRawText (String.join (children.map fun | .text s => s | _ => ""))).toList = false) ∧ ∀ c ∈ children, Html.EveryElementSafe c

mutual
  theorem Html.validIn_everyElementSafe (ctx : HtmlCtx) : (h : Html msg) → Html.validIn ctx h = true → Html.EveryElementSafe h
    | .text _, _ => by simp only [Html.EveryElementSafe]
    | .element tag attrs children, hv => by
        simp only [Html.validIn, Bool.and_eq_true] at hv; rcases hv with ⟨⟨⟨hattrs, hvoid⟩, _⟩, hrest⟩
        cases hctx : stepHtmlCtx ctx tag with
        | none => simp [hctx] at hrest
        | some childCtx =>
            simp only [hctx] at hrest; unfold stepHtmlCtx at hctx
            by_cases hbad : (!isSafeTagName tag || isForbiddenTag tag) = true
            · simp [hbad] at hctx
            · have hok : isSafeTagName tag = true ∧ isForbiddenTag tag = false := by simpa only [Bool.or_eq_false_iff, Bool.not_eq_false'] using Bool.eq_false_iff.2 hbad
              simp only [Html.EveryElementSafe]
              exact ⟨hok.1, hok.2, hattrs, hvoid, fun _ => containsCloseSeq_escapeRawText _, Html.validListIn_everyElementSafe childCtx children hrest⟩
  theorem Html.validListIn_everyElementSafe (ctx : HtmlCtx) : (cs : List (Html msg)) → Html.validListIn ctx cs = true → ∀ c ∈ cs, Html.EveryElementSafe c
    | [], _, _, h => nomatch h
    | y :: ys, hy, x, hx => by
        simp only [Html.validListIn, Bool.and_eq_true] at hy
        exact (List.mem_cons.1 hx).elim (· ▸ Html.validIn_everyElementSafe ctx y hy.1) (Html.validListIn_everyElementSafe ctx ys hy.2 x)
end

theorem Html.valid_everyElementSafe {h : Html msg} (hv : Html.valid h = true) : Html.EveryElementSafe h := Html.validIn_everyElementSafe {} h hv

theorem renderAttr_no_angle_brackets (hs : Array msg) (a : Attr msg) : ∀ c ∈ (renderAttr hs a).1.toList, c ≠ '<' ∧ c ≠ '>' := by
  cases a <;> simp only [renderAttr] <;> (try split) <;> (try simp only [toString_string])
  all_goals
    intro c; try simp only [String.toList_append, List.mem_append, or_imp]
    repeat refine And.intro ?_ ?_
    all_goals (revert c; first
      | with_reducible exact escapeHtml_no_angle _ | with_reducible exact nat_repr_no_angle _
      | with_reducible exact fun _ hc => isKeyChar_no_angle (sanitizeKey_safe _ _ hc) | (apply lit_no_angle; decide))

theorem renderAttrs_no_angle_brackets (hs : Array msg) : ∀ (attrs : List (Attr msg)), ∀ c ∈ (renderAttrs hs attrs).1.toList, c ≠ '<' ∧ c ≠ '>'
  | [] => lit_no_angle "" rfl
  | a :: as => fun c hc => by rw [renderAttrs, String.toList_append, List.mem_append] at hc; exact hc.elim (renderAttr_no_angle_brackets hs a c) (renderAttrs_no_angle_brackets (renderAttr hs a).2 as c)

end Qed
