module
prelude
public import Qed.Prelude
public import Qed.Html
import Init.Data.String.Lemmas
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs

@[expose] public section

namespace Qed

def localKey (component key : String) : String := component ++ "@" ++ key

@[inline] def isMarkupOrQuote (c : Char) : Bool := c == '<' || c == '>' || c == '"' || c == '\''
@[inline] def isHtmlSpecial (c : Char) : Bool := c == '&' || isMarkupOrQuote c

def escapeHtmlStep (acc : String) : Char → String
  | '&' => acc ++ "&amp;" | '<' => acc ++ "&lt;" | '>' => acc ++ "&gt;" | '"' => acc ++ "&quot;" | '\'' => acc ++ "&#39;" | c => acc.push c

def escapeHtml (s : String) : String := let cs := Str.toChars s; if !cs.any isHtmlSpecial then s else cs.foldl escapeHtmlStep ""

@[inline] def isHtmlSpecialByte (b : UInt8) : Bool := b ≤ 62 && 34 ≤ b && (b == 60 || b == 62 || b == 38 || b == 34 || b == 39)

def escapeHtmlLoop (s : @& String) (pos : Nat) (acc : String) : String :=
  let hit := scanByteUntil s isHtmlSpecialByte pos
  if h : hit < s.utf8ByteSize then
    let acc1 := if pos < hit then acc ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨hit⟩ else acc
    let b := s.getUTF8Byte ⟨hit⟩ h
    let ent := if b == 38 then "&amp;" else if b == 60 then "&lt;" else if b == 62 then "&gt;" else if b == 34 then "&quot;" else "&#39;"
    escapeHtmlLoop s (hit + 1) (acc1 ++ ent)
  else if pos == 0 then acc ++ s
  else if pos < hit then acc ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨hit⟩ else acc
termination_by s.utf8ByteSize - pos
decreasing_by have := scanByteUntil_ge s isHtmlSpecialByte pos; omega

def escapeHtmlAcc (acc : String) (s : @& String) : String := if s.utf8ByteSize == 0 then acc else escapeHtmlLoop s 0 acc
def escapeHtmlFast (s : String) : String := escapeHtmlAcc "" s

private theorem push_eq_append_r (a : String) (c : Char) : a.push c = a ++ String.singleton c := by ext; simp

private theorem escapeHtmlStep_append (a b : String) (c : Char) : escapeHtmlStep (a ++ b) c = a ++ escapeHtmlStep b c := by
  unfold escapeHtmlStep; split
  all_goals first | exact String.append_assoc | rw [push_eq_append_r, push_eq_append_r, String.append_assoc]

private theorem foldl_escapeHtmlStep_append : ∀ (cs : List Char) (a b : String), cs.foldl escapeHtmlStep (a ++ b) = a ++ cs.foldl escapeHtmlStep b
  | [], _, _ => rfl
  | c :: cs, a, b => by simp only [List.foldl_cons, escapeHtmlStep_append]; exact foldl_escapeHtmlStep_append cs a (escapeHtmlStep b c)

private theorem isHtmlSpecial_hi (c : Char) (hgt : c.toNat > 127) : isHtmlSpecial c = false := by
  simp only [isHtmlSpecial, isMarkupOrQuote, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨?_, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩ <;> (rintro rfl; exact absurd hgt (by decide))

private theorem escapeHtmlStep_clean (acc : String) (c : Char) (h : isHtmlSpecial c = false) : escapeHtmlStep acc c = acc.push c := by
  simp only [isHtmlSpecial, isMarkupOrQuote, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  unfold escapeHtmlStep; split <;> first | rfl | exact absurd rfl h.1 | exact absurd rfl h.2.1.1.1 | exact absurd rfl h.2.1.1.2 | exact absurd rfl h.2.1.2 | exact absurd rfl h.2.2

private theorem foldl_escapeHtmlStep_clean : ∀ (cs : List Char) (acc : String), (∀ c ∈ cs, isHtmlSpecial c = false) → cs.foldl escapeHtmlStep acc = acc ++ String.ofList cs
  | [], _, _ => String.append_empty.symm
  | c :: cs, acc, h => by simp only [List.foldl_cons, escapeHtmlStep_clean acc c (h c (.head _)), foldl_escapeHtmlStep_clean cs (acc.push c) (fun x hx => h x (.tail _ hx)), str_push_ofList]

private theorem escapeHtmlStep_special_byte (acc : String) (c : Char) (hsp : isHtmlSpecial c = true) :
    let b := UInt8.ofNat c.toNat
    acc ++ (if b == 38 then "&amp;" else if b == 60 then "&lt;" else if b == 62 then "&gt;" else if b == 34 then "&quot;" else "&#39;") = escapeHtmlStep acc c := by
  simp only [isHtmlSpecial, isMarkupOrQuote, Bool.or_eq_true, beq_iff_eq] at hsp; rcases hsp with rfl | (((rfl | rfl) | rfl) | rfl) <;> rfl

private theorem escapeHtmlLoop_eq (s : String) (cs : List Char) (pos : Nat) (acc : String) (hs : SplitAt s pos cs) (h0 : pos = 0 → cs = s.toList) :
    escapeHtmlLoop s pos acc = cs.foldl escapeHtmlStep acc := by
  have hlo : ∀ c : Char, c.toNat ≤ 127 → isHtmlSpecialByte (UInt8.ofNat c.toNat) = isHtmlSpecial c := char_forall_le127 (by decide)
  induction hlen : cs.length using Nat.strongRecOn generalizing cs pos acc with | ind _ ih =>
    have ⟨mid, rest, hEq, hmid, hscan, hsRest, hextr, hend⟩ := scanByteUntil_spec s isHtmlSpecialByte isHtmlSpecial
      (fun b hb => by simp only [isHtmlSpecialByte, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact .inl (.inl (show ¬ b.toNat ≤ 62 by omega))) hlo isHtmlSpecial_hi cs pos hs
    have hseg : (if pos < pos + utf8Len mid then acc ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨pos + utf8Len mid⟩ else acc) = acc ++ String.ofList mid := by
      cases mid with | nil => simp only [utf8Len_nil, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte, String.ofList_nil, String.append_empty] | cons c _ => have := Char.utf8Size_pos c; rw [ite_eq_left (by simp only [utf8Len_cons]; omega), hextr]
    unfold escapeHtmlLoop; rw [hscan]; dsimp only
    rcases hend with ⟨rfl, hendEq⟩ | ⟨c, tl, hlt, rfl, hcle, hqc, hb⟩
    · rw [dite_eq_right (by omega), hEq, List.append_nil, foldl_escapeHtmlStep_clean mid acc hmid]
      split; · rw [show mid = s.toList by rw [← List.append_nil mid, ← hEq]; exact h0 (beq_iff_eq.1 ‹_›), String.ofList_toList]
      exact hseg
    · rw [dite_eq_left hlt, hseg, show s.getUTF8Byte ⟨pos + utf8Len mid⟩ hlt = UInt8.ofNat c.toNat from hb, ← foldl_escapeHtmlStep_clean mid acc hmid, escapeHtmlStep_special_byte _ c hqc,
          ih tl.length (by rw [← hlen, hEq, List.length_append, List.length_cons]; omega) tl (pos + utf8Len mid + 1) _ (splitAt_step_ascii_one hsRest hcle) (fun _ => by omega) rfl, hEq, List.foldl_append, List.foldl_cons]

private theorem escapeHtml_eq_foldl (s : String) : escapeHtml s = s.toList.foldl escapeHtmlStep "" := by
  unfold escapeHtml; dsimp only; rw [Str.toChars_eq_toList]; cases h : s.toList.any isHtmlSpecial
  · simp only [Bool.not_false, ↓reduceIte, foldl_escapeHtmlStep_clean s.toList "" fun c hc => Bool.eq_false_iff.2 (List.any_eq_false.1 h c hc), String.empty_append, String.ofList_toList]
  · simp

theorem escapeHtmlAcc_eq (acc s : String) : escapeHtmlAcc acc s = acc ++ escapeHtml s := by
  unfold escapeHtmlAcc; by_cases h0 : (s.utf8ByteSize == 0) = true
  · rw [ite_eq_left h0]; obtain rfl : s = "" := String.ext ((splitAt_nil_iff (splitAt_zero s)).2 (beq_iff_eq.1 h0).symm); simp [escapeHtml, Str.toChars_empty]
  · rw [ite_eq_right h0, escapeHtmlLoop_eq s s.toList 0 acc (splitAt_zero s) (fun _ => rfl), escapeHtml_eq_foldl]; simpa using foldl_escapeHtmlStep_append s.toList acc ""

private theorem escapeHtml_append (a b : String) : escapeHtml (a ++ b) = escapeHtml a ++ escapeHtml b := by
  rw [escapeHtml_eq_foldl, escapeHtml_eq_foldl, escapeHtml_eq_foldl, String.toList_append, List.foldl_append]
  simpa using foldl_escapeHtmlStep_append b.toList (a.toList.foldl escapeHtmlStep "") ""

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
  unfold escapeHtml; dsimp only; rw [Str.toChars_eq_toList]; cases h : s.toList.any isHtmlSpecial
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

def sanitizeKey (k : String) : String := let cs := Str.toChars k; if cs.all isKeyChar then k else String.ofList (cs.filter isKeyChar)
def sanitizeKeyFast (k : String) : String :=
  if allAsciiBytes k isKeyByte then k else k.foldl (fun acc c => if isKeyChar c then acc.push c else acc) ""

private theorem foldl_filterPush_eq (p : Char → Bool) (cs : List Char) (acc : String) :
    cs.foldl (fun a c => if p c then a.push c else a) acc = acc ++ String.ofList (cs.filter p) := by
  induction cs generalizing acc with | nil => simp | cons c _ ih => simp only [List.foldl_cons, List.filter_cons]; cases p c <;> simp [ih]; ext; simp

@[csimp] theorem sanitizeKey_eq_sanitizeKeyFast : @sanitizeKey = @sanitizeKeyFast := by
  funext k; unfold sanitizeKey sanitizeKeyFast
  have h2 : k.foldl (fun acc c => if isKeyChar c then acc.push c else acc) "" = String.ofList (k.toList.filter isKeyChar) := by
    rw [show k.foldl (fun acc c => if isKeyChar c then acc.push c else acc) "" = k.toList.foldl (fun acc c => if isKeyChar c then acc.push c else acc) "" by simp, foldl_filterPush_eq]; simp
  rw [Str.toChars_eq_toList, allAsciiBytes_isKeyByte, h2]

theorem sanitizeKey_safe (k : String) : ∀ c ∈ (sanitizeKey k).toList, isKeyChar c = true := by
  unfold sanitizeKey; dsimp only; rw [Str.toChars_eq_toList]; cases h : k.toList.all isKeyChar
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
    (renderAttr hs (.attr k v)).1 = "" := by simp [renderAttr, isSafeRenderedKey, Str.toChars_eq_toList, hon]
theorem renderAttr_blocks_srcdoc (hs : Array msg) (k v : String) (hsd : asciiLower (sanitizeKey k) = "srcdoc") :
    (renderAttr hs (.attr k v)).1 = "" := by simp [renderAttr, isSafeRenderedKey, Str.toChars_eq_toList, hsd]
theorem renderAttr_blocks_unsafe_url (hs : Array msg) (k v : String) (hurl : isUrlAttrName (sanitizeKey k) = true) (hbad : isSafeUrl v = false) :
    (renderAttr hs (.attr k v)).1 = "" := by simp [renderAttr, hurl, hbad]

def renderAttrs (hs : Array msg) : List (Attr msg) → String × Array msg
  | [] => ("", hs) | a :: as => let (s1, hs1) := renderAttr hs a; let (s2, hs2) := renderAttrs hs1 as; (s1 ++ s2, hs2)

def renderElement (renderKids : Array msg → String × Array msg) (hs : Array msg) (tag : String) (attrs : List (Attr msg)) (children : List (Html msg)) : String × Array msg :=
  let (attrStr, hs1) := renderAttrs hs (normalizeAttrs attrs)
  if isRawTextTag tag then (s!"<{tag}{attrStr}>{escapeRawText (String.join (children.map fun | .text s => s | _ => ""))}</{tag}>", hs1)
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

def renderSafeAttrAcc (acc k v : String) : String :=
  let sk := sanitizeKey k
  if !isSafeRenderedKey sk || (isUrlAttrName sk && !isSafeUrl v) then acc else (escapeHtmlAcc (((acc.push ' ') ++ sk) ++ "=\"") v).push '"'

def renderPureAttrAcc (acc : String) : Attr msg → String
  | .cls c => (escapeHtmlAcc (acc ++ " class=\"") c).push '"'
  | .attr k v | .signalAttr _ k v => renderSafeAttrAcc acc k v
  | .flag k present => let sk := sanitizeKey k; if !present || !isSafeRenderedKey sk then acc else ((((acc.push ' ') ++ sk) ++ "=\"") ++ sk).push '"'
  | .key _ | .onValue _ _ => acc
  | .localCell key comp _ _ _ => (escapeHtmlAcc (acc ++ " data-qed-local=\"") (localKey comp key)).push '"'
  | .signalBind name => (escapeHtmlAcc (acc ++ " data-qed-signal=\"") name).push '"'
  | .on .. | .signalOn .. => acc

@[inline] def appendSmallNat (acc : String) (n : Nat) : String :=
  if n < 10 then acc.push (Char.ofNat (48 + n)) else acc ++ toString n

private theorem appendSmallNat_eq (acc : String) (n : Nat) : appendSmallNat acc n = acc ++ toString n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rw [appendSmallNat, ite_eq_left (by decide), push_eq_append_r]; rfl
  | k + 10 => rw [appendSmallNat, ite_eq_right (by omega)]

@[inline] def renderOnAttrAcc (acc event : String) (idx : Nat) : String × Bool :=
  let ev := sanitizeKey event
  if ev.isEmpty then (acc, false) else ((appendSmallNat (((acc ++ " data-qed-on-") ++ ev) ++ "=\"") idx).push '"', true)

@[inline] def renderAttrAcc (hs : Array msg) (acc : String) : Attr msg → String × Array msg
  | .on event m | .signalOn _ event m => let (acc', ok) := renderOnAttrAcc acc event hs.size; (acc', if ok then hs.push m else hs)
  | a => (renderPureAttrAcc acc a, hs)

@[inline] def renderAttrStrAcc (n : Nat) (acc : String) : Attr msg → String × Nat
  | .on event _ | .signalOn _ event _ => let (acc', ok) := renderOnAttrAcc acc event n; (acc', if ok then n + 1 else n)
  | a => (renderPureAttrAcc acc a, n)

private theorem renderAttrAcc_eq (hs : Array msg) (acc : String) (a : Attr msg) : renderAttrAcc hs acc a = (acc ++ (renderAttr hs a).1, (renderAttr hs a).2) := by
  cases a <;> unfold renderAttrAcc renderAttr <;> dsimp only [renderPureAttrAcc, renderSafeAttrAcc, renderOnAttrAcc]
  all_goals (try split) <;> simp only [escapeHtmlAcc_eq, appendSmallNat_eq, push_eq_append_r, show String.singleton '"' = "\"" from rfl, show String.singleton ' ' = " " from rfl, toString_string, String.append_assoc, String.append_empty, ↓reduceIte, Bool.false_eq_true]

private theorem renderAttrStrAcc_eq (hs : Array msg) (acc : String) (a : Attr msg) :
    renderAttrStrAcc hs.size acc a = ((renderAttrAcc hs acc a).1, (renderAttrAcc hs acc a).2.size) := by
  cases a <;> simp only [renderAttrStrAcc, renderAttrAcc, renderOnAttrAcc]; all_goals (split <;> simp)

@[inline] def appendOptCls (acc : String) (c : @& String) : String :=
  if c == "" then acc else (escapeHtmlAcc (acc ++ " class=\"") c).push '"'

@[inline] def Attr.cls? : Attr msg → Option String | .cls c => some c | _ => none
@[inline] def Attr.isCls : Attr msg → Bool | .cls _ => true | _ => false

def renderAllClassesLoop {msg : Type} (acc : String) (opened : Bool) (attrs : @& List (Attr msg)) : String :=
  match attrs with
  | [] => if opened then acc.push '"' else acc
  | a :: rest => match a.cls? with
      | some c => if c == "" then renderAllClassesLoop acc opened rest
          else renderAllClassesLoop (escapeHtmlAcc (if opened then acc.push ' ' else acc ++ " class=\"") c) true rest
      | none => renderAllClassesLoop acc opened rest

def hasLaterKey {msg : Type} (k : @& String) (attrs : @& List (Attr msg)) : Bool :=
  match attrs with | [] => false | a :: rest => (a.key? == some k) || hasLaterKey k rest

@[specialize step] def renderNonClassAttrsWith {msg σ : Type} (step : σ → String → Attr msg → String × σ)
    (st : σ) (acc : String) (attrs : @& List (Attr msg)) : String × σ :=
  match attrs with
  | [] => (acc, st)
  | a :: rest =>
      if a.isCls then renderNonClassAttrsWith step st acc rest
      else match a.key? with
        | some k => if hasLaterKey k rest then renderNonClassAttrsWith step st acc rest else let (acc', st') := step st acc a; renderNonClassAttrsWith step st' acc' rest
        | none => let (acc', st') := step st acc a; renderNonClassAttrsWith step st' acc' rest

@[inline] def appendTwoCls (acc : String) (c1 c2 : @& String) : String :=
  if c1 == "" then appendOptCls acc c2 else if c2 == "" then (escapeHtmlAcc (acc ++ " class=\"") c1).push '"'
  else (escapeHtmlAcc ((escapeHtmlAcc (acc ++ " class=\"") c1).push ' ') c2).push '"'

@[inline] def renderElemAttrsWith {msg σ : Type} (step : σ → String → Attr msg → String × σ)
    (st : σ) (acc0 : String) (attrs : @& List (Attr msg)) : String × σ :=
  match attrs with
  | [] => (acc0, st)
  | [a] => match a.cls? with | some c => (appendOptCls acc0 c, st) | none => step st acc0 a
  | [a, b] => match a.cls?, b.cls? with
      | some c1, some c2 => (appendTwoCls acc0 c1 c2, st)
      | some c, none => step st (appendOptCls acc0 c) b
      | none, some c => step st (appendOptCls acc0 c) a
      | none, none => renderNonClassAttrsWith step st acc0 [a, b]
  | a :: b :: c :: rest => let as := a :: b :: c :: rest; renderNonClassAttrsWith step st (renderAllClassesLoop acc0 false as) as

def renderElemAttrsAcc (hs : Array msg) (acc : String) (attrs : List (Attr msg)) : String × Array msg := renderElemAttrsWith renderAttrAcc hs acc attrs
def renderElemAttrsStrAcc (n : Nat) (acc : String) (attrs : List (Attr msg)) : String × Nat := renderElemAttrsWith renderAttrStrAcc n acc attrs

private theorem Attr.cls?_some {a : Attr msg} {c : String} (h : a.cls? = some c) : a = .cls c := by cases a <;> cases h; rfl
private theorem Attr.isCls_of_cls?_none {a : Attr msg} (h : a.cls? = none) : a.isCls = false := by cases a with | cls _ => cases h | _ => rfl
private theorem Attr.filter_eq_not_isCls (a : Attr msg) : (match a with | .cls _ => false | _ => true) = !a.isCls := by cases a <;> rfl
private theorem Attr.cls?_eq_filterMap (a : Attr msg) : (match a with | .cls c => some c | _ => none) = a.cls? := by cases a <;> rfl

private theorem hasLaterKey_eq {msg : Type} (k : String) : ∀ (as : List (Attr msg)),
    hasLaterKey k as = (as.filter (!·.isCls)).any (·.key? == some k)
  | [] => rfl
  | a :: rest => by unfold hasLaterKey; cases a <;> simp only [Attr.isCls, Attr.key?, Bool.not_true, Bool.not_false, List.filter_cons, List.any_cons, Bool.false_eq_true, ↓reduceIte, hasLaterKey_eq k rest, show (none == some k) = false from rfl, Bool.false_or]

private theorem intercalate_prepend (sep : String) : ∀ (xs : List String) (a b : String),
    String.intercalate sep ((a ++ b) :: xs) = a ++ String.intercalate sep (b :: xs)
  | [], _, _ => rfl
  | x :: xs, a, b => by
      change String.intercalate sep (((a ++ b) ++ sep ++ x) :: xs) = a ++ String.intercalate sep ((b ++ sep ++ x) :: xs)
      rw [show (a ++ b) ++ sep ++ x = a ++ (b ++ sep ++ x) by simp only [String.append_assoc]]; exact intercalate_prepend sep xs a (b ++ sep ++ x)

private theorem renderAllClassesLoop_eq {msg : Type} : ∀ (attrs : List (Attr msg)) (acc : String) (opened : Bool),
    let cs := (attrs.filterMap Attr.cls?).filter (· != "")
    renderAllClassesLoop acc opened attrs =
      if cs.isEmpty then (if opened then acc.push '"' else acc)
      else if opened then (acc.push ' ' ++ escapeHtml (String.intercalate " " cs)).push '"' else (acc ++ " class=\"" ++ escapeHtml (String.intercalate " " cs)).push '"'
  | [], _, opened => by cases opened <;> rfl
  | a :: rest, acc, opened => by
      unfold renderAllClassesLoop; simp only [List.filterMap_cons]
      rcases (by cases a.cls? <;> simp : a.cls? = none ∨ ∃ c, a.cls? = some c) with ha | ⟨c, ha⟩
      · simp only [ha]; exact renderAllClassesLoop_eq rest acc opened
      · simp only [ha]; by_cases hc : (c == "") = true
        · rw [ite_eq_left hc]; simpa only [List.filter_cons, show (c != "") = false by simp [bne, hc], Bool.false_eq_true, ↓reduceIte] using renderAllClassesLoop_eq rest acc opened
        · rw [ite_eq_right hc]; have hih := renderAllClassesLoop_eq rest (escapeHtmlAcc (if opened then acc.push ' ' else acc ++ " class=\"") c) true
          simp only [List.filter_cons, show (c != "") = true by simp [bne, Bool.eq_false_iff.2 hc], ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
          cases hcs : ((rest.filterMap Attr.cls?).filter (· != "")) with
          | nil => simp only [hcs, List.isEmpty_nil, ↓reduceIte, show String.intercalate " " [c] = c from rfl] at hih ⊢; cases opened <;> simpa only [↓reduceIte, Bool.false_eq_true, escapeHtmlAcc_eq] using hih
          | cons c2 cs2 =>
              simp only [hcs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hih ⊢
              rw [show String.intercalate " " (c :: c2 :: cs2) = c ++ " " ++ String.intercalate " " (c2 :: cs2) from intercalate_prepend " " cs2 (c ++ " ") c2, escapeHtml_append, escapeHtml_append]
              cases opened <;> simpa only [↓reduceIte, Bool.false_eq_true, escapeHtmlAcc_eq, push_eq_append_r, show String.singleton ' ' = " " from rfl, show escapeHtml " " = " " from rfl, String.append_assoc] using hih

private theorem renderNonClassAttrsAcc_eq {msg : Type} : ∀ (attrs : List (Attr msg)) (hs : Array msg) (acc : String),
    let xs := dedupAttrs (attrs.filter (!·.isCls))
    renderNonClassAttrsWith renderAttrAcc hs acc attrs = (acc ++ (renderAttrs hs xs).1, (renderAttrs hs xs).2)
  | [], _, _ => Prod.ext String.append_empty.symm rfl
  | a :: rest, hs, acc => by
      unfold renderNonClassAttrsWith; simp only [List.filter_cons]; cases a.isCls; rotate_left
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; exact renderNonClassAttrsAcc_eq rest hs acc
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, dedupAttrs]
      cases hk : a.key? with
      | none => dsimp only; rw [renderAttrAcc_eq]; dsimp only; rw [renderNonClassAttrsAcc_eq rest]; simp only [renderAttrs, String.append_assoc]
      | some k => dsimp only; rw [← hasLaterKey_eq k rest]; cases hasLaterKey k rest
                  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [renderAttrAcc_eq]; dsimp only; rw [renderNonClassAttrsAcc_eq rest]; simp only [renderAttrs, String.append_assoc]
                  · simp only [↓reduceIte]; exact renderNonClassAttrsAcc_eq rest hs acc

private theorem renderNonClassAttrsStr_eq {msg : Type} : ∀ (attrs : List (Attr msg)) (hs : Array msg) (acc : String),
    renderNonClassAttrsWith renderAttrStrAcc hs.size acc attrs = ((renderNonClassAttrsWith renderAttrAcc hs acc attrs).1, (renderNonClassAttrsWith renderAttrAcc hs acc attrs).2.size)
  | [], _, _ => rfl
  | a :: rest, hs, acc => by
      unfold renderNonClassAttrsWith; cases a.isCls; rotate_left; · simp only [↓reduceIte]; exact renderNonClassAttrsStr_eq rest hs acc
      simp only [Bool.false_eq_true, ↓reduceIte]; cases hk : a.key? with
      | none => simp only [renderAttrStrAcc_eq]; exact renderNonClassAttrsStr_eq rest _ _
      | some k => dsimp only; cases hasLaterKey k rest <;> simp only [Bool.false_eq_true, ↓reduceIte, renderAttrStrAcc_eq] <;> exact renderNonClassAttrsStr_eq rest _ _

private theorem renderElemAttrsAcc_eq (hs : Array msg) (acc : String) (attrs : List (Attr msg)) :
    renderElemAttrsAcc hs acc attrs = (acc ++ (renderAttrs hs (normalizeAttrs attrs)).1, (renderAttrs hs (normalizeAttrs attrs)).2) := by
  have hgen (as : List (Attr msg)) : renderNonClassAttrsWith renderAttrAcc hs (renderAllClassesLoop acc false as) as = (acc ++ (renderAttrs hs (normalizeAttrs as)).1, (renderAttrs hs (normalizeAttrs as)).2) := by
    have hnorm : normalizeAttrs as =
        (let cs := (as.filterMap Attr.cls?).filter (· != ""); (if cs.isEmpty then [] else [Attr.cls (String.intercalate " " cs)]) ++ dedupAttrs (as.filter (!·.isCls))) := by
      unfold normalizeAttrs; dsimp only
      have h1 : ∀ f : Attr msg → Option String, (∀ x, f x = x.cls?) → as.filterMap f = as.filterMap Attr.cls? := fun f hf => by
        induction as with | nil => rfl | cons x _ ih => simp [List.filterMap_cons, hf x, ih]
      have h2 : ∀ f : Attr msg → Bool, (∀ x, f x = !x.isCls) → as.filter f = as.filter (!·.isCls) := fun f hf => by
        clear h1; induction as with | nil => rfl | cons x _ ih => simp [List.filter_cons, hf x, ih]
      rw [h1 _ (fun x => by cases x <;> rfl), h2 _ (fun x => by cases x <;> rfl)]
    rw [renderNonClassAttrsAcc_eq, renderAllClassesLoop_eq as acc false, hnorm]; dsimp only
    cases ((as.filterMap Attr.cls?).filter (· != "")).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, renderAttrs, renderAttr, push_eq_append_r, show String.singleton '"' = "\"" from rfl, toString_string, String.append_assoc]
    · simp only [↓reduceIte, Bool.false_eq_true, List.nil_append]
  have hcls (c : String) (r : List (Attr msg)) (hr : ∀ x ∈ r, x.cls? = none) : appendOptCls acc c = renderAllClassesLoop acc false (.cls c :: r) := by
    have hnil (a : String) : ∀ o : Bool, renderAllClassesLoop a o r = if o then a.push '"' else a := by induction r with | nil => intro _; rfl | cons x _ ih => intro o; rw [renderAllClassesLoop, hr x (.head _)]; exact ih (fun y hy => hr y (.tail _ hy)) o
    unfold appendOptCls; rw [renderAllClassesLoop, show (Attr.cls c : Attr msg).cls? = some c from rfl]; cases h : (c == "") <;> simp only [h, ↓reduceIte, Bool.false_eq_true, hnil]
  have hcls2 (c1 c2 : String) : appendTwoCls acc c1 c2 = renderAllClassesLoop acc false ([.cls c1, .cls c2] : List (Attr msg)) := by
    unfold appendTwoCls appendOptCls; cases h1 : (c1 == "") <;> cases h2 : (c2 == "") <;> simp only [renderAllClassesLoop, Attr.cls?, h1, h2, ↓reduceIte, Bool.false_eq_true]
  have hstep1 {a : Attr msg} (h : a.cls? = none) (a0 : String) : renderNonClassAttrsWith renderAttrAcc hs a0 [a] = renderAttrAcc hs a0 a := by unfold renderNonClassAttrsWith; rw [Attr.isCls_of_cls?_none h]; cases a.key? <;> rfl
  have hstep2 {a : Attr msg} (h : a.cls? = none) (c : String) (a0 : String) : renderNonClassAttrsWith renderAttrAcc hs a0 [a, .cls c] = renderAttrAcc hs a0 a := by
    unfold renderNonClassAttrsWith; rw [Attr.isCls_of_cls?_none h]; cases a.key? <;> (simp only [hasLaterKey, Attr.key?, Bool.false_eq_true, ↓reduceIte]; rfl)
  unfold renderElemAttrsAcc renderElemAttrsWith
  match attrs with
  | [] => exact Prod.ext String.append_empty.symm rfl
  | [a] => dsimp only; cases ha : a.cls? with
      | some c => obtain rfl := Attr.cls?_some ha; dsimp only; rw [hcls c [] nofun]; exact hgen [.cls c]
      | none => dsimp only; rw [← hgen [a], renderAllClassesLoop, ha, renderAllClassesLoop]; exact (hstep1 ha acc).symm
  | [a, b] => dsimp only; cases ha : a.cls? with
      | some c1 => cases hb : b.cls? with
          | some c2 => obtain rfl := Attr.cls?_some ha; obtain rfl := Attr.cls?_some hb; dsimp only; rw [hcls2 c1 c2]; exact hgen [.cls c1, .cls c2]
          | none => obtain rfl := Attr.cls?_some ha; dsimp only; rw [← hstep1 hb, hcls c1 [b] fun _ hm => List.mem_singleton.1 hm ▸ hb]; exact hgen [.cls c1, b]
      | none => cases hb : b.cls? with
          | some c2 => obtain rfl := Attr.cls?_some hb; dsimp only; rw [← hstep2 ha c2, show appendOptCls acc c2 = renderAllClassesLoop acc false [a, .cls c2] by unfold renderAllClassesLoop; rw [ha]; exact hcls c2 [] nofun]; exact hgen [a, .cls c2]
          | none => dsimp only; rw [← hgen [a, b], renderAllClassesLoop, ha, renderAllClassesLoop, hb, renderAllClassesLoop]; rfl
  | _ :: _ :: _ :: _ => exact hgen _

private theorem renderElemAttrsWith_str_eq (hs : Array msg) (acc : String) (attrs : List (Attr msg)) :
    renderElemAttrsWith renderAttrStrAcc hs.size acc attrs = ((renderElemAttrsWith renderAttrAcc hs acc attrs).1, (renderElemAttrsWith renderAttrAcc hs acc attrs).2.size) := by
  unfold renderElemAttrsWith; match attrs with
  | [] => rfl | [a] => dsimp only; cases a.cls? with | some _ => rfl | none => exact renderAttrStrAcc_eq hs acc a
  | [a, b] => dsimp only; cases a.cls? <;> cases b.cls? <;> first | rfl | exact renderAttrStrAcc_eq hs _ _ | exact renderNonClassAttrsStr_eq [a, b] hs acc
  | _ :: _ :: _ :: _ => exact renderNonClassAttrsStr_eq _ hs _

/-- Fast tag classifier: `0` = normal, `1` = void, `2` = raw (`style`/`script`), `3` = `textarea`. -/
@[inline] def tagRenderKind (tag : @& String) : UInt8 :=
  match tag.utf8ByteSize with
  | 2 => if tag == "br" || tag == "hr" then 1 else 0
  | 3 => if tag == "img" || tag == "col" || tag == "wbr" then 1 else 0
  | 4 => if tag == "meta" || tag == "link" || tag == "area" || tag == "base" then 1 else 0
  | 5 => if isRawTextTag tag then 2 else if tag == "input" || tag == "embed" || tag == "track" then 1 else 0
  | 6 => if isRawTextTag tag then 2 else if tag == "source" then 1 else 0
  | 8 => if tag == "textarea" then 3 else 0
  | _ => 0

private theorem tagRenderKind_eq (tag : String) :
    tagRenderKind tag = if isRawTextTag tag then 2 else if isVoidTag tag then 1 else if tag == "textarea" then 3 else 0 := by
  rw [isVoidTag_eq_fast]
  by_cases hraw : isRawTextTag tag = true
  · rw [ite_eq_left hraw]
    by_cases h5 : tag.utf8ByteSize = 5
    · unfold tagRenderKind; simp only [h5, hraw, ↓reduceIte]
    · by_cases h6 : tag.utf8ByteSize = 6
      · unfold tagRenderKind; simp only [h6, hraw, ↓reduceIte]
      · unfold isRawTextTag at hraw; dsimp only at hraw; split at hraw <;> first | (exfalso; omega) | cases hraw
  · rw [ite_eq_right hraw]
    have hrawF : isRawTextTag tag = false := Bool.eq_false_iff.2 hraw
    by_cases h : tag ∈ ["textarea", "br", "hr", "col", "img", "wbr", "area", "base", "link", "meta", "embed", "input", "track", "source"]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      have hne {s : String} (hn : tag ≠ s) : (tag == s) = false := beq_eq_false_iff_ne.2 hn
      rcases h with ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      rw [show tagRenderKind tag = 0 by unfold tagRenderKind; simp only [hrawF, hne h3, hne h4, hne h5, hne h6, hne h7, hne h8, hne h9, hne h10, hne h11, hne h12, hne h13, hne h14, hne h15, hne h16, Bool.or_false, Bool.false_eq_true, ↓reduceIte]; split <;> rfl,
          show isVoidTagFast tag = false by unfold isVoidTagFast; simp only [hne h4, hne h5, hne h6, hne h7, hne h8, hne h9, hne h10, hne h11, hne h12, hne h13, hne h14, hne h15, hne h16, Bool.or_false]; split <;> rfl, hne h3]; rfl

mutual
  @[specialize step] def renderNodeWith {msg σ : Type} (step : σ → String → Attr msg → String × σ) (st : σ) (acc : String) : Html msg → String × σ
    | .text s => (escapeHtmlAcc acc s, st)
    | .element tag attrs children =>
        let (acc1, st1) := renderElemAttrsWith step st ((acc.push '<') ++ tag) attrs; let kind := tagRenderKind tag
        if kind == 0 then match children with
          | [] => (((acc1 ++ "></") ++ tag).push '>', st1)
          | [.text s] => (((escapeHtmlAcc (acc1.push '>') s ++ "</") ++ tag).push '>', st1)
          | cs => let (acc2, st2) := renderChildrenWith step st1 (acc1.push '>') cs; (((acc2 ++ "</") ++ tag).push '>', st2)
        else if kind == 1 then (acc1.push '>', st1)
        else if kind == 2 then (((((acc1.push '>') ++ escapeRawText (String.join (children.map fun | .text s => s | _ => ""))) ++ "</") ++ tag).push '>', st1)
        else
          let (childStr, st2) := renderChildrenWith step st1 "" children
          (((((if childStr.front? == some '\n' then (acc1.push '>').push '\n' else acc1.push '>') ++ childStr) ++ "</") ++ tag).push '>', st2)
  @[specialize step] def renderChildrenWith {msg σ : Type} (step : σ → String → Attr msg → String × σ) (st : σ) (acc : String) : List (Html msg) → String × σ
    | [] => (acc, st) | c :: cs => let (acc', st') := renderNodeWith step st acc c; renderChildrenWith step st' acc' cs
end

def renderNodeAcc (hs : Array msg) (acc : String) (h : Html msg) : String × Array msg := renderNodeWith renderAttrAcc hs acc h
def renderChildrenAcc (hs : Array msg) (acc : String) (cs : List (Html msg)) : String × Array msg := renderChildrenWith renderAttrAcc hs acc cs

mutual
  theorem renderNodeAcc_eq (hs : Array msg) (acc : String) (h : Html msg) : renderNodeAcc hs acc h = (acc ++ (renderNode hs h).1, (renderNode hs h).2) := by
    cases h with
    | text _ => simp only [renderNodeAcc, renderNodeWith, renderNode, escapeHtmlAcc_eq]
    | element tag _ children =>
        unfold renderNodeAcc renderNodeWith renderNode renderElement
        rw [show renderElemAttrsWith renderAttrAcc hs _ _ = renderElemAttrsAcc hs _ _ from rfl, renderElemAttrsAcc_eq, tagRenderKind_eq]
        have hlt : String.singleton '<' = "<" := rfl; have hgt : String.singleton '>' = ">" := rfl; have hnl : String.singleton '\n' = "\n" := rfl
        have hch (h : Array msg) (a : String) (cs : List (Html msg)) : renderChildrenWith renderAttrAcc h a cs = renderChildrenAcc h a cs := rfl
        cases isRawTextTag tag
        · cases isVoidTag tag
          · cases (tag == "textarea")
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, show ((0 : UInt8) == 0) = true from rfl]
              match children with
              | [] => simp only [renderChildren, push_eq_append_r, hlt, hgt, toString_string, String.append_empty, String.append_assoc]; rfl
              | [.text _] => simp only [renderChildren, renderNode, escapeHtmlAcc_eq, push_eq_append_r, hlt, hgt, toString_string, String.append_empty, String.append_assoc]
              | [.element _ _ _] | _ :: _ :: _ => simp only [hch, renderChildrenAcc_eq, push_eq_append_r, hlt, hgt, toString_string, String.append_assoc]
            · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_and, show ((3 : UInt8) == 0) = false from rfl, show ((3 : UInt8) == 1) = false from rfl, show ((3 : UInt8) == 2) = false from rfl, hch, renderChildrenAcc_eq, String.empty_append]; split <;> simp only [push_eq_append_r, hlt, hgt, hnl, toString_string, String.append_assoc]
          · simp only [↓reduceIte, Bool.false_eq_true, show ((1 : UInt8) == 0) = false from rfl, show ((1 : UInt8) == 1) = true from rfl, push_eq_append_r, hlt, hgt, toString_string, String.append_assoc]
        · simp only [↓reduceIte, Bool.false_eq_true, show ((2 : UInt8) == 0) = false from rfl, show ((2 : UInt8) == 1) = false from rfl, show ((2 : UInt8) == 2) = true from rfl, push_eq_append_r, hlt, hgt, toString_string, String.append_assoc]
  theorem renderChildrenAcc_eq (hs : Array msg) (acc : String) (cs : List (Html msg)) : renderChildrenAcc hs acc cs = (acc ++ (renderChildren hs cs).1, (renderChildren hs cs).2) := by
    cases cs with | nil => simp [renderChildrenAcc, renderChildrenWith, renderChildren] | cons _ _ => simp only [renderChildrenAcc, renderChildrenWith, renderChildren]; rw [show renderNodeWith renderAttrAcc hs acc _ = renderNodeAcc hs acc _ from rfl, renderNodeAcc_eq, show renderChildrenWith renderAttrAcc _ _ _ = renderChildrenAcc _ _ _ from rfl, renderChildrenAcc_eq, String.append_assoc]
end

mutual
  private theorem renderNodeWith_str_eq (hs : Array msg) (acc : String) (h : Html msg) :
      renderNodeWith renderAttrStrAcc hs.size acc h = ((renderNodeWith renderAttrAcc hs acc h).1, (renderNodeWith renderAttrAcc hs acc h).2.size) := by
    cases h with | text _ => rfl | element tag _ children =>
      unfold renderNodeWith; dsimp only; rw [renderElemAttrsWith_str_eq]
      cases (tagRenderKind tag == 0)
      · cases (tagRenderKind tag == 1)
        · cases (tagRenderKind tag == 2) <;> simp only [Bool.false_eq_true, ↓reduceIte, renderChildrenWith_str_eq]
        · simp only [↓reduceIte, Bool.false_eq_true]
      · simp only [↓reduceIte]; match children with | [] => rfl | [.text _] => rfl | [.element _ _ _] | _ :: _ :: _ => simp only [renderChildrenWith_str_eq]
  private theorem renderChildrenWith_str_eq (hs : Array msg) (acc : String) (cs : List (Html msg)) :
      renderChildrenWith renderAttrStrAcc hs.size acc cs = ((renderChildrenWith renderAttrAcc hs acc cs).1, (renderChildrenWith renderAttrAcc hs acc cs).2.size) := by
    cases cs with | nil => rfl | cons _ _ => simp only [renderChildrenWith, renderNodeWith_str_eq]; exact renderChildrenWith_str_eq _ _ _
end

def renderNodeFast (hs : Array msg) (h : Html msg) : String × Array msg := renderNodeAcc hs "" h
@[csimp] theorem renderNode_eq_renderNodeFast : @renderNode = @renderNodeFast := by funext _ hs h; simpa [renderNodeFast] using (renderNodeAcc_eq hs "" h).symm
def renderChildrenFast (hs : Array msg) (cs : List (Html msg)) : String × Array msg := renderChildrenAcc hs "" cs
@[csimp] theorem renderChildren_eq_renderChildrenFast : @renderChildren = @renderChildrenFast := by funext _ hs cs; simpa [renderChildrenFast] using (renderChildrenAcc_eq hs "" cs).symm
def Html.render (h : Html msg) : String := (renderNode #[] h).1
def Html.renderFast (h : Html msg) : String := (renderNodeWith renderAttrStrAcc 0 "" h).1
@[csimp] theorem Html.render_eq_renderFast : @Html.render = @Html.renderFast := by
  funext _ h; unfold Html.render Html.renderFast
  have h1 := congrArg Prod.fst (renderNodeWith_str_eq (#[] : Array _) "" h); have h2 := congrArg Prod.fst (renderNodeAcc_eq (#[] : Array _) "" h)
  simp only [Array.size_empty, renderNodeAcc, String.empty_append] at h1 h2; rw [h1, h2]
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
  induction cs with | nil => exact ⟨rfl, rfl⟩ | cons c _ ih =>
    rcases ih with ⟨ihF, ihT⟩; cases h : c.textOf? with
    | none => exact ⟨by simpa [hydrateChildrenSpec, coalesceTextRun, h] using ihF, by simpa [hydrateChildrenSpec, dropCurrentTextRun, h] using ihF⟩
    | some s => cases hs : (s == "") <;> exact ⟨by simpa [hydrateChildrenSpec, coalesceTextRun, h, hs] using (by first | exact ihF | exact ihT), by simpa [hydrateChildrenSpec, dropCurrentTextRun, h, hs] using ihT⟩

theorem hydrate_coalesce (cs : List (Html msg)) : hydrateChildrenSpec false cs (coalesceTextRun cs) = cs := (hydrateChildrenSpec_roundtrip cs).1

/-! ## End-to-End Serialization & Valid-Attribute Preservation Closure -/

theorem sanitizeKey_of_safe {k : String} (hk : k.toList.all isKeyChar = true) : sanitizeKey k = k := by simp [sanitizeKey, Str.toChars_eq_toList, hk]

theorem renderAttr_valid_attr (hs : Array msg) {k v : String} (hv : (Attr.attr k v : Attr msg).valid = true) :
    renderAttr hs (.attr k v) = (" " ++ k ++ "=\"" ++ escapeHtml v ++ "\"", hs) := by
  simp only [Attr.valid, Attr.validKeyValue, isSafeAttrName, Str.toChars_eq_toList, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hv
  rcases hv with ⟨⟨hkc, hsafe⟩, hurl⟩
  have hnb : (!isSafeRenderedKey k || isUrlAttrName k && !isSafeUrl v) = false := by cases hu : isUrlAttrName k <;> rcases hurl with huF | hsUrl <;> simp_all
  simp [renderAttr, sanitizeKey_of_safe hkc, hnb]

theorem renderAttr_valid_flag (hs : Array msg) {k : String} (hv : (Attr.flag k true : Attr msg).valid = true) :
    renderAttr hs (.flag k true) = (" " ++ k ++ "=\"" ++ k ++ "\"", hs) := by
  simp only [Attr.valid, isSafeAttrName, Str.toChars_eq_toList, Bool.and_eq_true] at hv; simp [renderAttr, sanitizeKey_of_safe hv.1, hv.2]

theorem renderAttr_valid_on (hs : Array msg) {ev : String} (m : msg) (hv : (Attr.on ev m).valid = true) (hne : ev ≠ "") :
    renderAttr hs (.on ev m) = (" data-qed-on-" ++ ev ++ "=\"" ++ toString hs.size ++ "\"", hs.push m) := by
  simp only [Attr.valid, isSafeAttrName, Str.toChars_eq_toList, Bool.and_eq_true] at hv
  simp [renderAttr, sanitizeKey_of_safe hv.1, Bool.eq_false_iff.2 fun h => hne (String.isEmpty_iff.1 h)]

abbrev NoAngle (c : Char) : Prop := c ≠ '<' ∧ c ≠ '>'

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
      (isStyleTag tag → containsCloseSeq (escapeRawText (String.join (children.map fun | .text s => s | _ => ""))).toList = false) ∧ ∀ c ∈ children, Html.EveryElementSafe c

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
              simp only [Html.EveryElementSafe]; exact ⟨hok.1, hok.2, hattrs, hvoid, fun _ => containsCloseSeq_escapeRawText _, Html.validListIn_everyElementSafe childCtx children hrest⟩
  theorem Html.validListIn_everyElementSafe (ctx : HtmlCtx) : (cs : List (Html msg)) → Html.validListIn ctx cs = true → ∀ c ∈ cs, Html.EveryElementSafe c
    | [], _, _, h => nomatch h
    | y :: ys, hy, x, hx => by simp only [Html.validListIn, Bool.and_eq_true] at hy; exact (List.mem_cons.1 hx).elim (· ▸ Html.validIn_everyElementSafe ctx y hy.1) (Html.validListIn_everyElementSafe ctx ys hy.2 x)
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

end
