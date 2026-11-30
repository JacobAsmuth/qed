import Qed.Html

namespace Qed

structure JsonNumber where
  mantissa : Int
  exponent : Int := 0
deriving Repr, BEq, DecidableEq, Inhabited

def JsonNumber.toInt? (n : JsonNumber) : Option Int :=
  if 0 ≤ n.exponent then some (n.mantissa * (10 ^ n.exponent.toNat))
  else let d : Int := 10 ^ (-n.exponent).toNat; if n.mantissa % d == 0 then some (n.mantissa / d) else none

inductive Json where
  | null | bool (b : Bool) | num (n : JsonNumber) | str (s : String)
  | arr (elems : List Json) | obj (members : List (String × Json))
deriving Inhabited

namespace Json
mutual
  def depth : Json → Nat | .arr es => 1 + maxArr es | .obj ms => 1 + maxObj ms | _ => 0
  def maxArr : List Json → Nat | [] => 0 | e :: es => Nat.max (depth e) (maxArr es)
  def maxObj : List (String × Json) → Nat | [] => 0 | (_, v) :: ms => Nat.max (depth v) (maxObj ms)
end
theorem maxArr_le_iff {k : Nat} : ∀ {es : List Json}, maxArr es ≤ k ↔ ∀ e ∈ es, depth e ≤ k
  | [] => by simp only [maxArr, Nat.zero_le, List.not_mem_nil, false_implies, implies_true]
  | _ :: es => by simp only [maxArr, Nat.max_le, maxArr_le_iff (es := es), List.mem_cons, forall_eq_or_imp]
theorem maxObj_le_iff {k : Nat} : ∀ {ms : List (String × Json)}, maxObj ms ≤ k ↔ ∀ kv ∈ ms, depth kv.2 ≤ k
  | [] => by simp only [maxObj, Nat.zero_le, List.not_mem_nil, false_implies, implies_true]
  | (_, _) :: ms => by simp only [maxObj, Nat.max_le, maxObj_le_iff (ms := ms), List.mem_cons, forall_eq_or_imp]
end Json

def isWs (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def skipWs : List Char → List Char | c :: cs => if isWs c then skipWs cs else c :: cs | [] => []
def takeDigits : List Char → List Char × List Char
  | c :: cs => if isDigit c then let (ds, r) := takeDigits cs; (c :: ds, r) else ([], c :: cs)
  | [] => ([], [])
def digitsToInt (ds : List Char) : Int := (ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0 : Nat)
abbrev hexVal : Char → Option Nat := unhexNat?
def hex4 (a b c d : Char) : Option Nat := do
  return (((← hexVal a) * 16 + (← hexVal b)) * 16 + (← hexVal c)) * 16 + (← hexVal d)
def unescape : Char → Option Char
  | '"' => some '"' | '\\' => some '\\' | '/' => some '/' | 'n' => some '\n'
  | 'r' => some '\r' | 't' => some '\t' | 'b' => some (Char.ofNat 8) | 'f' => some (Char.ofNat 12) | _ => none

def parseStrAux (acc : List Char) : List Char → Except String (String × List Char)
  | [] => .error "unterminated string"
  | c :: rest =>
      if c == '"' then .ok (String.ofList acc.reverse, rest)
      else if c == '\\' then match rest with
        | 'u' :: a :: b :: c :: d :: r => (hex4 a b c d).elim (.error "invalid \\u escape") fun n => parseStrAux (Char.ofNat n :: acc) r
        | e :: r => (unescape e).elim (.error "invalid escape") fun ch => parseStrAux (ch :: acc) r
        | [] => .error "unterminated string"
      else parseStrAux (c :: acc) rest
def parseStr (cs : List Char) : Except String (String × List Char) := parseStrAux [] cs

@[inline] def parseSigned (allowPlus : Bool) (cs : List Char) : Int × List Char × List Char :=
  let (sgn, cs1) : Int × List Char := match cs with
    | c :: r => if c == '-' then (-1, r) else if allowPlus && c == '+' then (1, r) else (1, cs)
    | [] => (1, [])
  let (ds, rest) := takeDigits cs1; (sgn, ds, rest)
def parseFrac : List Char → List Char × List Char | c :: r => if c == '.' then takeDigits r else ([], c :: r) | [] => ([], [])
def parseExp : List Char → Int × List Char
  | c :: r => if c == 'e' || c == 'E' then let (sgn, eds, r2) := parseSigned true r; (sgn * digitsToInt eds, r2) else (0, c :: r)
  | [] => (0, [])
def parseNum (cs : List Char) : Except String (JsonNumber × List Char) :=
  let (sgn, intDs, cs2) := parseSigned false cs
  if intDs.isEmpty then .error "expected a number"
  else let (fracDs, cs3) := parseFrac cs2; let (expVal, cs4) := parseExp cs3
       .ok (⟨sgn * digitsToInt (intDs ++ fracDs), expVal - (fracDs.length : Int)⟩, cs4)

def parseLit : List Char → Except String (Json × List Char)
  | 'n' :: 'u' :: 'l' :: 'l' :: r => .ok (.null, r) | 't' :: 'r' :: 'u' :: 'e' :: r => .ok (.bool true, r)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => .ok (.bool false, r) | _ => .error "unexpected character"

@[inline] def parseContainer {α : Type} (close : Char) (empty : Json) (wrap : α → Json)
    (parseItems : Nat → List Char → Except String (α × List Char)) : Nat → List Char → Except String (Json × List Char)
  | 0, _ => .error "maximum depth exceeded"
  | b + 1, r => match skipWs r with
      | [] => .error "unexpected end of input"
      | c :: r' => if c == close then .ok (empty, r') else (parseItems b (c :: r')).map fun (xs, r'') => (wrap xs, r'')

@[inline] def parseSep {α : Type} (close : Char) (err : String) (step : List Char → Except String (α × List Char))
    (rec : List Char → Except String (List α × List Char)) (cs : List Char) : Except String (List α × List Char) :=
  (step cs).bind fun (v, r) => match skipWs r with
    | [] => .error err
    | c :: r' => if c == ',' then (rec (skipWs r')).map fun (vs, r'') => (v :: vs, r'') else if c == close then .ok ([v], r') else .error err

@[inline] def parseMember (pVal : List Char → Except String (Json × List Char)) (cs : List Char) : Except String ((String × Json) × List Char) :=
  match skipWs cs with
  | '"' :: r => (parseStr r).bind fun (k, r1) => match skipWs r1 with
      | ':' :: r2 => (pVal (skipWs r2)).map fun (v, r3) => ((k, v), r3)
      | _ => .error "expected ':'"
  | _ => .error "expected string key"

mutual
  def parseVal : Nat → Nat → List Char → Except String (Json × List Char)
    | 0, _, _ => .error "out of fuel"
    | fuel + 1, budget, cs => match skipWs cs with
      | [] => .error "unexpected end of input"
      | c :: r =>
          if c == '"' then (parseStr r).map fun (s, r') => (.str s, r')
          else if c == '[' then parseContainer ']' (.arr []) .arr (parseElems fuel) budget r
          else if c == '{' then parseContainer '}' (.obj []) .obj (parseMembers fuel) budget r
          else if c == '-' || isDigit c then (parseNum (c :: r)).map fun (n, r') => (.num n, r')
          else parseLit (c :: r)
  def parseElems : Nat → Nat → List Char → Except String (List Json × List Char)
    | 0, _, _ => .error "out of fuel"
    | fuel + 1, budget, cs => parseSep ']' "expected ',' or ']'" (parseVal fuel budget) (parseElems fuel budget) cs
  def parseMembers : Nat → Nat → List Char → Except String (List (String × Json) × List Char)
    | 0, _, _ => .error "out of fuel"
    | fuel + 1, budget, cs => parseSep '}' "expected ',' or '}'" (parseMember (parseVal fuel budget)) (parseMembers fuel budget) cs
end

private def parseSlow (s : String) (maxDepth : Nat := 64) : Except String Json :=
  let cs := s.toList; (parseVal (cs.length + 1) maxDepth cs).bind fun (j, r) => if (skipWs r).isEmpty then .ok j else .error "trailing characters"
def parse (s : String) (maxDepth : Nat := 64) : Except String Json :=
  let cs := s.toList; (parseVal (cs.length + 1) maxDepth cs).bind fun (j, r) => if (skipWs r).isEmpty then .ok j else .error "trailing characters"
abbrev Json.parse (s : String) (maxDepth : Nat := 64) : Except String Json := Qed.parse s maxDepth
abbrev toHexDigit : Nat → Char := hexDigitLower
def hexEscapeL (n : Nat) : List Char := ['\\', 'u', toHexDigit (n / 4096 % 16), toHexDigit (n / 256 % 16), toHexDigit (n / 16 % 16), toHexDigit (n % 16)]
def escapeCharL : Char → List Char
  | '"' => ['\\', '"'] | '\\' => ['\\', '\\'] | '\n' => ['\\', 'n'] | '\r' => ['\\', 'r'] | '\t' => ['\\', 't']
  | c => if c.toNat < 0x20 then hexEscapeL c.toNat else [c]
def Json.renderStrL (s : String) : List Char := '"' :: (s.toList.flatMap escapeCharL ++ ['"'])

def natDigitsAux (n : Nat) (acc : List Char) : List Char :=
  let acc' := Char.ofNat ('0'.toNat + n % 10) :: acc; if n < 10 then acc' else natDigitsAux (n / 10) acc'
termination_by n
decreasing_by omega

def intCharsL (i : Int) : List Char := (if i < 0 then ['-'] else []) ++ natDigitsAux i.natAbs []
def Json.renderNumL (n : JsonNumber) : List Char := intCharsL n.mantissa ++ (if n.exponent == 0 then [] else 'e' :: intCharsL n.exponent)

namespace Json
mutual
  def renderL : Json → List Char
    | .null => ['n', 'u', 'l', 'l'] | .bool true => ['t', 'r', 'u', 'e'] | .bool false => ['f', 'a', 'l', 's', 'e']
    | .num n => renderNumL n | .str s => renderStrL s
    | .arr es => '[' :: (renderElemsL es ++ [']']) | .obj ms => '{' :: (renderMembersL ms ++ ['}'])
  def renderElemsL : List Json → List Char | [] => [] | [e] => renderL e | e :: x :: xs => renderL e ++ ',' :: renderElemsL (x :: xs)
  def renderMembersL : List (String × Json) → List Char
    | [] => [] | [(k, v)] => renderStrL k ++ ':' :: renderL v | (k, v) :: m :: ms => renderStrL k ++ ':' :: (renderL v ++ ',' :: renderMembersL (m :: ms))
end
def render (j : Json) : String := String.ofList (renderL j)

@[inline] private def needsJsonEscape (c : Char) : Bool := c == '"' || c == '\\' || c.toNat < 0x20
@[inline] private def needsJsonEscapeByte (b : UInt8) : Bool := b == 34 || b == 92 || b < 32
@[inline] private def isStrStopChar (c : Char) : Bool := c == '"' || c == '\\'
@[inline] private def isStrStopByte (b : UInt8) : Bool := b == 34 || b == 92

@[specialize 2] private def scanByteUntil (s : @& String) (p : UInt8 → Bool) (pos : Nat) : Nat :=
  if h : pos < s.utf8ByteSize then
    if p (s.getUTF8Byte ⟨pos⟩ h) then pos else scanByteUntil s p (pos + 1)
  else pos
termination_by s.utf8ByteSize - pos
decreasing_by exact Nat.sub_succ_lt_self s.utf8ByteSize pos h

private theorem scanByteUntil_ge (s : String) (p : UInt8 → Bool) (pos : Nat) : pos ≤ scanByteUntil s p pos := by
  induction hrem : s.utf8ByteSize - pos using Nat.strongRecOn generalizing pos with
  | ind _ ih =>
      unfold scanByteUntil
      by_cases hlt : pos < s.utf8ByteSize
      · rw [dite_eq_left hlt]; split; exact Nat.le_refl _; exact Nat.le_trans (Nat.le_succ pos) (ih _ (by omega) (pos + 1) rfl)
      · rw [dite_eq_right hlt]; exact Nat.le_refl _

private def appendEscapedByte (acc : String) (b : UInt8) : String :=
  if b == 34 then acc ++ "\\\""
  else if b == 92 then acc ++ "\\\\"
  else if b == 10 then acc ++ "\\n"
  else if b == 13 then acc ++ "\\r"
  else if b == 9 then acc ++ "\\t"
  else
    let d := b.toNat
    ((acc ++ "\\u00").push (toHexDigit (d / 16))).push (toHexDigit (d % 16))

private def renderStrEscLoop (s : @& String) (pos : Nat) (acc : String) : String :=
  let hit := scanByteUntil s needsJsonEscapeByte pos
  let acc1 := if pos < hit then acc ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨hit⟩ else acc
  if h : hit < s.utf8ByteSize then
    renderStrEscLoop s (hit + 1) (appendEscapedByte acc1 (s.getUTF8Byte ⟨hit⟩ h))
  else acc1
termination_by s.utf8ByteSize - pos
decreasing_by have := scanByteUntil_ge s needsJsonEscapeByte pos; omega

private def renderStrAcc (s acc : String) : String :=
  let acc1 := acc.push '"'; (if !hasAsciiByte s needsJsonEscapeByte then acc1 ++ s else renderStrEscLoop s 0 acc1).push '"'

private def pushNatAcc (n : Nat) (acc : String) : String :=
  if n < 10 then acc.push (Char.ofNat ('0'.toNat + n))
  else (pushNatAcc (n / 10) acc).push (Char.ofNat ('0'.toNat + n % 10))
termination_by n
decreasing_by omega

private def pushIntAcc (i : Int) (acc : String) : String := pushNatAcc i.natAbs (if i < 0 then acc.push '-' else acc)
private def renderNumAcc (n : JsonNumber) (acc : String) : String :=
  let acc1 := pushIntAcc n.mantissa acc; if n.exponent == 0 then acc1 else pushIntAcc n.exponent (acc1.push 'e')

mutual
  private def renderAcc (acc : String) : Json → String
    | .null => acc ++ "null" | .bool true => acc ++ "true" | .bool false => acc ++ "false"
    | .num n => renderNumAcc n acc | .str s => renderStrAcc s acc
    | .arr es => (renderElemsAcc (acc.push '[') es).push ']' | .obj ms => (renderMembersAcc (acc.push '{') ms).push '}'
  private def renderElemsAcc (acc : String) : List Json → String
    | [] => acc | [e] => renderAcc acc e | e :: x :: xs => renderElemsAcc ((renderAcc acc e).push ',') (x :: xs)
  private def renderMembersAcc (acc : String) : List (String × Json) → String
    | [] => acc | [(k, v)] => renderAcc ((renderStrAcc k acc).push ':') v
    | (k, v) :: m :: ms => renderMembersAcc ((renderAcc ((renderStrAcc k acc).push ':') v).push ',') (m :: ms)
end
def renderFast (j : Json) : String := renderAcc "" j

/-! ### Shared UTF-8 Cursor Lemmas (`SplitAt`, `rawExtract_mid`, `scanByteUntil_spec`) -/

private def utf8Len (cs : List Char) : Nat := (cs.flatMap String.utf8EncodeChar).length
private theorem utf8Len_nil : utf8Len [] = 0 := rfl
private theorem utf8Len_cons (c : Char) (cs : List Char) : utf8Len (c :: cs) = c.utf8Size + utf8Len cs := by
  simp only [utf8Len, List.flatMap_cons, List.length_append, String.length_utf8EncodeChar]
private theorem utf8Len_append (a b : List Char) : utf8Len (a ++ b) = utf8Len a + utf8Len b := by
  simp only [utf8Len, List.flatMap_append, List.length_append]

private theorem rawExtract_go2 : ∀ (mid suf : List Char) (i : Nat),
    String.Pos.Raw.extract.go₂ (mid ++ suf) ⟨i⟩ ⟨i + utf8Len mid⟩ = mid
  | [], [], _ => by unfold String.Pos.Raw.extract.go₂; rfl
  | [], c :: suf, i => by rw [List.nil_append, utf8Len_nil, Nat.add_zero]; unfold String.Pos.Raw.extract.go₂; simp
  | c :: mid, suf, i => by
      have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
      rw [List.cons_append, utf8Len_cons]; unfold String.Pos.Raw.extract.go₂
      rw [ite_eq_right (fun h => by have := congrArg String.Pos.Raw.byteIdx h; dsimp at this; omega)]
      congr 1
      have h1 : (⟨i⟩ : String.Pos.Raw) + c = ⟨i + c.utf8Size⟩ := rfl
      rw [h1, show i + (c.utf8Size + utf8Len mid) = (i + c.utf8Size) + utf8Len mid by omega]
      exact rawExtract_go2 mid suf (i + c.utf8Size)

private theorem rawExtract_go1 : ∀ (pre mid suf : List Char) (i : Nat),
    mid ≠ [] → String.Pos.Raw.extract.go₁ (pre ++ (mid ++ suf)) ⟨i⟩ ⟨i + utf8Len pre⟩ ⟨i + utf8Len pre + utf8Len mid⟩ = mid
  | [], [], _, _, hne => absurd rfl hne
  | [], c :: mid, suf, i, _ => by
      rw [List.nil_append, List.cons_append, utf8Len_nil, Nat.add_zero]; unfold String.Pos.Raw.extract.go₁
      rw [ite_eq_left rfl, ← List.cons_append]; exact rawExtract_go2 (c :: mid) suf i
  | c :: pre, mid, suf, i, hne => by
      have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
      rw [List.cons_append, utf8Len_cons]; unfold String.Pos.Raw.extract.go₁
      rw [ite_eq_right (fun h => by have := congrArg String.Pos.Raw.byteIdx h; dsimp at this; omega)]
      have h1 : (⟨i⟩ : String.Pos.Raw) + c = ⟨i + c.utf8Size⟩ := rfl
      rw [h1, show i + (c.utf8Size + utf8Len pre) = (i + c.utf8Size) + utf8Len pre by omega]
      exact rawExtract_go1 pre mid suf (i + c.utf8Size) hne

private theorem rawExtract_empty (s : String) (p : Nat) : String.Pos.Raw.extract s ⟨p⟩ ⟨p⟩ = "" := by
  unfold String.Pos.Raw.extract; simp

private theorem rawExtract_mid (s : String) (pre mid suf : List Char) (h : s.toList = pre ++ mid ++ suf) :
    String.Pos.Raw.extract s ⟨utf8Len pre⟩ ⟨utf8Len pre + utf8Len mid⟩ = String.ofList mid := by
  unfold String.Pos.Raw.extract; dsimp only
  cases mid with
  | nil => simp [utf8Len_nil]
  | cons c rest =>
      have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
      rw [ite_eq_right (by rw [utf8Len_cons]; omega), h, List.append_assoc]
      congr 1; simpa using rawExtract_go1 pre (c :: rest) suf 0 (List.cons_ne_nil c rest)

private def SplitAt (s : String) (pos : Nat) (cs : List Char) : Prop :=
  ∃ pre : List Char, s.toList = pre ++ cs ∧ utf8Len pre = pos

private theorem str_ba_eq_flatMap (s : String) : s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := by
  rw [← String.ofList_toList (s := s), String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray, String.toList_ofList]

private theorem str_len_bytes (s : String) : s.toByteArray.data.toList.length = s.utf8ByteSize := rfl

private theorem utf8_hi_byte_j (c : Char) (hgt : c.toNat > 127) : ∀ b ∈ String.utf8EncodeChar c, b.toNat ≥ 128 := by
  intro b hb; unfold String.utf8EncodeChar at hb; dsimp only at hb
  by_cases h1 : c.val.toNat ≤ 0x7f; · exact absurd h1 (by change ¬ c.toNat ≤ 127; omega)
  rw [ite_eq_right h1] at hb
  by_cases h2 : c.val.toNat ≤ 0x7ff
  · rw [ite_eq_left h2] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> (rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
  · rw [ite_eq_right h2] at hb
    by_cases h3 : c.val.toNat ≤ 0xffff
    · rw [ite_eq_left h3] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> (rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [ite_eq_right h3] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> (rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)

private theorem utf8_ne_nil_j (c : Char) : String.utf8EncodeChar c ≠ [] := by
  unfold String.utf8EncodeChar; dsimp only; repeat (split <;> try simp)

private theorem splitAt_zero (s : String) : SplitAt s 0 s.toList := ⟨[], rfl, rfl⟩

private theorem splitAt_drop {s : String} {pos : Nat} {cs : List Char} (hs : SplitAt s pos cs) :
    pos ≤ s.utf8ByteSize ∧ s.toByteArray.data.toList.drop pos = cs.flatMap String.utf8EncodeChar := by
  rcases hs with ⟨pre, htl, hlen⟩
  have hba : s.toByteArray.data.toList = pre.flatMap String.utf8EncodeChar ++ cs.flatMap String.utf8EncodeChar := by
    rw [str_ba_eq_flatMap, htl, List.flatMap_append]
  have h1 : (pre.flatMap String.utf8EncodeChar).length = pos := hlen
  refine ⟨by rw [← str_len_bytes, hba, List.length_append, h1]; omega, ?_⟩
  rw [hba, ← h1, List.drop_append_of_le_length (Nat.le_refl _), List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append]

private theorem splitAt_end {s : String} {pos : Nat} {cs : List Char} (hs : SplitAt s pos cs) (he : pos = s.utf8ByteSize) : cs = [] := by
  have ⟨_, hdrop⟩ := splitAt_drop hs
  rw [List.drop_eq_nil_of_le (str_len_bytes s ▸ Nat.le_of_eq he.symm)] at hdrop
  cases cs with | nil => rfl | cons c rest =>
    rw [List.flatMap_cons] at hdrop
    exact absurd (List.append_eq_nil_iff.1 hdrop.symm).1 (utf8_ne_nil_j c)

private theorem splitAt_head_ne_ascii {s : String} {pos : Nat} {c : Char} {r : List Char} (hs : SplitAt s pos (c :: r))
    (hlt : pos < s.utf8ByteSize) (t : Char) (ht : t.toNat ≤ 127)
    (hne : ¬ (s.getUTF8Byte ⟨pos⟩ hlt == UInt8.ofNat t.toNat) = true) : (c == t) = false := by
  by_cases hc : c = t
  · subst hc; have ⟨_, hdrop⟩ := splitAt_drop hs
    have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by unfold String.utf8EncodeChar; dsimp only; exact ite_eq_left (show c.val.toNat ≤ 127 from ht)
    rw [List.drop_eq_getElem_cons (str_len_bytes s ▸ hlt), List.flatMap_cons, he, List.singleton_append] at hdrop
    exact absurd (beq_iff_eq.2 (List.cons.inj hdrop).1) hne
  · exact beq_false_of_ne hc

private theorem splitAt_step_ascii {s : String} {pos : Nat} {cs : List Char} (hs : SplitAt s pos cs)
    (hlt : pos < s.utf8ByteSize) (hb : (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127) :
    ∃ rest, cs = Char.ofNat (s.getUTF8Byte ⟨pos⟩ hlt).toNat :: rest ∧ SplitAt s (pos + 1) rest := by
  rcases hs with ⟨pre, htl, hlen⟩
  have ⟨_, hdrop⟩ := splitAt_drop ⟨pre, htl, hlen⟩
  rw [List.drop_eq_getElem_cons (str_len_bytes s ▸ hlt)] at hdrop
  cases cs with
  | nil => cases hdrop
  | cons c rest =>
      rw [List.flatMap_cons] at hdrop
      have hcle : c.toNat ≤ 127 := by
        by_cases hc : c.toNat ≤ 127; · exact hc
        cases he : String.utf8EncodeChar c with
        | nil => exact absurd he (utf8_ne_nil_j c)
        | cons b0 _ =>
            rw [he, List.cons_append] at hdrop
            have hEq : s.toByteArray.data.toList[pos]'(str_len_bytes s ▸ hlt) = b0 := (List.cons.inj hdrop).1
            have := utf8_hi_byte_j c (by omega) b0 (he ▸ List.mem_cons_self)
            have : b0.toNat ≤ 127 := hEq ▸ hb; omega
      have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by unfold String.utf8EncodeChar; dsimp only; exact ite_eq_left (show c.val.toNat ≤ 127 from hcle)
      rw [he, List.singleton_append] at hdrop
      have hEq : s.getUTF8Byte ⟨pos⟩ hlt = UInt8.ofNat c.toNat := (List.cons.inj hdrop).1
      have hcEq : c = Char.ofNat (s.getUTF8Byte ⟨pos⟩ hlt).toNat := by
        rw [hEq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c.toNat < 256), Char.ofNat_toNat]
      refine ⟨rest, hcEq ▸ rfl, pre ++ [c], by rw [htl, List.append_assoc, List.singleton_append], ?_⟩
      rw [utf8Len_append, hlen, utf8Len_cons, utf8Len_nil, show c.utf8Size = 1 by rw [← String.length_utf8EncodeChar, he]; rfl]

private theorem splitAt_step_char_eq {s : String} {pos : Nat} {cs : List Char} (hs : SplitAt s pos cs)
    (hlt : pos < s.utf8ByteSize) (t : Char) (ht : t.toNat ≤ 127)
    (hb : (s.getUTF8Byte ⟨pos⟩ hlt == UInt8.ofNat t.toNat) = true) :
    ∃ rest, cs = t :: rest ∧ SplitAt s (pos + 1) rest := by
  have heq := beq_iff_eq.1 hb
  have hle : (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127 := by rw [heq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : t.toNat < 256)]; exact ht
  have ⟨rest, hcs, hs'⟩ := splitAt_step_ascii hs hlt hle
  rw [heq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : t.toNat < 256), Char.ofNat_toNat] at hcs
  exact ⟨rest, hcs, hs'⟩

private theorem splitAt_step_char {s : String} {pos : Nat} {c : Char} {rest : List Char} (hs : SplitAt s pos (c :: rest)) :
    pos + c.utf8Size ≤ s.utf8ByteSize ∧ SplitAt s (pos + c.utf8Size) rest := by
  rcases hs with ⟨pre, htl, hlen⟩
  have hs' : SplitAt s (pos + c.utf8Size) rest :=
    ⟨pre ++ [c], by rw [htl, List.append_assoc, List.singleton_append], by rw [utf8Len_append, hlen, utf8Len_cons, utf8Len_nil, Nat.add_zero]⟩
  exact ⟨(splitAt_drop hs').1, hs'⟩

private theorem splitAt_step_ascii_one {s : String} {pos : Nat} {c : Char} {rest : List Char}
    (hs : SplitAt s pos (c :: rest)) (hc : c.toNat ≤ 127) : SplitAt s (pos + 1) rest := by
  have ⟨_, hsN⟩ := splitAt_step_char hs
  have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by unfold String.utf8EncodeChar; dsimp only; exact ite_eq_left (show c.val.toNat ≤ 127 from hc)
  have h1 : c.utf8Size = 1 := by rw [← String.length_utf8EncodeChar, he]; rfl
  rwa [h1] at hsN

private theorem splitAt_non_ascii_head {s : String} {pos : Nat} {c : Char} {rest : List Char}
    (hs : SplitAt s pos (c :: rest)) (hlt : pos < s.utf8ByteSize) (hgt : ¬ (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127) : c.toNat > 127 := by
  by_cases hc : c.toNat ≤ 127
  · have ⟨_, hdrop⟩ := splitAt_drop hs
    have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by unfold String.utf8EncodeChar; dsimp only; exact ite_eq_left (show c.val.toNat ≤ 127 from hc)
    rw [List.drop_eq_getElem_cons (str_len_bytes s ▸ hlt), List.flatMap_cons, he, List.singleton_append] at hdrop
    have hEq : s.getUTF8Byte ⟨pos⟩ hlt = UInt8.ofNat c.toNat := (List.cons.inj hdrop).1
    have : (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127 := by rw [hEq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c.toNat < 256)]; exact hc
    omega
  · omega

private theorem scanByteUntil_skip_bytes (s : String) (p : UInt8 → Bool) (pos k : Nat)
    (hk : pos + k ≤ s.utf8ByteSize) (hmiss : ∀ j, pos ≤ j → (hj : j < pos + k) → p (s.getUTF8Byte ⟨j⟩ (show j < s.utf8ByteSize by omega)) = false) :
    scanByteUntil s p pos = scanByteUntil s p (pos + k) := by
  induction k generalizing pos with
  | zero => rfl
  | succ m ih =>
      conv => lhs; unfold scanByteUntil
      have hlt : pos < s.utf8ByteSize := by omega
      rw [dite_eq_left hlt, hmiss pos (Nat.le_refl _) (by omega), ite_eq_right Bool.false_ne_true]
      rw [show pos + (m + 1) = (pos + 1) + m by omega]
      exact ih (pos + 1) (by omega) fun j hj1 hj2 => hmiss j (by omega) (by omega)

private theorem scanByteUntil_spec (s : String) (p : UInt8 → Bool) (q : Char → Bool)
    (hhi : ∀ b : UInt8, b.toNat ≥ 128 → p b = false)
    (hlo : ∀ c : Char, c.toNat ≤ 127 → p (UInt8.ofNat c.toNat) = q c)
    (hqhi : ∀ c : Char, c.toNat > 127 → q c = false) :
    ∀ (cs : List Char) (pos : Nat), SplitAt s pos cs →
      ∃ mid rest, cs = mid ++ rest ∧ (∀ c ∈ mid, q c = false) ∧
        scanByteUntil s p pos = pos + utf8Len mid ∧ SplitAt s (pos + utf8Len mid) rest ∧
        String.Pos.Raw.extract s ⟨pos⟩ ⟨pos + utf8Len mid⟩ = String.ofList mid ∧
        (rest = [] ∧ pos + utf8Len mid = s.utf8ByteSize ∨
         ∃ (c : Char) (tl : List Char) (hlt : pos + utf8Len mid < s.utf8ByteSize),
           rest = c :: tl ∧ c.toNat ≤ 127 ∧ q c = true ∧ s.getUTF8Byte ⟨pos + utf8Len mid⟩ hlt = UInt8.ofNat c.toNat)
  | [], pos, hs => by
      have ⟨hle, hdrop⟩ := splitAt_drop hs
      have heq : pos = s.utf8ByteSize := by
        by_cases h : pos = s.utf8ByteSize; · exact h
        rw [List.drop_eq_getElem_cons (str_len_bytes s ▸ (by omega : pos < s.utf8ByteSize))] at hdrop; cases hdrop
      refine ⟨[], [], rfl, (fun _ h => nomatch h), ?_, hs, by rw [utf8Len_nil, Nat.add_zero]; exact rawExtract_empty s pos, .inl ⟨rfl, by rw [utf8Len_nil]; omega⟩⟩
      unfold scanByteUntil; rw [dite_eq_right (by omega), utf8Len_nil, Nat.add_zero]
  | c :: cs, pos, hs => by
      have ⟨hle, hdrop⟩ := splitAt_drop hs
      have hposSz : 0 < c.utf8Size := Char.utf8Size_pos c
      have ⟨hstepLe, hsNext⟩ := splitAt_step_char hs
      by_cases hqc : q c = true
      · have hcle : c.toNat ≤ 127 := by
          by_cases h : c.toNat ≤ 127
          · exact h
          · rw [hqhi c (by omega)] at hqc; cases hqc
        have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by unfold String.utf8EncodeChar; dsimp only; exact ite_eq_left (show c.val.toNat ≤ 127 from hcle)
        have hlt : pos < s.utf8ByteSize := by omega
        rw [List.drop_eq_getElem_cons (str_len_bytes s ▸ hlt), List.flatMap_cons, he, List.singleton_append] at hdrop
        have hb : s.getUTF8Byte ⟨pos⟩ hlt = UInt8.ofNat c.toNat := (List.cons.inj hdrop).1
        have hp : p (s.getUTF8Byte ⟨pos⟩ hlt) = true := by rw [hb, hlo c hcle, hqc]
        refine ⟨[], c :: cs, rfl, (fun _ h => nomatch h), ?_, hs, by rw [utf8Len_nil, Nat.add_zero]; exact rawExtract_empty s pos, .inr ⟨c, cs, hlt, rfl, hcle, hqc, hb⟩⟩
        unfold scanByteUntil; rw [dite_eq_left hlt, hp, ite_eq_left rfl, utf8Len_nil, Nat.add_zero]
      · have hqfalse : q c = false := Bool.eq_false_iff.2 hqc
        have hmiss : ∀ j, pos ≤ j → (hj : j < pos + c.utf8Size) → p (s.getUTF8Byte ⟨j⟩ (show j < s.utf8ByteSize by omega)) = false := fun j hj1 hj2 => by
          have hjmem : s.getUTF8Byte ⟨j⟩ (show j < s.utf8ByteSize by omega) ∈ String.utf8EncodeChar c := by
            have hidx : j - pos < (String.utf8EncodeChar c).length := by rw [String.length_utf8EncodeChar]; omega
            have hget := congrArg (·[j - pos]?) hdrop
            rw [List.getElem?_drop, show pos + (j - pos) = j by omega, List.getElem?_eq_getElem (str_len_bytes s ▸ (by omega : j < s.utf8ByteSize)),
                List.flatMap_cons, List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx] at hget
            have heqB := Option.some.inj hget
            change s.toByteArray.data.toList[j]'(str_len_bytes s ▸ (by omega)) ∈ _
            rw [heqB]; exact List.getElem_mem hidx
          by_cases hcle : c.toNat ≤ 127
          · have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by unfold String.utf8EncodeChar; dsimp only; exact ite_eq_left (show c.val.toNat ≤ 127 from hcle)
            rw [he, List.mem_singleton] at hjmem; rw [hjmem, hlo c hcle, hqfalse]
          · exact hhi _ (utf8_hi_byte_j c (by omega) _ hjmem)
        have hskip := scanByteUntil_skip_bytes s p pos c.utf8Size hstepLe hmiss
        have ⟨mid, rest, hcsEq, hmidQ, hscan, hsRest, _, hend⟩ := scanByteUntil_spec s p q hhi hlo hqhi cs (pos + c.utf8Size) hsNext
        rcases hs with ⟨pre, htl, hlen⟩
        have hlenSum : pos + utf8Len (c :: mid) = (pos + c.utf8Size) + utf8Len mid := by rw [utf8Len_cons]; omega
        refine ⟨c :: mid, rest, by rw [hcsEq]; rfl, fun x hx => (List.mem_cons.1 hx).elim (· ▸ hqfalse) (hmidQ x),
          by rw [hskip, hscan, hlenSum], hlenSum ▸ hsRest, ?_, hlenSum ▸ hend⟩
        rw [← hlen]; exact rawExtract_mid s pre (c :: mid) rest (by rw [htl, hcsEq, List.append_assoc, List.cons_append])

private theorem str_push_eq (a : String) (c : Char) : a.push c = a ++ String.ofList [c] :=
  String.toList_injective (by simp only [String.toList_push, String.toList_append, String.toList_ofList])
private theorem str_append_ofList (a : String) (xs ys : List Char) : (a ++ String.ofList xs) ++ String.ofList ys = a ++ String.ofList (xs ++ ys) :=
  String.toList_injective (by simp only [String.toList_append, String.toList_ofList, List.append_assoc])
private theorem str_push_ofList (a : String) (c : Char) (xs : List Char) : a.push c ++ String.ofList xs = a ++ String.ofList (c :: xs) :=
  by rw [str_push_eq, str_append_ofList, List.singleton_append]
private theorem str_wrap_ofList (a : String) (l r : Char) (xs : List Char) : ((a.push l) ++ String.ofList xs).push r = a ++ String.ofList (l :: (xs ++ [r])) :=
  by rw [str_push_ofList, str_push_eq, str_append_ofList, List.cons_append]

private theorem flatMap_escapeCharL_of_none : ∀ cs : List Char, (∀ c ∈ cs, needsJsonEscape c = false) → cs.flatMap escapeCharL = cs
  | [], _ => rfl
  | c :: cs, h => by
      have hc := h c List.mem_cons_self
      simp only [needsJsonEscape, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hc
      have he : escapeCharL c = [c] := by unfold escapeCharL; split <;> first | exact absurd rfl hc.1.1 | exact absurd rfl hc.1.2 | (exfalso; apply hc.2; decide) | exact ite_eq_right hc.2
      simp only [List.flatMap_cons, he, flatMap_escapeCharL_of_none cs fun x hx => h x (List.mem_cons_of_mem _ hx), List.singleton_append]

private theorem needsJsonEscape_hi (b : UInt8) (hb : b.toNat ≥ 128) : needsJsonEscapeByte b = false := by
  simp only [needsJsonEscapeByte, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  refine ⟨⟨?_, ?_⟩, fun h => absurd (UInt8.lt_iff_toNat_lt.1 h) (by change ¬ b.toNat < 32; omega)⟩ <;> (rintro rfl; exact absurd hb (by decide))
private theorem needsJsonEscape_lo (c : Char) (hc : c.toNat ≤ 127) : needsJsonEscapeByte (UInt8.ofNat c.toNat) = needsJsonEscape c := by
  simp only [needsJsonEscapeByte, needsJsonEscape, show (34 : UInt8) = UInt8.ofNat '"'.toNat from rfl, show (92 : UInt8) = UInt8.ofNat '\\'.toNat from rfl,
    asciiByte_beq_char c hc '"' (by decide), asciiByte_beq_char c hc '\\' (by decide), decide_eq_decide.2 (show (UInt8.ofNat c.toNat < 32) ↔ c.toNat < 0x20 by rw [UInt8.lt_iff_toNat_lt]; change c.toNat % 256 < 32 ↔ c.toNat < 32; omega)]
private theorem needsJsonEscape_qhi (c : Char) (hgt : c.toNat > 127) : needsJsonEscape c = false := by
  simp only [needsJsonEscape, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
  refine ⟨⟨?_, ?_⟩, by omega⟩ <;> (rintro rfl; exact absurd hgt (by decide))

private theorem hasJsonEscapeByte_eq (s : String) : hasAsciiByte s needsJsonEscapeByte = s.toList.any needsJsonEscape :=
  hasAsciiByte_eq_any s needsJsonEscapeByte needsJsonEscape needsJsonEscape_hi needsJsonEscape_lo needsJsonEscape_qhi

private theorem appendEscapedByte_spec : ∀ b : UInt8, b.toNat ≤ 127 → needsJsonEscapeByte b = true →
    ∀ acc : String, appendEscapedByte acc b = acc ++ String.ofList (escapeCharL (Char.ofNat b.toNat)) := by
  have htab : ∀ b : UInt8, b.toNat ≤ 127 → needsJsonEscapeByte b = true →
      appendEscapedByte "" b = String.ofList (escapeCharL (Char.ofNat b.toNat)) := by decide
  have happ : ∀ (acc : String) (b : UInt8), appendEscapedByte acc b = acc ++ appendEscapedByte "" b := fun acc b => by
    unfold appendEscapedByte
    split; · simp [String.empty_append]
    split; · simp [String.empty_append]
    split; · simp [String.empty_append]
    split; · simp [String.empty_append]
    split; · simp [String.empty_append]
    simp only [str_push_eq, String.empty_append, String.append_assoc]
  intro b hle hne acc; rw [happ, htab b hle hne]

private theorem renderStrEscLoop_eq (s : String) (cs : List Char) (pos : Nat) (acc : String) (hs : SplitAt s pos cs) :
    renderStrEscLoop s pos acc = acc ++ String.ofList (cs.flatMap escapeCharL) := by
  induction hlen : cs.length using Nat.strongRecOn generalizing cs pos acc with
  | ind _ ih =>
      unfold renderStrEscLoop
      have ⟨mid, rest, hcsEq, hmidNo, hscan, hsRest, hextr, hend⟩ :=
        scanByteUntil_spec s needsJsonEscapeByte needsJsonEscape needsJsonEscape_hi needsJsonEscape_lo needsJsonEscape_qhi cs pos hs
      rw [hscan]; dsimp only
      have hacc1 : (if pos < pos + utf8Len mid then acc ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨pos + utf8Len mid⟩ else acc) = acc ++ String.ofList mid := by
        cases mid with
        | nil => simp [utf8Len_nil]
        | cons c tl =>
            have hposC : 0 < c.utf8Size := Char.utf8Size_pos c
            rw [ite_eq_left (by rw [utf8Len_cons]; omega), hextr]
      rw [hacc1]
      rcases hend with ⟨rfl, hendEq⟩ | ⟨c, tl, hlt, rfl, hcle, hqc, hb⟩
      · rw [dite_eq_right (by omega), hcsEq, List.append_nil, flatMap_escapeCharL_of_none mid hmidNo]
      · rw [dite_eq_left hlt, hb]
        have hstep := splitAt_step_ascii_one hsRest hcle
        have htlLen : tl.length < cs.length := by rw [hcsEq, List.length_append, List.length_cons]; omega
        rw [ih tl.length (hlen ▸ htlLen) tl (pos + utf8Len mid + 1) _ hstep rfl]
        have hneB : needsJsonEscapeByte (UInt8.ofNat c.toNat) = true := by rw [needsJsonEscape_lo c hcle, hqc]
        have hle8 : (UInt8.ofNat c.toNat).toNat ≤ 127 := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c.toNat < 256)]; exact hcle
        have hcOf : Char.ofNat (UInt8.ofNat c.toNat).toNat = c := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c.toNat < 256), Char.ofNat_toNat]
        rw [appendEscapedByte_spec _ hle8 hneB, hcOf, str_append_ofList, str_append_ofList, hcsEq, List.flatMap_append, List.flatMap_cons, flatMap_escapeCharL_of_none mid hmidNo]

private theorem renderStrAcc_eq (s acc : String) : renderStrAcc s acc = acc ++ String.ofList (renderStrL s) := by
  unfold renderStrAcc renderStrL; dsimp only; rw [hasJsonEscapeByte_eq]
  cases ha : s.toList.any needsJsonEscape
  · have hno : ∀ c ∈ s.toList, needsJsonEscape c = false := fun c hc => Bool.eq_false_iff.2 (List.any_eq_false.1 ha c hc)
    simp only [Bool.not_false, ↓reduceIte, flatMap_escapeCharL_of_none s.toList hno]; rw [← String.ofList_toList (s := s), str_wrap_ofList, String.toList_ofList]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, renderStrEscLoop_eq s s.toList 0 _ (splitAt_zero s), str_wrap_ofList]

theorem natDigitsAux_append (n : Nat) : ∀ acc : List Char, natDigitsAux n acc = natDigitsAux n [] ++ acc := by
  induction n using Nat.strongRecOn with | _ n ih =>
    intro acc; rw [natDigitsAux.eq_def (acc := acc), natDigitsAux.eq_def (acc := [])]
    by_cases h : n < 10; · simp only [ite_eq_left h, List.singleton_append]
    simp only [ite_eq_right h]; rw [ih (n / 10) (by omega), ih (n / 10) (by omega) [_], List.append_assoc, List.singleton_append]

private theorem renderNumAcc_eq (n : JsonNumber) (acc : String) : renderNumAcc n acc = acc ++ String.ofList (renderNumL n) := by
  have hnat (m : Nat) : ∀ a : String, pushNatAcc m a = a ++ String.ofList (natDigitsAux m []) := by
    induction m using Nat.strongRecOn with | _ m ih =>
      intro a; unfold pushNatAcc; rw [natDigitsAux.eq_def]; dsimp only
      by_cases h10 : m < 10
      · rw [ite_eq_left h10, ite_eq_left h10, Nat.mod_eq_of_lt h10]; exact str_push_eq ..
      · rw [ite_eq_right h10, ite_eq_right h10, ih (m / 10) (by omega), str_push_eq, str_append_ofList, ← natDigitsAux_append]
  have hint (i : Int) (a : String) : pushIntAcc i a = a ++ String.ofList (intCharsL i) := by
    unfold pushIntAcc intCharsL; split <;> rw [hnat]
    · exact str_push_ofList ..
    · rfl
  unfold renderNumAcc renderNumL; split <;> simp only [hint]
  · rw [List.append_nil]
  · rw [str_push_ofList, str_append_ofList]

mutual
  private theorem renderAcc_eq (acc : String) : ∀ j, renderAcc acc j = acc ++ String.ofList (renderL j)
    | .null => rfl | .bool b => by cases b <;> rfl | .num n => renderNumAcc_eq n acc | .str s => renderStrAcc_eq s acc
    | .arr es => by unfold renderAcc renderL; rw [renderElemsAcc_eq]; exact str_wrap_ofList ..
    | .obj ms => by unfold renderAcc renderL; rw [renderMembersAcc_eq]; exact str_wrap_ofList ..
  private theorem renderElemsAcc_eq (acc : String) : ∀ es, renderElemsAcc acc es = acc ++ String.ofList (renderElemsL es)
    | [] => by simp only [renderElemsAcc, renderElemsL, String.ofList_nil, String.append_empty] | [e] => renderAcc_eq acc e
    | e :: x :: xs => by unfold renderElemsAcc renderElemsL; rw [renderElemsAcc_eq, renderAcc_eq, str_push_ofList, str_append_ofList]
  private theorem renderMembersAcc_eq (acc : String) : ∀ ms, renderMembersAcc acc ms = acc ++ String.ofList (renderMembersL ms)
    | [] => by simp only [renderMembersAcc, renderMembersL, String.ofList_nil, String.append_empty]
    | [(k, v)] => by unfold renderMembersAcc renderMembersL; rw [renderAcc_eq, renderStrAcc_eq, str_push_ofList, str_append_ofList]
    | (k, v) :: m :: ms => by unfold renderMembersAcc renderMembersL; rw [renderMembersAcc_eq, renderAcc_eq, renderStrAcc_eq, str_push_ofList, str_push_ofList, str_append_ofList, str_append_ofList, List.cons_append]
end
@[csimp] theorem render_eq_renderFast : @Json.render = @Json.renderFast := by
  funext j; symm; unfold render renderFast; rw [renderAcc_eq, String.empty_append]

/-! ### High-Throughput Direct UTF-8 Byte-Cursor JSON Parser (`@[csimp]`) -/

@[inline] private def isWsByte (b : UInt8) : Bool := b == 32 || b == 10 || b == 9 || b == 13
@[inline] private def isDigitByte (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
@[inline] private def unhexJsonByte (b : UInt8) : UInt8 :=
  let k := b.toNat
  if 48 ≤ k && k ≤ 57 then UInt8.ofNat (k - 48) else if 97 ≤ k && k ≤ 102 then UInt8.ofNat (k - 87) else if 65 ≤ k && k ≤ 70 then UInt8.ofNat (k - 55) else 255
@[inline] private def unescapeJsonByte : UInt8 → Option Char
  | 34 => some '"' | 92 => some '\\' | 47 => some '/' | 110 => some '\n'
  | 114 => some '\r' | 116 => some '\t' | 98 => some (Char.ofNat 8) | 102 => some (Char.ofNat 12) | _ => none

private def skipWsFast (s : @& String) (pos : Nat) : Nat :=
  if h : pos < s.utf8ByteSize then
    if isWsByte (s.getUTF8Byte ⟨pos⟩ h) then skipWsFast s (pos + 1) else pos
  else pos
termination_by s.utf8ByteSize - pos
decreasing_by exact Nat.sub_succ_lt_self s.utf8ByteSize pos h

private def parseDigitsFast (s : @& String) (pos val cnt : Nat) : Nat × Nat × Nat :=
  if h : pos < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨pos⟩ h
    if isDigitByte b then parseDigitsFast s (pos + 1) (val * 10 + (b.toNat - 48)) (cnt + 1)
    else (val, cnt, pos)
  else (val, cnt, pos)
termination_by s.utf8ByteSize - pos
decreasing_by exact Nat.sub_succ_lt_self s.utf8ByteSize pos h

@[inline] private def parseSignFast (allowPlus : Bool) (s : @& String) (pos : Nat) : Int × Nat :=
  if h : pos < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨pos⟩ h
    if b == 45 then (-1, pos + 1) else if allowPlus && b == 43 then (1, pos + 1) else (1, pos)
  else (1, pos)

@[inline] private def parseFracFast (s : @& String) (pos val : Nat) : Nat × Nat × Nat :=
  if h : pos < s.utf8ByteSize then
    if s.getUTF8Byte ⟨pos⟩ h == 46 then parseDigitsFast s (pos + 1) val 0 else (val, 0, pos)
  else (val, 0, pos)

@[inline] private def parseExpFast (s : @& String) (pos : Nat) : Int × Nat :=
  if h : pos < s.utf8ByteSize then
    let eb := s.getUTF8Byte ⟨pos⟩ h
    if eb == 101 || eb == 69 then
      let (eSgn, pE1) := parseSignFast true s (pos + 1)
      let (eMag, _, pE2) := parseDigitsFast s pE1 0 0
      (eSgn * (eMag : Int), pE2)
    else (0, pos)
  else (0, pos)

private def parseNumFast (s : @& String) (pos : Nat) : Option (JsonNumber × Nat) :=
  let (sgn, pos1) := parseSignFast false s pos
  let (val1, cnt1, pos2) := parseDigitsFast s pos1 0 0
  if cnt1 == 0 then none
  else
    let (val2, fracCnt, pos3) := parseFracFast s pos2 val1
    let (expVal, pos4) := parseExpFast s pos3
    some (⟨sgn * (val2 : Int), expVal - (fracCnt : Int)⟩, pos4)

private def parseStrEscLoop (s : @& String) (pos : Nat) (acc : String) : Option (String × Nat) :=
  let hit := scanByteUntil s isStrStopByte pos
  if h : hit < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨hit⟩ h
    let acc1 := if pos < hit then acc ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨hit⟩ else acc
    if b == 34 then some (acc1, hit + 1)
    else if h1 : hit + 1 < s.utf8ByteSize then
      let eb := s.getUTF8Byte ⟨hit + 1⟩ h1
      if eb == 117 then
        if h5 : hit + 5 < s.utf8ByteSize then
          let d0 := unhexJsonByte (s.getUTF8Byte ⟨hit + 2⟩ (show hit + 2 < s.utf8ByteSize by omega))
          let d1 := unhexJsonByte (s.getUTF8Byte ⟨hit + 3⟩ (show hit + 3 < s.utf8ByteSize by omega))
          let d2 := unhexJsonByte (s.getUTF8Byte ⟨hit + 4⟩ (show hit + 4 < s.utf8ByteSize by omega))
          let d3 := unhexJsonByte (s.getUTF8Byte ⟨hit + 5⟩ h5)
          if d0 < 16 && d1 < 16 && d2 < 16 && d3 < 16 then
            let cp := ((d0.toNat * 16 + d1.toNat) * 16 + d2.toNat) * 16 + d3.toNat
            parseStrEscLoop s (hit + 6) (acc1.push (Char.ofNat cp))
          else none
        else none
      else match unescapeJsonByte eb with
        | some ch => parseStrEscLoop s (hit + 2) (acc1.push ch)
        | none => none
    else none
  else none
termination_by s.utf8ByteSize - pos
decreasing_by
  all_goals (have := scanByteUntil_ge s isStrStopByte pos; omega)

private def parseStrFast (s : @& String) (pos : Nat) : Option (String × Nat) :=
  let hit := scanByteUntil s isStrStopByte pos
  if h : hit < s.utf8ByteSize then
    if s.getUTF8Byte ⟨hit⟩ h == 34 then some (String.Pos.Raw.extract s ⟨pos⟩ ⟨hit⟩, hit + 1)
    else parseStrEscLoop s pos ""
  else none

private def parseLitFast (s : @& String) (pos : Nat) : Option (Json × Nat) :=
  if h4 : pos + 3 < s.utf8ByteSize then
    let b0 := s.getUTF8Byte ⟨pos⟩ (show pos < s.utf8ByteSize by omega)
    let b1 := s.getUTF8Byte ⟨pos + 1⟩ (show pos + 1 < s.utf8ByteSize by omega)
    let b2 := s.getUTF8Byte ⟨pos + 2⟩ (show pos + 2 < s.utf8ByteSize by omega)
    let b3 := s.getUTF8Byte ⟨pos + 3⟩ h4
    if b0 == 110 && b1 == 117 && b2 == 108 && b3 == 108 then some (.null, pos + 4)
    else if b0 == 116 && b1 == 114 && b2 == 117 && b3 == 101 then some (.bool true, pos + 4)
    else if h5 : pos + 4 < s.utf8ByteSize then
      if b0 == 102 && b1 == 97 && b2 == 108 && b3 == 115 && s.getUTF8Byte ⟨pos + 4⟩ h5 == 101 then some (.bool false, pos + 5)
      else none
    else none
  else none

mutual
  private def parseValFast (s : @& String) : Nat → Nat → Nat → Option (Json × Nat)
    | 0, _, _ => none
    | fuel + 1, budget, pos =>
        let p0 := skipWsFast s pos
        if h : p0 < s.utf8ByteSize then
          let b := s.getUTF8Byte ⟨p0⟩ h
          if b == 34 then (parseStrFast s (p0 + 1)).map fun (sv, p1) => (.str sv, p1)
          else if b == 91 then
            match budget with
            | 0 => none
            | b' + 1 =>
                let p1 := skipWsFast s (p0 + 1)
                if h1 : p1 < s.utf8ByteSize then
                  if s.getUTF8Byte ⟨p1⟩ h1 == 93 then some (.arr [], p1 + 1)
                  else (parseElemsFast s fuel b' p1 []).map fun (xs, p2) => (.arr xs, p2)
                else none
          else if b == 123 then
            match budget with
            | 0 => none
            | b' + 1 =>
                let p1 := skipWsFast s (p0 + 1)
                if h1 : p1 < s.utf8ByteSize then
                  if s.getUTF8Byte ⟨p1⟩ h1 == 125 then some (.obj [], p1 + 1)
                  else (parseMembersFast s fuel b' p1 []).map fun (ms, p2) => (.obj ms, p2)
                else none
          else if b == 45 || isDigitByte b then (parseNumFast s p0).map fun (n, p1) => (.num n, p1)
          else parseLitFast s p0
        else none

  private def parseElemsFast (s : @& String) : Nat → Nat → Nat → List Json → Option (List Json × Nat)
    | 0, _, _, _ => none
    | fuel + 1, budget, pos, acc =>
        match parseValFast s fuel budget pos with
        | none => none
        | some (v, p1) =>
            let p2 := skipWsFast s p1
            if h : p2 < s.utf8ByteSize then
              let b := s.getUTF8Byte ⟨p2⟩ h
              if b == 44 then parseElemsFast s fuel budget (skipWsFast s (p2 + 1)) (v :: acc)
              else if b == 93 then some ((v :: acc).reverse, p2 + 1)
              else none
            else none

  private def parseMembersFast (s : @& String) : Nat → Nat → Nat → List (String × Json) → Option (List (String × Json) × Nat)
    | 0, _, _, _ => none
    | fuel + 1, budget, pos, acc =>
        let p0 := skipWsFast s pos
        if h0 : p0 < s.utf8ByteSize then
          if s.getUTF8Byte ⟨p0⟩ h0 == 34 then
            match parseStrFast s (p0 + 1) with
            | none => none
            | some (k, p1) =>
                let p2 := skipWsFast s p1
                if h2 : p2 < s.utf8ByteSize then
                  if s.getUTF8Byte ⟨p2⟩ h2 == 58 then
                    match parseValFast s fuel budget (skipWsFast s (p2 + 1)) with
                    | none => none
                    | some (v, p3) =>
                        let p4 := skipWsFast s p3
                        if h4 : p4 < s.utf8ByteSize then
                          let b := s.getUTF8Byte ⟨p4⟩ h4
                          if b == 44 then parseMembersFast s fuel budget (skipWsFast s (p4 + 1)) ((k, v) :: acc)
                          else if b == 125 then some (((k, v) :: acc).reverse, p4 + 1)
                          else none
                        else none
                  else none
                else none
          else none
        else none
end

def parseFast (s : String) (maxDepth : Nat := 64) : Except String Json :=
  match parseValFast s (s.utf8ByteSize + 1) maxDepth 0 with
  | some (j, pos') => if skipWsFast s pos' == s.utf8ByteSize then .ok j else parseSlow s maxDepth
  | none => parseSlow s maxDepth

private theorem isWsByte_spec : ∀ b : UInt8,
    (b.toNat ≥ 128 → isWsByte b = false) ∧ (b.toNat ≤ 127 → isWsByte b = isWs (Char.ofNat b.toNat)) := by decide
private theorem isDigitByte_spec : ∀ b : UInt8,
    (b.toNat ≥ 128 → isDigitByte b = false) ∧
    (b.toNat ≤ 127 → isDigitByte b = isDigit (Char.ofNat b.toNat)) ∧
    (isDigitByte b = true → b.toNat - 48 = (Char.ofNat b.toNat).toNat - '0'.toNat) := by decide
private theorem unhexJsonByte_spec : ∀ b : UInt8,
    unhexJsonByte b < 16 → b.toNat ≤ 127 ∧ hexVal (Char.ofNat b.toNat) = some (unhexJsonByte b).toNat := by decide
private theorem unescapeJsonByte_spec : ∀ b : UInt8,
    b ≠ 117 → ∀ ch, unescapeJsonByte b = some ch → b.toNat ≤ 127 ∧ unescape (Char.ofNat b.toNat) = some ch := by
  have htab : ∀ b : UInt8, b ≠ 117 → (unescapeJsonByte b).isSome = true →
      b.toNat ≤ 127 ∧ unescape (Char.ofNat b.toNat) = unescapeJsonByte b := by decide
  intro b hne ch hch; have hs := htab b hne (by simp [hch]); exact ⟨hs.1, hs.2.trans hch⟩
private theorem isStrStop_hi (b : UInt8) (hb : b.toNat ≥ 128) : isStrStopByte b = false := by
  simp only [isStrStopByte, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  constructor <;> (rintro rfl; exact absurd hb (by decide))
private theorem isStrStop_lo (c : Char) (hc : c.toNat ≤ 127) : isStrStopByte (UInt8.ofNat c.toNat) = isStrStopChar c := by
  simp only [isStrStopByte, isStrStopChar, show (34 : UInt8) = UInt8.ofNat '"'.toNat from rfl, show (92 : UInt8) = UInt8.ofNat '\\'.toNat from rfl,
    asciiByte_beq_char c hc '"' (by decide), asciiByte_beq_char c hc '\\' (by decide)]
private theorem isStrStop_qhi (c : Char) (hgt : c.toNat > 127) : isStrStopChar c = false := by
  simp only [isStrStopChar, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  constructor <;> (rintro rfl; exact absurd hgt (by decide))

private theorem skipWs_len_le : ∀ cs : List Char, (skipWs cs).length ≤ cs.length
  | [] => Nat.le_refl 0
  | c :: cs => by unfold skipWs; split; exact Nat.le_trans (skipWs_len_le cs) (Nat.le_succ _); exact Nat.le_refl _

private theorem skipWsFast_spec (s : String) (pos : Nat) (cs : List Char) (hs : SplitAt s pos cs) :
    SplitAt s (skipWsFast s pos) (skipWs cs) := by
  induction hrem : s.utf8ByteSize - pos using Nat.strongRecOn generalizing pos cs with
  | ind _ ih =>
      unfold skipWsFast
      by_cases hlt : pos < s.utf8ByteSize
      · rw [dite_eq_left hlt]
        by_cases hws : isWsByte (s.getUTF8Byte ⟨pos⟩ hlt) = true
        · rw [ite_eq_left hws]
          have hle : (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127 := by
            by_cases h : (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127; · exact h
            rw [(isWsByte_spec _).1 (by omega)] at hws; cases hws
          have ⟨rest, hcs, hs1⟩ := splitAt_step_ascii hs hlt hle
          rw [hcs, skipWs, ← (isWsByte_spec _).2 hle, hws, ite_eq_left rfl]
          exact ih _ (by omega) (pos + 1) rest hs1 rfl
        · rw [ite_eq_right hws]
          have hwf : isWsByte (s.getUTF8Byte ⟨pos⟩ hlt) = false := Bool.eq_false_iff.2 hws
          by_cases hle : (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127
          · have ⟨rest, hcs, _⟩ := splitAt_step_ascii hs hlt hle
            rw [hcs, skipWs, ← (isWsByte_spec _).2 hle, hwf, ite_eq_right Bool.false_ne_true]; exact hcs ▸ hs
          · cases cs with
            | nil => have ⟨_, hdrop⟩ := splitAt_drop hs; rw [List.drop_eq_getElem_cons (str_len_bytes s ▸ hlt)] at hdrop; cases hdrop
            | cons c rest =>
                have hgt := splitAt_non_ascii_head hs hlt hle
                have hnotws : isWs c = false := by
                  simp only [isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (rintro rfl; exact absurd hgt (by decide))
                rw [skipWs, hnotws, ite_eq_right Bool.false_ne_true]; exact hs
      · rw [dite_eq_right hlt]
        have ⟨hle, _⟩ := splitAt_drop hs
        have hnil := splitAt_end hs (by omega)
        subst hnil; exact hs

private theorem parseDigitsFast_spec (s : String) (pos val cnt : Nat) (cs : List Char) (hs : SplitAt s pos cs) :
    (parseDigitsFast s pos val cnt).1 = (takeDigits cs).1.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) val ∧
    (parseDigitsFast s pos val cnt).2.1 = cnt + (takeDigits cs).1.length ∧
    SplitAt s (parseDigitsFast s pos val cnt).2.2 (takeDigits cs).2 := by
  induction hrem : s.utf8ByteSize - pos using Nat.strongRecOn generalizing pos val cnt cs with
  | ind _ ih =>
      unfold parseDigitsFast
      by_cases hlt : pos < s.utf8ByteSize
      · rw [dite_eq_left hlt]; dsimp only
        by_cases hdig : isDigitByte (s.getUTF8Byte ⟨pos⟩ hlt) = true
        · rw [ite_eq_left hdig]
          have hle : (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127 := by
            by_cases h : (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127; · exact h
            rw [(isDigitByte_spec _).1 (by omega)] at hdig; cases hdig
          have ⟨rest, hcs, hs1⟩ := splitAt_step_ascii hs hlt hle
          have hdigC : isDigit (Char.ofNat (s.getUTF8Byte ⟨pos⟩ hlt).toNat) = true := by rw [← (isDigitByte_spec _).2.1 hle, hdig]
          have hsub : (s.getUTF8Byte ⟨pos⟩ hlt).toNat - 48 = (Char.ofNat (s.getUTF8Byte ⟨pos⟩ hlt).toNat).toNat - '0'.toNat := (isDigitByte_spec _).2.2 hdig
          have hrec := ih _ (by omega) (pos + 1) (val * 10 + ((s.getUTF8Byte ⟨pos⟩ hlt).toNat - 48)) (cnt + 1) rest hs1 rfl
          rw [hcs, takeDigits, hdigC, ite_eq_left rfl]; dsimp only
          rw [List.foldl_cons, ← hsub]; exact ⟨hrec.1, by simp [hrec.2.1]; omega, hrec.2.2⟩
        · rw [ite_eq_right hdig]
          have hnotd : isDigitByte (s.getUTF8Byte ⟨pos⟩ hlt) = false := Bool.eq_false_iff.2 hdig
          have htd : takeDigits cs = ([], cs) := by
            by_cases hle : (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127
            · have ⟨rest, hcs, _⟩ := splitAt_step_ascii hs hlt hle
              rw [hcs, takeDigits, ← (isDigitByte_spec _).2.1 hle, hnotd, ite_eq_right Bool.false_ne_true]
            · cases cs with
              | nil => rfl
              | cons c rest =>
                  have hgt := splitAt_non_ascii_head hs hlt hle
                  have hnd : isDigit c = false := by
                    simp only [isDigit, Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; change ¬ c.toNat ≤ 57; omega
                  rw [takeDigits, hnd, ite_eq_right Bool.false_ne_true]
          rw [htd]; exact ⟨rfl, by simp, hs⟩
      · rw [dite_eq_right hlt]
        have ⟨hle, _⟩ := splitAt_drop hs
        have hnil := splitAt_end hs (by omega)
        subst hnil; exact ⟨rfl, by simp [takeDigits], hs⟩

private theorem takeDigits_len_le : ∀ cs : List Char, (takeDigits cs).1.length + (takeDigits cs).2.length = cs.length
  | [] => rfl
  | c :: cs => by unfold takeDigits; split; (have := takeDigits_len_le cs; simp; omega); simp

private theorem parseSignFast_spec (allowPlus : Bool) (s : String) (p : Nat) (xs : List Char) (hxs : SplitAt s p xs) :
    ∃ xs1, SplitAt s (parseSignFast allowPlus s p).2 xs1 ∧ xs1.length ≤ xs.length ∧
      (parseSigned allowPlus xs).1 = (parseSignFast allowPlus s p).1 ∧
      (parseSigned allowPlus xs).2 = takeDigits xs1 := by
  unfold parseSignFast
  by_cases hlt : p < s.utf8ByteSize
  · rw [dite_eq_left hlt]
    by_cases h45 : (s.getUTF8Byte ⟨p⟩ hlt == 45) = true
    · rw [ite_eq_left h45]
      have ⟨r, hxsEq, hs1⟩ := splitAt_step_char_eq hxs hlt '-' (by decide) h45
      refine ⟨r, hs1, by rw [hxsEq, List.length_cons]; omega, ?_, ?_⟩ <;> (rw [hxsEq]; simp [parseSigned])
    · rw [ite_eq_right h45]
      by_cases h43 : (allowPlus && (s.getUTF8Byte ⟨p⟩ hlt == 43)) = true
      · rw [ite_eq_left h43]
        rcases Bool.and_eq_true_iff.1 h43 with ⟨hap, hb43⟩
        have ⟨r, hxsEq, hs1⟩ := splitAt_step_char_eq hxs hlt '+' (by decide) hb43
        refine ⟨r, hs1, by rw [hxsEq, List.length_cons]; omega, ?_, ?_⟩ <;> (rw [hxsEq]; simp [parseSigned, hap])
      · rw [ite_eq_right h43]; refine ⟨xs, hxs, Nat.le_refl _, ?_⟩
        cases xs with
        | nil => simp [parseSigned]
        | cons c r =>
            have hne45 : (c == '-') = false := splitAt_head_ne_ascii hxs hlt '-' (by decide) h45
            have hne43 : (allowPlus && (c == '+')) = false := by
              cases allowPlus; · rfl
              exact splitAt_head_ne_ascii hxs hlt '+' (by decide) (by simpa using h43)
            simp [parseSigned, hne45, hne43]
  · rw [dite_eq_right hlt]
    have ⟨hle, _⟩ := splitAt_drop hxs; have hnil := splitAt_end hxs (by omega); subst hnil
    exact ⟨[], hxs, Nat.le_refl 0, rfl, rfl⟩

private theorem parseFracFast_spec (s : String) (pos val : Nat) (xs : List Char) (hxs : SplitAt s pos xs) :
    (parseFracFast s pos val).1 = (parseFrac xs).1.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) val ∧
    (parseFracFast s pos val).2.1 = (parseFrac xs).1.length ∧
    SplitAt s (parseFracFast s pos val).2.2 (parseFrac xs).2 ∧ (parseFrac xs).2.length ≤ xs.length := by
  unfold parseFracFast
  by_cases hlt : pos < s.utf8ByteSize
  · rw [dite_eq_left hlt]
    by_cases hdot : (s.getUTF8Byte ⟨pos⟩ hlt == 46) = true
    · rw [ite_eq_left hdot]
      have ⟨r, hxsEq, hs1⟩ := splitAt_step_char_eq hxs hlt '.' (by decide) hdot
      have hD := parseDigitsFast_spec s (pos + 1) val 0 r hs1
      have hlen := takeDigits_len_le r
      rw [hxsEq, parseFrac, beq_self_eq_true, ite_eq_left rfl]
      exact ⟨hD.1, by simpa using hD.2.1, hD.2.2, by rw [List.length_cons]; omega⟩
    · rw [ite_eq_right hdot]
      have hpf : parseFrac xs = ([], xs) := by
        cases xs with | nil => rfl | cons c r => simp [parseFrac, splitAt_head_ne_ascii hxs hlt '.' (by decide) hdot]
      rw [hpf]; exact ⟨rfl, rfl, hxs, Nat.le_refl _⟩
  · rw [dite_eq_right hlt]
    have ⟨hle, _⟩ := splitAt_drop hxs; have hnil := splitAt_end hxs (by omega); subst hnil
    exact ⟨rfl, rfl, hxs, Nat.le_refl 0⟩

private theorem parseExpFast_spec (s : String) (pos : Nat) (xs : List Char) (hxs : SplitAt s pos xs) :
    (parseExpFast s pos).1 = (parseExp xs).1 ∧
    SplitAt s (parseExpFast s pos).2 (parseExp xs).2 ∧ (parseExp xs).2.length ≤ xs.length := by
  unfold parseExpFast
  by_cases hlt : pos < s.utf8ByteSize
  · rw [dite_eq_left hlt]
    by_cases he : (s.getUTF8Byte ⟨pos⟩ hlt == 101 || s.getUTF8Byte ⟨pos⟩ hlt == 69) = true
    · rw [ite_eq_left he]
      have hleE : (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127 := by
        rcases Bool.or_eq_true_iff.1 he with h1 | h1 <;> (rw [beq_iff_eq.1 h1]; decide)
      have ⟨r, hxsEq, hs1⟩ := splitAt_step_ascii hxs hlt hleE
      have hcE : (Char.ofNat (s.getUTF8Byte ⟨pos⟩ hlt).toNat == 'e' || Char.ofNat (s.getUTF8Byte ⟨pos⟩ hlt).toNat == 'E') = true := by
        rcases Bool.or_eq_true_iff.1 he with h1 | h1 <;> (rw [beq_iff_eq.1 h1]; decide)
      have ⟨xs1, hsE1, hlenE1, heSgnEq, htdEEq⟩ := parseSignFast_spec true s (pos + 1) r hs1
      have hDE := parseDigitsFast_spec s (parseSignFast true s (pos + 1)).2 0 0 xs1 hsE1
      have hDElen := takeDigits_len_le xs1
      rw [hxsEq, parseExp, hcE, ite_eq_left rfl]; dsimp only
      refine ⟨?_, ?_, ?_⟩
      · rw [heSgnEq, show (parseSigned true r).2.1 = (takeDigits xs1).1 from congrArg Prod.fst htdEEq, digitsToInt, hDE.1]
      · rw [show (parseSigned true r).2.2 = (takeDigits xs1).2 from congrArg Prod.snd htdEEq]; exact hDE.2.2
      · rw [show (parseSigned true r).2.2 = (takeDigits xs1).2 from congrArg Prod.snd htdEEq, List.length_cons]; omega
    · rw [ite_eq_right he]
      have hpe : parseExp xs = (0, xs) := by
        cases xs with
        | nil => rfl
        | cons c r =>
            have hneE1 : (c == 'e') = false := splitAt_head_ne_ascii hxs hlt 'e' (by decide) fun ht => he (Bool.or_eq_true_iff.2 (.inl ht))
            have hneE2 : (c == 'E') = false := splitAt_head_ne_ascii hxs hlt 'E' (by decide) fun ht => he (Bool.or_eq_true_iff.2 (.inr ht))
            simp [parseExp, hneE1, hneE2]
      rw [hpe]; exact ⟨rfl, hxs, Nat.le_refl _⟩
  · rw [dite_eq_right hlt]
    have ⟨hle, _⟩ := splitAt_drop hxs; have hnil := splitAt_end hxs (by omega); subst hnil
    exact ⟨rfl, hxs, Nat.le_refl 0⟩

private theorem parseNumFast_sound (s : String) (pos : Nat) (cs : List Char) (n : JsonNumber) (pos' : Nat)
    (hs : SplitAt s pos cs) (h : parseNumFast s pos = some (n, pos')) :
    ∃ rest, SplitAt s pos' rest ∧ rest.length + 1 ≤ cs.length ∧ parseNum cs = .ok (n, rest) := by
  unfold parseNumFast at h; dsimp only at h
  have ⟨cs1, hs1, hlen1, hsgnEq, htd1Eq⟩ := parseSignFast_spec false s pos cs hs
  have hD1 := parseDigitsFast_spec s (parseSignFast false s pos).2 0 0 cs1 hs1
  have hD1len := takeDigits_len_le cs1
  cases hcnt : ((parseDigitsFast s (parseSignFast false s pos).2 0 0).2.1 == 0)
  · rw [hcnt, ite_eq_right Bool.false_ne_true] at h; cases h
    have hcntPos : 0 < (takeDigits cs1).1.length := by have := beq_eq_false_iff_ne.1 hcnt; omega
    have hF := parseFracFast_spec s (parseDigitsFast s (parseSignFast false s pos).2 0 0).2.2
      (parseDigitsFast s (parseSignFast false s pos).2 0 0).1 (takeDigits cs1).2 hD1.2.2
    have hE := parseExpFast_spec s (parseFracFast s _ _).2.2 (parseFrac (takeDigits cs1).2).2 hF.2.2.1
    refine ⟨(parseExp (parseFrac (takeDigits cs1).2).2).2, hE.2.1, by omega, ?_⟩
    unfold parseNum; dsimp only
    have hp1b : (parseSigned false cs).2.1 = (takeDigits cs1).1 := congrArg Prod.fst htd1Eq
    have hp1c : (parseSigned false cs).2.2 = (takeDigits cs1).2 := congrArg Prod.snd htd1Eq
    have hneEmpty : (parseSigned false cs).2.1.isEmpty = false := by
      rw [hp1b]; cases htd : (takeDigits cs1).1 with | nil => rw [htd, List.length_nil] at hcntPos; omega | cons _ _ => rfl
    rw [hneEmpty, ite_eq_right Bool.false_ne_true]
    rw [hsgnEq, hp1b, hp1c, digitsToInt, List.foldl_append, ← hD1.1, ← hF.1, ← hF.2.1, ← hE.1]
  · rw [hcnt, ite_eq_left rfl] at h; cases h

private theorem parseStrAux_plain : ∀ (mid rest acc : List Char),
    (∀ c ∈ mid, isStrStopChar c = false) → parseStrAux acc (mid ++ rest) = parseStrAux (mid.reverse ++ acc) rest
  | [], _, _, _ => rfl
  | c :: mid, rest, acc, h => by
      have hc := h c List.mem_cons_self
      simp only [isStrStopChar, Bool.or_eq_false_iff] at hc
      rw [List.cons_append, parseStrAux.eq_def]; dsimp only
      rw [hc.1, hc.2, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      rw [parseStrAux_plain mid rest (c :: acc) fun x hx => h x (List.mem_cons_of_mem _ hx), List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem parseStrAux_esc_u (acc : List Char) (a b c d : Char) (r : List Char) :
    parseStrAux acc ('\\' :: 'u' :: a :: b :: c :: d :: r) =
      (hex4 a b c d).elim (.error "invalid \\u escape") fun n => parseStrAux (Char.ofNat n :: acc) r := rfl

private theorem parseStrAux_esc_ne_u (acc : List Char) (e : Char) (r : List Char) (hne : e ≠ 'u') :
    parseStrAux acc ('\\' :: e :: r) = (unescape e).elim (.error "invalid escape") fun ch => parseStrAux (ch :: acc) r := by
  rw [parseStrAux.eq_def]; simp only [show ('\\' == '"') = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i heq; exact absurd (List.cons.inj heq).1 hne
  · rename_i heq; cases heq; rfl
  · rename_i heq; cases heq

private theorem parseStrEscLoop_sound (s : String) (pos : Nat) (cs accL : List Char) (res : String) (pos' : Nat)
    (hs : SplitAt s pos cs) (h : parseStrEscLoop s pos (String.ofList accL.reverse) = some (res, pos')) :
    ∃ rest, SplitAt s pos' rest ∧ rest.length + 1 ≤ cs.length ∧ parseStrAux accL cs = .ok (res, rest) := by
  induction hlen : cs.length using Nat.strongRecOn generalizing pos cs accL with
  | ind _ ih =>
      unfold parseStrEscLoop at h
      have ⟨mid, rest, hcsEq, hmidNo, hscan, hsRest, hextr, hend⟩ :=
        scanByteUntil_spec s isStrStopByte isStrStopChar isStrStop_hi isStrStop_lo isStrStop_qhi cs pos hs
      simp only [hscan] at h
      rcases hend with ⟨rfl, hendEq⟩ | ⟨c, tl, hlt, rfl, hcle, hqc, hb⟩
      · rw [dite_eq_right (by omega)] at h; cases h
      · rw [dite_eq_left hlt, hb] at h
        have hacc1 : (if pos < pos + utf8Len mid then String.ofList accL.reverse ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨pos + utf8Len mid⟩ else String.ofList accL.reverse) =
            String.ofList (mid.reverse ++ accL).reverse := by
          rw [List.reverse_append, List.reverse_reverse]
          cases mid with
          | nil => simp [utf8Len_nil]
          | cons c0 tl0 =>
              have hposC : 0 < c0.utf8Size := Char.utf8Size_pos c0
              rw [ite_eq_left (by rw [utf8Len_cons]; omega), hextr, ← String.ofList_append]
        rw [hacc1] at h
        have hstep1 := splitAt_step_ascii_one hsRest hcle
        have hplain := parseStrAux_plain mid (c :: tl) accL hmidNo
        have hpush (xs : List Char) (ch : Char) : (String.ofList xs.reverse).push ch = String.ofList (ch :: xs).reverse := by
          rw [str_push_eq, ← String.ofList_append, List.reverse_cons]
        by_cases h34 : (UInt8.ofNat c.toNat == 34) = true
        · rw [ite_eq_left h34] at h; cases h
          have hcEq : c = '"' := by
            have := asciiByte_beq_char c hcle '"' (by decide)
            exact beq_iff_eq.1 (this.symm.trans h34)
          refine ⟨tl, hstep1, by rw [← hlen, hcsEq, List.length_append, List.length_cons]; omega, ?_⟩
          rw [hcsEq, hplain, hcEq, parseStrAux.eq_def]; simp
        · rw [ite_eq_right h34] at h
          have hcEq : c = '\\' := by
            have h1 := asciiByte_beq_char c hcle '"' (by decide)
            have h2 : (c == '"') = false := Bool.eq_false_iff.2 fun ht => h34 (h1.trans ht)
            simp only [isStrStopChar, h2, Bool.false_or] at hqc; exact beq_iff_eq.1 hqc
          by_cases h1lt : pos + utf8Len mid + 1 < s.utf8ByteSize
          · rw [dite_eq_left h1lt] at h
            by_cases h117 : (s.getUTF8Byte ⟨pos + utf8Len mid + 1⟩ h1lt == 117) = true
            · rw [ite_eq_left h117] at h
              by_cases h5lt : pos + utf8Len mid + 5 < s.utf8ByteSize
              · rw [dite_eq_left h5lt] at h
                split at h
                · rename_i hhex
                  rcases Bool.and_eq_true_iff.1 hhex with ⟨h012, hd3⟩
                  rcases Bool.and_eq_true_iff.1 h012 with ⟨h01, hd2⟩
                  rcases Bool.and_eq_true_iff.1 h01 with ⟨hd0, hd1⟩
                  have hs0 := unhexJsonByte_spec _ (of_decide_eq_true hd0)
                  have hs1 := unhexJsonByte_spec _ (of_decide_eq_true hd1)
                  have hs2 := unhexJsonByte_spec _ (of_decide_eq_true hd2)
                  have hs3 := unhexJsonByte_spec _ (of_decide_eq_true hd3)
                  have ⟨tl1, htlEq1, hs2a⟩ := splitAt_step_char_eq hstep1 h1lt 'u' (by decide) h117
                  have ⟨tl2, htlEq2, hs3a⟩ := splitAt_step_ascii hs2a (show pos + utf8Len mid + 2 < s.utf8ByteSize by omega) hs0.1
                  have ⟨tl3, htlEq3, hs4a⟩ := splitAt_step_ascii hs3a (show pos + utf8Len mid + 3 < s.utf8ByteSize by omega) hs1.1
                  have ⟨tl4, htlEq4, hs5a⟩ := splitAt_step_ascii hs4a (show pos + utf8Len mid + 4 < s.utf8ByteSize by omega) hs2.1
                  have ⟨tl5, htlEq5, hs6a⟩ := splitAt_step_ascii hs5a h5lt hs3.1
                  rw [hpush] at h
                  have htl5Len : tl5.length < cs.length := by rw [hcsEq, List.length_append, List.length_cons, htlEq1, htlEq2, htlEq3, htlEq4, htlEq5]; simp; omega
                  have ⟨outRest, hsOut, hlenOut, hauxOut⟩ := ih tl5.length (hlen ▸ htl5Len) (pos + utf8Len mid + 6) tl5 _ hs6a h rfl
                  refine ⟨outRest, hsOut, by omega, ?_⟩
                  rw [hcsEq, hplain, hcEq, htlEq1, htlEq2, htlEq3, htlEq4, htlEq5, parseStrAux_esc_u]
                  simp only [hex4, hs0.2, hs1.2, hs2.2, hs3.2, bind, Option.bind, pure, Option.elim]
                  exact hauxOut
                · cases h
              · rw [dite_eq_right h5lt] at h; cases h
            · rw [ite_eq_right h117] at h
              cases hesc : unescapeJsonByte (s.getUTF8Byte ⟨pos + utf8Len mid + 1⟩ h1lt) with
              | none => rw [hesc] at h; cases h
              | some ch =>
                  rw [hesc] at h; dsimp only at h
                  have ⟨hleE, hescSpec⟩ := unescapeJsonByte_spec _ (beq_eq_false_iff_ne.1 (Bool.eq_false_iff.2 h117)) ch hesc
                  have ⟨tl1, htlEq1, hs2a⟩ := splitAt_step_ascii hstep1 h1lt hleE
                  rw [hpush] at h
                  have htl1Len : tl1.length < cs.length := by rw [hcsEq, List.length_append, List.length_cons, htlEq1, List.length_cons]; omega
                  have ⟨outRest, hsOut, hlenOut, hauxOut⟩ := ih tl1.length (hlen ▸ htl1Len) (pos + utf8Len mid + 2) tl1 _ hs2a h rfl
                  refine ⟨outRest, hsOut, by omega, ?_⟩
                  have hneU : Char.ofNat (s.getUTF8Byte ⟨pos + utf8Len mid + 1⟩ h1lt).toNat ≠ 'u' := by
                    have htab : ∀ b : UInt8, b.toNat ≤ 127 → b ≠ 117 → Char.ofNat b.toNat ≠ 'u' := by decide
                    exact htab _ hleE (beq_eq_false_iff_ne.1 (Bool.eq_false_iff.2 h117))
                  rw [hcsEq, hplain, hcEq, htlEq1, parseStrAux_esc_ne_u _ _ _ hneU, hescSpec]; exact hauxOut
          · rw [dite_eq_right h1lt] at h; cases h

private theorem parseStrFast_sound (s : String) (pos : Nat) (cs : List Char) (res : String) (pos' : Nat)
    (hs : SplitAt s pos cs) (h : parseStrFast s pos = some (res, pos')) :
    ∃ rest, SplitAt s pos' rest ∧ rest.length + 1 ≤ cs.length ∧ parseStr cs = .ok (res, rest) := by
  unfold parseStrFast at h; dsimp only at h
  have ⟨mid, rest, hcsEq, hmidNo, hscan, hsRest, hextr, hend⟩ :=
    scanByteUntil_spec s isStrStopByte isStrStopChar isStrStop_hi isStrStop_lo isStrStop_qhi cs pos hs
  rw [hscan] at h
  rcases hend with ⟨rfl, hendEq⟩ | ⟨c, tl, hlt, rfl, hcle, _, hb⟩
  · rw [dite_eq_right (by omega)] at h; cases h
  · rw [dite_eq_left hlt, hb] at h
    by_cases h34 : (UInt8.ofNat c.toNat == 34) = true
    · rw [ite_eq_left h34] at h; cases h
      have hcEq : c = '"' := beq_iff_eq.1 ((asciiByte_beq_char c hcle '"' (by decide)).symm.trans h34)
      refine ⟨tl, splitAt_step_ascii_one hsRest hcle, by rw [hcsEq, List.length_append, List.length_cons]; omega, ?_⟩
      rw [parseStr, hcsEq, parseStrAux_plain mid (c :: tl) [] hmidNo, hcEq, parseStrAux.eq_def, List.append_nil, List.reverse_reverse, hextr]; simp
    · rw [ite_eq_right h34] at h
      exact parseStrEscLoop_sound s pos cs [] res pos' hs h

private theorem parseLitFast_sound (s : String) (pos : Nat) (cs : List Char) (j : Json) (pos' : Nat)
    (hs : SplitAt s pos cs) (h : parseLitFast s pos = some (j, pos')) :
    ∃ rest c0 r0, cs = c0 :: r0 ∧ (c0 = 'n' ∨ c0 = 't' ∨ c0 = 'f') ∧
      SplitAt s pos' rest ∧ rest.length + 4 ≤ cs.length ∧ parseLit cs = .ok (j, rest) := by
  unfold parseLitFast at h
  by_cases h4 : pos + 3 < s.utf8ByteSize
  · rw [dite_eq_left h4] at h; dsimp only at h
    split at h
    · rename_i hn; cases h
      rcases Bool.and_eq_true_iff.1 hn with ⟨hn2, hb3⟩; rcases Bool.and_eq_true_iff.1 hn2 with ⟨hn1, hb2⟩
      rcases Bool.and_eq_true_iff.1 hn1 with ⟨hb0, hb1⟩
      have ⟨r1, c1, s1⟩ := splitAt_step_char_eq hs (show pos < s.utf8ByteSize by omega) 'n' (by decide) hb0
      have ⟨r2, c2, s2⟩ := splitAt_step_char_eq s1 (show pos + 1 < s.utf8ByteSize by omega) 'u' (by decide) hb1
      have ⟨r3, c3, s3⟩ := splitAt_step_char_eq s2 (show pos + 2 < s.utf8ByteSize by omega) 'l' (by decide) hb2
      have ⟨r4, c4, s4⟩ := splitAt_step_char_eq s3 h4 'l' (by decide) hb3
      refine ⟨r4, 'n', r1, c1, .inl rfl, s4, by rw [c1, c2, c3, c4]; simp, by rw [c1, c2, c3, c4]; rfl⟩
    · split at h
      · rename_i ht; cases h
        rcases Bool.and_eq_true_iff.1 ht with ⟨ht2, hb3⟩; rcases Bool.and_eq_true_iff.1 ht2 with ⟨ht1, hb2⟩
        rcases Bool.and_eq_true_iff.1 ht1 with ⟨hb0, hb1⟩
        have ⟨r1, c1, s1⟩ := splitAt_step_char_eq hs (show pos < s.utf8ByteSize by omega) 't' (by decide) hb0
        have ⟨r2, c2, s2⟩ := splitAt_step_char_eq s1 (show pos + 1 < s.utf8ByteSize by omega) 'r' (by decide) hb1
        have ⟨r3, c3, s3⟩ := splitAt_step_char_eq s2 (show pos + 2 < s.utf8ByteSize by omega) 'u' (by decide) hb2
        have ⟨r4, c4, s4⟩ := splitAt_step_char_eq s3 h4 'e' (by decide) hb3
        refine ⟨r4, 't', r1, c1, .inr (.inl rfl), s4, by rw [c1, c2, c3, c4]; simp, by rw [c1, c2, c3, c4]; rfl⟩
      · by_cases h5 : pos + 4 < s.utf8ByteSize
        · rw [dite_eq_left h5] at h; split at h
          · rename_i hf; cases h
            rcases Bool.and_eq_true_iff.1 hf with ⟨hf3, hb4⟩; rcases Bool.and_eq_true_iff.1 hf3 with ⟨hf2, hb3⟩
            rcases Bool.and_eq_true_iff.1 hf2 with ⟨hf1, hb2⟩; rcases Bool.and_eq_true_iff.1 hf1 with ⟨hb0, hb1⟩
            have ⟨r1, c1, s1⟩ := splitAt_step_char_eq hs (show pos < s.utf8ByteSize by omega) 'f' (by decide) hb0
            have ⟨r2, c2, s2⟩ := splitAt_step_char_eq s1 (show pos + 1 < s.utf8ByteSize by omega) 'a' (by decide) hb1
            have ⟨r3, c3, s3⟩ := splitAt_step_char_eq s2 (show pos + 2 < s.utf8ByteSize by omega) 'l' (by decide) hb2
            have ⟨r4, c4, s4⟩ := splitAt_step_char_eq s3 h4 's' (by decide) hb3
            have ⟨r5, c5, s5⟩ := splitAt_step_char_eq s4 h5 'e' (by decide) hb4
            refine ⟨r5, 'f', r1, c1, .inr (.inr rfl), s5, by rw [c1, c2, c3, c4, c5]; simp, by rw [c1, c2, c3, c4, c5]; rfl⟩
          · cases h
        · rw [dite_eq_right h5] at h; cases h
  · rw [dite_eq_right h4] at h; cases h

private theorem parseContainerFast_sound {α : Type} (s : String) (closeC : Char) (hClose : closeC.toNat ≤ 127)
    (empty : Json) (wrap : List α → Json)
    (pItemsFast : Nat → Nat → List α → Option (List α × Nat))
    (pItems : Nat → Nat → List Char → Except String (List α × List Char))
    (ihItems : ∀ budget pos cs acc xs pos', SplitAt s pos cs → pItemsFast budget pos acc = some (xs, pos') →
      ∃ tail rest, xs = acc.reverse ++ tail ∧ SplitAt s pos' rest ∧ rest.length + 2 ≤ cs.length ∧
        ∀ f, cs.length - rest.length ≤ f → pItems f budget cs = .ok (tail, rest))
    (budget pos : Nat) (r0 : List Char) (j : Json) (pos' : Nat) (hs1 : SplitAt s pos r0)
    (h : (match budget with
      | 0 => none
      | b' + 1 =>
          let p1 := skipWsFast s pos
          if h1 : p1 < s.utf8ByteSize then
            if s.getUTF8Byte ⟨p1⟩ h1 == UInt8.ofNat closeC.toNat then some (empty, p1 + 1)
            else (pItemsFast b' p1 []).map fun (xs, p2) => (wrap xs, p2)
          else none) = some (j, pos')) :
    ∃ rest, SplitAt s pos' rest ∧ rest.length + 1 ≤ r0.length ∧
      ∀ f, r0.length - rest.length ≤ f → parseContainer closeC empty wrap (pItems f) budget r0 = .ok (j, rest) := by
  cases budget with
  | zero => cases h
  | succ b' =>
      dsimp only at h
      have hs2 := skipWsFast_spec s pos r0 hs1
      have hws1Len := skipWs_len_le r0
      by_cases hlt1 : skipWsFast s pos < s.utf8ByteSize
      · rw [dite_eq_left hlt1] at h
        by_cases hcl : (s.getUTF8Byte ⟨skipWsFast s pos⟩ hlt1 == UInt8.ofNat closeC.toNat) = true
        · rw [ite_eq_left hcl] at h; cases h
          have ⟨rest, hws1Eq, hsRest⟩ := splitAt_step_char_eq hs2 hlt1 closeC hClose hcl
          rw [hws1Eq, List.length_cons] at hws1Len
          refine ⟨rest, hsRest, by omega, fun f _ => ?_⟩
          unfold parseContainer; dsimp only; rw [hws1Eq]; simp
        · rw [ite_eq_right hcl] at h
          cases hp : pItemsFast b' (skipWsFast s pos) [] with
          | none => rw [hp] at h; cases h
          | some xp =>
              rw [hp] at h; cases h
              have ⟨tail, rest, hxsEq, hsRest, hlenR, hspec⟩ := ihItems b' (skipWsFast s pos) (skipWs r0) [] xp.1 xp.2 hs2 hp
              simp only [List.reverse_nil, List.nil_append] at hxsEq; subst hxsEq
              cases hws1Eq : skipWs r0 with
              | nil => rw [hws1Eq, List.length_nil] at hlenR; omega
              | cons c1 r1 =>
                  have hneC : (c1 == closeC) = false := splitAt_head_ne_ascii (hws1Eq ▸ hs2) hlt1 closeC hClose hcl
                  refine ⟨rest, hsRest, by omega, fun f hf => ?_⟩
                  unfold parseContainer; dsimp only; rw [hws1Eq]; dsimp only
                  rw [hneC, ite_eq_right Bool.false_ne_true, ← hws1Eq, hspec f (by omega)]; rfl
      · rw [dite_eq_right hlt1] at h; cases h

private theorem parseFast_sound_all (s : String) (fuel : Nat) :
    (∀ budget pos cs j pos', SplitAt s pos cs → parseValFast s fuel budget pos = some (j, pos') →
      ∃ rest, SplitAt s pos' rest ∧ rest.length + 1 ≤ cs.length ∧ ∀ f, cs.length - rest.length ≤ f → parseVal f budget cs = .ok (j, rest)) ∧
    (∀ budget pos cs acc xs pos', SplitAt s pos cs → parseElemsFast s fuel budget pos acc = some (xs, pos') →
      ∃ tail rest, xs = acc.reverse ++ tail ∧ SplitAt s pos' rest ∧ rest.length + 2 ≤ cs.length ∧
        ∀ f, cs.length - rest.length ≤ f → parseElems f budget cs = .ok (tail, rest)) ∧
    (∀ budget pos cs acc ms pos', SplitAt s pos cs → parseMembersFast s fuel budget pos acc = some (ms, pos') →
      ∃ tail rest, ms = acc.reverse ++ tail ∧ SplitAt s pos' rest ∧ rest.length + 4 ≤ cs.length ∧
        ∀ f, cs.length - rest.length ≤ f → parseMembers f budget cs = .ok (tail, rest)) := by
  induction fuel with
  | zero => exact ⟨(fun _ _ _ _ _ _ h => by unfold parseValFast at h; cases h), (fun _ _ _ _ _ _ _ h => by unfold parseElemsFast at h; cases h), (fun _ _ _ _ _ _ _ h => by unfold parseMembersFast at h; cases h)⟩
  | succ fuel' ih =>
      obtain ⟨ihV, ihE, ihM⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro budget pos cs j pos' hs h
        unfold parseValFast at h; dsimp only at h
        have hs0 := skipWsFast_spec s pos cs hs
        have hwsLen := skipWs_len_le cs
        by_cases hlt : skipWsFast s pos < s.utf8ByteSize
        · rw [dite_eq_left hlt] at h
          by_cases h34 : (s.getUTF8Byte ⟨skipWsFast s pos⟩ hlt == 34) = true
          · rw [ite_eq_left h34] at h
            have ⟨r0, hwsEq, hs1⟩ := splitAt_step_char_eq hs0 hlt '"' (by decide) h34
            rw [hwsEq, List.length_cons] at hwsLen
            cases hp : parseStrFast s (skipWsFast s pos + 1) with
            | none => rw [hp] at h; cases h
            | some sp =>
                rw [hp] at h; cases h
                have ⟨rest, hsRest, hlenR, hspec⟩ := parseStrFast_sound s (skipWsFast s pos + 1) r0 sp.1 sp.2 hs1 hp
                refine ⟨rest, hsRest, by omega, fun f hf => ?_⟩
                cases f with | zero => omega | succ f' =>
                  unfold parseVal; rw [hwsEq]; simp only [beq_self_eq_true, ↓reduceIte, hspec, Except.map]
          · rw [ite_eq_right h34] at h
            by_cases h91 : (s.getUTF8Byte ⟨skipWsFast s pos⟩ hlt == 91) = true
            · rw [ite_eq_left h91] at h
              have ⟨r0, hwsEq, hs1⟩ := splitAt_step_char_eq hs0 hlt '[' (by decide) h91
              rw [hwsEq, List.length_cons] at hwsLen
              have ⟨rest, hsRest, hlenR, hspec⟩ := parseContainerFast_sound s ']' (by decide) (.arr []) .arr (parseElemsFast s fuel') parseElems ihE budget (skipWsFast s pos + 1) r0 j pos' hs1 h
              refine ⟨rest, hsRest, by omega, fun f hf => ?_⟩
              cases f with | zero => omega | succ f' =>
                unfold parseVal; rw [hwsEq]; dsimp only
                rw [show ('[' == '"') = false from rfl, beq_self_eq_true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, hspec f' (by omega)]
            · rw [ite_eq_right h91] at h
              by_cases h123 : (s.getUTF8Byte ⟨skipWsFast s pos⟩ hlt == 123) = true
              · rw [ite_eq_left h123] at h
                have ⟨r0, hwsEq, hs1⟩ := splitAt_step_char_eq hs0 hlt '{' (by decide) h123
                rw [hwsEq, List.length_cons] at hwsLen
                have ⟨rest, hsRest, hlenR, hspec⟩ := parseContainerFast_sound s '}' (by decide) (.obj []) .obj (parseMembersFast s fuel') parseMembers
                  (fun b p c a m p' hs hm => have ⟨t, r, he, hsr, hl, hf⟩ := ihM b p c a m p' hs hm; ⟨t, r, he, hsr, by omega, hf⟩)
                  budget (skipWsFast s pos + 1) r0 j pos' hs1 h
                refine ⟨rest, hsRest, by omega, fun f hf => ?_⟩
                cases f with | zero => omega | succ f' =>
                  unfold parseVal; rw [hwsEq]; dsimp only
                  rw [show ('{' == '"') = false from rfl, show ('{' == '[') = false from rfl, beq_self_eq_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, hspec f' (by omega)]
              · rw [ite_eq_right h123] at h
                by_cases hnum : (s.getUTF8Byte ⟨skipWsFast s pos⟩ hlt == 45 || isDigitByte (s.getUTF8Byte ⟨skipWsFast s pos⟩ hlt)) = true
                · rw [ite_eq_left hnum] at h
                  have hleB : (s.getUTF8Byte ⟨skipWsFast s pos⟩ hlt).toNat ≤ 127 := by
                    rcases Bool.or_eq_true_iff.1 hnum with h45 | hdg
                    · rw [beq_iff_eq.1 h45]; decide
                    · by_cases h1 : (s.getUTF8Byte ⟨skipWsFast s pos⟩ hlt).toNat ≤ 127
                      · exact h1
                      · rw [(isDigitByte_spec _).1 (by omega)] at hdg; cases hdg
                  have ⟨r0, hwsEq, _⟩ := splitAt_step_ascii hs0 hlt hleB
                  cases hp : parseNumFast s (skipWsFast s pos) with
                  | none => rw [hp] at h; cases h
                  | some np =>
                      rw [hp] at h; cases h
                      have ⟨rest, hsRest, hlenR, hspec⟩ := parseNumFast_sound s (skipWsFast s pos) (skipWs cs) np.1 np.2 hs0 hp
                      have hcondC : ∀ k : UInt8, k.toNat ≤ 127 → (k == 34) = false → (k == 91) = false → (k == 123) = false → (k == 45 || isDigitByte k) = true →
                          (Char.ofNat k.toNat == '"') = false ∧ (Char.ofNat k.toNat == '[') = false ∧ (Char.ofNat k.toNat == '{') = false ∧
                          (Char.ofNat k.toNat == '-' || isDigit (Char.ofNat k.toNat)) = true := by decide
                      have hc := hcondC _ hleB (Bool.eq_false_iff.2 h34) (Bool.eq_false_iff.2 h91) (Bool.eq_false_iff.2 h123) hnum
                      refine ⟨rest, hsRest, by omega, fun f hf => ?_⟩
                      cases f with | zero => omega | succ f' =>
                        unfold parseVal; rw [hwsEq]; dsimp only
                        rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, ← hwsEq, hspec]; rfl
                · rw [ite_eq_right hnum] at h
                  have ⟨rest, c0, r0, hwsEq, hcLit, hsRest, hlenR, hspec⟩ := parseLitFast_sound s (skipWsFast s pos) (skipWs cs) j pos' hs0 h
                  refine ⟨rest, hsRest, by omega, fun f hf => ?_⟩
                  cases f with | zero => omega | succ f' =>
                    unfold parseVal; rw [hwsEq]; dsimp only
                    rcases hcLit with rfl | rfl | rfl <;> (
                      rw [show (_ == '"') = false from rfl, show (_ == '[') = false from rfl, show (_ == '{') = false from rfl, show (_ == '-' || isDigit _) = false from rfl,
                          ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ← hwsEq]
                      exact hspec)
        · rw [dite_eq_right hlt] at h; cases h
      · intro budget pos cs acc xs pos' hs h
        unfold parseElemsFast at h
        cases hv : parseValFast s fuel' budget pos with
        | none => rw [hv] at h; cases h
        | some vp =>
            rw [hv] at h; dsimp only at h
            have ⟨cs1, hs1, hlen1, hvSpec⟩ := ihV budget pos cs vp.1 vp.2 hs hv
            have hs2 := skipWsFast_spec s vp.2 cs1 hs1
            have hwsLen := skipWs_len_le cs1
            by_cases hlt : skipWsFast s vp.2 < s.utf8ByteSize
            · rw [dite_eq_left hlt] at h
              by_cases h44 : (s.getUTF8Byte ⟨skipWsFast s vp.2⟩ hlt == 44) = true
              · rw [ite_eq_left h44] at h
                have ⟨r2, hwsEq, hs3⟩ := splitAt_step_char_eq hs2 hlt ',' (by decide) h44
                rw [hwsEq, List.length_cons] at hwsLen
                have hs4 := skipWsFast_spec s (skipWsFast s vp.2 + 1) r2 hs3
                have hws4Len := skipWs_len_le r2
                have ⟨tailR, rest, hxsEq, hsRest, hlenR, hspecR⟩ := ihE budget _ (skipWs r2) (vp.1 :: acc) xs pos' hs4 h
                refine ⟨vp.1 :: tailR, rest, by rw [hxsEq, List.reverse_cons, List.append_assoc, List.singleton_append], hsRest, by omega, fun f hf => ?_⟩
                cases f with | zero => omega | succ f' =>
                  unfold parseElems parseSep
                  rw [hvSpec f' (by omega)]; dsimp only [Except.bind]
                  rw [hwsEq]; simp only [beq_self_eq_true, ↓reduceIte, hspecR f' (by omega), Except.map]
              · rw [ite_eq_right h44] at h
                by_cases h93 : (s.getUTF8Byte ⟨skipWsFast s vp.2⟩ hlt == 93) = true
                · rw [ite_eq_left h93] at h; cases h
                  have ⟨rest, hwsEq, hsRest⟩ := splitAt_step_char_eq hs2 hlt ']' (by decide) h93
                  rw [hwsEq, List.length_cons] at hwsLen
                  refine ⟨[vp.1], rest, by simp, hsRest, by omega, fun f hf => ?_⟩
                  cases f with | zero => omega | succ f' =>
                    unfold parseElems parseSep
                    rw [hvSpec f' (by omega)]; dsimp only [Except.bind]
                    rw [hwsEq]; simp
                · rw [ite_eq_right h93] at h; cases h
            · rw [dite_eq_right hlt] at h; cases h
      · intro budget pos cs acc ms pos' hs h
        unfold parseMembersFast at h; dsimp only at h
        have hs0 := skipWsFast_spec s pos cs hs
        have hws0Len := skipWs_len_le cs
        by_cases hlt0 : skipWsFast s pos < s.utf8ByteSize
        · rw [dite_eq_left hlt0] at h
          by_cases h34 : (s.getUTF8Byte ⟨skipWsFast s pos⟩ hlt0 == 34) = true
          · rw [ite_eq_left h34] at h
            have ⟨r0, hws0Eq, hs1⟩ := splitAt_step_char_eq hs0 hlt0 '"' (by decide) h34
            rw [hws0Eq, List.length_cons] at hws0Len
            cases hk : parseStrFast s (skipWsFast s pos + 1) with
            | none => rw [hk] at h; cases h
            | some kp =>
                rw [hk] at h; dsimp only at h
                have ⟨cs1, hs2, hlenK, hkSpec⟩ := parseStrFast_sound s _ r0 kp.1 kp.2 hs1 hk
                have hs3 := skipWsFast_spec s kp.2 cs1 hs2
                have hws1Len := skipWs_len_le cs1
                by_cases hlt2 : skipWsFast s kp.2 < s.utf8ByteSize
                · rw [dite_eq_left hlt2] at h
                  by_cases h58 : (s.getUTF8Byte ⟨skipWsFast s kp.2⟩ hlt2 == 58) = true
                  · rw [ite_eq_left h58] at h
                    have ⟨r2, hws1Eq, hs4⟩ := splitAt_step_char_eq hs3 hlt2 ':' (by decide) h58
                    rw [hws1Eq, List.length_cons] at hws1Len
                    have hs5 := skipWsFast_spec s (skipWsFast s kp.2 + 1) r2 hs4
                    have hws2Len := skipWs_len_le r2
                    cases hv : parseValFast s fuel' budget (skipWsFast s (skipWsFast s kp.2 + 1)) with
                    | none => rw [hv] at h; cases h
                    | some vp =>
                        rw [hv] at h; dsimp only at h
                        have ⟨cs3, hs6, hlenV, hvSpec⟩ := ihV budget _ (skipWs r2) vp.1 vp.2 hs5 hv
                        have hs7 := skipWsFast_spec s vp.2 cs3 hs6
                        have hws3Len := skipWs_len_le cs3
                        by_cases hlt4 : skipWsFast s vp.2 < s.utf8ByteSize
                        · rw [dite_eq_left hlt4] at h
                          by_cases h44 : (s.getUTF8Byte ⟨skipWsFast s vp.2⟩ hlt4 == 44) = true
                          · rw [ite_eq_left h44] at h
                            have ⟨r4, hws3Eq, hs8⟩ := splitAt_step_char_eq hs7 hlt4 ',' (by decide) h44
                            rw [hws3Eq, List.length_cons] at hws3Len
                            have hs9 := skipWsFast_spec s (skipWsFast s vp.2 + 1) r4 hs8
                            have hws4Len := skipWs_len_le r4
                            have ⟨tailR, rest, hmsEq, hsRest, hlenR, hspecR⟩ := ihM budget _ (skipWs r4) ((kp.1, vp.1) :: acc) ms pos' hs9 h
                            refine ⟨(kp.1, vp.1) :: tailR, rest, by rw [hmsEq, List.reverse_cons, List.append_assoc, List.singleton_append], hsRest, by omega, fun f hf => ?_⟩
                            cases f with | zero => omega | succ f' =>
                              unfold parseMembers parseSep parseMember
                              simp only [hws0Eq, hkSpec, Except.bind, hws1Eq, hvSpec f' (by omega), Except.map, hws3Eq, beq_self_eq_true, ↓reduceIte, hspecR f' (by omega)]
                          · rw [ite_eq_right h44] at h
                            by_cases h125 : (s.getUTF8Byte ⟨skipWsFast s vp.2⟩ hlt4 == 125) = true
                            · rw [ite_eq_left h125] at h; cases h
                              have ⟨rest, hws3Eq, hsRest⟩ := splitAt_step_char_eq hs7 hlt4 '}' (by decide) h125
                              rw [hws3Eq, List.length_cons] at hws3Len
                              refine ⟨[(kp.1, vp.1)], rest, by simp, hsRest, by omega, fun f hf => ?_⟩
                              cases f with | zero => omega | succ f' =>
                                unfold parseMembers parseSep parseMember
                                simp [hws0Eq, hkSpec, Except.bind, hws1Eq, hvSpec f' (by omega), Except.map, hws3Eq]
                            · rw [ite_eq_right h125] at h; cases h
                        · rw [dite_eq_right hlt4] at h; cases h
                  · rw [ite_eq_right h58] at h; cases h
                · rw [dite_eq_right hlt2] at h; cases h
          · rw [ite_eq_right h34] at h; cases h
        · rw [dite_eq_right hlt0] at h; cases h

end Json

abbrev parseFast (s : String) (maxDepth : Nat := 64) : Except String Json := Json.parseFast s maxDepth

@[csimp] theorem parse_eq_parseFast : @Qed.parse = @Qed.parseFast := by
  funext s maxDepth; unfold parseFast Json.parseFast
  cases h : Json.parseValFast s (s.utf8ByteSize + 1) maxDepth 0 with
  | none => rfl
  | some jp =>
      rcases jp with ⟨j, pos'⟩; dsimp only
      split
      · rename_i hend
        have ⟨rest, hsRest, _, hspec⟩ := (Json.parseFast_sound_all s (s.utf8ByteSize + 1)).1 maxDepth 0 s.toList j pos' (Json.splitAt_zero s) h
        have hsEnd := Json.skipWsFast_spec s pos' rest hsRest
        have hnil := Json.splitAt_end hsEnd (beq_iff_eq.1 hend)
        unfold parse; dsimp only
        rw [hspec (s.toList.length + 1) (by omega)]; dsimp only [Except.bind]
        rw [hnil]; rfl
      · rfl

instance : Repr Json where reprPrec j _ := Std.Format.text j.render

def Json.bool? : Json → Option Bool                   | .bool b => some b | _ => none
def Json.str?  : Json → Option String                 | .str s  => some s | _ => none
def Json.num?  : Json → Option JsonNumber             | .num n  => some n | _ => none
def Json.arr?  : Json → Option (List Json)            | .arr es => some es | _ => none
def Json.obj?  : Json → Option (List (String × Json)) | .obj ms => some ms | _ => none
def Json.object (entries : Array (String × Json)) : Json := .obj entries.toList
def Json.array  (entries : Array Json) : Json := .arr entries.toList
@[noinline] def Json.field (j : Json) (key : String) : Except String Json :=
  match j with | .obj ms => (ms.foldl (fun acc kv => if kv.1 == key then some kv.2 else acc) none).elim (.error s!"missing key '{key}'") .ok | _ => .error "expected an object"
@[noinline] def Json.get? (j : Json) (key : String) : Option Json := (j.field key).toOption
def Json.strAt? (j : Json) (k : String) : Option String := (j.get? k).bind (·.str?)
def Json.strAtD (j : Json) (k : String) (d : String := "") : String := (j.strAt? k).getD d
def Json.boolAt? (j : Json) (k : String) : Option Bool := (j.get? k).bind (·.bool?)
def Json.natAt? (j : Json) (k : String) : Option Nat := (j.get? k).bind (·.num?) |>.bind fun n => n.toInt?.bind fun i => if 0 ≤ i then some i.toNat else none
def Json.arrAt (j : Json) (k : String) : List Json := ((j.get? k).bind (·.arr?)).getD []
/-- Walks a dot-separated path (object keys and numeric array indices, e.g. `"choices.0.delta.content"`). -/
def Json.atPath (j : Json) (path : String) : Option Json :=
  (Str.splitChar path '.').foldlM (init := j) fun cur seg => match cur with | .arr es => (Str.parseNat? seg).bind (es[·]?) | .obj _ => cur.get? seg | _ => none
def Json.pathStr? (j : Json) (path : String) : Option String := (j.atPath path).bind (·.str?)
def Json.path? (raw : String) (path : String) : Option Json := (Json.parse raw).toOption.bind (·.atPath path)
def Json.pathStr (raw : String) (path : String) (default : String := "") : String := ((Json.path? raw path).bind (·.str?)).getD default

class ToJson (α : Type) where toJson : α → Json
class FromJson (α : Type) where fromJson : Json → Except String α
export ToJson (toJson)
export FromJson (fromJson)

instance : ToJson Unit := ⟨fun _ => .arr []⟩
instance : FromJson Unit := ⟨fun | .arr [] => .ok () | _ => .error "expected []"⟩
instance : ToJson Json := ⟨id⟩
instance : FromJson Json := ⟨.ok⟩
instance : ToJson JsonNumber := ⟨.num⟩
instance : FromJson JsonNumber := ⟨fun j => j.num?.elim (.error "expected a number") .ok⟩
instance : ToJson Bool := ⟨.bool⟩
instance : FromJson Bool := ⟨fun j => j.bool?.elim (.error "expected a boolean") .ok⟩
instance : ToJson String := ⟨.str⟩
instance : FromJson String := ⟨fun j => j.str?.elim (.error "expected a string") .ok⟩
instance : ToJson Int := ⟨fun i => .num ⟨i, 0⟩⟩
instance : FromJson Int := ⟨fun | .num n => n.toInt?.elim (.error "expected an integer") .ok | _ => .error "expected an integer"⟩
instance : ToJson Nat := ⟨fun n => .num ⟨(n : Int), 0⟩⟩
instance : FromJson Nat := ⟨fun | .num n => n.toInt?.elim (.error "expected an integer") fun m => if 0 ≤ m then .ok m.toNat else .error "expected a non-negative integer" | _ => .error "expected a natural number"⟩
instance : ToJson Float := ⟨fun f => (Json.parse (toString f)).toOption.getD (.num ⟨0, 0⟩)⟩
instance : FromJson Float := ⟨fun | .num n => let mag := Float.ofScientific n.mantissa.natAbs (n.exponent < 0) n.exponent.natAbs; .ok (if n.mantissa < 0 then -mag else mag) | _ => .error "expected a number"⟩
section
variable {α β : Type}
instance [ToJson α] : ToJson (List α) := ⟨fun xs => .arr (xs.map toJson)⟩
instance [FromJson α] : FromJson (List α) := ⟨fun | .arr es => es.mapM fromJson | _ => .error "expected an array"⟩
instance [ToJson α] : ToJson (Array α) := ⟨fun xs => .arr (xs.toList.map toJson)⟩
instance [FromJson α] : FromJson (Array α) := ⟨fun j => (fromJson j : Except String (List α)).map List.toArray⟩
instance [ToJson α] : ToJson (Option α) := ⟨fun a => a.elim .null toJson⟩
instance [FromJson α] : FromJson (Option α) := ⟨fun | .null => .ok none | j => (fromJson j : Except String α).map some⟩
instance [ToJson α] [ToJson β] : ToJson (α × β) := ⟨fun (a, b) => .arr [toJson a, toJson b]⟩
instance [FromJson α] [FromJson β] : FromJson (α × β) := ⟨fun | .arr [ja, jb] => (fromJson ja).bind fun a => (fromJson jb).map (a, ·) | _ => .error "expected a 2-element array"⟩
instance [ToJson α] [ToJson β] : ToJson (Sum α β) := ⟨fun | .inl a => .arr [.num ⟨0, 0⟩, toJson a] | .inr b => .arr [.num ⟨1, 0⟩, toJson b]⟩
instance [FromJson α] [FromJson β] : FromJson (Sum α β) := ⟨fun | .arr [.num ⟨0, 0⟩, ja] => (fromJson ja : Except String α).map .inl | .arr [.num ⟨1, 0⟩, jb] => (fromJson jb : Except String β).map .inr | _ => .error "expected a tagged sum array"⟩
end

class FromJsonField (α : Type) where fromField : Json → String → Except String α
export FromJsonField (fromField)
@[noinline, nospecialize] def fromFieldVal [FromJson α] (key : String) (v : Json) : Except String α :=
  match (fromJson v : Except String α) with | .ok a => .ok a | .error e => .error s!"{key}: {e}"
instance (priority := low) [FromJson α] : FromJsonField α where fromField j key := (j.field key).bind (fromFieldVal key)
instance [FromJson α] : FromJsonField (Option α) where
  fromField j key := match j.get? key with | none | some .null => .ok none | some v => (fromFieldVal key v).map some

@[noinline, nospecialize] def jsonObjFromField {α : Type} [FromJsonField α] (j : Json) (k : String) : Except String α := fromField j k
@[noinline, nospecialize] def jsonObjToJson {α : Type} [ToJson α] (v : α) : Json := toJson v

declare_syntax_cat jsonObjField
syntax ident (" := " term)? : jsonObjField

syntax "json_obj_codec% " (&"private ")? ident " [" jsonObjField,* "]" (" validate " term)? : command

macro_rules
  | `(json_obj_codec% $[private%$p?]? $ty:ident [$fs:jsonObjField,*] $[validate $val?:term]?) => do
      let rec go : List (Lean.TSyntax `jsonObjField) → Array (Lean.TSyntax `term) → Array Lean.Ident → Array (Lean.TSyntax `term) →
          Lean.MacroM (Array (Lean.TSyntax `term) × Array Lean.Ident × Array (Lean.TSyntax `term))
        | [], es, ds, vs => pure (es, ds, vs)
        | f :: rest, es, ds, vs => do
            let `(jsonObjField| $id:ident $[:= $d?:term]?) := f | Lean.Macro.throwUnsupported
            let k := Lean.Syntax.mkStrLit id.getId.eraseMacroScopes.toString
            let decVal ← match d? with
              | some d => `((← Qed.jsonObjFromField (α := Option _) j $k).getD $d)
              | none   => `(← Qed.jsonObjFromField j $k)
            go rest (es.push (← `(($k, Qed.jsonObjToJson v.$id)))) (ds.push id) (vs.push decVal)
      let (encItems, decFields, decVals) ← go fs.getElems.toList #[] #[] #[]
      let toFnId := Lean.mkIdentFrom ty (ty.getId ++ `_toJsonCodec)
      let fromFnId := Lean.mkIdentFrom ty (ty.getId ++ `_fromJsonCodec)
      let recExpr ← `(({ $[$decFields:ident := $decVals:term],* } : $ty))
      let fromBody ← match val? with
        | some vfn => `(do let r := $recExpr; let () ← ($vfn:term) r; return r)
        | none     => `(do return $recExpr)
      let mkToDef ← match p? with
        | some _ => `(command| @[noinline] private def $toFnId (v : $ty) : Qed.Json := Qed.Json.obj [$[$encItems:term],*])
        | none   => `(command| @[noinline] def $toFnId (v : $ty) : Qed.Json := Qed.Json.obj [$[$encItems:term],*])
      let mkFromDef ← match p? with
        | some _ => `(command| @[noinline] private def $fromFnId (j : Qed.Json) : Except String $ty := $fromBody)
        | none   => `(command| @[noinline] def $fromFnId (j : Qed.Json) : Except String $ty := $fromBody)
      let mkInst (cls body : Lean.TSyntax `term) (low : Bool := false) := match p?, low with
        | some _, true  => `(command| private instance (priority := low) : $cls := ⟨$body⟩)
        | some _, false => `(command| private instance : $cls := ⟨$body⟩)
        | none,   true  => `(command| instance (priority := low) : $cls := ⟨$body⟩)
        | none,   false => `(command| instance : $cls := ⟨$body⟩)
      return Lean.mkNullNode #[mkToDef, mkFromDef, ← mkInst (← `(Qed.ToJson $ty)) toFnId, ← mkInst (← `(Qed.FromJson $ty)) fromFnId,
        ← mkInst (← `(Repr $ty)) (← `(fun (v : $ty) _ => Std.Format.text (Qed.Json.render ($toFnId v)))) (low := true)]

end Qed
