import Qed.Html

namespace Qed.Base64

def encodeChar (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n) else if n < 52 then Char.ofNat (71 + n)
  else if n < 62 then Char.ofNat (n - 4) else if n == 62 then '+' else '/'
def decodeChar (c : Char) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then some (n - 65) else if 97 ≤ n && n ≤ 122 then some (n - 71)
  else if 48 ≤ n && n ≤ 57 then some (n + 4) else if n == 43 then some 62 else if n == 47 then some 63 else none
def isUrlChar (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-' || c == '_'
def toUrlChar : Char → Char | '+' => '-' | '/' => '_' | c => c
def fromUrlChar : Char → Char | '-' => '+' | '_' => '/' | c => c

private def decChar (c : Char) : Except String Nat := (decodeChar c).elim (.error "base64: invalid character") .ok

private theorem char_ne_of_toNat {n k : Nat} {t : Char} (hle : n ≤ 127) (hne : n ≠ k) (ht : t.toNat = k := by decide) : Char.ofNat n ≠ t := fun e =>
  hne (by have := congrArg Char.toNat e; rw [char_ofNat_toNat_le_127 hle, ht] at this; exact this)
private theorem toUrlChar_id {n : Nat} (hle : n ≤ 127) (h1 : n ≠ 43) (h2 : n ≠ 47) : toUrlChar (Char.ofNat n) = Char.ofNat n := by
  unfold toUrlChar; split <;> first | exact absurd ‹_› (char_ne_of_toNat hle h1 (t := '+')) | exact absurd ‹_› (char_ne_of_toNat hle h2 (t := '/')) | rfl
private theorem fromUrlChar_id {n : Nat} (hle : n ≤ 127) (h1 : n ≠ 45) (h2 : n ≠ 95) : fromUrlChar (Char.ofNat n) = Char.ofNat n := by
  unfold fromUrlChar; split <;> first | exact absurd ‹_› (char_ne_of_toNat hle h1 (t := '-')) | exact absurd ‹_› (char_ne_of_toNat hle h2 (t := '_')) | rfl
private theorem rng_true {n lo hi : Nat} (h1 : lo ≤ n) (h2 : n ≤ hi) : (lo ≤ n && n ≤ hi) = true := by rw [decide_eq_true h1, decide_eq_true h2]; rfl
private theorem rng_false {n lo hi : Nat} (h : n < lo ∨ hi < n) : (lo ≤ n && n ≤ hi) = false :=
  Bool.and_eq_false_iff.2 (h.elim (fun h1 => .inl (decide_eq_false (by omega))) (fun h2 => .inr (decide_eq_false (by omega))))

private theorem char_spec (n : Nat) (hn : n < 64) : decodeChar (encodeChar n) = some n ∧ isUrlChar (toUrlChar (encodeChar n)) = true := by
  unfold encodeChar
  by_cases h1 : n < 26
  · rw [ite_eq_left h1, toUrlChar_id (by omega) (by omega) (by omega)]; have hto := char_ofNat_toNat_le_127 (n := 65 + n) (by omega)
    exact ⟨by unfold decodeChar; dsimp only; rw [hto, rng_true (by omega) (by omega)]; simp only [↓reduceIte, show 65 + n - 65 = n by omega],
      by simp only [isUrlChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; left; left; left; left; change 65 ≤ (Char.ofNat _).toNat ∧ (Char.ofNat _).toNat ≤ 90; rw [hto]; omega⟩
  · rw [ite_eq_right h1]; by_cases h2 : n < 52
    · rw [ite_eq_left h2, toUrlChar_id (by omega) (by omega) (by omega)]; have hto := char_ofNat_toNat_le_127 (n := 71 + n) (by omega)
      exact ⟨by unfold decodeChar; dsimp only; rw [hto, rng_false (.inr (by omega)), rng_true (by omega) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte, show 71 + n - 71 = n by omega],
        by simp only [isUrlChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; left; left; left; right; change 97 ≤ (Char.ofNat _).toNat ∧ (Char.ofNat _).toNat ≤ 122; rw [hto]; omega⟩
    · rw [ite_eq_right h2]; by_cases h3 : n < 62
      · rw [ite_eq_left h3, toUrlChar_id (by omega) (by omega) (by omega)]; have hto := char_ofNat_toNat_le_127 (n := n - 4) (by omega)
        exact ⟨by unfold decodeChar; dsimp only; rw [hto, rng_false (.inl (by omega)), rng_false (.inl (by omega)), rng_true (by omega) (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte, show n - 4 + 4 = n by omega],
          by simp only [isUrlChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; left; left; right; change 48 ≤ (Char.ofNat _).toNat ∧ (Char.ofNat _).toNat ≤ 57; rw [hto]; omega⟩
      · rw [ite_eq_right h3]; rcases (show n = 62 ∨ n = 63 by omega) with rfl | rfl <;> decide

private theorem dec_enc (n : Nat) (h : n < 64) : decChar (encodeChar n) = .ok n := by simp [decChar, (char_spec n h).1]
private theorem enc_ne_pad (n : Nat) (h : n < 64) : (encodeChar n == '=') = false :=
  beq_false_of_ne fun heq => by have h1 := (char_spec n h).1; rw [heq] at h1; cases h1

def encodeListWith (f : Nat → Char) (pad : Bool) : List UInt8 → List Char
  | [] => []
  | [b0] => let n0 := b0.toNat; let cs := [f (n0 / 4), f ((n0 % 4) * 16)]; if pad then cs ++ ['=', '='] else cs
  | [b0, b1] => let n0 := b0.toNat; let n1 := b1.toNat; let cs := [f (n0 / 4), f ((n0 % 4) * 16 + n1 / 16), f ((n1 % 16) * 4)]; if pad then cs ++ ['='] else cs
  | b0 :: b1 :: b2 :: rest =>
      let n0 := b0.toNat; let n1 := b1.toNat; let n2 := b2.toNat
      f (n0 / 4) :: f ((n0 % 4) * 16 + n1 / 16) :: f ((n1 % 16) * 4 + n2 / 64) :: f (n2 % 64) :: encodeListWith f pad rest

def decodeQuad (c0 c1 c2 c3 : Char) (isLast : Bool) : Except String (List UInt8) :=
  (decChar c0).bind fun v0 => (decChar c1).bind fun v1 =>
    let b0 := UInt8.ofNat (v0 * 4 + v1 / 16)
    if isLast && c2 == '=' && c3 == '=' then
      if v1 % 16 == 0 then .ok [b0] else .error "base64: non-canonical padding bits"
    else (decChar c2).bind fun v2 =>
      let b1 := UInt8.ofNat ((v1 % 16) * 16 + v2 / 4)
      if isLast && c3 == '=' then
        if v2 % 4 == 0 then .ok [b0, b1] else .error "base64: non-canonical padding bits"
      else (decChar c3).map fun v3 => [b0, b1, UInt8.ofNat ((v2 % 4) * 64 + v3)]

def decodeList : List Char → Except String (List UInt8)
  | [] => .ok []
  | c0 :: c1 :: c2 :: c3 :: rest => (decodeQuad c0 c1 c2 c3 rest.isEmpty).bind fun chunk => (decodeList rest).map (chunk ++ ·)
  | _ => .error "base64: invalid length"

private theorem u8_eq (b : UInt8) {k : Nat} (h : k = b.toNat) : UInt8.ofNat k = b := h ▸ UInt8.ofNat_toNat

theorem decodeList_encodeList : ∀ bs : List UInt8, decodeList (encodeListWith encodeChar true bs) = .ok bs
  | [] => rfl
  | [b0] => by
      have := b0.toNat_lt; have hpad : ((b0.toNat % 4) * 16) % 16 = 0 := by omega
      simp only [encodeListWith, decodeList, decodeQuad, List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.cons_append, List.nil_append]
      repeat rw [dec_enc _ (by omega)]
      simp only [Except.bind, Except.map, hpad, beq_self_eq_true, ↓reduceIte, List.append_nil, Except.ok.injEq, List.cons.injEq, and_true]; exact u8_eq b0 (by omega)
  | [b0, b1] => by
      have := b0.toNat_lt; have := b1.toNat_lt; have hpad : ((b1.toNat % 16) * 4) % 4 = 0 := by omega
      simp only [encodeListWith, ↓reduceIte, List.cons_append, List.nil_append, decodeList, decodeQuad, List.isEmpty_nil]
      repeat rw [dec_enc _ (by omega)]
      simp only [Except.bind, enc_ne_pad ((b1.toNat % 16) * 4) (by omega), hpad, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Except.map, List.append_nil, Except.ok.injEq, List.cons.injEq, and_true]
      exact ⟨u8_eq b0 (by omega), u8_eq b1 (by omega)⟩
  | b0 :: b1 :: b2 :: rest => by
      have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt
      simp only [encodeListWith, decodeList, decodeQuad]
      repeat rw [dec_enc _ (by omega)]
      simp only [Except.bind, Except.map, enc_ne_pad (b2.toNat % 64) (by omega), Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        decodeList_encodeList rest, List.cons_append, List.nil_append, Except.ok.injEq, List.cons.injEq, and_true]
      exact ⟨u8_eq b0 (by omega), u8_eq b1 (by omega), u8_eq b2 (by omega)⟩

def encode (bs : ByteArray) : String := String.ofList (encodeListWith encodeChar true bs.data.toList)
def decode (s : String) : Except String ByteArray := (decodeList s.toList).map fun xs => ByteArray.mk xs.toArray
theorem decode_encode (bs : ByteArray) : decode (encode bs) = .ok bs := by unfold decode encode; rw [String.toList_ofList, decodeList_encodeList]; cases bs; rfl

def encodeUrl (bs : ByteArray) : String := String.ofList (encodeListWith (fun n => toUrlChar (encodeChar n)) false bs.data.toList)
private def decodeUrlSlow (s : String) : Except String ByteArray :=
  let cs := s.toList; let stripped := if cs.isEmpty then [] else (cs.reverse.dropWhile (· == '=')).reverse
  if stripped.length % 4 == 1 then .error "base64url: invalid length"
  else if stripped.any (fun c => c == '+' || c == '/' || c == '=') then .error "base64url: invalid character"
  else let m := stripped.map fromUrlChar; decode (String.ofList (m ++ match m.length % 4 with | 2 => ['=', '='] | 3 => ['='] | _ => []))
def decodeUrl (s : String) : Except String ByteArray := decodeUrlSlow s

private theorem encodeListWith_all (f : Nat → Char) (p : Char → Bool) (hf : ∀ {n}, n < 64 → p (f n) = true) :
    ∀ bs : List UInt8, (encodeListWith f false bs).all p = true
  | [] => rfl
  | [b0] => by have := b0.toNat_lt; simp only [encodeListWith, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]; rw [hf (by omega), hf (by omega)]; rfl
  | [b0, b1] => by have := b0.toNat_lt; have := b1.toNat_lt; simp only [encodeListWith, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]; rw [hf (by omega), hf (by omega), hf (by omega)]; rfl
  | b0 :: b1 :: b2 :: rest => by
      have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt
      simp only [encodeListWith, List.all_cons, encodeListWith_all f p hf rest, Bool.and_true]; rw [hf (by omega), hf (by omega), hf (by omega), hf (by omega)]; rfl

theorem encodeUrl_safe (bs : ByteArray) : (encodeUrl bs).toList.all isUrlChar = true := by
  unfold encodeUrl; rw [String.toList_ofList]; exact encodeListWith_all (fun n => toUrlChar (encodeChar n)) isUrlChar (fun h => (char_spec _ h).2) bs.data.toList

abbrev encodedLength (n : Nat) : Nat := 4 * ((n + 2) / 3)
abbrev encodedUrlLength (n : Nat) : Nat := (4 * n + 2) / 3

private theorem encodeListWith_length (f : Nat → Char) (pad : Bool) :
    ∀ bs : List UInt8, (encodeListWith f pad bs).length = if pad then encodedLength bs.length else encodedUrlLength bs.length
  | [] => by cases pad <;> rfl
  | [_] | [_, _] => by cases pad <;> simp [encodeListWith, encodedLength, encodedUrlLength]
  | _ :: _ :: _ :: rest => by
      have ih := encodeListWith_length f pad rest
      cases pad <;> simp only [encodeListWith, List.length_cons, encodedLength, encodedUrlLength, ↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> omega

theorem encode_length (bs : ByteArray) : (encode bs).length = encodedLength bs.size := by
  unfold encode; rw [String.length_ofList, encodeListWith_length]; rfl
theorem encodeUrl_length (bs : ByteArray) : (encodeUrl bs).length = encodedUrlLength bs.size := by
  unfold encodeUrl; rw [String.length_ofList, encodeListWith_length]; rfl

/-! ## Direct `ByteArray` UTF-8 Fast Implementations (`@[csimp]`) -/

@[inline] private def encodeByte (url : Bool) (n : UInt8) : UInt8 :=
  let k := n.toNat
  if k < 26 then UInt8.ofNat (65 + k) else if k < 52 then UInt8.ofNat (71 + k)
  else if k < 62 then UInt8.ofNat (k - 4) else if k == 62 then (if url then 45 else 43) else (if url then 95 else 47)

@[inline] private def decodeByte (url : Bool) (b : UInt8) : UInt8 :=
  let k := b.toNat
  if 65 ≤ k && k ≤ 90 then UInt8.ofNat (k - 65) else if 97 ≤ k && k ≤ 122 then UInt8.ofNat (k - 71)
  else if 48 ≤ k && k ≤ 57 then UInt8.ofNat (k + 4)
  else if url then (if k == 45 then 62 else if k == 95 then 63 else 255)
  else (if k == 43 then 62 else if k == 47 then 63 else 255)

private def encodeBytesLoop (url pad : Bool) (bs : @& ByteArray) (i : Nat) (acc : ByteArray) : ByteArray :=
  if h3 : i + 2 < bs.size then
    let b0 := bs[i]'(by omega); let b1 := bs[i + 1]'(by omega); let b2 := bs[i + 2]
    let acc := (((acc.push (encodeByte url (b0 >>> 2))).push (encodeByte url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)))).push
      (encodeByte url (((b1 &&& 15) <<< 2) ||| (b2 >>> 6)))).push (encodeByte url (b2 &&& 63))
    encodeBytesLoop url pad bs (i + 3) acc
  else if h2 : i + 1 < bs.size then
    let b0 := bs[i]'(by omega); let b1 := bs[i + 1]
    let acc := ((acc.push (encodeByte url (b0 >>> 2))).push (encodeByte url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)))).push
      (encodeByte url ((b1 &&& 15) <<< 2))
    if pad then acc.push 61 else acc
  else if h1 : i < bs.size then
    let b0 := bs[i]
    let acc := (acc.push (encodeByte url (b0 >>> 2))).push (encodeByte url ((b0 &&& 3) <<< 4))
    if pad then (acc.push 61).push 61 else acc
  else acc
termination_by bs.size - i
decreasing_by omega

private theorem u8_lor_enc1 (a b : UInt8) : (((a &&& 3) <<< 4) ||| (b >>> 4)).toNat = (a.toNat % 4) * 16 + b.toNat / 16 := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [u8_shl_lor_eq _ _ 4 16 16 (by rw [u8_shr_toNat b 4 16]; omega), u8_and_mask_toNat a 3 4 2, u8_shr_toNat b 4 16, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem u8_lor_enc2 (a b : UInt8) : (((a &&& 15) <<< 2) ||| (b >>> 6)).toNat = (a.toNat % 16) * 4 + b.toNat / 64 := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [u8_shl_lor_eq _ _ 2 64 4 (by rw [u8_shr_toNat b 6 64]; omega), u8_and_mask_toNat a 15 16 4, u8_shr_toNat b 6 64, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem encodeByte_utf8 (url : Bool) (x : UInt8) {k : Nat} (hk : k < 64) (hx : x.toNat = k) :
    [encodeByte url x] = String.utf8EncodeChar ((if url then fun m => toUrlChar (encodeChar m) else encodeChar) k) := by
  rw [show (if url then fun m => toUrlChar (encodeChar m) else encodeChar) k = if url then toUrlChar (encodeChar k) else encodeChar k by cases url <;> rfl]
  unfold encodeByte encodeChar; rw [hx]
  have hcase (m : Nat) (hm : m ≤ 127) (h1 : m ≠ 43) (h2 : m ≠ 47) :
      [UInt8.ofNat m] = String.utf8EncodeChar (if url then toUrlChar (Char.ofNat m) else Char.ofNat m) := by
    cases url <;> (simp only [↓reduceIte, Bool.false_eq_true]; (try rw [toUrlChar_id hm h1 h2]); rw [utf8EncodeChar_le_127 _ (by rw [char_ofNat_toNat_le_127 hm]; exact hm), char_ofNat_toNat_le_127 hm])
  by_cases h1 : k < 26; · simp only [h1, ↓reduceIte]; exact hcase (65 + k) (by omega) (by omega) (by omega)
  by_cases h2 : k < 52; · simp only [h1, h2, ↓reduceIte]; exact hcase (71 + k) (by omega) (by omega) (by omega)
  by_cases h3 : k < 62; · simp only [h1, h2, h3, ↓reduceIte]; exact hcase (k - 4) (by omega) (by omega) (by omega)
  rcases (show k = 62 ∨ k = 63 by omega) with rfl | rfl <;> cases url <;> rfl

private theorem encodeBytesLoop_data (url pad : Bool) (bs : ByteArray) (i : Nat) (acc : ByteArray) :
    (encodeBytesLoop url pad bs i acc).data.toList =
      acc.data.toList ++ (encodeListWith (if url then fun n => toUrlChar (encodeChar n) else encodeChar) pad (bs.data.toList.drop i)).flatMap String.utf8EncodeChar := by
  have hbsLen : bs.data.toList.length = bs.size := Array.length_toList
  induction hrem : bs.size - i using Nat.strongRecOn generalizing i acc with
  | ind _ ih =>
      unfold encodeBytesLoop; split
      · rename_i h3; let b0 := bs[i]'(by omega); let b1 := bs[i + 1]'(by omega); let b2 := bs[i + 2]
        have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt
        have hdrop : bs.data.toList.drop i = b0 :: b1 :: b2 :: bs.data.toList.drop (i + 3) := by
          rw [List.drop_eq_getElem_cons (hbsLen ▸ (by omega)), List.drop_eq_getElem_cons (hbsLen ▸ (by omega)), List.drop_eq_getElem_cons (hbsLen ▸ h3)]; rfl
        rw [ih (bs.size - (i + 3)) (by omega) (i + 3) _ rfl, hdrop, encodeListWith]
        simp only [ByteArray.push, Array.toList_push, List.flatMap_cons, List.append_assoc]
        rw [← encodeByte_utf8 url (b0 >>> 2) (by omega) (u8_shr_toNat b0 2 4), ← encodeByte_utf8 url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)) (by omega) (u8_lor_enc1 b0 b1),
            ← encodeByte_utf8 url (((b1 &&& 15) <<< 2) ||| (b2 >>> 6)) (by omega) (u8_lor_enc2 b1 b2), ← encodeByte_utf8 url (b2 &&& 63) (by omega) (u8_and_mask_toNat b2 63 64 6)]
      · split
        · rename_i _ h2; let b0 := bs[i]'(by omega); let b1 := bs[i + 1]; have := b0.toNat_lt; have := b1.toNat_lt
          have hdrop : bs.data.toList.drop i = [b0, b1] := by
            rw [List.drop_eq_getElem_cons (hbsLen ▸ (by omega)), List.drop_eq_getElem_cons (hbsLen ▸ h2), List.drop_eq_nil_of_le (hbsLen ▸ (by omega))]; rfl
          have hshl2 : ((b1 &&& 15) <<< 2).toNat = (b1.toNat % 16) * 4 := by rw [u8_shl_toNat _ 2 64 4, u8_and_mask_toNat b1 15 16 4, Nat.mod_eq_of_lt (by omega)]
          rw [hdrop, encodeListWith]; cases pad <;> (
            simp only [ByteArray.push, Array.toList_push, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, ↓reduceIte, Bool.false_eq_true]
            rw [← encodeByte_utf8 url (b0 >>> 2) (by omega) (u8_shr_toNat b0 2 4), ← encodeByte_utf8 url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)) (by omega) (u8_lor_enc1 b0 b1), ← encodeByte_utf8 url ((b1 &&& 15) <<< 2) (by omega) hshl2]; try rfl)
        · split
          · rename_i _ _ h1; let b0 := bs[i]; have := b0.toNat_lt
            have hdrop : bs.data.toList.drop i = [b0] := by rw [List.drop_eq_getElem_cons (hbsLen ▸ h1), List.drop_eq_nil_of_le (hbsLen ▸ (by omega))]; rfl
            have hshl4 : ((b0 &&& 3) <<< 4).toNat = (b0.toNat % 4) * 16 := by rw [u8_shl_toNat _ 4 16 16, u8_and_mask_toNat b0 3 4 2, Nat.mod_eq_of_lt (by omega)]
            rw [hdrop, encodeListWith]; cases pad <;> (
              simp only [ByteArray.push, Array.toList_push, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, ↓reduceIte, Bool.false_eq_true]
              rw [← encodeByte_utf8 url (b0 >>> 2) (by omega) (u8_shr_toNat b0 2 4), ← encodeByte_utf8 url ((b0 &&& 3) <<< 4) (by omega) hshl4]; try rfl)
          · rw [List.drop_eq_nil_of_le (hbsLen ▸ (by omega)), encodeListWith, List.flatMap_nil, List.append_nil]

private theorem encodeBytes_eq_toByteArray (url pad : Bool) (bs : ByteArray) (cap : Nat) :
    encodeBytesLoop url pad bs 0 (ByteArray.emptyWithCapacity cap) =
      (String.ofList (encodeListWith (if url then fun n => toUrlChar (encodeChar n) else encodeChar) pad bs.data.toList)).toByteArray := by
  apply ByteArray.ext; apply Array.ext'
  rw [encodeBytesLoop_data, show (ByteArray.emptyWithCapacity cap).data.toList = [] from rfl, List.nil_append, List.drop_zero,
      String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray]

def encodeFast (bs : ByteArray) : String :=
  String.fromUTF8 (encodeBytesLoop false true bs 0 (ByteArray.emptyWithCapacity (encodedLength bs.size)))
    (by rw [encodeBytes_eq_toByteArray]; exact (String.ofList _).isValidUTF8)
@[csimp] theorem encode_eq_fast : @encode = @encodeFast := by
  funext bs; apply String.toByteArray_inj.1; exact (encodeBytes_eq_toByteArray false true bs (encodedLength bs.size)).symm

def encodeUrlFast (bs : ByteArray) : String :=
  String.fromUTF8 (encodeBytesLoop true false bs 0 (ByteArray.emptyWithCapacity (encodedUrlLength bs.size)))
    (by rw [encodeBytes_eq_toByteArray]; exact (String.ofList _).isValidUTF8)
@[csimp] theorem encodeUrl_eq_fast : @encodeUrl = @encodeUrlFast := by
  funext bs; apply String.toByteArray_inj.1; exact (encodeBytes_eq_toByteArray true false bs (encodedUrlLength bs.size)).symm

private def stripTrailingEq (s : @& String) (n : Nat) (hn : n ≤ s.utf8ByteSize) : { k : Nat // k ≤ s.utf8ByteSize } :=
  match n with | 0 => ⟨0, Nat.zero_le _⟩ | m + 1 => if strByteAt s m (by omega) == 61 then stripTrailingEq s m (by omega) else ⟨m + 1, hn⟩

private def decodeBytesLoop (url : Bool) (s : @& String) (i len : Nat) (hlen : len ≤ s.utf8ByteSize) (out : ByteArray) : Option ByteArray :=
  if h4 : i + 4 ≤ len then
    let b0 := strByteAt s i (by omega); let b1 := strByteAt s (i + 1) (by omega)
    let b2 := strByteAt s (i + 2) (by omega); let b3 := strByteAt s (i + 3) (by omega)
    let v0 := decodeByte url b0; let v1 := decodeByte url b1
    if v0 < 64 && v1 < 64 then
      let o0 := (v0 <<< 2) ||| (v1 >>> 4)
      if !url && i + 4 == len && b2 == 61 && b3 == 61 then
        if (v1 &&& 15) == 0 then some (out.push o0) else none
      else
        let v2 := decodeByte url b2
        if v2 < 64 then
          let o1 := (v1 <<< 4) ||| (v2 >>> 2)
          if !url && i + 4 == len && b3 == 61 then
            if (v2 &&& 3) == 0 then some ((out.push o0).push o1) else none
          else
            let v3 := decodeByte url b3
            if v3 < 64 then decodeBytesLoop url s (i + 4) len hlen (((out.push o0).push o1).push ((v2 <<< 6) ||| v3)) else none
        else none
    else none
  else if i == len then some out
  else if h2 : url && i + 2 == len then
    let b0 := strByteAt s i (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h2).2; omega)
    let b1 := strByteAt s (i + 1) (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h2).2; omega)
    let v0 := decodeByte true b0; let v1 := decodeByte true b1
    if v0 < 64 && v1 < 64 && (v1 &&& 15) == 0 then some (out.push ((v0 <<< 2) ||| (v1 >>> 4))) else none
  else if h3 : url && i + 3 == len then
    let b0 := strByteAt s i (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h3).2; omega)
    let b1 := strByteAt s (i + 1) (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h3).2; omega)
    let b2 := strByteAt s (i + 2) (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h3).2; omega)
    let v0 := decodeByte true b0; let v1 := decodeByte true b1; let v2 := decodeByte true b2
    if v0 < 64 && v1 < 64 && v2 < 64 && (v2 &&& 3) == 0 then
      some ((out.push ((v0 <<< 2) ||| (v1 >>> 4))).push ((v1 <<< 4) ||| (v2 >>> 2)))
    else none
  else none
termination_by len - i
decreasing_by omega

def decodeFast (s : String) : Except String ByteArray :=
  let n := s.utf8ByteSize
  if n &&& 3 == 0 then
    match decodeBytesLoop false s 0 n (Nat.le_refl _) (ByteArray.emptyWithCapacity ((n >>> 2) * 3)) with
    | some out => .ok out | none => (decodeList s.toList).map fun xs => ByteArray.mk xs.toArray
  else (decodeList s.toList).map fun xs => ByteArray.mk xs.toArray

def decodeUrlFast (s : String) : Except String ByteArray :=
  let ⟨len, hlen⟩ := stripTrailingEq s s.utf8ByteSize (Nat.le_refl _)
  if len &&& 3 == 1 then decodeUrlSlow s
  else match decodeBytesLoop true s 0 len hlen (ByteArray.emptyWithCapacity ((len * 3) >>> 2)) with
    | some out => .ok out | none => decodeUrlSlow s

private abbrev b64Char (url : Bool) (b : UInt8) : Char := if url then fromUrlChar (Char.ofNat b.toNat) else Char.ofNat b.toNat
private abbrev b64Pad (url : Bool) (n : Nat) : List Char := if url then match n % 4 with | 2 => ['=', '='] | 3 => ['='] | _ => [] else []
private theorem push_data (out : ByteArray) (b : UInt8) : (out.push b).data.toList = out.data.toList ++ [b] := Array.toList_push ..

private theorem decodeByte_spec (url : Bool) (b : UInt8) (h : decodeByte url b < 64) :
    b.toNat ≤ 127 ∧ (url = true → (Char.ofNat b.toNat == '+' || Char.ofNat b.toNat == '/' || Char.ofNat b.toNat == '=') = false) ∧
    (b64Char url b == '=') = false ∧ decodeChar (b64Char url b) = some (decodeByte url b).toNat := by
  have hrng (lo hi v : Nat) (h127 : b.toNat ≤ 127) (hv : v ≤ 127)
      (hnb : b.toNat ≠ 43 ∧ b.toNat ≠ 45 ∧ b.toNat ≠ 47 ∧ b.toNat ≠ 61 ∧ b.toNat ≠ 95) (hdec : decodeChar (Char.ofNat b.toNat) = some v) :
      b.toNat ≤ 127 ∧ (url = true → (Char.ofNat b.toNat == '+' || Char.ofNat b.toNat == '/' || Char.ofNat b.toNat == '=') = false) ∧
      (b64Char url b == '=') = false ∧ decodeChar (b64Char url b) = some (UInt8.ofNat v).toNat := by
    have hid : b64Char url b = Char.ofNat b.toNat := by cases url <;> simp only [b64Char, ↓reduceIte, Bool.false_eq_true, fromUrlChar_id h127 hnb.2.1 hnb.2.2.2.2]
    refine ⟨h127, fun _ => by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨⟨char_ne_of_toNat h127 hnb.1, char_ne_of_toNat h127 hnb.2.2.1⟩, char_ne_of_toNat h127 hnb.2.2.2.1⟩,
      by rw [hid]; exact beq_false_of_ne (char_ne_of_toNat h127 hnb.2.2.2.1), by rw [hid, hdec, u8_ofNat_toNat_le_127 hv]⟩
  unfold decodeByte at h ⊢; dsimp only at h ⊢
  cases h1 : (65 ≤ b.toNat && b.toNat ≤ 90)
  · cases h2 : (97 ≤ b.toNat && b.toNat ≤ 122)
    · cases h3 : (48 ≤ b.toNat && b.toNat ≤ 57)
      · simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hbn {k : Nat} (hk : b.toNat = k) : b = UInt8.ofNat k := u8_eq_of_toNat_eq (hk.trans (Nat.mod_eq_of_lt (hk ▸ b.toNat_lt)).symm)
        cases url <;> (simp only [↓reduceIte, Bool.false_eq_true] at h ⊢; split at h <;> first | (obtain rfl := hbn (beq_iff_eq.1 ‹_›); decide) | (split at h <;> first | (obtain rfl := hbn (beq_iff_eq.1 ‹_›); decide) | exact absurd h (by decide)))
      · simp only [Bool.false_eq_true, ↓reduceIte]; rcases Bool.and_eq_true_iff.1 h3 with ⟨ha, hb⟩; simp only [decide_eq_true_eq] at ha hb
        exact hrng 48 57 (b.toNat + 4) (by omega) (by omega) (by omega) (by unfold decodeChar; dsimp only; rw [char_ofNat_toNat_le_127 (by omega), h1, h2, h3]; rfl)
    · simp only [Bool.false_eq_true, ↓reduceIte]; rcases Bool.and_eq_true_iff.1 h2 with ⟨ha, hb⟩; simp only [decide_eq_true_eq] at ha hb
      exact hrng 97 122 (b.toNat - 71) (by omega) (by omega) (by omega) (by unfold decodeChar; dsimp only; rw [char_ofNat_toNat_le_127 (by omega), h1, h2]; rfl)
  · simp only [↓reduceIte]; rcases Bool.and_eq_true_iff.1 h1 with ⟨ha, hb⟩; simp only [decide_eq_true_eq] at ha hb
    exact hrng 65 90 (b.toNat - 65) (by omega) (by omega) (by omega) (by unfold decodeChar; dsimp only; rw [char_ofNat_toNat_le_127 (by omega), h1]; rfl)

private theorem decChar_of_decodeChar {c : Char} {n : Nat} (h : decodeChar c = some n) : decChar c = .ok n := by unfold decChar; rw [h]; rfl
private theorem u8_dec_b0 (v0 v1 : UInt8) (h0 : v0.toNat < 64) (h1 : v1.toNat < 64) : (v0 <<< 2) ||| (v1 >>> 4) = UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16) := by
  rw [u8_shl_lor_eq v0 _ 2 64 4 (by rw [u8_shr_toNat v1 4 16]; omega), u8_shr_toNat v1 4 16, Nat.mod_eq_of_lt h0]
private theorem u8_dec_b1 (v1 v2 : UInt8) (h2 : v2.toNat < 64) : (v1 <<< 4) ||| (v2 >>> 2) = UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4) := by
  rw [u8_shl_lor_eq v1 _ 4 16 16 (by rw [u8_shr_toNat v2 2 4]; omega), u8_shr_toNat v2 2 4]
private theorem u8_dec_b2 (v2 v3 : UInt8) (h3 : v3.toNat < 64) : (v2 <<< 6) ||| v3 = UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat) := u8_shl_lor_eq v2 v3 6 4 64 h3

private theorem decodeList_quad2 {c0 c1 : Char} {v0 v1 : UInt8} (hv0 : v0 < 64) (hv1 : v1 < 64)
    (h0 : decodeChar c0 = some v0.toNat) (h1 : decodeChar c1 = some v1.toNat) (hmod : (v1 &&& 15 == 0) = true) :
    decodeList [c0, c1, '=', '='] = .ok [(v0 <<< 2) ||| (v1 >>> 4)] := by
  have hm : v1.toNat % 16 = 0 := by have := congrArg UInt8.toNat (beq_iff_eq.1 hmod); rw [u8_and_mask_toNat v1 15 16 4] at this; exact this
  rw [u8_dec_b0 v0 v1 hv0 hv1]; simp only [decodeList, List.isEmpty_nil, decodeQuad, decChar_of_decodeChar h0, decChar_of_decodeChar h1, Except.bind, Except.map, hm, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.append_nil]

private theorem decodeList_quad3 {c0 c1 c2 : Char} {v0 v1 v2 : UInt8} (hv0 : v0 < 64) (hv1 : v1 < 64) (hv2 : v2 < 64)
    (h0 : decodeChar c0 = some v0.toNat) (h1 : decodeChar c1 = some v1.toNat) (h2 : decodeChar c2 = some v2.toNat) (hne2 : (c2 == '=') = false) (hmod : (v2 &&& 3 == 0) = true) :
    decodeList [c0, c1, c2, '='] = .ok [(v0 <<< 2) ||| (v1 >>> 4), (v1 <<< 4) ||| (v2 >>> 2)] := by
  have hm : v2.toNat % 4 = 0 := by have := congrArg UInt8.toNat (beq_iff_eq.1 hmod); rw [u8_and_mask_toNat v2 3 4 2] at this; exact this
  rw [u8_dec_b0 v0 v1 hv0 hv1, u8_dec_b1 v1 v2 hv2]
  simp only [decodeList, List.isEmpty_nil, decodeQuad, decChar_of_decodeChar h0, decChar_of_decodeChar h1, decChar_of_decodeChar h2, hne2, hm, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Except.bind, Except.map, List.append_nil]

private theorem decodeList_quad4 {c0 c1 c2 c3 : Char} {rest : List Char} {v0 v1 v2 v3 : UInt8} {tail : List UInt8}
    (hv0 : v0 < 64) (hv1 : v1 < 64) (hv2 : v2 < 64) (hv3 : v3 < 64)
    (h0 : decodeChar c0 = some v0.toNat) (h1 : decodeChar c1 = some v1.toNat) (h2 : decodeChar c2 = some v2.toNat) (h3 : decodeChar c3 = some v3.toNat)
    (hne2 : (c2 == '=') = false) (hne3 : (c3 == '=') = false) (hrest : decodeList rest = .ok tail) :
    decodeList (c0 :: c1 :: c2 :: c3 :: rest) = .ok ([(v0 <<< 2) ||| (v1 >>> 4), (v1 <<< 4) ||| (v2 >>> 2), (v2 <<< 6) ||| v3] ++ tail) := by
  rw [u8_dec_b0 v0 v1 hv0 hv1, u8_dec_b1 v1 v2 hv2, u8_dec_b2 v2 v3 hv3]
  simp only [decodeList, decodeQuad, decChar_of_decodeChar h0, decChar_of_decodeChar h1, decChar_of_decodeChar h2, decChar_of_decodeChar h3, hne2, hne3, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Except.bind, Except.map, hrest]

private theorem drop_take_byte (s : String) {i len : Nat} (hi : i < len) (hlen : len ≤ s.utf8ByteSize) :
    (s.toByteArray.data.toList.take len).drop i = strByteAt s i (by omega) :: (s.toByteArray.data.toList.take len).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [List.length_take_of_le (string_bytes_len s ▸ hlen)]; omega), List.getElem_take]; rfl

private theorem decodeBytesLoop_sound (url : Bool) (s : String) (len : Nat) (hlen : len ≤ s.utf8ByteSize) (i : Nat) (out res : ByteArray) (hi : i ≤ len)
    (h : decodeBytesLoop url s i len hlen out = some res) :
    (∀ j, i ≤ j → (hj : j < len) → (strByteAt s j (Nat.lt_of_lt_of_le hj hlen)).toNat ≤ 127 ∧
      (url = true → let c := Char.ofNat (strByteAt s j (Nat.lt_of_lt_of_le hj hlen)).toNat; (c == '+' || c == '/' || c == '=') = false)) ∧
    (len - i) % 4 ≠ 1 ∧
    let seg := ((s.toByteArray.data.toList.take len).drop i).map (b64Char url)
    ∃ tail, decodeList (seg ++ b64Pad url seg.length) = .ok tail ∧ res.data.toList = out.data.toList ++ tail := by
  induction hrem : len - i using Nat.strongRecOn generalizing i out with
  | ind _ ih =>
      unfold decodeBytesLoop at h; have htakeLen : (s.toByteArray.data.toList.take len).length = len := List.length_take_of_le (string_bytes_len s ▸ hlen)
      split at h
      · rename_i h4; dsimp only at h
        have hdrop : (s.toByteArray.data.toList.take len).drop i =
            strByteAt s i (by omega) :: strByteAt s (i + 1) (by omega) :: strByteAt s (i + 2) (by omega) :: strByteAt s (i + 3) (by omega) :: (s.toByteArray.data.toList.take len).drop (i + 4) := by
          rw [drop_take_byte s (by omega) hlen, drop_take_byte s (by omega) hlen, drop_take_byte s (by omega) hlen, drop_take_byte s (by omega) hlen]
        split at h
        · rename_i hv01; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv01
          have hs0 := decodeByte_spec url _ hv01.1; have hs1 := decodeByte_spec url _ hv01.2
          split at h
          · rename_i hpad2; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpad2; obtain ⟨⟨⟨rfl, hend⟩, hb2⟩, hb3⟩ := hpad2
            split at h
            · rename_i hmod; cases h
              refine ⟨fun j hj1 hj2 => by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl | rfl | rfl; exact ⟨hs0.1, nofun⟩; exact ⟨hs1.1, nofun⟩; exact ⟨by rw [hb2]; decide, nofun⟩; exact ⟨by rw [hb3]; decide, nofun⟩,
                by omega, _, by rw [hdrop, List.drop_eq_nil_of_le (by omega)]; simpa only [List.map_cons, List.map_nil, b64Pad, Bool.false_eq_true, ↓reduceIte, List.append_nil, b64Char, hb2, hb3, show Char.ofNat (UInt8.toNat 61) = '=' from rfl] using decodeList_quad2 hv01.1 hv01.2 hs0.2.2.2 hs1.2.2.2 hmod,
                push_data ..⟩
            · cases h
          · split at h
            · rename_i hv2; have hs2 := decodeByte_spec url _ hv2
              split at h
              · rename_i hpad1; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpad1; obtain ⟨⟨rfl, hend⟩, hb3⟩ := hpad1
                split at h
                · rename_i hmod; cases h
                  refine ⟨fun j hj1 hj2 => by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl | rfl | rfl; exact ⟨hs0.1, nofun⟩; exact ⟨hs1.1, nofun⟩; exact ⟨hs2.1, nofun⟩; exact ⟨by rw [hb3]; decide, nofun⟩,
                    by omega, _, by rw [hdrop, List.drop_eq_nil_of_le (by omega)]; simpa only [List.map_cons, List.map_nil, b64Pad, Bool.false_eq_true, ↓reduceIte, List.append_nil, b64Char, hb3, show Char.ofNat (UInt8.toNat 61) = '=' from rfl] using decodeList_quad3 hv01.1 hv01.2 hv2 hs0.2.2.2 hs1.2.2.2 hs2.2.2.2 hs2.2.2.1 hmod,
                    by rw [push_data, push_data, List.append_assoc]; rfl⟩
                · cases h
              · split at h
                · rename_i hv3; have hs3 := decodeByte_spec url _ hv3
                  have ⟨hallR, hmodR, tailR, hdecR, hresR⟩ := ih (len - (i + 4)) (by omega) (i + 4) _ (by omega) h rfl
                  have hpadEq : b64Pad url (((strByteAt s i (by omega) :: strByteAt s (i + 1) (by omega) :: strByteAt s (i + 2) (by omega) :: strByteAt s (i + 3) (by omega) :: (s.toByteArray.data.toList.take len).drop (i + 4)).map (b64Char url)).length) =
                      b64Pad url ((((s.toByteArray.data.toList.take len).drop (i + 4)).map (b64Char url)).length) := by
                    simp only [b64Pad, List.length_map, List.length_cons, show ∀ k, (k + 1 + 1 + 1 + 1) % 4 = k % 4 by intro k; omega]
                  refine ⟨fun j hj1 hj2 => if hge : i + 4 ≤ j then hallR j hge hj2 else by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl | rfl | rfl <;> first | exact ⟨hs0.1, hs0.2.1⟩ | exact ⟨hs1.1, hs1.2.1⟩ | exact ⟨hs2.1, hs2.2.1⟩ | exact ⟨hs3.1, hs3.2.1⟩,
                    by omega, _, by rw [hdrop, hpadEq]; simpa only [List.map_cons, List.cons_append] using decodeList_quad4 hv01.1 hv01.2 hv2 hv3 hs0.2.2.2 hs1.2.2.2 hs2.2.2.2 hs3.2.2.2 hs2.2.2.1 hs3.2.2.1 hdecR,
                    by simp only [hresR, push_data, List.append_assoc, List.cons_append, List.nil_append]⟩
                · cases h
            · cases h
        · cases h
      · split at h
        · rename_i _ h0; cases h; obtain rfl := beq_iff_eq.1 h0
          exact ⟨fun _ h1 h2 => by omega, by omega, [], by rw [List.drop_eq_nil_of_le (by omega)]; cases url <;> rfl, (List.append_nil _).symm⟩
        · split at h
          · rename_i _ _ h2; dsimp only at h; rcases Bool.and_eq_true_iff.1 h2 with ⟨rfl, h2'⟩; have := beq_iff_eq.1 h2'
            split at h
            · rename_i hok; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
              have hs0 := decodeByte_spec true _ hok.1.1; have hs1 := decodeByte_spec true _ hok.1.2
              have hdrop : (s.toByteArray.data.toList.take len).drop i = [strByteAt s i (by omega), strByteAt s (i + 1) (by omega)] := by
                rw [drop_take_byte s (by omega) hlen, drop_take_byte s (by omega) hlen, List.drop_eq_nil_of_le (by omega)]
              refine ⟨fun j hj1 hj2 => by rcases (show j = i ∨ j = i + 1 by omega) with rfl | rfl; exact ⟨hs0.1, hs0.2.1⟩; exact ⟨hs1.1, hs1.2.1⟩,
                by omega, _, by rw [hdrop]; simpa only [List.map_cons, List.map_nil, b64Pad, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod, List.cons_append, List.nil_append] using decodeList_quad2 hok.1.1 hok.1.2 hs0.2.2.2 hs1.2.2.2 hok.2,
                push_data ..⟩
            · cases h
          · split at h
            · rename_i _ _ _ h3; dsimp only at h; rcases Bool.and_eq_true_iff.1 h3 with ⟨rfl, h3'⟩; have := beq_iff_eq.1 h3'
              split at h
              · rename_i hok; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
                have hs0 := decodeByte_spec true _ hok.1.1.1; have hs1 := decodeByte_spec true _ hok.1.1.2; have hs2 := decodeByte_spec true _ hok.1.2
                have hdrop : (s.toByteArray.data.toList.take len).drop i = [strByteAt s i (by omega), strByteAt s (i + 1) (by omega), strByteAt s (i + 2) (by omega)] := by
                  rw [drop_take_byte s (by omega) hlen, drop_take_byte s (by omega) hlen, drop_take_byte s (by omega) hlen, List.drop_eq_nil_of_le (by omega)]
                refine ⟨fun j hj1 hj2 => by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 by omega) with rfl | rfl | rfl <;> first | exact ⟨hs0.1, hs0.2.1⟩ | exact ⟨hs1.1, hs1.2.1⟩ | exact ⟨hs2.1, hs2.2.1⟩,
                  by omega, _, by rw [hdrop]; simpa only [List.map_cons, List.map_nil, b64Pad, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod, List.cons_append, List.nil_append] using decodeList_quad3 hok.1.1.1 hok.1.1.2 hok.1.2 hs0.2.2.2 hs1.2.2.2 hs2.2.2.2 hs2.2.2.1 hok.2,
                  by rw [push_data, push_data, List.append_assoc]; rfl⟩
              · cases h
            · cases h

private theorem byteArray_of_empty_res {cap : Nat} {out : ByteArray} {tail : List UInt8} (hres : out.data.toList = (ByteArray.emptyWithCapacity cap).data.toList ++ tail) :
    ByteArray.mk tail.toArray = out := by
  apply ByteArray.ext; apply Array.ext'; rw [List.toList_toArray, hres, show (ByteArray.emptyWithCapacity cap).data.toList = [] from rfl, List.nil_append]

@[csimp] theorem decode_eq_fast : @decode = @decodeFast := by
  funext s; unfold decodeFast; dsimp only; split
  · cases h : decodeBytesLoop false s 0 s.utf8ByteSize (Nat.le_refl _) (ByteArray.emptyWithCapacity ((s.utf8ByteSize >>> 2) * 3)) with
    | none => rfl
    | some out =>
        have ⟨hall, _, tail, hdec, hres⟩ := decodeBytesLoop_sound false s s.utf8ByteSize (Nat.le_refl _) 0 _ out (Nat.zero_le _) h
        have ht : s.toByteArray.data.toList.take s.utf8ByteSize = s.toByteArray.data.toList := List.take_of_length_le (by rw [string_bytes_len]; exact Nat.le_refl _)
        simp only [ht, List.drop_zero, b64Pad, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hdec
        unfold decode; rw [utf8_ascii_toList_of_bytes fun j hj => (hall j (Nat.zero_le _) hj).1, show (fun b : UInt8 => Char.ofNat b.toNat) = b64Char false from rfl, hdec]; exact congrArg Except.ok (byteArray_of_empty_res hres)
  · rfl

private theorem stripTrailingEq_spec (s : String) (n : Nat) (hn : n ≤ s.utf8ByteSize) :
    let r := stripTrailingEq s n hn
    r.val ≤ n ∧ (∀ j, r.val ≤ j → (hj : j < n) → strByteAt s j (Nat.lt_of_lt_of_le hj hn) = 61) ∧
    (r.val = 0 ∨ ∃ (_ : 0 < r.val) (hlt : r.val - 1 < s.utf8ByteSize), strByteAt s (r.val - 1) hlt ≠ 61) := by
  induction n with
  | zero => exact ⟨Nat.le_refl 0, fun _ h1 h2 => by omega, .inl rfl⟩
  | succ m ih =>
      unfold stripTrailingEq; split
      · rename_i heq; have h := ih (by omega); exact ⟨by omega, fun j h1 h2 => if hjm : j < m then h.2.1 j h1 hjm else by simp only [show j = m by omega]; exact beq_iff_eq.1 heq, h.2.2⟩
      · dsimp only; exact ⟨Nat.le_refl _, fun _ h1 h2 => by omega, .inr ⟨Nat.zero_lt_succ m, by omega, beq_eq_false_iff_ne.1 (Bool.eq_false_iff.2 ‹_›)⟩⟩

private theorem dropWhile_eq_trail (pre suf : List Char) (hsuf : ∀ c ∈ suf, c = '=') (hlast : ∀ c, pre.getLast? = some c → c ≠ '=') :
    ((pre ++ suf).reverse.dropWhile (· == '=')).reverse = pre := by
  let rec hdw : ∀ xs : List Char, (∀ c ∈ xs, c = '=') → ∀ ys, (xs ++ ys).dropWhile (· == '=') = ys.dropWhile (· == '=')
    | [], _, _ => rfl | c :: xs, h, ys => by rw [List.cons_append, List.dropWhile_cons, h c List.mem_cons_self]; simp only [beq_self_eq_true, ↓reduceIte]; exact hdw xs (fun x hx => h x (List.mem_cons_of_mem _ hx)) ys
  rw [List.reverse_append, hdw suf.reverse (fun c hc => hsuf c (List.mem_reverse.1 hc))]
  cases hpr : pre.reverse with
  | nil => rw [List.dropWhile_nil]; exact (List.reverse_eq_nil_iff.1 hpr).symm
  | cons c rest => rw [List.dropWhile_cons, beq_false_of_ne (hlast c (by rw [← List.head?_reverse, hpr]; rfl))]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hpr, List.reverse_reverse]

@[csimp] theorem decodeUrl_eq_fast : @decodeUrl = @decodeUrlFast := by
  funext s; unfold decodeUrl decodeUrlFast
  have hst := stripTrailingEq_spec s s.utf8ByteSize (Nat.le_refl _)
  match hs : stripTrailingEq s s.utf8ByteSize (Nat.le_refl _) with
  | ⟨len, hlen⟩ =>
      rw [hs] at hst; dsimp only at hst ⊢; split; · rfl
      cases hd : decodeBytesLoop true s 0 len hlen (ByteArray.emptyWithCapacity ((len * 3) >>> 2)) with
      | none => rfl
      | some out =>
          have ⟨hall, hmod, tail, hdec, hres⟩ := decodeBytesLoop_sound true s len hlen 0 _ out (Nat.zero_le _) hd
          have htl := utf8_ascii_toList_of_bytes fun j hj => if hjl : j < len then (hall j (Nat.zero_le _) hjl).1 else by rw [hst.2.1 j (by omega) hj]; decide
          let bs := s.toByteArray.data.toList; have htakeLen : (bs.take len).length = len := List.length_take_of_le (string_bytes_len s ▸ hlen)
          let pre := (bs.take len).map fun b => Char.ofNat b.toNat; let suf := (bs.drop len).map fun b => Char.ofNat b.toNat
          have hpreLen : pre.length = len := by simp only [pre, List.length_map, htakeLen]
          have hsplit : s.toList = pre ++ suf := by rw [htl, ← List.map_append, List.take_append_drop]
          have hsufEq : ∀ c ∈ suf, c = '=' := fun c hc => by
            rcases List.mem_map.1 hc with ⟨_, hb, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
            have hlt : len + j < s.utf8ByteSize := by rw [List.length_drop, string_bytes_len] at hj; omega
            rw [List.getElem_drop]; change Char.ofNat (strByteAt s (len + j) hlt).toNat = '='; rw [hst.2.1 (len + j) (by omega) hlt]; rfl
          have hpreLast : ∀ c, pre.getLast? = some c → c ≠ '=' := fun c hc => by
            rcases hst.2.2 with rfl | ⟨hpos, hlt, hne61⟩
            · simp only [pre, List.take_zero, List.map_nil, List.getLast?_nil] at hc; cases hc
            · have h1 := List.getLast?_eq_getElem? (l := pre); rw [hpreLen, List.getElem?_eq_getElem (by omega), hc] at h1
              have hget : Char.ofNat (strByteAt s (len - 1) hlt).toNat = c := by have := (Option.some.inj h1).symm; simp only [pre, bs, List.getElem_map, List.getElem_take] at this; exact this
              rw [← hget]; exact char_ne_of_toNat (hall (len - 1) (Nat.zero_le _) (by omega)).1 fun e => hne61 (u8_eq_of_toNat_eq e)
          have hstripped : (if s.toList.isEmpty then [] else (s.toList.reverse.dropWhile (· == '=')).reverse) = pre := by
            cases hsl : s.toList with | nil => rw [hsl] at hsplit; exact (List.append_eq_nil_iff.1 hsplit.symm).1.symm | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; rw [← hsl, hsplit]; exact dropWhile_eq_trail pre suf hsufEq hpreLast
          have hnoBad : pre.any (fun c => c == '+' || c == '/' || c == '=') = false := by
            rw [List.any_eq_false]; intro c hc; rcases List.mem_map.1 hc with ⟨_, hb, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
            rw [List.getElem_take]; exact Bool.eq_false_iff.1 ((hall j (Nat.zero_le _) (htakeLen ▸ hj)).2 rfl)
          unfold decodeUrlSlow; dsimp only; rw [hstripped, hpreLen, beq_false_of_ne (by omega : len % 4 ≠ 1), hnoBad]
          simp only [Bool.false_eq_true, ↓reduceIte, decode, String.toList_ofList]
          simp only [b64Pad, ↓reduceIte, List.drop_zero] at hdec
          rw [show pre.map fromUrlChar = (bs.take len).map (b64Char true) by simp only [pre, List.map_map]; rfl, hdec]
          exact congrArg Except.ok (byteArray_of_empty_res hres)

def encodeString (s : String) : String := encode s.toUTF8
def decode? (s : String) : Option ByteArray := (decode s).toOption
def decodeUrl? (s : String) : Option ByteArray := (decodeUrl s).toOption
def decodeString (s : String) : Except String String := (decode s).bind fun bs => (String.fromUTF8? bs).elim (.error "base64: invalid UTF-8") .ok
def decodeString? (s : String) : Option String := (decodeString s).toOption

end Qed.Base64
