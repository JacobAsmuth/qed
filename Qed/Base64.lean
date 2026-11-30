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
private theorem char_spec : ∀ n : Fin 64, decodeChar (encodeChar n.val) = some n.val ∧ isUrlChar (toUrlChar (encodeChar n.val)) = true := by decide
private theorem dec_enc (n : Nat) (h : n < 64) : decChar (encodeChar n) = .ok n := by simp [decChar, (char_spec ⟨n, h⟩).1]
private theorem enc_ne_pad (n : Nat) (h : n < 64) : (encodeChar n == '=') = false := beq_false_of_ne fun heq => by have h1 := (char_spec ⟨n, h⟩).1; rw [heq] at h1; cases h1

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
      have := b0.toNat_lt
      have hpad : ((b0.toNat % 4) * 16) % 16 = 0 := by omega
      simp only [encodeListWith, decodeList, decodeQuad, List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.cons_append, List.nil_append]
      repeat rw [dec_enc _ (by omega)]
      simp only [Except.bind, Except.map, hpad, beq_self_eq_true, ↓reduceIte, List.append_nil, Except.ok.injEq, List.cons.injEq, and_true]; exact u8_eq b0 (by omega)
  | [b0, b1] => by
      have := b0.toNat_lt; have := b1.toNat_lt
      have hpad : ((b1.toNat % 16) * 4) % 4 = 0 := by omega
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
  unfold encodeUrl; rw [String.toList_ofList]; exact encodeListWith_all (fun n => toUrlChar (encodeChar n)) isUrlChar (fun h => (char_spec ⟨_, h⟩).2) bs.data.toList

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

@[inline] private abbrev byteAt (s : @& String) (i : Nat) (h : i < s.utf8ByteSize) : UInt8 := s.getUTF8Byte ⟨i⟩ h
private theorem str_bytes_len (s : String) : s.toByteArray.data.toList.length = s.utf8ByteSize := rfl

@[inline] private def encodeByte (url : Bool) (n : UInt8) : UInt8 :=
  let k := n.toNat
  if k < 26 then UInt8.ofNat (65 + k)
  else if k < 52 then UInt8.ofNat (71 + k)
  else if k < 62 then UInt8.ofNat (k - 4)
  else if k == 62 then (if url then 45 else 43)
  else (if url then 95 else 47)

@[inline] private def decodeByte (url : Bool) (b : UInt8) : UInt8 :=
  let k := b.toNat
  if 65 ≤ k && k ≤ 90 then UInt8.ofNat (k - 65)
  else if 97 ≤ k && k ≤ 122 then UInt8.ofNat (k - 71)
  else if 48 ≤ k && k ≤ 57 then UInt8.ofNat (k + 4)
  else if url then (if k == 45 then 62 else if k == 95 then 63 else 255)
  else (if k == 43 then 62 else if k == 47 then 63 else 255)

private def encodeBytesLoop (url pad : Bool) (bs : @& ByteArray) (i : Nat) (acc : ByteArray) : ByteArray :=
  if h3 : i + 2 < bs.size then
    let b0 := bs[i]'(by omega); let b1 := bs[i + 1]'(by omega); let b2 := bs[i + 2]
    let acc := (((acc.push (encodeByte url (b0 >>> 2))).push
      (encodeByte url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)))).push
      (encodeByte url (((b1 &&& 15) <<< 2) ||| (b2 >>> 6)))).push
      (encodeByte url (b2 &&& 63))
    encodeBytesLoop url pad bs (i + 3) acc
  else if h2 : i + 1 < bs.size then
    let b0 := bs[i]'(by omega); let b1 := bs[i + 1]
    let acc := ((acc.push (encodeByte url (b0 >>> 2))).push
      (encodeByte url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)))).push
      (encodeByte url ((b1 &&& 15) <<< 2))
    if pad then acc.push 61 else acc
  else if h1 : i < bs.size then
    let b0 := bs[i]
    let acc := (acc.push (encodeByte url (b0 >>> 2))).push (encodeByte url ((b0 &&& 3) <<< 4))
    if pad then (acc.push 61).push 61 else acc
  else acc
termination_by bs.size - i
decreasing_by omega

private theorem u8_ops : ∀ b : UInt8,
    (b >>> 2).toNat = b.toNat / 4 ∧ (b >>> 4).toNat = b.toNat / 16 ∧ (b >>> 6).toNat = b.toNat / 64 ∧
    (b &&& 3).toNat = b.toNat % 4 ∧ (b &&& 15).toNat = b.toNat % 16 ∧ (b &&& 63).toNat = b.toNat % 64 ∧
    ((b &&& 3) <<< 4).toNat = (b.toNat % 4) * 16 ∧ ((b &&& 15) <<< 2).toNat = (b.toNat % 16) * 4 ∧
    b <<< 4 = UInt8.ofNat (b.toNat % 16) <<< 4 ∧ b <<< 6 = UInt8.ofNat (b.toNat % 4) <<< 6 := by decide

private theorem u8_lor_shl2_fin : ∀ (x : Fin 64) (y : Fin 4),
    ((UInt8.ofNat x.val <<< 2) ||| UInt8.ofNat y.val) = UInt8.ofNat (x.val * 4 + y.val) := by decide
private theorem u8_lor_shl4_fin : ∀ (x : Fin 16) (y : Fin 16),
    ((UInt8.ofNat x.val <<< 4) ||| UInt8.ofNat y.val) = UInt8.ofNat (x.val * 16 + y.val) := by decide
private theorem u8_lor_shl6_fin : ∀ (x : Fin 4) (y : Fin 64),
    ((UInt8.ofNat x.val <<< 6) ||| UInt8.ofNat y.val) = UInt8.ofNat (x.val * 64 + y.val) := by decide

private theorem u8_lor_enc1 (a b : UInt8) : (((a &&& 3) <<< 4) ||| (b >>> 4)).toNat = (a.toNat % 4) * 16 + b.toNat / 16 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have ho0 := u8_ops a; have ho1 := u8_ops b
  have h1 : a &&& 3 = UInt8.ofNat (a.toNat % 4) := by rw [← ho0.2.2.2.1, UInt8.ofNat_toNat]
  have h2 : b >>> 4 = UInt8.ofNat (b.toNat / 16) := by rw [← ho1.2.1, UInt8.ofNat_toNat]
  rw [h1, h2, u8_lor_shl4_fin ⟨a.toNat % 4, by omega⟩ ⟨b.toNat / 16, by omega⟩, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem u8_lor_enc2 (a b : UInt8) : (((a &&& 15) <<< 2) ||| (b >>> 6)).toNat = (a.toNat % 16) * 4 + b.toNat / 64 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have ho0 := u8_ops a; have ho1 := u8_ops b
  have h1 : a &&& 15 = UInt8.ofNat (a.toNat % 16) := by rw [← ho0.2.2.2.2.1, UInt8.ofNat_toNat]
  have h2 : b >>> 6 = UInt8.ofNat (b.toNat / 64) := by rw [← ho1.2.2.1, UInt8.ofNat_toNat]
  rw [h1, h2, u8_lor_shl2_fin ⟨a.toNat % 16, by omega⟩ ⟨b.toNat / 64, by omega⟩, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem encodeByte_spec : ∀ (url : Bool) (n : Fin 64),
    String.utf8EncodeChar ((if url then fun k => toUrlChar (encodeChar k) else encodeChar) n.val) = [encodeByte url (UInt8.ofNat n.val)] := by decide

private theorem encodeByte_utf8 (url : Bool) (x : UInt8) {k : Nat} (hk : k < 64) (hx : x.toNat = k) :
    [encodeByte url x] = String.utf8EncodeChar ((if url then fun m => toUrlChar (encodeChar m) else encodeChar) k) := by
  have hxeq : x = UInt8.ofNat k := by rw [← hx, UInt8.ofNat_toNat]
  rw [hxeq]; exact (encodeByte_spec url ⟨k, hk⟩).symm

private theorem encodeBytesLoop_data (url pad : Bool) (bs : ByteArray) (i : Nat) (acc : ByteArray) :
    (encodeBytesLoop url pad bs i acc).data.toList =
      acc.data.toList ++ (encodeListWith (if url then fun n => toUrlChar (encodeChar n) else encodeChar) pad (bs.data.toList.drop i)).flatMap String.utf8EncodeChar := by
  induction hrem : bs.size - i using Nat.strongRecOn generalizing i acc with
  | ind _ ih =>
      unfold encodeBytesLoop
      by_cases h3 : i + 2 < bs.size
      · rw [dite_eq_left h3]; dsimp only
        let b0 := bs[i]'(by omega); let b1 := bs[i + 1]'(by omega); let b2 := bs[i + 2]
        have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
        have ho0 := u8_ops b0; have ho1 := u8_ops b1; have ho2 := u8_ops b2
        have hdrop : bs.data.toList.drop i = b0 :: b1 :: b2 :: bs.data.toList.drop (i + 3) := by
          rw [List.drop_eq_getElem_cons (by simpa using (by omega : i < bs.size)),
              List.drop_eq_getElem_cons (by simpa using (by omega : i + 1 < bs.size)),
              List.drop_eq_getElem_cons (by simpa using h3)]; rfl
        rw [ih (bs.size - (i + 3)) (by omega) (i + 3) _ rfl, hdrop, encodeListWith]
        simp only [ByteArray.push, Array.toList_push, List.flatMap_cons, List.append_assoc]
        rw [← encodeByte_utf8 url (b0 >>> 2) (by omega) ho0.1,
            ← encodeByte_utf8 url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)) (by omega) (u8_lor_enc1 b0 b1),
            ← encodeByte_utf8 url (((b1 &&& 15) <<< 2) ||| (b2 >>> 6)) (by omega) (u8_lor_enc2 b1 b2),
            ← encodeByte_utf8 url (b2 &&& 63) (by omega) ho2.2.2.2.2.2.1]
      · rw [dite_eq_right h3]
        by_cases h2 : i + 1 < bs.size
        · rw [dite_eq_left h2]; dsimp only
          let b0 := bs[i]'(by omega); let b1 := bs[i + 1]
          have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have ho0 := u8_ops b0; have ho1 := u8_ops b1
          have hdrop : bs.data.toList.drop i = [b0, b1] := by
            rw [List.drop_eq_getElem_cons (by simpa using (by omega : i < bs.size)),
                List.drop_eq_getElem_cons (by simpa using h2),
                List.drop_eq_nil_of_le (by simpa using (by omega : bs.size ≤ i + 2))]; rfl
          rw [hdrop, encodeListWith]
          have hpre : (((acc.push (encodeByte url (b0 >>> 2))).push (encodeByte url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)))).push (encodeByte url ((b1 &&& 15) <<< 2))).data.toList =
              acc.data.toList ++ (String.utf8EncodeChar ((if url then fun n => toUrlChar (encodeChar n) else encodeChar) (b0.toNat / 4)) ++
                (String.utf8EncodeChar ((if url then fun n => toUrlChar (encodeChar n) else encodeChar) ((b0.toNat % 4) * 16 + b1.toNat / 16)) ++
                 String.utf8EncodeChar ((if url then fun n => toUrlChar (encodeChar n) else encodeChar) ((b1.toNat % 16) * 4)))) := by
            simp only [ByteArray.push, Array.toList_push, List.append_assoc]
            rw [← encodeByte_utf8 url (b0 >>> 2) (by omega) ho0.1,
                ← encodeByte_utf8 url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)) (by omega) (u8_lor_enc1 b0 b1),
                ← encodeByte_utf8 url ((b1 &&& 15) <<< 2) (by omega) ho1.2.2.2.2.2.2.2.1]
          cases pad
          · simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hpre
          · simp only [↓reduceIte]; rw [ByteArray.push, Array.toList_push, hpre]
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; rfl
        · rw [dite_eq_right h2]
          by_cases h1 : i < bs.size
          · rw [dite_eq_left h1]; dsimp only
            let b0 := bs[i]; have h0 := b0.toNat_lt; have ho0 := u8_ops b0
            have hdrop : bs.data.toList.drop i = [b0] := by
              rw [List.drop_eq_getElem_cons (by simpa using h1), List.drop_eq_nil_of_le (by simpa using (by omega : bs.size ≤ i + 1))]; rfl
            rw [hdrop, encodeListWith]
            have hpre : ((acc.push (encodeByte url (b0 >>> 2))).push (encodeByte url ((b0 &&& 3) <<< 4))).data.toList =
                acc.data.toList ++ (String.utf8EncodeChar ((if url then fun n => toUrlChar (encodeChar n) else encodeChar) (b0.toNat / 4)) ++
                  String.utf8EncodeChar ((if url then fun n => toUrlChar (encodeChar n) else encodeChar) ((b0.toNat % 4) * 16))) := by
              simp only [ByteArray.push, Array.toList_push, List.append_assoc]
              rw [← encodeByte_utf8 url (b0 >>> 2) (by omega) ho0.1, ← encodeByte_utf8 url ((b0 &&& 3) <<< 4) (by omega) ho0.2.2.2.2.2.2.1]
            cases pad
            · simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hpre
            · simp only [↓reduceIte]; rw [ByteArray.push, Array.toList_push, ByteArray.push, Array.toList_push, hpre]
              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; rfl
          · rw [dite_eq_right h1, List.drop_eq_nil_of_le (by simpa using (by omega : bs.size ≤ i)), encodeListWith, List.flatMap_nil, List.append_nil]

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
  match n with
  | 0 => ⟨0, Nat.zero_le _⟩
  | m + 1 => if byteAt s m (by omega) == 61 then stripTrailingEq s m (by omega) else ⟨m + 1, hn⟩

private def decodeBytesLoop (url : Bool) (s : @& String) (i len : Nat) (hlen : len ≤ s.utf8ByteSize) (out : ByteArray) : Option ByteArray :=
  if h4 : i + 4 ≤ len then
    let b0 := byteAt s i (by omega); let b1 := byteAt s (i + 1) (by omega)
    let b2 := byteAt s (i + 2) (by omega); let b3 := byteAt s (i + 3) (by omega)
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
            if v3 < 64 then
              decodeBytesLoop url s (i + 4) len hlen (((out.push o0).push o1).push ((v2 <<< 6) ||| v3))
            else none
        else none
    else none
  else if i == len then some out
  else if h2 : url && i + 2 == len then
    let b0 := byteAt s i (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h2).2; omega)
    let b1 := byteAt s (i + 1) (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h2).2; omega)
    let v0 := decodeByte true b0; let v1 := decodeByte true b1
    if v0 < 64 && v1 < 64 && (v1 &&& 15) == 0 then some (out.push ((v0 <<< 2) ||| (v1 >>> 4))) else none
  else if h3 : url && i + 3 == len then
    let b0 := byteAt s i (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h3).2; omega)
    let b1 := byteAt s (i + 1) (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h3).2; omega)
    let b2 := byteAt s (i + 2) (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h3).2; omega)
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
    | some out => .ok out
    | none => (decodeList s.toList).map fun xs => ByteArray.mk xs.toArray
  else (decodeList s.toList).map fun xs => ByteArray.mk xs.toArray

def decodeUrlFast (s : String) : Except String ByteArray :=
  let ⟨len, hlen⟩ := stripTrailingEq s s.utf8ByteSize (Nat.le_refl _)
  if len &&& 3 == 1 then decodeUrlSlow s
  else match decodeBytesLoop true s 0 len hlen (ByteArray.emptyWithCapacity ((len * 3) >>> 2)) with
    | some out => .ok out
    | none => decodeUrlSlow s

private theorem decodeByte_std_spec : ∀ b : UInt8,
    decodeByte false b < 64 → b.toNat ≤ 127 ∧ (Char.ofNat b.toNat == '=') = false ∧
      decodeChar (Char.ofNat b.toNat) = some (decodeByte false b).toNat := by decide
private theorem decodeByte_url_spec : ∀ b : UInt8,
    decodeByte true b < 64 → b.toNat ≤ 127 ∧
      (Char.ofNat b.toNat == '+' || Char.ofNat b.toNat == '/' || Char.ofNat b.toNat == '=') = false ∧
      (fromUrlChar (Char.ofNat b.toNat) == '=') = false ∧
      decodeChar (fromUrlChar (Char.ofNat b.toNat)) = some (decodeByte true b).toNat := by decide
private theorem byte_ne61_char : ∀ b : UInt8, b.toNat ≤ 127 → b ≠ 61 → Char.ofNat b.toNat ≠ '=' := by decide

private theorem decChar_of_decodeChar {c : Char} {n : Nat} (h : decodeChar c = some n) : decChar c = .ok n := by
  unfold decChar; rw [h]; rfl

private theorem utf8_hi_byte (c : Char) (hgt : c.toNat > 127) : ∀ b ∈ String.utf8EncodeChar c, b.toNat ≥ 128 := by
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

private theorem utf8_ascii_toList {s : String} (hall : ∀ b ∈ s.toByteArray.data.toList, b.toNat ≤ 127) :
    s.toList = s.toByteArray.data.toList.map fun b => Char.ofNat b.toNat := by
  have hba : s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := by
    rw [← String.ofList_toList (s := s), String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray, String.toList_ofList]
  have hc : ∀ c ∈ s.toList, c.toNat ≤ 127 := fun c hm => by
    by_cases h : c.toNat ≤ 127; · exact h
    have hne : String.utf8EncodeChar c ≠ [] := by unfold String.utf8EncodeChar; dsimp only; repeat (split <;> try simp)
    cases he : String.utf8EncodeChar c with
    | nil => exact absurd he hne
    | cons b _ =>
        have hbmem : b ∈ s.toByteArray.data.toList := hba ▸ List.mem_flatMap.2 ⟨c, hm, he ▸ List.mem_cons_self⟩
        have := hall b hbmem; have := utf8_hi_byte c (by omega) b (he ▸ List.mem_cons_self); omega
  let rec hmap : ∀ cs : List Char, (∀ c ∈ cs, c.toNat ≤ 127) → (cs.flatMap String.utf8EncodeChar).map (fun b => Char.ofNat b.toNat) = cs
    | [], _ => rfl
    | c :: rest, h => by
        have hle := h c List.mem_cons_self
        have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by unfold String.utf8EncodeChar; dsimp only; exact ite_eq_left (show c.val.toNat ≤ 127 from hle)
        rw [List.flatMap_cons, he, List.singleton_append, List.map_cons, hmap rest fun x hx => h x (List.mem_cons_of_mem _ hx)]
        congr 1; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c.toNat < 256), Char.ofNat_toNat]
  rw [hba, hmap s.toList hc]

private theorem u8_dec_b0 (v0 v1 : UInt8) (h0 : v0.toNat < 64) (h1 : v1.toNat < 64) :
    (v0 <<< 2) ||| (v1 >>> 4) = UInt8.ofNat (v0.toNat * 4 + v1.toNat / 16) := by
  have h1' : v1 >>> 4 = UInt8.ofNat (v1.toNat / 16) := by rw [← (u8_ops v1).2.1, UInt8.ofNat_toNat]
  rw [h1']; simpa only [UInt8.ofNat_toNat] using u8_lor_shl2_fin ⟨v0.toNat, h0⟩ ⟨v1.toNat / 16, by omega⟩
private theorem u8_dec_b1 (v1 v2 : UInt8) (h2 : v2.toNat < 64) :
    (v1 <<< 4) ||| (v2 >>> 2) = UInt8.ofNat ((v1.toNat % 16) * 16 + v2.toNat / 4) := by
  have h2' : v2 >>> 2 = UInt8.ofNat (v2.toNat / 4) := by rw [← (u8_ops v2).1, UInt8.ofNat_toNat]
  rw [(u8_ops v1).2.2.2.2.2.2.2.2.1, h2', u8_lor_shl4_fin ⟨v1.toNat % 16, by omega⟩ ⟨v2.toNat / 4, by omega⟩]
private theorem u8_dec_b2 (v2 v3 : UInt8) (h3 : v3.toNat < 64) :
    (v2 <<< 6) ||| v3 = UInt8.ofNat ((v2.toNat % 4) * 64 + v3.toNat) := by
  rw [(u8_ops v2).2.2.2.2.2.2.2.2.2]; simpa only [UInt8.ofNat_toNat] using u8_lor_shl6_fin ⟨v2.toNat % 4, by omega⟩ ⟨v3.toNat, h3⟩

private theorem decodeList_quad2 {c0 c1 : Char} {v0 v1 : UInt8} (hv0 : v0 < 64) (hv1 : v1 < 64)
    (h0 : decodeChar c0 = some v0.toNat) (h1 : decodeChar c1 = some v1.toNat) (hmod : (v1 &&& 15 == 0) = true) :
    decodeList [c0, c1, '=', '='] = .ok [(v0 <<< 2) ||| (v1 >>> 4)] := by
  have hm : v1.toNat % 16 = 0 := by have := congrArg UInt8.toNat (beq_iff_eq.1 hmod); rw [(u8_ops v1).2.2.2.2.1] at this; exact this
  rw [u8_dec_b0 v0 v1 hv0 hv1]
  simp only [decodeList, List.isEmpty_nil, decodeQuad, decChar_of_decodeChar h0, decChar_of_decodeChar h1,
    Except.bind, Except.map, hm, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.append_nil]

private theorem decodeList_quad3 {c0 c1 c2 : Char} {v0 v1 v2 : UInt8} (hv0 : v0 < 64) (hv1 : v1 < 64) (hv2 : v2 < 64)
    (h0 : decodeChar c0 = some v0.toNat) (h1 : decodeChar c1 = some v1.toNat) (h2 : decodeChar c2 = some v2.toNat)
    (hne2 : (c2 == '=') = false) (hmod : (v2 &&& 3 == 0) = true) :
    decodeList [c0, c1, c2, '='] = .ok [(v0 <<< 2) ||| (v1 >>> 4), (v1 <<< 4) ||| (v2 >>> 2)] := by
  have hm : v2.toNat % 4 = 0 := by have := congrArg UInt8.toNat (beq_iff_eq.1 hmod); rw [(u8_ops v2).2.2.2.1] at this; exact this
  rw [u8_dec_b0 v0 v1 hv0 hv1, u8_dec_b1 v1 v2 hv2]
  simp only [decodeList, List.isEmpty_nil, decodeQuad, decChar_of_decodeChar h0, decChar_of_decodeChar h1, decChar_of_decodeChar h2,
    hne2, hm, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Except.bind, Except.map, List.append_nil]

private theorem decodeList_quad4 {c0 c1 c2 c3 : Char} {rest : List Char} {v0 v1 v2 v3 : UInt8} {tail : List UInt8}
    (hv0 : v0 < 64) (hv1 : v1 < 64) (hv2 : v2 < 64) (hv3 : v3 < 64)
    (h0 : decodeChar c0 = some v0.toNat) (h1 : decodeChar c1 = some v1.toNat) (h2 : decodeChar c2 = some v2.toNat) (h3 : decodeChar c3 = some v3.toNat)
    (hne2 : (c2 == '=') = false) (hne3 : (c3 == '=') = false) (hrest : decodeList rest = .ok tail) :
    decodeList (c0 :: c1 :: c2 :: c3 :: rest) = .ok ([(v0 <<< 2) ||| (v1 >>> 4), (v1 <<< 4) ||| (v2 >>> 2), (v2 <<< 6) ||| v3] ++ tail) := by
  rw [u8_dec_b0 v0 v1 hv0 hv1, u8_dec_b1 v1 v2 hv2, u8_dec_b2 v2 v3 hv3]
  simp only [decodeList, decodeQuad, decChar_of_decodeChar h0, decChar_of_decodeChar h1, decChar_of_decodeChar h2, decChar_of_decodeChar h3,
    hne2, hne3, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Except.bind, Except.map, hrest]

private theorem decodeBytesLoop_std_sound (s : String) (i : Nat) (out res : ByteArray) (hi : i ≤ s.utf8ByteSize)
    (h : decodeBytesLoop false s i s.utf8ByteSize (Nat.le_refl _) out = some res) :
    (∀ j, i ≤ j → (hj : j < s.utf8ByteSize) → (byteAt s j hj).toNat ≤ 127) ∧
    ∃ tail, decodeList ((s.toByteArray.data.toList.drop i).map fun b => Char.ofNat b.toNat) = .ok tail ∧
      res.data.toList = out.data.toList ++ tail := by
  induction hrem : s.utf8ByteSize - i using Nat.strongRecOn generalizing i out with
  | ind _ ih =>
      unfold decodeBytesLoop at h
      by_cases h4 : i + 4 ≤ s.utf8ByteSize
      · rw [dite_eq_left h4] at h; dsimp only at h
        have hdrop : s.toByteArray.data.toList.drop i =
            byteAt s i (by omega) :: byteAt s (i + 1) (by omega) :: byteAt s (i + 2) (by omega) :: byteAt s (i + 3) (by omega) :: s.toByteArray.data.toList.drop (i + 4) := by
          rw [List.drop_eq_getElem_cons (str_bytes_len s ▸ (by omega : i < s.utf8ByteSize)),
              List.drop_eq_getElem_cons (str_bytes_len s ▸ (by omega : i + 1 < s.utf8ByteSize)),
              List.drop_eq_getElem_cons (str_bytes_len s ▸ (by omega : i + 2 < s.utf8ByteSize)),
              List.drop_eq_getElem_cons (str_bytes_len s ▸ (by omega : i + 3 < s.utf8ByteSize))]; rfl
        split at h
        · rename_i hv01; rcases Bool.and_eq_true_iff.1 hv01 with ⟨hv0, hv1⟩
          have hv0' := of_decide_eq_true hv0; have hv1' := of_decide_eq_true hv1
          have hs0 := decodeByte_std_spec _ hv0'; have hs1 := decodeByte_std_spec _ hv1'
          split at h
          · rename_i hpad2
            rcases Bool.and_eq_true_iff.1 hpad2 with ⟨hpad2a, hb3eq⟩; rcases Bool.and_eq_true_iff.1 hpad2a with ⟨hpad2b, hb2eq⟩
            have hend' : i + 4 = s.utf8ByteSize := beq_iff_eq.1 (Bool.and_eq_true_iff.1 hpad2b).2
            have hb2 : byteAt s (i + 2) (by omega) = 61 := beq_iff_eq.1 hb2eq
            have hb3 : byteAt s (i + 3) (by omega) = 61 := beq_iff_eq.1 hb3eq
            split at h
            · rename_i hmod; cases h
              have hnil : s.toByteArray.data.toList.drop (i + 4) = [] := List.drop_eq_nil_of_le (str_bytes_len s ▸ (by omega : s.utf8ByteSize ≤ i + 4))
              have hq := decodeList_quad2 hv0' hv1' hs0.2.2 hs1.2.2 hmod
              refine ⟨fun j hj1 hj2 => by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl | rfl | rfl; exact hs0.1; exact hs1.1; (rw [hb2]; decide); (rw [hb3]; decide),
                _, by rw [hdrop, hnil]; simpa only [List.map_cons, List.map_nil, hb2, hb3, show Char.ofNat (UInt8.toNat 61) = '=' from rfl] using hq, by simp [ByteArray.push, Array.toList_push]⟩
            · cases h
          · split at h
            · rename_i hv2; have hs2 := decodeByte_std_spec _ hv2
              split at h
              · rename_i hpad1
                rcases Bool.and_eq_true_iff.1 hpad1 with ⟨hpad1a, hb3eq⟩
                have hend' : i + 4 = s.utf8ByteSize := beq_iff_eq.1 (Bool.and_eq_true_iff.1 hpad1a).2
                have hb3 : byteAt s (i + 3) (by omega) = 61 := beq_iff_eq.1 hb3eq
                split at h
                · rename_i hmod; cases h
                  have hnil : s.toByteArray.data.toList.drop (i + 4) = [] := List.drop_eq_nil_of_le (str_bytes_len s ▸ (by omega : s.utf8ByteSize ≤ i + 4))
                  have hq := decodeList_quad3 hv0' hv1' hv2 hs0.2.2 hs1.2.2 hs2.2.2 hs2.2.1 hmod
                  refine ⟨fun j hj1 hj2 => by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl | rfl | rfl; exact hs0.1; exact hs1.1; exact hs2.1; (rw [hb3]; decide),
                    _, by rw [hdrop, hnil]; simpa only [List.map_cons, List.map_nil, hb3, show Char.ofNat (UInt8.toNat 61) = '=' from rfl] using hq, by simp [ByteArray.push, Array.toList_push, List.append_assoc]⟩
                · cases h
              · split at h
                · rename_i hv3; have hs3 := decodeByte_std_spec _ hv3
                  have ⟨hallR, tailR, hdecR, hresR⟩ := ih (s.utf8ByteSize - (i + 4)) (by omega) (i + 4) _ (by omega) h rfl
                  have hq := decodeList_quad4 hv0' hv1' hv2 hv3 hs0.2.2 hs1.2.2 hs2.2.2 hs3.2.2 hs2.2.1 hs3.2.1 hdecR
                  refine ⟨fun j hj1 hj2 => if hge : i + 4 ≤ j then hallR j hge hj2 else by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl | rfl | rfl <;> first | exact hs0.1 | exact hs1.1 | exact hs2.1 | exact hs3.1,
                    _, by rw [hdrop]; simpa only [List.map_cons] using hq, by simp only [hresR, ByteArray.push, Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]⟩
                · cases h
            · cases h
        · cases h
      · rw [dite_eq_right h4] at h
        by_cases h0 : i = s.utf8ByteSize
        · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          refine ⟨fun _ h1 h2 => by omega, [], ?_, by simp⟩
          rw [List.drop_eq_nil_of_le (str_bytes_len s ▸ Nat.le_refl _)]; rfl
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, Bool.false_and, ↓reduceIte, ↓reduceDIte] at h; cases h

@[csimp] theorem decode_eq_fast : @decode = @decodeFast := by
  funext s; unfold decodeFast; dsimp only; split
  · cases h : decodeBytesLoop false s 0 s.utf8ByteSize (Nat.le_refl _) (ByteArray.emptyWithCapacity ((s.utf8ByteSize >>> 2) * 3)) with
    | none => rfl
    | some out =>
        have ⟨hall, tail, hdec, hres⟩ := decodeBytesLoop_std_sound s 0 _ out (Nat.zero_le _) h
        have hbaAll : ∀ b ∈ s.toByteArray.data.toList, b.toNat ≤ 127 := fun b hb => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
          exact hall j (Nat.zero_le _) (str_bytes_len s ▸ hj)
        have htl := utf8_ascii_toList hbaAll
        rw [List.drop_zero] at hdec; unfold decode; rw [htl, hdec]; dsimp only [Except.map]; congr 1
        apply ByteArray.ext; apply Array.ext'
        rw [List.toList_toArray, hres, show (ByteArray.emptyWithCapacity ((s.utf8ByteSize >>> 2) * 3)).data.toList = [] from rfl, List.nil_append]
  · rfl

private theorem stripTrailingEq_spec (s : String) (n : Nat) (hn : n ≤ s.utf8ByteSize) :
    let r := stripTrailingEq s n hn
    r.val ≤ n ∧ (∀ j, r.val ≤ j → (hj : j < n) → byteAt s j (Nat.lt_of_lt_of_le hj hn) = 61) ∧
    (r.val = 0 ∨ ∃ (_ : 0 < r.val) (hlt : r.val - 1 < s.utf8ByteSize), byteAt s (r.val - 1) hlt ≠ 61) := by
  induction n with
  | zero => exact ⟨Nat.le_refl 0, fun _ h1 h2 => by omega, .inl rfl⟩
  | succ m ih =>
      unfold stripTrailingEq
      by_cases heq : (byteAt s m (by omega) == 61) = true
      · rw [ite_eq_left heq]; have h := ih (by omega); refine ⟨by omega, fun j h1 h2 => ?_, h.2.2⟩
        by_cases hjm : j < m; · exact h.2.1 j h1 hjm
        have : j = m := by omega
        subst this; exact beq_iff_eq.1 heq
      · rw [ite_eq_right heq]; dsimp only
        exact ⟨Nat.le_refl _, fun _ h1 h2 => by omega, .inr ⟨Nat.zero_lt_succ m, by omega, beq_eq_false_iff_ne.1 (Bool.eq_false_iff.2 heq)⟩⟩

private theorem decodeBytesLoop_url_sound (s : String) (len : Nat) (hlen : len ≤ s.utf8ByteSize) (i : Nat) (out res : ByteArray) (hi : i ≤ len)
    (h : decodeBytesLoop true s i len hlen out = some res) :
    (∀ j, i ≤ j → (hj : j < len) → (byteAt s j (Nat.lt_of_lt_of_le hj hlen)).toNat ≤ 127 ∧
      let c := Char.ofNat (byteAt s j (Nat.lt_of_lt_of_le hj hlen)).toNat; (c == '+' || c == '/' || c == '=') = false) ∧
    (len - i) % 4 ≠ 1 ∧
    let seg := ((s.toByteArray.data.toList.take len).drop i).map (fun b => fromUrlChar (Char.ofNat b.toNat))
    let pad := match seg.length % 4 with | 2 => ['=', '='] | 3 => ['='] | _ => []
    ∃ tail, decodeList (seg ++ pad) = .ok tail ∧ res.data.toList = out.data.toList ++ tail := by
  induction hrem : len - i using Nat.strongRecOn generalizing i out with
  | ind _ ih =>
      unfold decodeBytesLoop at h
      have htakeLen : (s.toByteArray.data.toList.take len).length = len := List.length_take_of_le (str_bytes_len s ▸ hlen)
      by_cases h4 : i + 4 ≤ len
      · rw [dite_eq_left h4] at h; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hv01; rcases Bool.and_eq_true_iff.1 hv01 with ⟨hv0, hv1⟩
          split at h
          · rename_i hv2; split at h
            · rename_i hv3
              have hv0' := of_decide_eq_true hv0; have hv1' := of_decide_eq_true hv1
              have hs0 := decodeByte_url_spec _ hv0'; have hs1 := decodeByte_url_spec _ hv1'
              have hs2 := decodeByte_url_spec _ hv2; have hs3 := decodeByte_url_spec _ hv3
              have ⟨hallR, hmodR, tailR, hdecR, hresR⟩ := ih (len - (i + 4)) (by omega) (i + 4) _ (by omega) h rfl
              have hdrop : (s.toByteArray.data.toList.take len).drop i =
                  byteAt s i (by omega) :: byteAt s (i + 1) (by omega) :: byteAt s (i + 2) (by omega) :: byteAt s (i + 3) (by omega) :: (s.toByteArray.data.toList.take len).drop (i + 4) := by
                rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
                    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]; simp only [List.getElem_take]; rfl
              have hq := decodeList_quad4 hv0' hv1' hv2 hv3 hs0.2.2.2 hs1.2.2.2 hs2.2.2.2 hs3.2.2.2 hs2.2.2.1 hs3.2.2.1 hdecR
              have hlenMod : ((byteAt s i (by omega) :: byteAt s (i + 1) (by omega) :: byteAt s (i + 2) (by omega) :: byteAt s (i + 3) (by omega) :: (s.toByteArray.data.toList.take len).drop (i + 4)).map (fun b => fromUrlChar (Char.ofNat b.toNat))).length % 4 =
                  (((s.toByteArray.data.toList.take len).drop (i + 4)).map (fun b => fromUrlChar (Char.ofNat b.toNat))).length % 4 := by simp [List.length_cons]; omega
              refine ⟨fun j hj1 hj2 => if hge : i + 4 ≤ j then hallR j hge hj2 else by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl | rfl | rfl <;> first | exact ⟨hs0.1, hs0.2.1⟩ | exact ⟨hs1.1, hs1.2.1⟩ | exact ⟨hs2.1, hs2.2.1⟩ | exact ⟨hs3.1, hs3.2.1⟩,
                by omega, _, by rw [hdrop, hlenMod]; simpa only [List.map_cons, List.cons_append] using hq, by simp only [hresR, ByteArray.push, Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]⟩
            · cases h
          · cases h
        · cases h
      · rw [dite_eq_right h4] at h
        by_cases h0 : i = len
        · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          refine ⟨fun _ h1 h2 => by omega, by omega, [], ?_, by simp⟩
          rw [List.drop_eq_nil_of_le (by omega)]; rfl
        · rw [ite_eq_right (by simp [h0])] at h
          by_cases h2 : i + 2 = len
          · rw [dite_eq_left (by simp [h2])] at h; dsimp only at h
            split at h
            · rename_i hok; cases h
              rcases Bool.and_eq_true_iff.1 hok with ⟨hv01, hmod⟩; rcases Bool.and_eq_true_iff.1 hv01 with ⟨hv0, hv1⟩
              have hv0' := of_decide_eq_true hv0; have hv1' := of_decide_eq_true hv1
              have hs0 := decodeByte_url_spec _ hv0'; have hs1 := decodeByte_url_spec _ hv1'
              have hdrop : (s.toByteArray.data.toList.take len).drop i = [byteAt s i (by omega), byteAt s (i + 1) (by omega)] := by
                rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]; simp only [List.getElem_take]; rfl
              have hq := decodeList_quad2 hv0' hv1' hs0.2.2.2 hs1.2.2.2 hmod
              refine ⟨fun j hj1 hj2 => by rcases (show j = i ∨ j = i + 1 by omega) with rfl | rfl; exact ⟨hs0.1, hs0.2.1⟩; exact ⟨hs1.1, hs1.2.1⟩,
                by omega, _, by rw [hdrop]; simpa only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod, List.cons_append, List.nil_append] using hq, by simp [ByteArray.push, Array.toList_push]⟩
            · cases h
          · rw [dite_eq_right (by simp [h2])] at h
            by_cases h3 : i + 3 = len
            · rw [dite_eq_left (by simp [h3])] at h; dsimp only at h
              split at h
              · rename_i hok; cases h
                rcases Bool.and_eq_true_iff.1 hok with ⟨h012, hmod⟩; rcases Bool.and_eq_true_iff.1 h012 with ⟨hv01, hv2⟩
                rcases Bool.and_eq_true_iff.1 hv01 with ⟨hv0, hv1⟩
                have hv0' := of_decide_eq_true hv0; have hv1' := of_decide_eq_true hv1; have hv2' := of_decide_eq_true hv2
                have hs0 := decodeByte_url_spec _ hv0'; have hs1 := decodeByte_url_spec _ hv1'; have hs2 := decodeByte_url_spec _ hv2'
                have hdrop : (s.toByteArray.data.toList.take len).drop i = [byteAt s i (by omega), byteAt s (i + 1) (by omega), byteAt s (i + 2) (by omega)] := by
                  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]; simp only [List.getElem_take]; rfl
                have hq := decodeList_quad3 hv0' hv1' hv2' hs0.2.2.2 hs1.2.2.2 hs2.2.2.2 hs2.2.2.1 hmod
                refine ⟨fun j hj1 hj2 => by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 by omega) with rfl | rfl | rfl <;> first | exact ⟨hs0.1, hs0.2.1⟩ | exact ⟨hs1.1, hs1.2.1⟩ | exact ⟨hs2.1, hs2.2.1⟩,
                  by omega, _, by rw [hdrop]; simpa only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod, List.cons_append, List.nil_append] using hq, by simp [ByteArray.push, Array.toList_push, List.append_assoc]⟩
              · cases h
            · rw [dite_eq_right (by simp [h3])] at h; cases h

private theorem dropWhile_eq_trail (pre suf : List Char) (hsuf : ∀ c ∈ suf, c = '=') (hlast : ∀ c, pre.getLast? = some c → c ≠ '=') :
    ((pre ++ suf).reverse.dropWhile (· == '=')).reverse = pre := by
  let rec hdw : ∀ xs : List Char, (∀ c ∈ xs, c = '=') → ∀ ys, (xs ++ ys).dropWhile (· == '=') = ys.dropWhile (· == '=')
    | [], _, _ => rfl
    | c :: xs, h, ys => by rw [List.cons_append, List.dropWhile_cons, h c List.mem_cons_self]; simp only [beq_self_eq_true, ↓reduceIte]; exact hdw xs (fun x hx => h x (List.mem_cons_of_mem _ hx)) ys
  rw [List.reverse_append, hdw suf.reverse (fun c hc => hsuf c (List.mem_reverse.1 hc))]
  cases hpr : pre.reverse with
  | nil => rw [List.dropWhile_nil]; exact (List.reverse_eq_nil_iff.1 hpr).symm
  | cons c rest =>
      have hgl : pre.getLast? = some c := by rw [← List.head?_reverse, hpr]; rfl
      rw [List.dropWhile_cons, beq_false_of_ne (hlast c hgl)]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hpr, List.reverse_reverse]

@[csimp] theorem decodeUrl_eq_fast : @decodeUrl = @decodeUrlFast := by
  funext s; unfold decodeUrl decodeUrlFast
  have hst := stripTrailingEq_spec s s.utf8ByteSize (Nat.le_refl _)
  match hs : stripTrailingEq s s.utf8ByteSize (Nat.le_refl _) with
  | ⟨len, hlen⟩ =>
      rw [hs] at hst; dsimp only at hst ⊢
      split; · rfl
      cases hd : decodeBytesLoop true s 0 len hlen (ByteArray.emptyWithCapacity ((len * 3) >>> 2)) with
      | none => rfl
      | some out =>
          have ⟨hall, hmod, tail, hdec, hres⟩ := decodeBytesLoop_url_sound s len hlen 0 _ out (Nat.zero_le _) hd
          have hbaAll : ∀ b ∈ s.toByteArray.data.toList, b.toNat ≤ 127 := fun b hb => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
            have hj' : j < s.utf8ByteSize := str_bytes_len s ▸ hj
            if hjl : j < len then exact (hall j (Nat.zero_le _) hjl).1
            else have h61 := hst.2.1 j (by omega) hj'; change (byteAt s j hj').toNat ≤ 127; rw [h61]; decide
          have htl := utf8_ascii_toList hbaAll
          let bs := s.toByteArray.data.toList
          have htakeLen : (bs.take len).length = len := List.length_take_of_le (str_bytes_len s ▸ hlen)
          let pre := (bs.take len).map fun b => Char.ofNat b.toNat
          let suf := (bs.drop len).map fun b => Char.ofNat b.toNat
          have hsplit : s.toList = pre ++ suf := by rw [htl, ← List.map_append, List.take_append_drop]
          have hsufEq : ∀ c ∈ suf, c = '=' := fun c hc => by
            rcases List.mem_map.1 hc with ⟨b, hb, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
            have hlt : len + j < s.utf8ByteSize := by rw [List.length_drop, str_bytes_len] at hj; omega
            have h61 := hst.2.1 (len + j) (by omega) hlt
            rw [List.getElem_drop]; change Char.ofNat (byteAt s (len + j) hlt).toNat = '='; rw [h61]; rfl
          have hpreLen : pre.length = len := by simp only [pre, List.length_map, htakeLen]
          have hpreLast : ∀ c, pre.getLast? = some c → c ≠ '=' := fun c hc => by
            rcases hst.2.2 with rfl | ⟨hpos, hlt, hne61⟩
            · simp [pre] at hc
            · have hget : pre[len - 1]'(by omega) = c := by
                have := List.getLast?_eq_getElem? (l := pre); rw [hpreLen, List.getElem?_eq_getElem (by omega), hc] at this; exact (Option.some.inj this).symm
              have h1 : Char.ofNat (byteAt s (len - 1) hlt).toNat = c := by
                simp only [pre, bs, List.getElem_map, List.getElem_take] at hget; exact hget
              rw [← h1]; exact byte_ne61_char _ (hall (len - 1) (Nat.zero_le _) (by omega)).1 hne61
          have hstripped : (if s.toList.isEmpty then [] else (s.toList.reverse.dropWhile (· == '=')).reverse) = pre := by
            cases hsl : s.toList with
            | nil => rw [hsl] at hsplit; exact ((List.append_eq_nil_iff.1 hsplit.symm).1).symm
            | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; rw [← hsl, hsplit]; exact dropWhile_eq_trail pre suf hsufEq hpreLast
          have hnoBad : pre.any (fun c => c == '+' || c == '/' || c == '=') = false := by
            rw [List.any_eq_false]; intro c hc
            rcases List.mem_map.1 hc with ⟨b, hb, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
            have hjl : j < len := htakeLen ▸ hj
            rw [List.getElem_take]
            exact Bool.eq_false_iff.1 (hall j (Nat.zero_le _) hjl).2
          unfold decodeUrlSlow; dsimp only; rw [hstripped, hpreLen, beq_false_of_ne (by omega : len % 4 ≠ 1), hnoBad]
          simp only [Bool.false_eq_true, ↓reduceIte, decode, String.toList_ofList]
          have hmapEq : pre.map fromUrlChar = ((bs.take len).drop 0).map fun b => fromUrlChar (Char.ofNat b.toNat) := by
            simp only [pre, List.drop_zero, List.map_map]; rfl
          rw [hmapEq, hdec]; dsimp only [Except.map]; congr 1
          apply ByteArray.ext; apply Array.ext'
          rw [List.toList_toArray, hres, show (ByteArray.emptyWithCapacity ((len * 3) >>> 2)).data.toList = [] from rfl, List.nil_append]

def encodeString (s : String) : String := encode s.toUTF8
def decode? (s : String) : Option ByteArray := (decode s).toOption
def decodeUrl? (s : String) : Option ByteArray := (decodeUrl s).toOption
def decodeString (s : String) : Except String String :=
  (decode s).bind fun bs => (String.fromUTF8? bs).elim (.error "base64: invalid UTF-8") .ok
def decodeString? (s : String) : Option String := (decodeString s).toOption

end Qed.Base64
