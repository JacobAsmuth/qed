module
prelude
public import Qed.Prelude
public import Qed.Html
import Init.Data.UInt.Lemmas
import Init.Data.String.Lemmas

@[expose] public section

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

def decChar (c : Char) : Except String Nat := (decodeChar c).elim (.error "base64: invalid character") .ok

private theorem char_spec (n : Nat) (hn : n < 64) : decodeChar (encodeChar n) = some n ∧ isUrlChar (toUrlChar (encodeChar n)) = true :=
  (by decide : ∀ k : Fin 64, decodeChar (encodeChar k.1) = some k.1 ∧ isUrlChar (toUrlChar (encodeChar k.1)) = true) ⟨n, hn⟩
private theorem dec_enc (n : Nat) (h : n < 64) : decChar (encodeChar n) = .ok n := by simp [decChar, (char_spec n h).1]
private theorem enc_ne_pad (n : Nat) (h : n < 64) : (encodeChar n == '=') = false :=
  beq_false_of_ne fun heq => by have h1 := (char_spec n h).1; rw [heq] at h1; cases h1

inductive B64EncSt where | s0 | s1 (b0 : UInt8) | s2 (b0 b1 : UInt8)

def encodeListAux (f : Nat → Char) (pad : Bool) : B64EncSt → List UInt8 → List Char
  | .s0, [] => []
  | .s1 b0, [] =>
      let n0 := b0.toNat; let cs := [f (n0 / 4), f ((n0 % 4) * 16)]; if pad then cs ++ ['=', '='] else cs
  | .s2 b0 b1, [] =>
      let n0 := b0.toNat; let n1 := b1.toNat; let cs := [f (n0 / 4), f ((n0 % 4) * 16 + n1 / 16), f ((n1 % 16) * 4)]; if pad then cs ++ ['='] else cs
  | .s0, b0 :: rest => encodeListAux f pad (.s1 b0) rest
  | .s1 b0, b1 :: rest => encodeListAux f pad (.s2 b0 b1) rest
  | .s2 b0 b1, b2 :: rest =>
      let n0 := b0.toNat; let n1 := b1.toNat; let n2 := b2.toNat
      f (n0 / 4) :: f ((n0 % 4) * 16 + n1 / 16) :: f ((n1 % 16) * 4 + n2 / 64) :: f (n2 % 64) :: encodeListAux f pad .s0 rest

def encodeListWith (f : Nat → Char) (pad : Bool) (bs : List UInt8) : List Char := encodeListAux f pad .s0 bs

private theorem encodeListWith_nil (f : Nat → Char) (pad : Bool) : encodeListWith f pad [] = [] := rfl
private theorem encodeListWith_one (f : Nat → Char) (pad : Bool) (b0 : UInt8) :
    encodeListWith f pad [b0] = let n0 := b0.toNat; let cs := [f (n0 / 4), f ((n0 % 4) * 16)]; if pad then cs ++ ['=', '='] else cs := rfl
private theorem encodeListWith_two (f : Nat → Char) (pad : Bool) (b0 b1 : UInt8) :
    encodeListWith f pad [b0, b1] = let n0 := b0.toNat; let n1 := b1.toNat; let cs := [f (n0 / 4), f ((n0 % 4) * 16 + n1 / 16), f ((n1 % 16) * 4)]; if pad then cs ++ ['='] else cs := rfl
private theorem encodeListWith_three (f : Nat → Char) (pad : Bool) (b0 b1 b2 : UInt8) (rest : List UInt8) :
    encodeListWith f pad (b0 :: b1 :: b2 :: rest) =
      let n0 := b0.toNat; let n1 := b1.toNat; let n2 := b2.toNat
      f (n0 / 4) :: f ((n0 % 4) * 16 + n1 / 16) :: f ((n1 % 16) * 4 + n2 / 64) :: f (n2 % 64) :: encodeListWith f pad rest := rfl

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

inductive B64DecSt where | s0 | s1 (c0 : Char) | s2 (c0 c1 : Char) | s3 (c0 c1 c2 : Char)

def decodeListAux : B64DecSt → List Char → Except String (List UInt8)
  | .s0, [] => .ok []
  | .s1 _, [] | .s2 _ _, [] | .s3 _ _ _, [] => .error "base64: invalid length"
  | .s0, c0 :: rest => decodeListAux (.s1 c0) rest
  | .s1 c0, c1 :: rest => decodeListAux (.s2 c0 c1) rest
  | .s2 c0 c1, c2 :: rest => decodeListAux (.s3 c0 c1 c2) rest
  | .s3 c0 c1 c2, c3 :: rest => (decodeQuad c0 c1 c2 c3 rest.isEmpty).bind fun chunk => (decodeListAux .s0 rest).map (chunk ++ ·)

def decodeList (cs : List Char) : Except String (List UInt8) := decodeListAux .s0 cs

private theorem decodeList_nil : decodeList [] = .ok [] := rfl
private theorem decodeList_cons4 (c0 c1 c2 c3 : Char) (rest : List Char) :
    decodeList (c0 :: c1 :: c2 :: c3 :: rest) = (decodeQuad c0 c1 c2 c3 rest.isEmpty).bind fun chunk => (decodeList rest).map (chunk ++ ·) := rfl

private theorem u8_eq (b : UInt8) {k : Nat} (h : k = b.toNat) : UInt8.ofNat k = b := h ▸ UInt8.ofNat_toNat

theorem decodeList_encodeList : ∀ bs : List UInt8, decodeList (encodeListWith encodeChar true bs) = .ok bs
  | [] => rfl
  | [b0] => by
      have := b0.toNat_lt; have hp : ((b0.toNat % 4) * 16) % 16 = 0 := by omega
      simp only [encodeListWith_one, decodeList_cons4, decodeList_nil, decodeQuad, List.isEmpty_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.cons_append, List.nil_append]
      repeat rw [dec_enc _ (by omega)]
      simp only [Except.bind, Except.map, hp, beq_self_eq_true, ↓reduceIte, List.append_nil, Except.ok.injEq, List.cons.injEq, and_true]; exact u8_eq b0 (by omega)
  | [b0, b1] => by
      have := b0.toNat_lt; have := b1.toNat_lt; have hp : ((b1.toNat % 16) * 4) % 4 = 0 := by omega
      simp only [encodeListWith_two, ↓reduceIte, List.cons_append, List.nil_append, decodeList_cons4, decodeList_nil, decodeQuad, List.isEmpty_nil]
      repeat rw [dec_enc _ (by omega)]
      simp only [Except.bind, enc_ne_pad ((b1.toNat % 16) * 4) (by omega), hp, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Except.map, List.append_nil, Except.ok.injEq, List.cons.injEq, and_true]
      exact ⟨u8_eq b0 (by omega), u8_eq b1 (by omega)⟩
  | b0 :: b1 :: b2 :: rest => by
      have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt
      simp only [encodeListWith_three, decodeList_cons4, decodeQuad]; repeat rw [dec_enc _ (by omega)]
      simp only [Except.bind, Except.map, enc_ne_pad (b2.toNat % 64) (by omega), Bool.and_false, Bool.false_eq_true, ↓reduceIte, decodeList_encodeList rest, List.cons_append, List.nil_append, Except.ok.injEq, List.cons.injEq, and_true]
      exact ⟨u8_eq b0 (by omega), u8_eq b1 (by omega), u8_eq b2 (by omega)⟩

@[inline] def encodeB64Byte (url : Bool) (n : Nat) : UInt8 :=
  if n < 26 then UInt8.ofNat (65 + n) else if n < 52 then UInt8.ofNat (71 + n)
  else if n < 62 then UInt8.ofNat (n - 4) else if n == 62 then (if url then 45 else 43) else (if url then 95 else 47)

def encodeBytesListAux (url pad : Bool) : B64EncSt → List UInt8 → List UInt8
  | .s0, [] => []
  | .s1 b0, [] =>
      let n0 := b0.toNat; let cs := [encodeB64Byte url (n0 / 4), encodeB64Byte url ((n0 % 4) * 16)]; if pad then cs ++ [61, 61] else cs
  | .s2 b0 b1, [] =>
      let n0 := b0.toNat; let n1 := b1.toNat
      let cs := [encodeB64Byte url (n0 / 4), encodeB64Byte url ((n0 % 4) * 16 + n1 / 16), encodeB64Byte url ((n1 % 16) * 4)]
      if pad then cs ++ [61] else cs
  | .s0, b0 :: rest => encodeBytesListAux url pad (.s1 b0) rest
  | .s1 b0, b1 :: rest => encodeBytesListAux url pad (.s2 b0 b1) rest
  | .s2 b0 b1, b2 :: rest =>
      let n0 := b0.toNat; let n1 := b1.toNat; let n2 := b2.toNat
      encodeB64Byte url (n0 / 4) :: encodeB64Byte url ((n0 % 4) * 16 + n1 / 16) ::
        encodeB64Byte url ((n1 % 16) * 4 + n2 / 64) :: encodeB64Byte url (n2 % 64) :: encodeBytesListAux url pad .s0 rest

def encodeBytesList (url pad : Bool) (bs : List UInt8) : List UInt8 := encodeBytesListAux url pad .s0 bs

private theorem encodeB64Byte_spec (url : Bool) (n : Nat) (hn : n < 64) :
    (encodeB64Byte url n).toNat ≤ 127 ∧
    Char.ofNat (encodeB64Byte url n).toNat = (if url then fun k => toUrlChar (encodeChar k) else encodeChar) n :=
  (by decide : ∀ (u : Bool) (k : Fin 64), (encodeB64Byte u k.1).toNat ≤ 127 ∧
    Char.ofNat (encodeB64Byte u k.1).toNat = (if u then fun m => toUrlChar (encodeChar m) else encodeChar) k.1) url ⟨n, hn⟩

theorem encodeBytesList_spec (url pad : Bool) : ∀ bs : List UInt8,
    (∀ b ∈ encodeBytesList url pad bs, b.toNat ≤ 127) ∧
    (encodeBytesList url pad bs).map (fun b => Char.ofNat b.toNat) =
      encodeListWith (if url then fun n => toUrlChar (encodeChar n) else encodeChar) pad bs
  | [] => ⟨nofun, rfl⟩
  | [b0] => by
      have := b0.toNat_lt
      have h0 := encodeB64Byte_spec url (b0.toNat / 4) (by omega)
      have h1 := encodeB64Byte_spec url ((b0.toNat % 4) * 16) (by omega)
      cases pad <;> refine ⟨fun b hb => ?_, ?_⟩
      · simp only [encodeBytesList, encodeBytesListAux, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl; exact h0.1; exact h1.1
      · simp only [encodeBytesList, encodeBytesListAux, encodeListWith_one, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, h0.2, h1.2]
      · simp only [encodeBytesList, encodeBytesListAux, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> first | exact h0.1 | exact h1.1 | decide
      · simp only [encodeBytesList, encodeBytesListAux, encodeListWith_one, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil, h0.2, h1.2]; rfl
  | [b0, b1] => by
      have := b0.toNat_lt; have := b1.toNat_lt
      have h0 := encodeB64Byte_spec url (b0.toNat / 4) (by omega)
      have h1 := encodeB64Byte_spec url ((b0.toNat % 4) * 16 + b1.toNat / 16) (by omega)
      have h2 := encodeB64Byte_spec url ((b1.toNat % 16) * 4) (by omega)
      cases pad <;> refine ⟨fun b hb => ?_, ?_⟩
      · simp only [encodeBytesList, encodeBytesListAux, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl; exact h0.1; exact h1.1; exact h2.1
      · simp only [encodeBytesList, encodeBytesListAux, encodeListWith_two, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, h0.2, h1.2, h2.2]
      · simp only [encodeBytesList, encodeBytesListAux, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> first | exact h0.1 | exact h1.1 | exact h2.1 | decide
      · simp only [encodeBytesList, encodeBytesListAux, encodeListWith_two, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil, h0.2, h1.2, h2.2]; rfl
  | b0 :: b1 :: b2 :: rest => by
      have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt
      have h0 := encodeB64Byte_spec url (b0.toNat / 4) (by omega)
      have h1 := encodeB64Byte_spec url ((b0.toNat % 4) * 16 + b1.toNat / 16) (by omega)
      have h2 := encodeB64Byte_spec url ((b1.toNat % 16) * 4 + b2.toNat / 64) (by omega)
      have h3 := encodeB64Byte_spec url (b2.toNat % 64) (by omega)
      have ih := encodeBytesList_spec url pad rest
      refine ⟨fun b hb => ?_, ?_⟩
      · change b ∈ encodeB64Byte url _ :: encodeB64Byte url _ :: encodeB64Byte url _ :: encodeB64Byte url _ :: encodeBytesList url pad rest at hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | rfl | rfl | rfl | hb <;> first | exact h0.1 | exact h1.1 | exact h2.1 | exact h3.1 | exact ih.1 b hb
      · change (encodeB64Byte url _ :: encodeB64Byte url _ :: encodeB64Byte url _ :: encodeB64Byte url _ :: encodeBytesList url pad rest).map _ = _
        simp only [encodeListWith_three, List.map_cons, h0.2, h1.2, h2.2, h3.2, ih.2]

def encode (bs : ByteArray) : String :=
  Str.ofAsciiBytes (encodeBytesList false true bs.data.toList) (encodeBytesList_spec false true bs.data.toList).1

theorem encode_eq_ofList (bs : ByteArray) : encode bs = String.ofList (encodeListWith encodeChar true bs.data.toList) := by
  rw [encode, Str.ofAsciiBytes_eq_ofList, (encodeBytesList_spec false true bs.data.toList).2]; rfl

def decode (s : String) : Except String ByteArray := (decodeList (Str.toChars s)).map fun xs => ByteArray.mk xs.toArray
theorem decode_encode (bs : ByteArray) : decode (encode bs) = .ok bs := by unfold decode; rw [encode_eq_ofList, Str.toChars_ofList, decodeList_encodeList]; cases bs; rfl

def encodeUrl (bs : ByteArray) : String :=
  Str.ofAsciiBytes (encodeBytesList true false bs.data.toList) (encodeBytesList_spec true false bs.data.toList).1

theorem encodeUrl_eq_ofList (bs : ByteArray) : encodeUrl bs = String.ofList (encodeListWith (fun n => toUrlChar (encodeChar n)) false bs.data.toList) := by
  rw [encodeUrl, Str.ofAsciiBytes_eq_ofList, (encodeBytesList_spec true false bs.data.toList).2]; rfl

def decodeUrlSlow (s : String) : Except String ByteArray :=
  let cs := Str.toChars s; let stripped := if cs.isEmpty then [] else (cs.reverse.dropWhile (· == '=')).reverse
  if stripped.length % 4 == 1 then .error "base64url: invalid length"
  else if stripped.any (fun c => c == '+' || c == '/' || c == '=') then .error "base64url: invalid character"
  else let m := stripped.map fromUrlChar; (decodeList (m ++ match m.length % 4 with | 2 => ['=', '='] | 3 => ['='] | _ => [])).map fun xs => ByteArray.mk xs.toArray
def decodeUrl (s : String) : Except String ByteArray := decodeUrlSlow s

private theorem encodeListWith_all (f : Nat → Char) (p : Char → Bool) (hf : ∀ {n}, n < 64 → p (f n) = true) : ∀ bs : List UInt8, (encodeListWith f false bs).all p = true
  | [] => rfl
  | [b0] => by have := b0.toNat_lt; simp only [encodeListWith_one, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]; rw [hf (by omega), hf (by omega)]; rfl
  | [b0, b1] => by have := b0.toNat_lt; have := b1.toNat_lt; simp only [encodeListWith_two, Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]; rw [hf (by omega), hf (by omega), hf (by omega)]; rfl
  | b0 :: b1 :: b2 :: rest => by have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; simp only [encodeListWith_three, List.all_cons, encodeListWith_all f p hf rest, Bool.and_true]; rw [hf (by omega), hf (by omega), hf (by omega), hf (by omega)]; rfl

theorem encodeUrl_safe (bs : ByteArray) : (encodeUrl bs).toList.all isUrlChar = true := by
  rw [encodeUrl_eq_ofList, String.toList_ofList]; exact encodeListWith_all (fun n => toUrlChar (encodeChar n)) isUrlChar (fun h => (char_spec _ h).2) bs.data.toList

abbrev encodedLength (n : Nat) : Nat := 4 * ((n + 2) / 3)
abbrev encodedUrlLength (n : Nat) : Nat := (4 * n + 2) / 3

private theorem encodeListWith_length (f : Nat → Char) (pad : Bool) :
    ∀ bs : List UInt8, (encodeListWith f pad bs).length = if pad then encodedLength bs.length else encodedUrlLength bs.length
  | [] => by cases pad <;> rfl
  | [_] => by cases pad <;> simp [encodeListWith_one, encodedLength, encodedUrlLength]
  | [_, _] => by cases pad <;> simp [encodeListWith_two, encodedLength, encodedUrlLength]
  | _ :: _ :: _ :: rest => by
      have ih := encodeListWith_length f pad rest
      cases pad <;> simp only [encodeListWith_three, List.length_cons, encodedLength, encodedUrlLength, ↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> omega

theorem encode_length (bs : ByteArray) : (encode bs).length = encodedLength bs.size := by rw [encode_eq_ofList, String.length_ofList, encodeListWith_length]; rfl
theorem encodeUrl_length (bs : ByteArray) : (encodeUrl bs).length = encodedUrlLength bs.size := by rw [encodeUrl_eq_ofList, String.length_ofList, encodeListWith_length]; rfl

/-! ## Direct `ByteArray` UTF-8 Fast Implementations (`@[csimp]`) -/

@[inline] def encodeByte (url : Bool) (n : UInt8) : UInt8 :=
  if n < 26 then (n.toUInt32 + 65).toUInt8 else if n < 52 then (n.toUInt32 + 71).toUInt8
  else if n < 62 then (n.toUInt32 - 4).toUInt8 else if n == 62 then (if url then 45 else 43) else (if url then 95 else 47)

@[inline] def decodeByte (url : Bool) (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then (b.toUInt32 - 65).toUInt8 else if 97 ≤ b && b ≤ 122 then (b.toUInt32 - 71).toUInt8
  else if 48 ≤ b && b ≤ 57 then (b.toUInt32 + 4).toUInt8
  else if url then (if b == 45 then 62 else if b == 95 then 63 else 255)
  else (if b == 43 then 62 else if b == 47 then 63 else 255)

@[specialize 1] def encodeBytesLoop (url : Bool) (bs : @& ByteArray) (i : Nat) (acc : ByteArray) : ByteArray :=
  if h3 : i + 2 < bs.size then
    let b0 := bs[i]'(by omega); let b1 := bs[i + 1]'(by omega); let b2 := bs[i + 2]
    encodeBytesLoop url bs (i + 3) ((((acc.push (encodeByte url (b0 >>> 2))).push (encodeByte url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)))).push (encodeByte url (((b1 &&& 15) <<< 2) ||| (b2 >>> 6)))).push (encodeByte url (b2 &&& 63)))
  else if h2 : i + 1 < bs.size then
    let b0 := bs[i]'(by omega); let b1 := bs[i + 1]
    let acc := ((acc.push (encodeByte url (b0 >>> 2))).push (encodeByte url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)))).push (encodeByte url ((b1 &&& 15) <<< 2))
    if url then acc else acc.push 61
  else if h1 : i < bs.size then
    let b0 := bs[i]; let acc := (acc.push (encodeByte url (b0 >>> 2))).push (encodeByte url ((b0 &&& 3) <<< 4))
    if url then acc else (acc.push 61).push 61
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
  have h : ∀ (u : Bool) (n : Fin 64), [encodeByte u (UInt8.ofNat n.1)] = String.utf8EncodeChar ((if u then fun m => toUrlChar (encodeChar m) else encodeChar) n.1) := by decide
  rw [show x = UInt8.ofNat k from u8_eq_of_toNat_eq (hx.trans (u8_ofNat_toNat_le_127 (by omega)).symm)]; exact h url ⟨k, hk⟩

private theorem encodeBytesLoop_data (url : Bool) (bs : ByteArray) (i : Nat) (acc : ByteArray) :
    (encodeBytesLoop url bs i acc).data.toList =
      acc.data.toList ++ (encodeListWith (if url then fun n => toUrlChar (encodeChar n) else encodeChar) (!url) (bs.data.toList.drop i)).flatMap String.utf8EncodeChar := by
  have hbsLen : bs.data.toList.length = bs.size := Array.length_toList
  induction hrem : bs.size - i using Nat.strongRecOn generalizing i acc with
  | ind _ ih =>
      unfold encodeBytesLoop; split
      · rename_i h3; let b0 := bs[i]'(by omega); let b1 := bs[i + 1]'(by omega); let b2 := bs[i + 2]; have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt
        have hdrop : bs.data.toList.drop i = b0 :: b1 :: b2 :: bs.data.toList.drop (i + 3) := by
          rw [List.drop_eq_getElem_cons (hbsLen ▸ (by omega)), List.drop_eq_getElem_cons (hbsLen ▸ (by omega)), List.drop_eq_getElem_cons (hbsLen ▸ h3)]; rfl
        rw [ih (bs.size - (i + 3)) (by omega) (i + 3) _ rfl, hdrop, encodeListWith_three]; simp only [ByteArray.push, Array.toList_push, List.flatMap_cons, List.append_assoc]
        rw [← encodeByte_utf8 url (b0 >>> 2) (by omega) (u8_shr_toNat b0 2 4), ← encodeByte_utf8 url (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)) (by omega) (u8_lor_enc1 b0 b1),
            ← encodeByte_utf8 url (((b1 &&& 15) <<< 2) ||| (b2 >>> 6)) (by omega) (u8_lor_enc2 b1 b2), ← encodeByte_utf8 url (b2 &&& 63) (by omega) (u8_and_mask_toNat b2 63 64 6)]
      · split
        · rename_i _ h2; let b0 := bs[i]'(by omega); let b1 := bs[i + 1]; have := b0.toNat_lt; have := b1.toNat_lt
          have hdrop : bs.data.toList.drop i = [b0, b1] := by rw [List.drop_eq_getElem_cons (hbsLen ▸ (by omega)), List.drop_eq_getElem_cons (hbsLen ▸ h2), List.drop_eq_nil_of_le (hbsLen ▸ (by omega))]; rfl
          have hshl2 : ((b1 &&& 15) <<< 2).toNat = (b1.toNat % 16) * 4 := by rw [u8_shl_toNat _ 2 64 4, u8_and_mask_toNat b1 15 16 4, Nat.mod_eq_of_lt (by omega)]
          rw [hdrop, encodeListWith_two]; cases url <;> (simp only [ByteArray.push, Array.toList_push, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]; rw [encodeByte_utf8 _ (b0 >>> 2) (by omega) (u8_shr_toNat b0 2 4), encodeByte_utf8 _ (((b0 &&& 3) <<< 4) ||| (b1 >>> 4)) (by omega) (u8_lor_enc1 b0 b1), encodeByte_utf8 _ ((b1 &&& 15) <<< 2) (by omega) hshl2]; rfl)
        · split
          · rename_i _ _ h1; let b0 := bs[i]; have := b0.toNat_lt
            have hdrop : bs.data.toList.drop i = [b0] := by rw [List.drop_eq_getElem_cons (hbsLen ▸ h1), List.drop_eq_nil_of_le (hbsLen ▸ (by omega))]; rfl
            have hshl4 : ((b0 &&& 3) <<< 4).toNat = (b0.toNat % 4) * 16 := by rw [u8_shl_toNat _ 4 16 16, u8_and_mask_toNat b0 3 4 2, Nat.mod_eq_of_lt (by omega)]
            rw [hdrop, encodeListWith_one]; cases url <;> (simp only [ByteArray.push, Array.toList_push, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]; rw [encodeByte_utf8 _ (b0 >>> 2) (by omega) (u8_shr_toNat b0 2 4), encodeByte_utf8 _ ((b0 &&& 3) <<< 4) (by omega) hshl4]; rfl)
          · rw [List.drop_eq_nil_of_le (hbsLen ▸ (by omega)), encodeListWith_nil, List.flatMap_nil, List.append_nil]

private theorem encodeBytes_eq_toByteArray (url : Bool) (bs : ByteArray) (cap : Nat) :
    encodeBytesLoop url bs 0 (ByteArray.emptyWithCapacity cap) =
      (String.ofList (encodeListWith (if url then fun n => toUrlChar (encodeChar n) else encodeChar) (!url) bs.data.toList)).toByteArray := by
  apply ByteArray.ext; apply Array.ext'
  rw [encodeBytesLoop_data, show (ByteArray.emptyWithCapacity cap).data.toList = [] from rfl, List.nil_append, List.drop_zero,
      String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray]

def encodeFast (bs : ByteArray) : String :=
  String.fromUTF8 (encodeBytesLoop false bs 0 (ByteArray.emptyWithCapacity (encodedLength bs.size))) (by rw [encodeBytes_eq_toByteArray]; exact (String.ofList _).isValidUTF8)
@[csimp] theorem encode_eq_fast : @encode = @encodeFast := by funext bs; rw [encode_eq_ofList]; apply String.toByteArray_inj.1; exact (encodeBytes_eq_toByteArray false bs (encodedLength bs.size)).symm
@[cbv_eval] theorem encodeFast_eq (bs : ByteArray) : encodeFast bs = encode bs := (congrFun encode_eq_fast bs).symm

def encodeUrlFast (bs : ByteArray) : String :=
  String.fromUTF8 (encodeBytesLoop true bs 0 (ByteArray.emptyWithCapacity (encodedUrlLength bs.size))) (by rw [encodeBytes_eq_toByteArray]; exact (String.ofList _).isValidUTF8)
@[csimp] theorem encodeUrl_eq_fast : @encodeUrl = @encodeUrlFast := by funext bs; rw [encodeUrl_eq_ofList]; apply String.toByteArray_inj.1; exact (encodeBytes_eq_toByteArray true bs (encodedUrlLength bs.size)).symm
@[cbv_eval] theorem encodeUrlFast_eq (bs : ByteArray) : encodeUrlFast bs = encodeUrl bs := (congrFun encodeUrl_eq_fast bs).symm

def stripTrailingEqFrom (s : @& String) (lo : Nat) : (n : Nat) → lo ≤ n → n ≤ s.utf8ByteSize → { k : Nat // lo ≤ k ∧ k ≤ s.utf8ByteSize }
  | 0, hlo, hn => ⟨0, hlo, hn⟩
  | m + 1, hlo, hn =>
      if h : lo < m + 1 then
        if strByteAt s m (by omega) == 61 then stripTrailingEqFrom s lo m (by omega) (by omega) else ⟨m + 1, hlo, hn⟩
      else ⟨m + 1, hlo, hn⟩

@[specialize 1] def decodeBytesLoop (url : Bool) (s : @& String) (i len : Nat) (hlen : len ≤ s.utf8ByteSize) (out : ByteArray) : Option ByteArray :=
  if h4 : i + 4 ≤ len then
    let b0 := strByteAt s i (by omega); let b1 := strByteAt s (i + 1) (by omega); let b2 := strByteAt s (i + 2) (by omega); let b3 := strByteAt s (i + 3) (by omega)
    let v0 := decodeByte url b0; let v1 := decodeByte url b1
    if v0 < 64 && v1 < 64 then
      let o0 := (v0 <<< 2) ||| (v1 >>> 4)
      if !url && i + 4 == len && b2 == 61 && b3 == 61 then if (v1 &&& 15) == 0 then some (out.push o0) else none
      else let v2 := decodeByte url b2
        if v2 < 64 then
          let o1 := (v1 <<< 4) ||| (v2 >>> 2)
          if !url && i + 4 == len && b3 == 61 then if (v2 &&& 3) == 0 then some ((out.push o0).push o1) else none
          else let v3 := decodeByte url b3; if v3 < 64 then decodeBytesLoop url s (i + 4) len hlen (((out.push o0).push o1).push ((v2 <<< 6) ||| v3)) else none
        else none
    else none
  else if i == len then some out
  else if h2 : url && i + 2 == len then
    let v0 := decodeByte true (strByteAt s i (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h2).2; omega))
    let v1 := decodeByte true (strByteAt s (i + 1) (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h2).2; omega))
    if v0 < 64 && v1 < 64 && (v1 &&& 15) == 0 then some (out.push ((v0 <<< 2) ||| (v1 >>> 4))) else none
  else if h3 : url && i + 3 == len then
    let v0 := decodeByte true (strByteAt s i (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h3).2; omega))
    let v1 := decodeByte true (strByteAt s (i + 1) (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h3).2; omega))
    let v2 := decodeByte true (strByteAt s (i + 2) (by have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h3).2; omega))
    if v0 < 64 && v1 < 64 && v2 < 64 && (v2 &&& 3) == 0 then some ((out.push ((v0 <<< 2) ||| (v1 >>> 4))).push ((v1 <<< 4) ||| (v2 >>> 2))) else none
  else none
termination_by len - i
decreasing_by omega

@[inline] def decodeUrlRangeCore (s : @& String) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ s.utf8ByteSize) : Option ByteArray :=
  let ⟨len, _, hlen⟩ := if h1 : lo < hi then if strByteAt s (hi - 1) (by omega) == 61 then stripTrailingEqFrom s lo (hi - 1) (by omega) (by omega) else ⟨hi, hlo, hhi⟩ else ⟨hi, hlo, hhi⟩
  let span := len - lo
  if span &&& 3 == 1 then none else decodeBytesLoop true s lo len hlen (ByteArray.emptyWithCapacity ((span * 3) >>> 2))

/-- Direct zero-slice base64url decoder over `s[lo..hi)` (unpadded or `=`-padded). -/
@[inline] def decodeUrlRange (s : @& String) (lo hi : Nat) : Option ByteArray :=
  let hiCap := min hi s.utf8ByteSize
  if hle : lo ≤ hiCap then decodeUrlRangeCore s lo hiCap hle (Nat.min_le_right _ _) else none

def decodeFast (s : String) : Except String ByteArray :=
  let n := s.utf8ByteSize
  if n &&& 3 == 0 then
    match decodeBytesLoop false s 0 n (Nat.le_refl _) (ByteArray.emptyWithCapacity ((n >>> 2) * 3)) with
    | some out => .ok out | none => (decodeList (Str.toChars s)).map fun xs => ByteArray.mk xs.toArray
  else (decodeList (Str.toChars s)).map fun xs => ByteArray.mk xs.toArray

def decodeUrlFast (s : String) : Except String ByteArray :=
  match decodeUrlRangeCore s 0 s.utf8ByteSize (Nat.zero_le _) (Nat.le_refl _) with | some out => .ok out | none => decodeUrlSlow s

abbrev b64Char (url : Bool) (b : UInt8) : Char := if url then fromUrlChar (Char.ofNat b.toNat) else Char.ofNat b.toNat
abbrev b64Pad (url : Bool) (n : Nat) : List Char := if url then match n % 4 with | 2 => ['=', '='] | 3 => ['='] | _ => [] else []
abbrev ByteOk (url : Bool) (b : UInt8) : Prop :=
  b.toNat ≤ 127 ∧ (url = true → let c := Char.ofNat b.toNat; (c == '+' || c == '/' || c == '=') = false)
private theorem push_data (out : ByteArray) (b : UInt8) : (out.push b).data.toList = out.data.toList ++ [b] := Array.toList_push ..

private theorem decodeByte_spec (url : Bool) (b : UInt8) (h : decodeByte url b < 64) :
    ByteOk url b ∧ (b64Char url b == '=') = false ∧ decodeChar (b64Char url b) = some (decodeByte url b).toNat := by
  by_cases hle : b.toNat ≤ 127
  · revert h; revert url; exact u8_forall_le127 (P := fun x => ∀ u, decodeByte u x < 64 → ByteOk u x ∧ (b64Char u x == '=') = false ∧ decodeChar (b64Char u x) = some (decodeByte u x).toNat) (by decide) b hle
  · have h255 : decodeByte url b = 255 := by
      have hne {t : UInt8} (ht : t.toNat ≤ 127) : (b == t) = false := beq_eq_false_iff_ne.2 fun e => by subst e; omega
      unfold decodeByte; simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
      rw [ite_eq_right (fun h => by have : b.toNat ≤ 90 := h.2; omega), ite_eq_right (fun h => by have : b.toNat ≤ 122 := h.2; omega), ite_eq_right (fun h => by have : b.toNat ≤ 57 := h.2; omega)]
      cases url <;> simp only [↓reduceIte, Bool.false_eq_true, hne (t := 45) (by decide), hne (t := 95) (by decide), hne (t := 43) (by decide), hne (t := 47) (by decide)]
    exact absurd (h255 ▸ h) (by decide)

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
  rw [u8_dec_b0 v0 v1 hv0 hv1]; simp only [decodeList_cons4, decodeList_nil, List.isEmpty_nil, decodeQuad, decChar_of_decodeChar h0, decChar_of_decodeChar h1, Except.bind, Except.map, hm, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.append_nil]

private theorem decodeList_quad3 {c0 c1 c2 : Char} {v0 v1 v2 : UInt8} (hv0 : v0 < 64) (hv1 : v1 < 64) (hv2 : v2 < 64)
    (h0 : decodeChar c0 = some v0.toNat) (h1 : decodeChar c1 = some v1.toNat) (h2 : decodeChar c2 = some v2.toNat) (hne2 : (c2 == '=') = false) (hmod : (v2 &&& 3 == 0) = true) :
    decodeList [c0, c1, c2, '='] = .ok [(v0 <<< 2) ||| (v1 >>> 4), (v1 <<< 4) ||| (v2 >>> 2)] := by
  have hm : v2.toNat % 4 = 0 := by have := congrArg UInt8.toNat (beq_iff_eq.1 hmod); rw [u8_and_mask_toNat v2 3 4 2] at this; exact this
  rw [u8_dec_b0 v0 v1 hv0 hv1, u8_dec_b1 v1 v2 hv2]
  simp only [decodeList_cons4, decodeList_nil, List.isEmpty_nil, decodeQuad, decChar_of_decodeChar h0, decChar_of_decodeChar h1, decChar_of_decodeChar h2, hne2, hm, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Except.bind, Except.map, List.append_nil]

private theorem decodeList_quad4 {c0 c1 c2 c3 : Char} {rest : List Char} {v0 v1 v2 v3 : UInt8} {tail : List UInt8}
    (hv0 : v0 < 64) (hv1 : v1 < 64) (hv2 : v2 < 64) (hv3 : v3 < 64)
    (h0 : decodeChar c0 = some v0.toNat) (h1 : decodeChar c1 = some v1.toNat) (h2 : decodeChar c2 = some v2.toNat) (h3 : decodeChar c3 = some v3.toNat)
    (hne2 : (c2 == '=') = false) (hne3 : (c3 == '=') = false) (hrest : decodeList rest = .ok tail) :
    decodeList (c0 :: c1 :: c2 :: c3 :: rest) = .ok ([(v0 <<< 2) ||| (v1 >>> 4), (v1 <<< 4) ||| (v2 >>> 2), (v2 <<< 6) ||| v3] ++ tail) := by
  rw [u8_dec_b0 v0 v1 hv0 hv1, u8_dec_b1 v1 v2 hv2, u8_dec_b2 v2 v3 hv3]
  simp only [decodeList_cons4, decodeQuad, decChar_of_decodeChar h0, decChar_of_decodeChar h1, decChar_of_decodeChar h2, decChar_of_decodeChar h3, hne2, hne3, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Except.bind, Except.map, hrest]

private theorem drop_take_byte (s : String) {i len : Nat} (hi : i < len) (hlen : len ≤ s.utf8ByteSize) :
    (s.toByteArray.data.toList.take len).drop i = strByteAt s i (by omega) :: (s.toByteArray.data.toList.take len).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [List.length_take_of_le (string_bytes_len s ▸ hlen)]; omega), List.getElem_take]; rfl

private theorem decodeBytesLoop_sound (url : Bool) (s : String) (len : Nat) (hlen : len ≤ s.utf8ByteSize) (i : Nat) (out res : ByteArray) (hi : i ≤ len)
    (h : decodeBytesLoop url s i len hlen out = some res) :
    (∀ j, i ≤ j → (hj : j < len) → ByteOk url (strByteAt s j (Nat.lt_of_lt_of_le hj hlen))) ∧ (len - i) % 4 ≠ 1 ∧
    let seg := ((s.toByteArray.data.toList.take len).drop i).map (b64Char url)
    ∃ tail, decodeList (seg ++ b64Pad url seg.length) = .ok tail ∧ res.data.toList = out.data.toList ++ tail := by
  have htakeLen : (s.toByteArray.data.toList.take len).length = len := List.length_take_of_le (string_bytes_len s ▸ hlen)
  induction hrem : len - i using Nat.strongRecOn generalizing i out with | ind _ ih =>
    unfold decodeBytesLoop at h; split at h
    · rename_i h4; dsimp only at h
      have hdrop : (s.toByteArray.data.toList.take len).drop i = strByteAt s i (by omega) :: strByteAt s (i + 1) (by omega) :: strByteAt s (i + 2) (by omega) :: strByteAt s (i + 3) (by omega) :: (s.toByteArray.data.toList.take len).drop (i + 4) := by repeat rw [drop_take_byte s (by omega) hlen]
      split at h; rotate_left; · cases h
      rename_i hv01; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv01; have hs0 := decodeByte_spec url _ hv01.1; have hs1 := decodeByte_spec url _ hv01.2
      split at h
      · rename_i hpad2; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpad2; obtain ⟨⟨⟨rfl, hend⟩, hb2⟩, hb3⟩ := hpad2
        split at h; rotate_left; · cases h
        rename_i hmod; cases h
        exact ⟨fun j _ _ => by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl | rfl | rfl; exact hs0.1; exact hs1.1; exact ⟨by rw [hb2]; decide, nofun⟩; exact ⟨by rw [hb3]; decide, nofun⟩,
          by omega, _, by rw [hdrop, List.drop_eq_nil_of_le (by omega)]; simpa only [List.map_cons, List.map_nil, b64Pad, Bool.false_eq_true, ↓reduceIte, List.append_nil, b64Char, hb2, hb3, show Char.ofNat (UInt8.toNat 61) = '=' from rfl] using decodeList_quad2 hv01.1 hv01.2 hs0.2.2 hs1.2.2 hmod, push_data ..⟩
      · split at h; rotate_left; · cases h
        rename_i hv2; have hs2 := decodeByte_spec url _ hv2; split at h
        · rename_i hpad1; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpad1; obtain ⟨⟨rfl, hend⟩, hb3⟩ := hpad1
          split at h; rotate_left; · cases h
          rename_i hmod; cases h
          exact ⟨fun j _ _ => by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl | rfl | rfl; exact hs0.1; exact hs1.1; exact hs2.1; exact ⟨by rw [hb3]; decide, nofun⟩,
            by omega, _, by rw [hdrop, List.drop_eq_nil_of_le (by omega)]; simpa only [List.map_cons, List.map_nil, b64Pad, Bool.false_eq_true, ↓reduceIte, List.append_nil, b64Char, hb3, show Char.ofNat (UInt8.toNat 61) = '=' from rfl] using decodeList_quad3 hv01.1 hv01.2 hv2 hs0.2.2 hs1.2.2 hs2.2.2 hs2.2.1 hmod, by rw [push_data, push_data, List.append_assoc]; rfl⟩
        · split at h; rotate_left; · cases h
          rename_i hv3; have hs3 := decodeByte_spec url _ hv3
          have ⟨hallR, hmodR, tailR, hdecR, hresR⟩ := ih (len - (i + 4)) (by omega) (i + 4) _ (by omega) h rfl
          have hpadEq : b64Pad url (((strByteAt s i (by omega) :: strByteAt s (i + 1) (by omega) :: strByteAt s (i + 2) (by omega) :: strByteAt s (i + 3) (by omega) :: (s.toByteArray.data.toList.take len).drop (i + 4)).map (b64Char url)).length) = b64Pad url ((((s.toByteArray.data.toList.take len).drop (i + 4)).map (b64Char url)).length) := by
            simp only [b64Pad, List.length_map, List.length_cons, show ∀ k, (k + 1 + 1 + 1 + 1) % 4 = k % 4 by intro k; omega]
          exact ⟨fun j hj1 hj2 => if hge : i + 4 ≤ j then hallR j hge hj2 else by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl | rfl | rfl <;> first | exact hs0.1 | exact hs1.1 | exact hs2.1 | exact hs3.1,
            by omega, _, by rw [hdrop, hpadEq]; simpa only [List.map_cons, List.cons_append] using decodeList_quad4 hv01.1 hv01.2 hv2 hv3 hs0.2.2 hs1.2.2 hs2.2.2 hs3.2.2 hs2.2.1 hs3.2.1 hdecR, by simp only [hresR, push_data, List.append_assoc, List.cons_append, List.nil_append]⟩
    · split at h
      · rename_i _ h0; cases h; obtain rfl := beq_iff_eq.1 h0; exact ⟨fun _ _ _ => by omega, by omega, [], by rw [List.drop_eq_nil_of_le (by omega)]; cases url <;> rfl, (List.append_nil _).symm⟩
      · split at h
        · rename_i _ _ h2; dsimp only at h; rcases Bool.and_eq_true_iff.1 h2 with ⟨rfl, h2'⟩; have := beq_iff_eq.1 h2'; split at h; rotate_left; · cases h
          rename_i hok; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; have hs0 := decodeByte_spec true _ hok.1.1; have hs1 := decodeByte_spec true _ hok.1.2
          have hdrop : (s.toByteArray.data.toList.take len).drop i = [strByteAt s i (by omega), strByteAt s (i + 1) (by omega)] := by rw [drop_take_byte s (by omega) hlen, drop_take_byte s (by omega) hlen, List.drop_eq_nil_of_le (by omega)]
          exact ⟨fun j _ _ => by rcases (show j = i ∨ j = i + 1 by omega) with rfl | rfl; exact hs0.1; exact hs1.1, by omega, _, by rw [hdrop]; simpa only [List.map_cons, List.map_nil, b64Pad, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod, List.cons_append, List.nil_append] using decodeList_quad2 hok.1.1 hok.1.2 hs0.2.2 hs1.2.2 hok.2, push_data ..⟩
        · split at h; rotate_left; · cases h
          rename_i _ _ _ h3; dsimp only at h; rcases Bool.and_eq_true_iff.1 h3 with ⟨rfl, h3'⟩; have := beq_iff_eq.1 h3'; split at h; rotate_left; · cases h
          rename_i hok; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; have hs0 := decodeByte_spec true _ hok.1.1.1; have hs1 := decodeByte_spec true _ hok.1.1.2; have hs2 := decodeByte_spec true _ hok.1.2
          have hdrop : (s.toByteArray.data.toList.take len).drop i = [strByteAt s i (by omega), strByteAt s (i + 1) (by omega), strByteAt s (i + 2) (by omega)] := by rw [drop_take_byte s (by omega) hlen, drop_take_byte s (by omega) hlen, drop_take_byte s (by omega) hlen, List.drop_eq_nil_of_le (by omega)]
          exact ⟨fun j _ _ => by rcases (show j = i ∨ j = i + 1 ∨ j = i + 2 by omega) with rfl | rfl | rfl <;> first | exact hs0.1 | exact hs1.1 | exact hs2.1, by omega, _, by rw [hdrop]; simpa only [List.map_cons, List.map_nil, b64Pad, ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod, List.cons_append, List.nil_append] using decodeList_quad3 hok.1.1.1 hok.1.1.2 hok.1.2 hs0.2.2 hs1.2.2 hs2.2.2 hs2.2.1 hok.2, by rw [push_data, push_data, List.append_assoc]; rfl⟩

private theorem byteArray_of_empty_res {cap : Nat} {out : ByteArray} {tail : List UInt8} (hres : out.data.toList = (ByteArray.emptyWithCapacity cap).data.toList ++ tail) : ByteArray.mk tail.toArray = out := by
  apply ByteArray.ext; apply Array.ext'; rw [List.toList_toArray, hres, show (ByteArray.emptyWithCapacity cap).data.toList = [] from rfl, List.nil_append]

@[csimp] theorem decode_eq_fast : @decode = @decodeFast := by
  funext s; unfold decodeFast; dsimp only; split; rotate_left; · rfl
  cases h : decodeBytesLoop false s 0 s.utf8ByteSize (Nat.le_refl _) (ByteArray.emptyWithCapacity ((s.utf8ByteSize >>> 2) * 3)) with | none => rfl | some out =>
    have ⟨hall, _, tail, hdec, hres⟩ := decodeBytesLoop_sound false s s.utf8ByteSize (Nat.le_refl _) 0 _ out (Nat.zero_le _) h
    have ht : s.toByteArray.data.toList.take s.utf8ByteSize = s.toByteArray.data.toList := List.take_of_length_le (string_bytes_len s ▸ Nat.le_refl _)
    simp only [ht, List.drop_zero, b64Pad, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hdec
    unfold decode; rw [Str.toChars_eq_toList, utf8_ascii_toList_of_bytes fun j hj => (hall j (Nat.zero_le _) hj).1, show (fun b : UInt8 => Char.ofNat b.toNat) = b64Char false from rfl, hdec]; exact congrArg Except.ok (byteArray_of_empty_res hres)
@[cbv_eval] theorem decodeFast_eq (s : String) : decodeFast s = decode s := (congrFun decode_eq_fast s).symm

private theorem stripTrailingEqFrom_spec (s : String) (lo n : Nat) (hlo : lo ≤ n) (hn : n ≤ s.utf8ByteSize) :
    let r := stripTrailingEqFrom s lo n hlo hn; r.val ≤ n ∧ ∀ j, r.val ≤ j → (hj : j < n) → strByteAt s j (Nat.lt_of_lt_of_le hj hn) = 61 := by
  induction n with | zero => exact ⟨Nat.le_refl _, fun _ _ _ => by omega⟩ | succ m ih =>
    unfold stripTrailingEqFrom; by_cases hlt : lo < m + 1
    · rw [dite_eq_left hlt]; split
      · rename_i heq; have h := ih (by omega) (by omega); exact ⟨by omega, fun j h1 h2 => if hjm : j < m then h.2 j h1 hjm else by simp only [show j = m by omega]; exact beq_iff_eq.1 heq⟩
      · dsimp only; exact ⟨Nat.le_refl _, fun _ _ _ => by omega⟩
    · rw [dite_eq_right hlt]; dsimp only; exact ⟨Nat.le_refl _, fun _ _ _ => by omega⟩

private theorem dropWhile_eq_trail (pre suf : List Char) (hsuf : ∀ c ∈ suf, c = '=') (hpre : ∀ c ∈ pre, c ≠ '=') :
    ((pre ++ suf).reverse.dropWhile (· == '=')).reverse = pre := by
  let rec hdw : ∀ xs : List Char, (∀ c ∈ xs, c = '=') → ∀ ys, (xs ++ ys).dropWhile (· == '=') = ys.dropWhile (· == '=')
    | [], _, _ => rfl | c :: xs, h, ys => by rw [List.cons_append, List.dropWhile_cons, h c (.head _)]; simp only [beq_self_eq_true, ↓reduceIte]; exact hdw xs (fun x hx => h x (.tail _ hx)) ys
  rw [List.reverse_append, hdw suf.reverse (fun c hc => hsuf c (List.mem_reverse.1 hc))]
  cases hpr : pre.reverse with | nil => rw [List.dropWhile_nil]; exact (List.reverse_eq_nil_iff.1 hpr).symm | cons c _ =>
    rw [List.dropWhile_cons, beq_false_of_ne (hpre c (List.mem_reverse.1 (hpr ▸ .head _)))]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hpr, List.reverse_reverse]

private theorem decodeUrl_of_strip (s : String) (len : Nat) (hlen : len ≤ s.utf8ByteSize) (out : ByteArray)
    (hsuf : ∀ j, len ≤ j → (hj : j < s.utf8ByteSize) → strByteAt s j hj = 61)
    (hd : decodeBytesLoop true s 0 len hlen (ByteArray.emptyWithCapacity ((len * 3) >>> 2)) = some out) : decodeUrlSlow s = .ok out := by
  have ⟨hall, hmod, tail, hdec, hres⟩ := decodeBytesLoop_sound true s len hlen 0 _ out (Nat.zero_le _) hd
  have htl := utf8_ascii_toList_of_bytes fun j hj => if hjl : j < len then (hall j (Nat.zero_le _) hjl).1 else by rw [hsuf j (by omega) hj]; decide
  have htakeLen : (s.toByteArray.data.toList.take len).length = len := List.length_take_of_le (string_bytes_len s ▸ hlen)
  let pre := (s.toByteArray.data.toList.take len).map fun b => Char.ofNat b.toNat; let suf := (s.toByteArray.data.toList.drop len).map fun b => Char.ofNat b.toNat
  have hsplit : s.toList = pre ++ suf := by rw [htl, ← List.map_append, List.take_append_drop]
  have hsufEq : ∀ c ∈ suf, c = '=' := fun _ hc => by
    rcases List.mem_map.1 hc with ⟨_, hb, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
    have hlt : len + j < s.utf8ByteSize := by rw [List.length_drop, string_bytes_len] at hj; omega
    rw [List.getElem_drop]; change Char.ofNat (strByteAt s (len + j) hlt).toNat = '='; rw [hsuf (len + j) (by omega) hlt]; rfl
  have hpreOk : ∀ c ∈ pre, (c == '+' || c == '/' || c == '=') = false := fun _ hc => by
    rcases List.mem_map.1 hc with ⟨_, hb, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb; rw [List.getElem_take]; exact (hall j (Nat.zero_le _) (htakeLen ▸ hj)).2 rfl
  have hstripped : (if s.toList.isEmpty then [] else (s.toList.reverse.dropWhile (· == '=')).reverse) = pre := by
    cases hsl : s.toList with
    | nil => rw [hsl] at hsplit; exact (List.append_eq_nil_iff.1 hsplit.symm).1.symm
    | cons _ _ => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; rw [← hsl, hsplit]; exact dropWhile_eq_trail pre suf hsufEq fun c hc heq => by have := hpreOk c hc; rw [heq] at this; cases this
  unfold decodeUrlSlow; dsimp only; rw [Str.toChars_eq_toList, hstripped, show pre.length = len by rw [List.length_map, htakeLen], beq_false_of_ne (by omega : len % 4 ≠ 1), List.any_eq_false.2 fun c hc => Bool.eq_false_iff.1 (hpreOk c hc)]
  simp only [Bool.false_eq_true, ↓reduceIte]; simp only [b64Pad, ↓reduceIte, List.drop_zero] at hdec
  rw [show pre.map fromUrlChar = (s.toByteArray.data.toList.take len).map (b64Char true) by rw [List.map_map]; rfl, hdec]; exact congrArg Except.ok (byteArray_of_empty_res hres)

@[csimp] theorem decodeUrl_eq_fast : @decodeUrl = @decodeUrlFast := by
  funext s; unfold decodeUrl decodeUrlFast; cases h : decodeUrlRangeCore s 0 s.utf8ByteSize (Nat.zero_le _) (Nat.le_refl _) with | none => rfl | some out =>
    unfold decodeUrlRangeCore at h; dsimp only at h
    have hfull (hd : (if s.utf8ByteSize &&& 3 == 1 then none else decodeBytesLoop true s 0 s.utf8ByteSize (Nat.le_refl _) (ByteArray.emptyWithCapacity ((s.utf8ByteSize * 3) >>> 2))) = some out) : decodeUrlSlow s = .ok out := by
      split at hd; · cases hd
      exact decodeUrl_of_strip s s.utf8ByteSize (Nat.le_refl _) out (fun _ _ _ => by omega) hd
    by_cases h1 : 0 < s.utf8ByteSize; rotate_left; · rw [dite_eq_right h1] at h; simpa only [Nat.sub_zero] using hfull h
    rw [dite_eq_left h1] at h; by_cases heq : (strByteAt s (s.utf8ByteSize - 1) (by omega) == 61) = true; rotate_left; · rw [ite_eq_right heq] at h; simpa only [Nat.sub_zero] using hfull h
    rw [ite_eq_left heq] at h; have hst := stripTrailingEqFrom_spec s 0 (s.utf8ByteSize - 1) (Nat.zero_le _) (by omega)
    match hs : stripTrailingEqFrom s 0 (s.utf8ByteSize - 1) (Nat.zero_le _) (by omega) with
    | ⟨len, _, hlen⟩ =>
        rw [hs] at hst h; simp only [Nat.sub_zero] at h; split at h; · cases h
        exact decodeUrl_of_strip s len hlen out (fun j hj1 hj2 => if hjm : j < s.utf8ByteSize - 1 then hst.2 j hj1 hjm else by simp only [show j = s.utf8ByteSize - 1 by omega]; exact beq_iff_eq.1 heq) h
@[cbv_eval] theorem decodeUrlFast_eq (s : String) : decodeUrlFast s = decodeUrl s := (congrFun decodeUrl_eq_fast s).symm

def encodeString (s : String) : String := encode s.toUTF8
def decode? (s : String) : Option ByteArray := (decode s).toOption
def decodeUrl? (s : String) : Option ByteArray := (decodeUrl s).toOption
def decodeString (s : String) : Except String String := (decode s).bind fun bs => (Qed.Str.fromUtf8? bs).elim (.error "base64: invalid UTF-8") .ok
def decodeString? (s : String) : Option String := (decodeString s).toOption

end Qed.Base64

end
