module
prelude
public import Qed.Prelude
import Init.Data.BitVec.Lemmas
import Init.Data.String.Lemmas
import Init.Data.UInt.Lemmas
import Init.Data.UInt.Bitwise
import Init.Data.Char.Lemmas
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.String.Modify

@[expose] public section

namespace Qed.Str

/-- Single-step structural UTF-8 byte decoder (avoids multi-step `List.brecOn` nested `List.below`
    motives, which blow up exponentially in `Lean.Meta.whnf` / `by decide` on `String.ofList s.toList`). -/
def decodeUtf8BytesAux (rem acc : Nat) : List UInt8 → List Char
  | [] => []
  | b :: rest =>
      let n := b.toNat
      match rem with
      | 0 =>
          if n < 0x80 then Char.ofNat n :: decodeUtf8BytesAux 0 0 rest
          else if n < 0xE0 then decodeUtf8BytesAux 1 (n - 0xC0) rest
          else if n < 0xF0 then decodeUtf8BytesAux 2 (n - 0xE0) rest
          else decodeUtf8BytesAux 3 (n - 0xF0) rest
      | 1 => Char.ofNat (acc * 64 + (n - 0x80)) :: decodeUtf8BytesAux 0 0 rest
      | r + 2 => decodeUtf8BytesAux (r + 1) (acc * 64 + (n - 0x80)) rest

def decodeUtf8Bytes (bs : List UInt8) : List Char := decodeUtf8BytesAux 0 0 bs

def countUtf8Chars : List UInt8 → Nat
  | [] => 0
  | b :: rest =>
      let n := b.toNat
      (if n < 0x80 || n ≥ 0xC0 then 1 else 0) + countUtf8Chars rest

/-- Kernel-fast UTF-8 decoding of `s` into `List Char`.
    Avoids `String.toList` (`ByteArray.utf8Decode?.go`), which blows up super-quadratically under
    kernel reduction. Logically equal to `s.toList` (`toChars_eq_toList`) and `@[csimp]`'d to
    `String.toListImpl` for native/JS runtime speed. -/
def toChars (s : String) : List Char := decodeUtf8Bytes s.toByteArray.data.toList

/-- Kernel-fast character count of `s` (logically equal to `s.length`, `@[csimp]`'d to `String.length`). -/
def charLen (s : String) : Nat := countUtf8Chars s.toByteArray.data.toList

theorem isValidUTF8_ofList_bytes (cs : List Char) :
    (ByteArray.mk (cs.flatMap String.utf8EncodeChar).toArray).IsValidUTF8 := by
  have h : ByteArray.mk (cs.flatMap String.utf8EncodeChar).toArray = (String.ofList cs).toByteArray := by
    apply ByteArray.ext; apply Array.ext'
    rw [String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray]
  exact h ▸ (String.ofList cs).isValidUTF8

/-- Kernel-fast O(n) string construction from `List Char` (avoids `String.ofList`'s
    `O(n^2)` `List.toByteArray.loop`), `@[csimp]`'d to `String.ofList` at runtime. -/
def ofListFast (cs : List Char) : String :=
  String.ofByteArray ⟨(cs.flatMap String.utf8EncodeChar).toArray⟩ (isValidUTF8_ofList_bytes cs)

theorem ofListFast_eq (cs : List Char) : ofListFast cs = String.ofList cs := by
  apply String.toByteArray_inj.1; apply ByteArray.ext; apply Array.ext'
  rw [ofListFast, String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray]

@[csimp] theorem ofListFast_eq_ofList : @ofListFast = @String.ofList := funext ofListFast_eq

private theorem flatMap_utf8_ascii_bytes : ∀ (bs : List UInt8), (∀ b ∈ bs, b.toNat ≤ 127) →
    (bs.map fun b => Char.ofNat b.toNat).flatMap String.utf8EncodeChar = bs
  | [], _ => rfl
  | b :: rest, h => by
      have hb := h b (.head _)
      have hv : Nat.isValidChar b.toNat := Or.inl (by omega)
      have hcn : (Char.ofNat b.toNat).val.toNat = b.toNat := by simp only [Char.ofNat, hv, ↓reduceDIte, Char.ofNatAux]; rfl
      have henc : String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
        unfold String.utf8EncodeChar; simp only [hcn, hb, ↓reduceIte, UInt8.ofNat_toNat]
      rw [List.map_cons, List.flatMap_cons, henc, List.singleton_append,
        flatMap_utf8_ascii_bytes rest (fun x hx => h x (.tail _ hx))]

theorem isValidUTF8_ascii_bytes (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat ≤ 127) :
    (ByteArray.mk bs.toArray).IsValidUTF8 :=
  flatMap_utf8_ascii_bytes bs h ▸ isValidUTF8_ofList_bytes (bs.map fun b => Char.ofNat b.toNat)

/-- Kernel-fast O(n) string construction from validated ASCII bytes (avoids `List Char`
    and `utf8EncodeChar` altogether in kernel reduction). -/
def ofAsciiBytes (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat ≤ 127) : String :=
  String.ofByteArray ⟨bs.toArray⟩ (isValidUTF8_ascii_bytes bs h)

theorem ofAsciiBytes_eq_ofList (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat ≤ 127) :
    ofAsciiBytes bs h = String.ofList (bs.map fun b => Char.ofNat b.toNat) := by
  apply String.toByteArray_inj.1; apply ByteArray.ext; apply Array.ext'
  rw [ofAsciiBytes, String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray,
    List.toList_toArray, List.toList_toArray, flatMap_utf8_ascii_bytes bs h]

/-- Kernel-fast UTF-8 validation and zero-copy decoding over `b.data.toList`,
    `@[csimp]`'d to `String.fromUTF8?`. -/
def fromUtf8? (b : ByteArray) : Option String :=
  let bs := b.data.toList
  let cs := decodeUtf8Bytes bs
  if h : (cs.flatMap String.utf8EncodeChar == bs) = true then
    some (String.ofByteArray b (by
      have h1 : (String.ofList cs).toByteArray = b :=
        ByteArray.ext (Array.ext' (by
          rw [String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray]
          exact beq_iff_eq.1 h))
      exact h1 ▸ (String.ofList cs).isValidUTF8))
  else none

def intercalateLoop (sep acc : String) : List String → String
  | [] => acc
  | s :: ss => intercalateLoop sep (acc ++ sep ++ s) ss

/-- Kernel-fast, single-step structural string join (avoids `String.intercalate` kernel blowups). -/
def intercalate (sep : String) : List String → String
  | [] => ""
  | s :: ss => intercalateLoop sep s ss

def natDigitsBytesAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      let acc' := UInt8.ofNat (48 + n % 10) :: acc
      if n < 10 then acc' else natDigitsBytesAux fuel (n / 10) acc'

theorem natDigitsBytesAux_ascii : ∀ fuel n acc, (∀ b ∈ acc, b.toNat ≤ 127) →
    ∀ b ∈ natDigitsBytesAux fuel n acc, b.toNat ≤ 127
  | 0, _, _, hacc, b, hb => hacc b hb
  | fuel + 1, n, acc, hacc, b, hb => by
      have hd : (UInt8.ofNat (48 + n % 10)).toNat ≤ 127 := by
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
      unfold natDigitsBytesAux at hb; dsimp only at hb
      split at hb
      · exact (List.mem_cons.1 hb).elim (· ▸ hd) (hacc b)
      · exact natDigitsBytesAux_ascii fuel (n / 10) _ (fun x hx => (List.mem_cons.1 hx).elim (· ▸ hd) (hacc x)) b hb

private theorem natDigitsBytesAux_toChars : ∀ fuel n acc,
    (natDigitsBytesAux fuel n acc).map (fun b => Char.ofNat b.toNat) =
      Nat.toDigitsCore 10 fuel n (acc.map fun b => Char.ofNat b.toNat)
  | 0, _, _ => rfl
  | fuel + 1, n, acc => by
      have hd : Char.ofNat (UInt8.ofNat (48 + n % 10)).toNat = Nat.digitChar (n % 10) := by
        have hlt : n % 10 < 10 := Nat.mod_lt n (by decide)
        exact (by decide : ∀ k : Fin 10, Char.ofNat (UInt8.ofNat (48 + k.1)).toNat = Nat.digitChar k.1) ⟨n % 10, hlt⟩
      have hdiv : (n / 10 = 0) ↔ (n < 10) := ⟨fun h => by omega, fun h => Nat.div_eq_of_lt h⟩
      unfold natDigitsBytesAux Nat.toDigitsCore; dsimp only
      by_cases hlt : n < 10
      · rw [ite_eq_left hlt, ite_eq_left (hdiv.2 hlt), List.map_cons, hd]
      · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (hdiv.1 h)), natDigitsBytesAux_toChars fuel (n / 10), List.map_cons, hd]

/-- Exposed, kernel-reducible `Nat -> String` formatter (`@[csimp]`'d to `Nat.repr`).
    Avoids Lean 4.36's non-exposed `Nat.repr` under `module`. -/
def natToString (n : Nat) : String :=
  ofAsciiBytes (natDigitsBytesAux (n + 1) n []) (natDigitsBytesAux_ascii (n + 1) n [] nofun)

theorem natToString_eq_repr (n : Nat) : natToString n = Nat.repr n := by
  rw [natToString, ofAsciiBytes_eq_ofList, natDigitsBytesAux_toChars]; rfl

@[csimp] theorem natToString_eq_repr_csimp : @natToString = @Nat.repr := funext natToString_eq_repr

end Qed.Str

namespace Qed

/-- Kernel-fast O(n) `ByteArray` equality over `List UInt8` (avoids `ByteArray.beq` ->
    `Array.isEqvAux` `Nat.brecOn` + `O(n^2)` `List.getElem`), `@[csimp]`'d to `BEq.beq`. -/
def bytesEqSpec (a b : ByteArray) : Bool := a.data.toList == b.data.toList
@[inline] def bytesBeqRuntime (a b : ByteArray) : Bool := a == b

theorem bytesEqSpec_eq_beq (a b : ByteArray) : bytesEqSpec a b = (a == b) := by
  apply Bool.eq_iff_iff.2
  rw [bytesEqSpec, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => ByteArray.ext (Array.ext' h), fun h => congrArg (fun x => x.data.toList) h⟩

@[csimp] theorem bytesEqSpec_eq_runtime : @bytesEqSpec = @bytesBeqRuntime := by
  funext a b; exact bytesEqSpec_eq_beq a b

/-- Kernel-fast O(n) `Array` equality over `List` (avoids `Array.isEqvAux` `Nat.brecOn`),
    `@[csimp]`'d to `BEq.beq`. -/
def arrayEqSpec {α : Type u} [BEq α] (a b : Array α) : Bool := a.toList == b.toList
@[inline] def arrayBeqRuntime {α : Type u} [BEq α] (a b : Array α) : Bool := a == b

theorem arrayEqSpec_eq_beq {α : Type u} [BEq α] (a b : Array α) : arrayEqSpec a b = (a == b) := by
  change (a.toList == b.toList) = a.isEqv b (· == ·)
  rw [Array.isEqv_eq_decide]
  cases a with | mk la => cases b with | mk lb =>
    have hgo : ∀ (xs ys : List α), (xs == ys) = true ↔ ∃ h : xs.length = ys.length, ∀ i (hi : i < xs.length), (xs[i] == ys[i]'(h ▸ hi)) = true := by
      intro xs; induction xs with
      | nil => intro ys; cases ys <;> simp
      | cons x xs ih =>
          intro ys; cases ys with
          | nil => simp
          | cons y ys =>
              change List.beq (x :: xs) (y :: ys) = true ↔ _
              cases hxy : (x == y) <;> simp only [List.beq, hxy, Bool.false_and, Bool.true_and, List.length_cons, Nat.add_right_cancel_iff]
              · simp only [Bool.false_eq_true, false_iff, not_exists]
                intro hlen hall; have := hall 0 (Nat.zero_lt_succ _); rw [List.getElem_cons_zero, List.getElem_cons_zero, hxy] at this; cases this
              · rw [show xs.beq ys = (xs == ys) from rfl, ih ys]
                exact ⟨fun ⟨hlen, hall⟩ => ⟨hlen, fun i hi => match i with | 0 => hxy | i' + 1 => hall i' (Nat.lt_of_succ_lt_succ hi)⟩,
                       fun ⟨hlen, hall⟩ => ⟨hlen, fun i hi => hall (i + 1) (Nat.succ_lt_succ hi)⟩⟩
    apply Bool.eq_iff_iff.2
    split
    · rename_i hlen; rw [decide_eq_true_iff, hgo]; exact ⟨fun ⟨_, hall⟩ => hall, fun hall => ⟨hlen, hall⟩⟩
    · rename_i hne; simp only [Bool.false_eq_true, iff_false]; intro heq; exact hne (hgo la lb |>.1 heq).1

@[csimp] theorem arrayEqSpec_eq_runtime : @arrayEqSpec = @arrayBeqRuntime := by
  funext α _ a b; exact arrayEqSpec_eq_beq a b

@[inline] def isSafeUrlChar (c : Char) : Bool := c.toNat > 0x20 && c.toNat != 0x7F

def hasSafeAfter : List Char → List Char → Bool
  | [], c :: _ => c != '/' && c != '\\'
  | p :: ps, c :: cs => c == p && hasSafeAfter ps cs
  | _, _ => false

def hasSafeUrlPrefix : List Char → Bool
  | ['/'] | '#' :: _ | '?' :: _ => true
  | '/' :: c :: _ => c != '/' && c != '\\'
  | 'h' :: r => hasSafeAfter ['t', 't', 'p', 's', ':', '/', '/'] r || hasSafeAfter ['t', 't', 'p', ':', '/', '/'] r
  | 'm' :: r => hasSafeAfter ['a', 'i', 'l', 't', 'o', ':'] r
  | 't' :: r => hasSafeAfter ['e', 'l', ':'] r
  | _ => false

def isSafeUrl (s : String) : Bool := let cs := Str.toChars s; hasSafeUrlPrefix cs && cs.all isSafeUrlChar

/-! ## UTF-8 Byte-Level Helpers & Fast-Path `@[csimp]` Equivalences -/

@[inline] def strByteAt (s : String) (i : Nat) (h : i < s.utf8ByteSize) : UInt8 := s.getUTF8Byte ⟨i⟩ h
@[inline] def nextByte (s : @& String) (pos : Nat) : UInt8 := if h : pos < s.utf8ByteSize then s.getUTF8Byte ⟨pos⟩ h else 0

def scanByteList (p : UInt8 → Bool) : Nat → List UInt8 → Nat
  | i, [] => i
  | i, b :: bs => if p b then i else scanByteList p (i + 1) bs

/-- Kernel-fast byte scan over `s.toByteArray.data.toList`, `@[csimp]`'d to `scanByteUntilFast` at runtime. -/
def scanByteUntil (s : @& String) (p : UInt8 → Bool) (pos : Nat) : Nat :=
  if pos < s.utf8ByteSize then scanByteList p pos (s.toByteArray.data.toList.drop pos) else pos

@[specialize 2] def scanByteUntilFast (s : @& String) (p : UInt8 → Bool) (pos : Nat) : Nat :=
  if h : pos < s.utf8ByteSize then if p (s.getUTF8Byte ⟨pos⟩ h) then pos else scanByteUntilFast s p (pos + 1) else pos
termination_by s.utf8ByteSize - pos
decreasing_by exact Nat.sub_succ_lt_self s.utf8ByteSize pos h

private theorem scanByteUntilFast_eq (s : String) (p : UInt8 → Bool) (pos : Nat) :
    scanByteUntilFast s p pos = scanByteUntil s p pos := by
  fun_induction scanByteUntilFast s p pos with
  | case1 pos h hp =>
      unfold scanByteUntil; rw [ite_eq_left h, List.drop_eq_getElem_cons (show pos < s.toByteArray.data.toList.length from h)]
      unfold scanByteList; rw [show s.toByteArray.data.toList[pos] = s.getUTF8Byte ⟨pos⟩ h from rfl, ite_eq_left hp]
  | case2 pos h hp ih =>
      unfold scanByteUntil; rw [ite_eq_left h, List.drop_eq_getElem_cons (show pos < s.toByteArray.data.toList.length from h)]
      unfold scanByteList; rw [show s.toByteArray.data.toList[pos] = s.getUTF8Byte ⟨pos⟩ h from rfl, ite_eq_right hp, ih]
      unfold scanByteUntil; split
      · rfl
      · rename_i hge; rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)]; rfl
  | case3 pos h => unfold scanByteUntil; exact (ite_eq_right h).symm

@[csimp] theorem scanByteUntil_eq_fast : @scanByteUntil = @scanByteUntilFast := by
  funext s p pos; exact (scanByteUntilFast_eq s p pos).symm

theorem scanByteUntil_unfold (s : String) (p : UInt8 → Bool) (pos : Nat) :
    scanByteUntil s p pos = if h : pos < s.utf8ByteSize then if p (s.getUTF8Byte ⟨pos⟩ h) then pos else scanByteUntil s p (pos + 1) else pos := by
  rw [← scanByteUntilFast_eq]; conv => lhs; unfold scanByteUntilFast
  split
  · split
    · rfl
    · exact scanByteUntilFast_eq s p (pos + 1)
  · rfl

private theorem scanByteList_ge (p : UInt8 → Bool) : ∀ (i : Nat) (bs : List UInt8), i ≤ scanByteList p i bs
  | i, [] => Nat.le_refl i
  | i, b :: bs => by unfold scanByteList; split; exact Nat.le_refl i; exact Nat.le_trans (Nat.le_succ i) (scanByteList_ge p (i + 1) bs)

theorem scanByteUntil_ge (s : String) (p : UInt8 → Bool) (pos : Nat) : pos ≤ scanByteUntil s p pos := by
  unfold scanByteUntil; split; exact scanByteList_ge p pos _; exact Nat.le_refl pos

@[specialize 2] def hasAsciiByteLoop (s : String) (p : UInt8 → Bool) (sz : Nat) (hsz : sz = s.utf8ByteSize) (i : Nat) : Bool :=
  if h : i < sz then
    if p (strByteAt s i (hsz ▸ h)) then true else hasAsciiByteLoop s p sz hsz (i + 1)
  else false
termination_by sz - i
decreasing_by exact Nat.sub_succ_lt_self sz i h

/-- Kernel-fast byte predicate scan over `s.toByteArray.data.toList`, `@[csimp]`'d to `hasAsciiByteFast` at runtime. -/
def hasAsciiByte (s : String) (p : UInt8 → Bool) : Bool := s.toByteArray.data.toList.any p
@[inline] def hasAsciiByteFast (s : String) (p : UInt8 → Bool) : Bool := hasAsciiByteLoop s p s.utf8ByteSize rfl 0
@[inline] def allAsciiBytes (s : String) (p : UInt8 → Bool) : Bool := !hasAsciiByte s (!p ·)
@[inline] def asciiLowerByte (b : UInt8) : UInt8 := if 65 ≤ b && b ≤ 90 then b ||| 32 else b

def Str.listStartsWith {α : Type} [BEq α] : List α → List α → Bool | _, [] => true | [], _ :: _ => false | a :: as, b :: bs => a == b && Str.listStartsWith as bs

def eqLowerBytesFrom (s pat : String) (i : Nat) (hs : s.utf8ByteSize = pat.utf8ByteSize) : Bool :=
  if h : i < s.utf8ByteSize then
    if asciiLowerByte (strByteAt s i h) == strByteAt pat i (hs ▸ h) then eqLowerBytesFrom s pat (i + 1) hs else false
  else true
termination_by s.utf8ByteSize - i
decreasing_by exact Nat.sub_succ_lt_self s.utf8ByteSize i h

def eqBytesAtLoop (s pat : @& String) (off i : Nat) (hle : off + pat.utf8ByteSize ≤ s.utf8ByteSize) : Bool :=
  if h : i < pat.utf8ByteSize then
    if strByteAt s (off + i) (by omega) == strByteAt pat i h then eqBytesAtLoop s pat off (i + 1) hle else false
  else true
termination_by pat.utf8ByteSize - i
decreasing_by exact Nat.sub_succ_lt_self pat.utf8ByteSize i h

@[inline] def strEqBytesAt (s pat : @& String) (off : Nat) : Bool :=
  if h : off + pat.utf8ByteSize ≤ s.utf8ByteSize then eqBytesAtLoop s pat off 0 h else false

theorem char_utf8Size_eq (c : Char) : (String.utf8EncodeChar c).length = c.utf8Size := String.length_utf8EncodeChar c

def utf8Len (cs : List Char) : Nat := (cs.flatMap String.utf8EncodeChar).length

@[simp] theorem utf8Len_nil : utf8Len [] = 0 := rfl
@[simp] theorem utf8Len_cons (c : Char) (cs : List Char) : utf8Len (c :: cs) = c.utf8Size + utf8Len cs := by
  simp only [utf8Len, List.flatMap_cons, List.length_append, String.length_utf8EncodeChar]
@[simp] theorem utf8Len_append (xs ys : List Char) : utf8Len (xs ++ ys) = utf8Len xs + utf8Len ys := by
  simp only [utf8Len, List.flatMap_append, List.length_append]

theorem string_toByteArray_data (s : String) : s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := by
  rw [← String.ofList_toList (s := s), String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray, String.toList_ofList]
theorem string_bytes_len (s : String) : s.toByteArray.data.toList.length = s.utf8ByteSize := rfl
theorem utf8Len_toList (s : String) : utf8Len s.toList = s.utf8ByteSize := by rw [utf8Len, ← string_toByteArray_data, string_bytes_len]

namespace Str

private theorem u8_ofNat_toNat_lt {n : Nat} (hn : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt hn

private theorem decodeUtf8Bytes_utf8EncodeChar (c : Char) (rest : List UInt8) :
    decodeUtf8Bytes (String.utf8EncodeChar c ++ rest) = c :: decodeUtf8Bytes rest := by
  have hle : c.val.toNat ≤ 0x10ffff := by
    have h := c.valid; simp only [UInt32.isValidChar, Nat.isValidChar] at h; omega
  unfold String.utf8EncodeChar decodeUtf8Bytes; dsimp only
  split
  · rename_i h1
    simp only [List.cons_append, List.nil_append]; conv => lhs; unfold decodeUtf8BytesAux
    dsimp only; rw [u8_ofNat_toNat_lt (by omega), ite_eq_left (by omega)]
    exact congrArg (· :: decodeUtf8BytesAux 0 0 rest) (Char.ofNat_toNat c)
  · split
    · rename_i h1 h2
      simp only [List.cons_append, List.nil_append]; conv => lhs; unfold decodeUtf8BytesAux
      dsimp only; rw [u8_ofNat_toNat_lt (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      conv => lhs; unfold decodeUtf8BytesAux
      dsimp only; rw [u8_ofNat_toNat_lt (by omega)]
      rw [show (c.val.toNat / 64 % 32 + 192 - 192) * 64 + (c.val.toNat % 64 + 128 - 128) = c.val.toNat by omega]
      exact congrArg (· :: decodeUtf8BytesAux 0 0 rest) (Char.ofNat_toNat c)
    · split
      · rename_i h1 h2 h3
        simp only [List.cons_append, List.nil_append]; conv => lhs; unfold decodeUtf8BytesAux
        dsimp only; rw [u8_ofNat_toNat_lt (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        conv => lhs; unfold decodeUtf8BytesAux
        dsimp only; rw [u8_ofNat_toNat_lt (by omega)]
        conv => lhs; unfold decodeUtf8BytesAux
        dsimp only; rw [u8_ofNat_toNat_lt (by omega)]
        rw [show ((c.val.toNat / 4096 % 16 + 224 - 224) * 64 + (c.val.toNat / 64 % 64 + 128 - 128)) * 64 + (c.val.toNat % 64 + 128 - 128) = c.val.toNat by omega]
        exact congrArg (· :: decodeUtf8BytesAux 0 0 rest) (Char.ofNat_toNat c)
      · rename_i h1 h2 h3
        simp only [List.cons_append, List.nil_append]; conv => lhs; unfold decodeUtf8BytesAux
        dsimp only; rw [u8_ofNat_toNat_lt (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        conv => lhs; unfold decodeUtf8BytesAux
        dsimp only; rw [u8_ofNat_toNat_lt (by omega)]
        conv => lhs; unfold decodeUtf8BytesAux
        dsimp only; rw [u8_ofNat_toNat_lt (by omega)]
        conv => lhs; unfold decodeUtf8BytesAux
        dsimp only; rw [u8_ofNat_toNat_lt (by omega)]
        rw [show (((c.val.toNat / 262144 % 8 + 240 - 240) * 64 + (c.val.toNat / 4096 % 64 + 128 - 128)) * 64 + (c.val.toNat / 64 % 64 + 128 - 128)) * 64 + (c.val.toNat % 64 + 128 - 128) = c.val.toNat by omega]
        exact congrArg (· :: decodeUtf8BytesAux 0 0 rest) (Char.ofNat_toNat c)

private theorem countUtf8Chars_lead {b : UInt8} (h : b.toNat < 0x80 ∨ b.toNat ≥ 0xC0) (rest : List UInt8) :
    countUtf8Chars (b :: rest) = 1 + countUtf8Chars rest := by
  conv => lhs; unfold countUtf8Chars
  dsimp only
  have hb : (decide (b.toNat < 0x80) || decide (b.toNat ≥ 0xC0)) = true := by
    cases h with | inl h => simp [h] | inr h => simp [h]
  rw [hb]; rfl

private theorem countUtf8Chars_cont {b : UInt8} (h1 : ¬ b.toNat < 0x80) (h2 : ¬ b.toNat ≥ 0xC0) (rest : List UInt8) :
    countUtf8Chars (b :: rest) = countUtf8Chars rest := by
  conv => lhs; unfold countUtf8Chars
  dsimp only
  have hb : (decide (b.toNat < 0x80) || decide (b.toNat ≥ 0xC0)) = false := by simp [h1, h2]
  rw [hb]; exact Nat.zero_add _

private theorem countUtf8Chars_utf8EncodeChar (c : Char) (rest : List UInt8) :
    countUtf8Chars (String.utf8EncodeChar c ++ rest) = 1 + countUtf8Chars rest := by
  have hle : c.val.toNat ≤ 0x10ffff := by
    have h := c.valid; simp only [UInt32.isValidChar, Nat.isValidChar] at h; omega
  have hlead {n : Nat} (h : n < 256) (h2 : n < 0x80 ∨ n ≥ 0xC0) (bs : List UInt8) :
      countUtf8Chars (UInt8.ofNat n :: bs) = 1 + countUtf8Chars bs :=
    countUtf8Chars_lead (by rw [u8_ofNat_toNat_lt h]; exact h2) bs
  have hcont {n : Nat} (h1 : 0x80 ≤ n) (h2 : n < 0xC0) (bs : List UInt8) :
      countUtf8Chars (UInt8.ofNat n :: bs) = countUtf8Chars bs :=
    countUtf8Chars_cont (by rw [u8_ofNat_toNat_lt (by omega)]; omega) (by rw [u8_ofNat_toNat_lt (by omega)]; omega) bs
  unfold String.utf8EncodeChar; dsimp only
  split
  · simp only [List.cons_append, List.nil_append]; exact hlead (by omega) (.inl (by omega)) rest
  · split
    · simp only [List.cons_append, List.nil_append]; rw [hlead (by omega) (.inr (by omega)), hcont (by omega) (by omega)]
    · split
      · simp only [List.cons_append, List.nil_append]
        rw [hlead (by omega) (.inr (by omega)), hcont (by omega) (by omega), hcont (by omega) (by omega)]
      · simp only [List.cons_append, List.nil_append]
        rw [hlead (by omega) (.inr (by omega)), hcont (by omega) (by omega), hcont (by omega) (by omega), hcont (by omega) (by omega)]

private theorem decodeUtf8Bytes_flatMap : ∀ cs : List Char, decodeUtf8Bytes (cs.flatMap String.utf8EncodeChar) = cs
  | [] => rfl
  | c :: cs => by rw [List.flatMap_cons, decodeUtf8Bytes_utf8EncodeChar, decodeUtf8Bytes_flatMap cs]

private theorem countUtf8Chars_flatMap : ∀ cs : List Char, countUtf8Chars (cs.flatMap String.utf8EncodeChar) = cs.length
  | [] => rfl
  | c :: cs => by rw [List.flatMap_cons, countUtf8Chars_utf8EncodeChar, countUtf8Chars_flatMap cs, List.length_cons, Nat.add_comm]

theorem toChars_eq_toList (s : String) : toChars s = s.toList := by
  rw [toChars, string_toByteArray_data, decodeUtf8Bytes_flatMap]

theorem charLen_eq_length (s : String) : charLen s = s.length := by
  rw [charLen, string_toByteArray_data, countUtf8Chars_flatMap, String.length_toList]

theorem toChars_ofList (cs : List Char) : toChars (String.ofList cs) = cs := by
  rw [toChars_eq_toList, String.toList_ofList]

theorem charLen_ofList (cs : List Char) : charLen (String.ofList cs) = cs.length := by
  rw [charLen_eq_length, String.length_ofList]

theorem toChars_append (a b : String) : toChars (a ++ b) = toChars a ++ toChars b := by
  rw [toChars_eq_toList, toChars_eq_toList, toChars_eq_toList, String.toList_append]

theorem toChars_empty : toChars "" = [] := rfl

theorem str_append_ofList (l₁ l₂ : List Char) :
    String.ofList l₁ ++ String.ofList l₂ = String.ofList (l₁ ++ l₂) :=
  String.ofList_append.symm

theorem str_push_ofList_char (l : List Char) (c : Char) :
    (String.ofList l).push c = String.ofList (l ++ [c]) :=
  String.toList_injective (by simp only [String.toList_push, String.toList_ofList])

theorem str_toByteArray_ofList_mk (l : List Char) :
    (String.ofList l).toByteArray = ByteArray.mk (Array.mk (l.flatMap String.utf8EncodeChar)) := by
  apply ByteArray.ext; apply Array.ext'
  rw [string_toByteArray_data, String.toList_ofList]

theorem str_utf8ByteSize_ofList (l : List Char) :
    (String.ofList l).utf8ByteSize = (l.flatMap String.utf8EncodeChar).length := by
  rw [← string_bytes_len, string_toByteArray_data, String.toList_ofList]

theorem str_beq_self (s : String) : (s == s) = true := beq_self_eq_true s
theorem str_bne_self (s : String) : (s != s) = false := bne_self_eq_false s
theorem str_beq_false_of_ne {a b : String} (h : a ≠ b) : (a == b) = false := beq_false_of_ne h
theorem str_bne_true_of_ne {a b : String} (h : a ≠ b) : (a != b) = true := bne_iff_ne.2 h

theorem str_map_ofList (f : Char → Char) (cs : List Char) :
    String.map f (String.ofList cs) = String.ofList (cs.map f) :=
  String.toList_injective (by simp only [String.toList_map, String.toList_ofList])

theorem str_toLower_ofList (cs : List Char) :
    (String.ofList cs).toLower = String.ofList (cs.map Char.toLower) :=
  str_map_ofList Char.toLower cs

theorem str_toUpper_ofList (cs : List Char) :
    (String.ofList cs).toUpper = String.ofList (cs.map Char.toUpper) :=
  str_map_ofList Char.toUpper cs

theorem str_fromUTF8?_ofList_bytes (cs : List Char) :
    String.fromUTF8? (ByteArray.mk (Array.mk (cs.flatMap String.utf8EncodeChar))) = some (String.ofList cs) := by
  have h : ByteArray.mk (Array.mk (cs.flatMap String.utf8EncodeChar)) = (String.ofList cs).toByteArray :=
    (str_toByteArray_ofList_mk cs).symm
  rw [h]; unfold String.fromUTF8?; exact dite_eq_left (String.ofList cs).isValidUTF8

theorem str_intercalate_eq (sep : String) (ss : List String) :
    sep.intercalate ss = String.ofList (sep.toList.intercalate (ss.map String.toList)) :=
  String.toList_injective (by simp only [String.toList_intercalate, String.toList_ofList])

@[csimp] theorem toChars_eq_toListImpl : @toChars = @String.toListImpl := by
  funext s; rw [toChars_eq_toList, ← String.toList_eq_toListImpl]

@[csimp] theorem charLen_eq_lengthImpl : @charLen = @String.length := by
  funext s; exact charLen_eq_length s

theorem fromUtf8?_eq (b : ByteArray) : fromUtf8? b = String.fromUTF8? b := by
  unfold fromUtf8? String.fromUTF8?; dsimp only
  by_cases hv : b.IsValidUTF8
  · rw [dite_eq_left hv]
    have hcs : b.data.toList = (String.fromUTF8 b hv).toList.flatMap String.utf8EncodeChar := by
      have h1 := string_toByteArray_data (String.fromUTF8 b hv)
      simpa [String.fromUTF8] using h1
    have hdec : decodeUtf8Bytes b.data.toList = (String.fromUTF8 b hv).toList := by
      rw [hcs, decodeUtf8Bytes_flatMap]
    rw [dite_eq_left (by rw [hdec, ← hcs, beq_self_eq_true])]; rfl
  · rw [dite_eq_right hv]
    split
    · rename_i heq; exfalso; apply hv
      have h1 : (String.ofList (decodeUtf8Bytes b.data.toList)).toByteArray = b :=
        ByteArray.ext (Array.ext' (by rw [str_toByteArray_ofList_mk]; exact beq_iff_eq.1 heq))
      exact h1 ▸ (String.ofList (decodeUtf8Bytes b.data.toList)).isValidUTF8
    · rfl

@[csimp] theorem fromUtf8?_eq_fromUTF8? : @fromUtf8? = @String.fromUTF8? :=
  funext fromUtf8?_eq

/-- Kernel-fast UTF-8 byte-range slice (avoids `String.Pos.Raw.extract` and `ByteArray.extract`),
    `@[csimp]`'d to `sliceBytesFast` for zero-list runtime slicing. -/
def sliceBytes (s : String) (lo hi : Nat) : String :=
  if lo == 0 && hi == s.utf8ByteSize then s
  else (fromUtf8? ⟨((s.toByteArray.data.toList.drop lo).take (hi - lo)).toArray⟩).getD ""

def sliceBytesFast (s : String) (lo hi : Nat) : String :=
  if lo == 0 && hi == s.utf8ByteSize then s
  else (String.fromUTF8? (s.toByteArray.extract lo hi)).getD ""

@[csimp] theorem sliceBytes_eq_fast : @sliceBytes = @sliceBytesFast := by
  funext s lo hi; unfold sliceBytes sliceBytesFast
  have hba : (⟨((s.toByteArray.data.toList.drop lo).take (hi - lo)).toArray⟩ : ByteArray) = s.toByteArray.extract lo hi := by
    apply ByteArray.ext; apply Array.ext'; simp only [ByteArray.data_extract, Array.toList_extract, List.take_drop]
  rw [hba, fromUtf8?_eq]

end Str

-- Avoids `String.Slice` from Lean ≥ 4.30 `trimAscii` so JS bundles stay free of `Slice` primitives.
def _root_.String.trimmed (s : String) : String :=
  let isWs (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13
  let lo := scanByteUntil s (!isWs ·) 0
  if lo == s.utf8ByteSize then ""
  else
    let rec rtrim : Nat → Nat
      | 0 => 0 | h' + 1 => if h' < lo then h' + 1 else if isWs (nextByte s h') then rtrim h' else h' + 1
    Str.sliceBytes s lo (rtrim s.utf8ByteSize)

theorem utf8EncodeChar_le_127 (c : Char) (hc : c.toNat ≤ 127) : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  unfold String.utf8EncodeChar; simp only [show c.val.toNat ≤ 127 from hc, ↓reduceIte]; rfl

theorem char_utf8Size_of_le_127 {c : Char} (hc : c.toNat ≤ 127) : c.utf8Size = 1 := by
  rw [← String.length_utf8EncodeChar, utf8EncodeChar_le_127 c hc]; rfl

theorem char_ofNat_u8_toNat {c : Char} (hc : c.toNat ≤ 127) : Char.ofNat (UInt8.ofNat c.toNat).toNat = c := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c.toNat < 256), Char.ofNat_toNat]
theorem u8_ofNat_toNat_le_127 {n : Nat} (hn : n ≤ 127) : (UInt8.ofNat n).toNat = n := Nat.mod_eq_of_lt (by omega)
theorem u8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
theorem char_ofNat_toNat_le_127 {n : Nat} (hn : n ≤ 127) : (Char.ofNat n).toNat = n := by
  have hv : Nat.isValidChar n := Or.inl (by omega); simp only [Char.ofNat, hv, ↓reduceDIte, Char.toNat, Char.ofNatAux]; rfl

theorem u8_forall_le127 {P : UInt8 → Prop} (h : ∀ n : Fin 128, P (UInt8.ofNat n.1)) (b : UInt8) (hb : b.toNat ≤ 127) : P b := by
  have h1 := h ⟨b.toNat, Nat.lt_succ_of_le hb⟩; rwa [UInt8.ofNat_toNat] at h1
theorem char_forall_le127 {P : Char → Prop} (h : ∀ n : Fin 128, P (Char.ofNat n.1)) (c : Char) (hc : c.toNat ≤ 127) : P c := by
  have h1 := h ⟨c.toNat, Nat.lt_succ_of_le hc⟩; rwa [Char.ofNat_toNat] at h1
private theorem u8_ne_ge128 {b : UInt8} (hb : b.toNat ≥ 128) (t : UInt8) (ht : t.toNat ≤ 127) : (b == t) = false :=
  beq_eq_false_iff_ne.2 fun h => by subst h; omega

private theorem uint8_ofNat_mod_add_ge_128 {x m base : Nat} (hm : 0 < m) (hb : 128 ≤ base) (hlt : m + base ≤ 256) :
    (UInt8.ofNat (x % m + base)).toNat ≥ 128 := by
  change (x % m + base) % 256 ≥ 128; have := Nat.mod_lt x hm; rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem utf8EncodeChar_gt_127 (c : Char) (h : c.toNat > 127) : ∀ b ∈ String.utf8EncodeChar c, b.toNat ≥ 128 := by
  unfold String.utf8EncodeChar; simp only [show ¬(c.val.toNat ≤ 127) from Nat.not_le_of_gt h, ↓reduceIte]; split <;> try split
  all_goals (intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; repeat (rcases hb with rfl | hb; · apply uint8_ofNat_mod_add_ge_128 <;> decide); try (subst hb; apply uint8_ofNat_mod_add_ge_128 <;> decide))

theorem utf8EncodeChar_ne_nil (c : Char) : String.utf8EncodeChar c ≠ [] := by unfold String.utf8EncodeChar; dsimp only; repeat (split <;> try simp)

theorem flatMap_utf8_ascii : ∀ cs : List Char, (∀ c ∈ cs, c.toNat ≤ 127) → cs.flatMap String.utf8EncodeChar = cs.map (fun c => UInt8.ofNat c.toNat)
  | [], _ => rfl
  | c :: rest, hc => by rw [List.flatMap_cons, utf8EncodeChar_le_127 c (hc c (.head _)), List.singleton_append, List.map_cons, flatMap_utf8_ascii rest fun x hx => hc x (.tail _ hx)]

theorem utf8_ascii_toList {s : String} (hall : ∀ b ∈ s.toByteArray.data.toList, b.toNat ≤ 127) :
    s.toList = s.toByteArray.data.toList.map fun b => Char.ofNat b.toNat := by
  have hc : ∀ c ∈ s.toList, c.toNat ≤ 127 := fun c hm => by
    by_cases h : c.toNat ≤ 127; · exact h
    cases he : String.utf8EncodeChar c with
    | nil => exact absurd he (utf8EncodeChar_ne_nil c)
    | cons b _ => have := hall b (string_toByteArray_data s ▸ List.mem_flatMap.2 ⟨c, hm, he ▸ .head _⟩); have := utf8EncodeChar_gt_127 c (by omega) b (he ▸ .head _); omega
  rw [string_toByteArray_data, flatMap_utf8_ascii s.toList hc, List.map_map]
  exact ((List.map_congr_left fun c hm => char_ofNat_u8_toNat (hc c hm)).trans (List.map_id' s.toList)).symm

theorem utf8_ascii_toList_of_bytes {s : String} (hall : ∀ j (hj : j < s.utf8ByteSize), (strByteAt s j hj).toNat ≤ 127) :
    s.toList = s.toByteArray.data.toList.map fun b => Char.ofNat b.toNat :=
  utf8_ascii_toList fun _ hb => by obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb; exact hall j (string_bytes_len s ▸ hj)

theorem asciiByte_beq_char (c : Char) (hc : c.toNat ≤ 127) (target : Char) (ht : target.toNat ≤ 127) :
    (UInt8.ofNat c.toNat == UInt8.ofNat target.toNat) = (c == target) :=
  Bool.eq_iff_iff.2 ⟨fun h => by have := congrArg UInt8.toNat (beq_iff_eq.1 h); rw [u8_ofNat_toNat_le_127 hc, u8_ofNat_toNat_le_127 ht] at this; exact beq_iff_eq.2 (Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this))), fun h => by rw [beq_iff_eq.1 h]; exact beq_self_eq_true _⟩

theorem firstByte_eq_ascii {c t : Char} (ht : t.toNat ≤ 127) (b : UInt8) (hb : String.utf8EncodeChar c = b :: rest) : (b == UInt8.ofNat t.toNat) = (c == t) := by
  by_cases hc : c.toNat ≤ 127
  · rw [utf8EncodeChar_le_127 c hc] at hb; cases hb; exact asciiByte_beq_char c hc t ht
  · have hge := utf8EncodeChar_gt_127 c (by omega) b (hb ▸ .head _)
    rw [beq_eq_false_iff_ne.2 (fun h => by have := congrArg UInt8.toNat h; rw [u8_ofNat_toNat_le_127 ht] at this; omega), beq_eq_false_iff_ne.2 (fun h => by subst h; omega)]

theorem str_push_eq (a : String) (c : Char) : a.push c = a ++ String.ofList [c] :=
  String.toList_injective (by simp only [String.toList_push, String.toList_append, String.toList_ofList])
theorem str_append_ofList (a : String) (xs ys : List Char) : (a ++ String.ofList xs) ++ String.ofList ys = a ++ String.ofList (xs ++ ys) :=
  String.toList_injective (by simp only [String.toList_append, String.toList_ofList, List.append_assoc])
theorem str_push_ofList (a : String) (c : Char) (xs : List Char) : a.push c ++ String.ofList xs = a ++ String.ofList (c :: xs) := by
  rw [str_push_eq, str_append_ofList, List.singleton_append]
theorem str_wrap_ofList (a : String) (l r : Char) (xs : List Char) : ((a.push l) ++ String.ofList xs).push r = a ++ String.ofList (l :: (xs ++ [r])) := by
  rw [str_push_ofList, str_push_eq, str_append_ofList, List.cons_append]

theorem u8_shr_toNat (b k : UInt8) (d : Nat) (hk : k.toNat < 8 := by decide) (hd : 2 ^ k.toNat = d := by decide) : (b >>> k).toNat = b.toNat / d := by
  rw [UInt8.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow, hd]

theorem u8_and_mask_toNat (b m : UInt8) (d : Nat) (k : Nat) (hm : m.toNat = 2 ^ k - 1 := by decide) (hd : 2 ^ k = d := by decide) : (b &&& m).toNat = b.toNat % d := by
  rw [UInt8.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, hd]

theorem u8_shl_toNat (b k : UInt8) (m d : Nat) (hk : k.toNat < 8 := by decide) (hm : 2 ^ (8 - k.toNat) = m := by decide) (hd : 2 ^ k.toNat = d := by decide) :
    (b <<< k).toNat = (b.toNat % m) * d := by
  have h256 : 2 ^ 8 = 2 ^ (8 - k.toNat) * 2 ^ k.toNat := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  rw [UInt8.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, h256, Nat.mul_mod_mul_right, hm, hd]

theorem u8_shl_lor_eq (x y k : UInt8) (m d : Nat) (hy : y.toNat < d) (hk : k.toNat < 8 := by decide) (hm : 2 ^ (8 - k.toNat) = m := by decide) (hd : 2 ^ k.toNat = d := by decide) :
    (x <<< k) ||| y = UInt8.ofNat ((x.toNat % m) * d + y.toNat) := by
  apply u8_eq_of_toNat_eq
  have hy' : y.toNat < 2 ^ k.toNat := hd.symm ▸ hy
  have hsum : (x.toNat % 2 ^ (8 - k.toNat)) * 2 ^ k.toNat + y.toNat < 256 := by
    have hpow : 2 ^ (8 - k.toNat) * 2 ^ k.toNat = 256 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have := Nat.add_mul (x.toNat % 2 ^ (8 - k.toNat)) 1 (2 ^ k.toNat) ▸ hpow ▸ Nat.mul_le_mul_right (2 ^ k.toNat) (Nat.mod_lt x.toNat (Nat.two_pow_pos _))
    rw [Nat.one_mul] at this; omega
  rw [UInt8.toNat_or, u8_shl_toNat x k m d hk hm hd, ← hm, ← hd, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hsum]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.mul_comm _ (2 ^ k.toNat), Nat.testBit_two_pow_mul_add (a := x.toNat % 2 ^ (8 - k.toNat)) (b := y.toNat) (i := k.toNat) hy', ← Nat.mul_comm _ (2 ^ k.toNat), ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hi : k.toNat ≤ i
  · simp only [hi, decide_true, Bool.true_and, Nat.not_lt.2 hi, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy' (Nat.pow_le_pow_right (by decide) hi)), Bool.or_false, ↓reduceIte]
  · simp only [hi, decide_false, Bool.false_and, Bool.false_or, Nat.lt_of_not_le hi, ↓reduceIte]

private theorem pos_ne_add_utf8 (k : Nat) (c : Char) (xs : List Char) : (⟨k⟩ : String.Pos.Raw) ≠ ⟨k + utf8Len (c :: xs)⟩ :=
  fun h => by have hb := congrArg String.Pos.Raw.byteIdx h; have := Char.utf8Size_pos c; simp only [utf8Len_cons] at hb; omega

private theorem extract_go2_eq : ∀ (ys zs : List Char) (k : Nat), String.Pos.Raw.extract.go₂ (ys ++ zs) ⟨k⟩ ⟨k + utf8Len ys⟩ = ys
  | [], [], _ => by simp only [List.nil_append, utf8Len_nil, Nat.add_zero]; exact String.Pos.Raw.extract.go₂.eq_1 _ _
  | [], _ :: _, _ => by rw [List.nil_append, utf8Len_nil, Nat.add_zero, String.Pos.Raw.extract.go₂.eq_2, ite_eq_left rfl]
  | c :: ys, zs, k => by rw [List.cons_append, String.Pos.Raw.extract.go₂.eq_2, ite_eq_right (pos_ne_add_utf8 k c ys), show (⟨k⟩ : String.Pos.Raw) + c = ⟨k + c.utf8Size⟩ from String.Pos.Raw.ext rfl, show k + utf8Len (c :: ys) = (k + c.utf8Size) + utf8Len ys by simp only [utf8Len_cons]; omega, extract_go2_eq ys zs (k + c.utf8Size)]

private theorem extract_go1_eq : ∀ (xs ys zs : List Char) (k : Nat), String.Pos.Raw.extract.go₁ (xs ++ ys ++ zs) ⟨k⟩ ⟨k + utf8Len xs⟩ ⟨k + utf8Len xs + utf8Len ys⟩ = ys
  | [], [], [], _ => by simp only [List.nil_append, utf8Len_nil, Nat.add_zero]; exact String.Pos.Raw.extract.go₁.eq_1 _ _ _
  | [], [], _ :: _, _ => by simp only [List.nil_append, utf8Len_nil, Nat.add_zero, String.Pos.Raw.extract.go₁.eq_2, ↓reduceIte, String.Pos.Raw.extract.go₂.eq_2]
  | [], c :: ys, zs, k => by simp only [List.nil_append, utf8Len_nil, Nat.add_zero, List.cons_append]; rw [String.Pos.Raw.extract.go₁.eq_2, ite_eq_left rfl]; exact extract_go2_eq (c :: ys) zs k
  | c :: xs, ys, zs, k => by rw [List.cons_append, List.cons_append, String.Pos.Raw.extract.go₁.eq_2, ite_eq_right (pos_ne_add_utf8 k c xs), show (⟨k⟩ : String.Pos.Raw) + c = ⟨k + c.utf8Size⟩ from String.Pos.Raw.ext rfl, show k + utf8Len (c :: xs) = (k + c.utf8Size) + utf8Len xs by simp only [utf8Len_cons]; omega]; exact extract_go1_eq xs ys zs (k + c.utf8Size)

theorem extract_empty (s : String) (p : Nat) : String.Pos.Raw.extract s ⟨p⟩ ⟨p⟩ = "" := by unfold String.Pos.Raw.extract; simp only [ge_iff_le, Nat.le_refl, ↓reduceIte]
theorem extract_slice_eq {s : String} {xs ys zs : List Char} (h : s.toList = xs ++ ys ++ zs) :
    String.Pos.Raw.extract s ⟨utf8Len xs⟩ ⟨utf8Len xs + utf8Len ys⟩ = String.ofList ys := by
  unfold String.Pos.Raw.extract; dsimp only; cases ys with
  | nil => simp only [utf8Len_nil, Nat.add_zero, Nat.le_refl, ↓reduceIte]
  | cons c ys' => have := Char.utf8Size_pos c; rw [ite_eq_right (show ¬ (utf8Len xs ≥ utf8Len xs + utf8Len (c :: ys')) by simp only [utf8Len_cons]; omega), h]; have hgo := extract_go1_eq xs (c :: ys') zs 0; simp only [Nat.zero_add] at hgo; exact congrArg String.ofList hgo

theorem strByteAt_of_toList {s : String} {xs : List Char} {c : Char} {zs : List Char} (h : s.toList = xs ++ c :: zs) (j : Nat) (hj : j < (String.utf8EncodeChar c).length) :
    strByteAt s (utf8Len xs + j) (by rw [← utf8Len_toList, h, utf8Len_append, utf8Len_cons, ← char_utf8Size_eq]; omega) = (String.utf8EncodeChar c)[j] := by
  have hbytes : s.toByteArray.data.toList = xs.flatMap String.utf8EncodeChar ++ String.utf8EncodeChar c ++ zs.flatMap String.utf8EncodeChar := by rw [string_toByteArray_data, h, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  change s.toByteArray.data.toList[utf8Len xs + j]'_ = _; simp only [hbytes, List.append_assoc]
  rw [List.getElem_append_right (by change (xs.flatMap String.utf8EncodeChar).length ≤ utf8Len xs + j; simp only [utf8Len]; omega)]
  simp only [show utf8Len xs + j - (xs.flatMap String.utf8EncodeChar).length = j by simp only [utf8Len]; omega, List.getElem_append_left hj]

/-- Shared UTF-8 byte-cursor invariant linking byte offset `pos` in `s` to remaining characters `cs`. -/
def SplitAt (s : String) (pos : Nat) (cs : List Char) : Prop := ∃ pre : List Char, s.toList = pre ++ cs ∧ utf8Len pre = pos
theorem splitAt_zero (s : String) : SplitAt s 0 s.toList := ⟨[], rfl, rfl⟩
theorem splitAt_le {s : String} {pos : Nat} {cs : List Char} (hs : SplitAt s pos cs) : pos ≤ s.utf8ByteSize := by rcases hs with ⟨pre, htl, rfl⟩; rw [← utf8Len_toList, htl, utf8Len_append]; omega
theorem splitAt_nil_iff {s : String} {pos : Nat} {cs : List Char} (hs : SplitAt s pos cs) : cs = [] ↔ pos = s.utf8ByteSize := by
  rcases hs with ⟨pre, htl, rfl⟩; exact ⟨by rintro rfl; rw [← utf8Len_toList, htl, List.append_nil], fun heq => by cases cs with | nil => rfl | cons c _ => have := Char.utf8Size_pos c; rw [← utf8Len_toList, htl, utf8Len_append, utf8Len_cons] at heq; omega⟩
theorem splitAt_step_char {s : String} {pos : Nat} {c : Char} {rest : List Char} (hs : SplitAt s pos (c :: rest)) : pos + c.utf8Size ≤ s.utf8ByteSize ∧ SplitAt s (pos + c.utf8Size) rest := by
  rcases hs with ⟨pre, htl, rfl⟩; have hs' : SplitAt s (utf8Len pre + c.utf8Size) rest := ⟨pre ++ [c], by rw [htl, List.append_assoc, List.singleton_append], by simp only [utf8Len_append, utf8Len_cons, utf8Len_nil, Nat.add_zero]⟩; exact ⟨splitAt_le hs', hs'⟩
theorem splitAt_step_ascii_one {s : String} {pos : Nat} {c : Char} {rest : List Char} (hs : SplitAt s pos (c :: rest)) (hc : c.toNat ≤ 127) : SplitAt s (pos + 1) rest := char_utf8Size_of_le_127 hc ▸ (splitAt_step_char hs).2
theorem splitAt_head_byte {s : String} {pos : Nat} {cs : List Char} (hs : SplitAt s pos cs) (hlt : pos < s.utf8ByteSize) :
    ∃ c rest b bs, cs = c :: rest ∧ String.utf8EncodeChar c = b :: bs ∧ strByteAt s pos hlt = b ∧ SplitAt s (pos + c.utf8Size) rest := by
  cases cs with
  | nil => exact absurd ((splitAt_nil_iff hs).1 rfl) (by omega)
  | cons c rest => cases he : String.utf8EncodeChar c with
      | nil => exact absurd he (utf8EncodeChar_ne_nil c)
      | cons b bs => rcases hs with ⟨pre, htl, rfl⟩; exact ⟨c, rest, b, bs, rfl, he, by simpa only [Nat.add_zero, he, List.getElem_cons_zero] using strByteAt_of_toList htl 0 (by rw [he]; exact Nat.zero_lt_succ _), (splitAt_step_char ⟨pre, htl, rfl⟩).2⟩
theorem splitAt_step_ascii {s : String} {pos : Nat} {cs : List Char} (hs : SplitAt s pos cs) (hlt : pos < s.utf8ByteSize) (hb : (strByteAt s pos hlt).toNat ≤ 127) :
    ∃ rest, cs = Char.ofNat (strByteAt s pos hlt).toNat :: rest ∧ SplitAt s (pos + 1) rest := by
  obtain ⟨c, rest, b, _, rfl, he, hbeq, hs'⟩ := splitAt_head_byte hs hlt
  have hcle : c.toNat ≤ 127 := by by_cases h : c.toNat ≤ 127; exact h; have := utf8EncodeChar_gt_127 c (by omega) b (he ▸ .head _); rw [hbeq] at hb; omega
  rw [utf8EncodeChar_le_127 c hcle] at he; cases he; rw [hbeq]; exact ⟨rest, (char_ofNat_u8_toNat hcle).symm ▸ rfl, char_utf8Size_of_le_127 hcle ▸ hs'⟩
theorem splitAt_nextByte_eq {s : String} {pos : Nat} {cs : List Char} {t : Char} (hs : SplitAt s pos cs) (ht : t.toNat ≤ 127) (ht0 : t.toNat ≠ 0) :
    (nextByte s pos == UInt8.ofNat t.toNat) = true ↔ ∃ r, cs = t :: r ∧ SplitAt s (pos + 1) r := by
  unfold nextByte; constructor
  · intro h; by_cases hlt : pos < s.utf8ByteSize
    · rw [dite_eq_left hlt] at h; have heq := beq_iff_eq.1 h
      obtain ⟨r, hcs, hs'⟩ := splitAt_step_ascii hs hlt (by change (s.getUTF8Byte ⟨pos⟩ hlt).toNat ≤ 127; rw [heq, u8_ofNat_toNat_le_127 ht]; exact ht)
      change cs = Char.ofNat (s.getUTF8Byte ⟨pos⟩ hlt).toNat :: r at hcs; rw [heq, char_ofNat_u8_toNat ht] at hcs; exact ⟨r, hcs, hs'⟩
    · rw [dite_eq_right hlt] at h; have := congrArg UInt8.toNat (beq_iff_eq.1 h); rw [u8_ofNat_toNat_le_127 ht] at this; exact absurd this.symm ht0
  · rintro ⟨r, rfl, _⟩; have ⟨hlt', _⟩ := splitAt_step_char hs; have := char_utf8Size_of_le_127 ht; have hlt : pos < s.utf8ByteSize := by omega
    rw [dite_eq_left hlt]; obtain ⟨_, _, b, _, hcc, he, hb, _⟩ := splitAt_head_byte hs hlt; cases hcc; rw [utf8EncodeChar_le_127 t ht] at he; cases he; exact beq_iff_eq.2 hb
theorem splitAt_nextByte_pos {s : String} {pos : Nat} {cs : List Char} (hs : SplitAt s pos cs) (h0 : 0 < (nextByte s pos).toNat) (hle : (nextByte s pos).toNat ≤ 127) :
    ∃ r, cs = Char.ofNat (nextByte s pos).toNat :: r ∧ SplitAt s (pos + 1) r := by
  unfold nextByte at h0 hle ⊢; by_cases hlt : pos < s.utf8ByteSize; (rw [dite_eq_left hlt] at hle ⊢; exact splitAt_step_ascii hs hlt hle); rw [dite_eq_right hlt] at h0; cases h0

theorem scanByteUntil_skip (s : String) (p : UInt8 → Bool) (pos : Nat) :
    ∀ (k : Nat) (hk : pos + k ≤ s.utf8ByteSize), (∀ j (hj : j < k), p (strByteAt s (pos + j) (by omega)) = false) → scanByteUntil s p pos = scanByteUntil s p (pos + k)
  | 0, _, _ => rfl
  | k + 1, hk, hmiss => by
      rw [scanByteUntil_unfold]
      have hlt : pos < s.utf8ByteSize := by omega
      rw [dite_eq_left hlt, show p (s.getUTF8Byte ⟨pos⟩ hlt) = false from hmiss 0 (Nat.zero_lt_succ k), ite_eq_right Bool.false_ne_true, show pos + (k + 1) = (pos + 1) + k by omega]
      exact scanByteUntil_skip s p (pos + 1) k (by omega) fun j hj => by simpa only [show pos + 1 + j = pos + (j + 1) by omega] using hmiss (j + 1) (Nat.succ_lt_succ hj)

theorem scanByteUntil_spec (s : String) (p : UInt8 → Bool) (q : Char → Bool)
    (hhi : ∀ b : UInt8, b.toNat ≥ 128 → p b = false) (hlo : ∀ c : Char, c.toNat ≤ 127 → p (UInt8.ofNat c.toNat) = q c)
    (hqhi : ∀ c : Char, c.toNat > 127 → q c = false) :
    ∀ (cs : List Char) (pos : Nat), SplitAt s pos cs →
      ∃ mid rest, cs = mid ++ rest ∧ (∀ c ∈ mid, q c = false) ∧ scanByteUntil s p pos = pos + utf8Len mid ∧ SplitAt s (pos + utf8Len mid) rest ∧
        String.Pos.Raw.extract s ⟨pos⟩ ⟨pos + utf8Len mid⟩ = String.ofList mid ∧
        (rest = [] ∧ pos + utf8Len mid = s.utf8ByteSize ∨
         ∃ (c : Char) (tl : List Char) (hlt : pos + utf8Len mid < s.utf8ByteSize), rest = c :: tl ∧ c.toNat ≤ 127 ∧ q c = true ∧ strByteAt s (pos + utf8Len mid) hlt = UInt8.ofNat c.toNat)
  | [], pos, hs => by
      have heq := (splitAt_nil_iff hs).1 rfl
      exact ⟨[], [], rfl, nofun, by rw [scanByteUntil_unfold, dite_eq_right (by omega), utf8Len_nil, Nat.add_zero], hs, by rw [utf8Len_nil, Nat.add_zero]; exact extract_empty s pos, .inl ⟨rfl, by rw [utf8Len_nil]; omega⟩⟩
  | c :: cs, pos, hs => by
      have ⟨hstepLe, hsNext⟩ := splitAt_step_char hs; have hlt : pos < s.utf8ByteSize := by have := Char.utf8Size_pos c; omega
      by_cases hqc : q c = true
      · have hcle : c.toNat ≤ 127 := by by_cases h : c.toNat ≤ 127; exact h; rw [hqhi c (by omega)] at hqc; cases hqc
        obtain ⟨_, _, b, _, hcc, he, hb, _⟩ := splitAt_head_byte hs hlt; cases hcc; rw [utf8EncodeChar_le_127 c hcle] at he; cases he
        exact ⟨[], c :: cs, rfl, nofun, by rw [scanByteUntil_unfold, dite_eq_left hlt, show s.getUTF8Byte ⟨pos⟩ hlt = UInt8.ofNat c.toNat from hb, hlo c hcle, hqc, ite_eq_left rfl, utf8Len_nil, Nat.add_zero],
          hs, by rw [utf8Len_nil, Nat.add_zero]; exact extract_empty s pos, .inr ⟨c, cs, hlt, rfl, hcle, hqc, hb⟩⟩
      · have hqf : q c = false := Bool.eq_false_iff.2 hqc; rcases hs with ⟨pre, htl, rfl⟩
        have hskip := scanByteUntil_skip s p (utf8Len pre) c.utf8Size hstepLe fun j hj => by
          have hj' : j < (String.utf8EncodeChar c).length := char_utf8Size_eq c ▸ hj; rw [strByteAt_of_toList htl j hj']
          by_cases hcle : c.toNat ≤ 127
          · have hmem : (String.utf8EncodeChar c)[j] ∈ [UInt8.ofNat c.toNat] := utf8EncodeChar_le_127 c hcle ▸ List.getElem_mem hj'
            rw [List.mem_singleton.1 hmem, hlo c hcle, hqf]
          · exact hhi _ (utf8EncodeChar_gt_127 c (by omega) _ (List.getElem_mem hj'))
        have ⟨mid, rest, hcsEq, hmidQ, hscan, hsRest, _, hend⟩ := scanByteUntil_spec s p q hhi hlo hqhi cs (utf8Len pre + c.utf8Size) hsNext
        have hsum : utf8Len pre + utf8Len (c :: mid) = (utf8Len pre + c.utf8Size) + utf8Len mid := by simp [utf8Len_cons]; omega
        exact ⟨c :: mid, rest, by rw [hcsEq]; rfl, fun x hx => (List.mem_cons.1 hx).elim (· ▸ hqf) (hmidQ x),
          by rw [hskip, hscan, hsum], hsum ▸ hsRest, extract_slice_eq (by rw [htl, hcsEq, List.append_assoc, List.cons_append]), hsum.symm ▸ hend⟩

private theorem hasAsciiByteLoop_eq (s : String) (p : UInt8 → Bool) (i : Nat) : hasAsciiByteLoop s p s.utf8ByteSize rfl i = (s.toByteArray.data.toList.drop i).any p := by
  fun_induction hasAsciiByteLoop s p s.utf8ByteSize rfl i with
  | case1 i h hp => rw [List.drop_eq_getElem_cons (string_bytes_len s ▸ h), List.any_cons, show s.toByteArray.data.toList[i] = strByteAt s i h from rfl, hp]; rfl
  | case2 i h hp ih => rw [List.drop_eq_getElem_cons (string_bytes_len s ▸ h), List.any_cons, show s.toByteArray.data.toList[i] = strByteAt s i h from rfl, Bool.eq_false_iff.2 hp, Bool.false_or, ih]
  | case3 i h => rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt (string_bytes_len s ▸ h))]; rfl

@[csimp] theorem hasAsciiByte_eq_fast : @hasAsciiByte = @hasAsciiByteFast := by
  funext s p; exact (hasAsciiByteLoop_eq s p 0).symm

theorem hasAsciiByte_eq_any (s : String) (p : UInt8 → Bool) (q : Char → Bool)
    (hhi : ∀ b : UInt8, b.toNat ≥ 128 → p b = false) (hlo : ∀ c : Char, c.toNat ≤ 127 → p (UInt8.ofNat c.toNat) = q c)
    (hqhi : ∀ c : Char, c.toNat > 127 → q c = false) : hasAsciiByte s p = s.toList.any q := by
  rw [hasAsciiByte, string_toByteArray_data, List.any_flatMap]
  congr 1; funext c; by_cases hc : c.toNat ≤ 127
  · rw [utf8EncodeChar_le_127 c hc, List.any_cons, List.any_nil, Bool.or_false]; exact hlo c hc
  · rw [hqhi c (by omega), List.any_eq_false]; exact fun b hb => by simp [hhi b (utf8EncodeChar_gt_127 c (by omega) b hb)]

theorem not_any_not_eq_all {α : Type} (p : α → Bool) : ∀ xs : List α, (!xs.any (!p ·)) = xs.all p
  | [] => rfl | x :: xs => by simp only [List.any_cons, List.all_cons, Bool.not_or, Bool.not_not, not_any_not_eq_all p xs]

theorem allAsciiBytes_eq_all (s : String) (p : UInt8 → Bool) (q : Char → Bool)
    (hhi : ∀ b : UInt8, b.toNat ≥ 128 → p b = false) (hlo : ∀ c : Char, c.toNat ≤ 127 → p (UInt8.ofNat c.toNat) = q c)
    (hqhi : ∀ c : Char, c.toNat > 127 → q c = false) : allAsciiBytes s p = s.toList.all q := by
  rw [allAsciiBytes, hasAsciiByte, not_any_not_eq_all, string_toByteArray_data, List.all_flatMap]
  congr 1; funext c; by_cases hc : c.toNat ≤ 127
  · rw [utf8EncodeChar_le_127 c hc, List.all_cons, List.all_nil, Bool.and_true]; exact hlo c hc
  · rw [hqhi c (by omega), List.all_eq_false]
    cases hne : String.utf8EncodeChar c with | nil => exact absurd hne (utf8EncodeChar_ne_nil c) | cons b _ => exact ⟨b, .head _, by rw [hhi b (utf8EncodeChar_gt_127 c (by omega) b (hne ▸ .head _))]; decide⟩

private theorem eqLowerBytesFrom_eq (s pat : String) (i : Nat) (hs : s.utf8ByteSize = pat.utf8ByteSize) :
    eqLowerBytesFrom s pat i hs = ((s.toByteArray.data.toList.drop i).map asciiLowerByte == pat.toByteArray.data.toList.drop i) := by
  fun_induction eqLowerBytesFrom s pat i hs with
  | case1 i h hm ih => rw [List.drop_eq_getElem_cons (l := s.toByteArray.data.toList) (string_bytes_len s ▸ h), List.drop_eq_getElem_cons (l := pat.toByteArray.data.toList) (string_bytes_len pat ▸ (hs ▸ h)), List.map_cons]; change _ = (asciiLowerByte (strByteAt s i h) == strByteAt pat i (hs ▸ h) && _); rw [hm, Bool.true_and, ih]; rfl
  | case2 i h hm => rw [List.drop_eq_getElem_cons (l := s.toByteArray.data.toList) (string_bytes_len s ▸ h), List.drop_eq_getElem_cons (l := pat.toByteArray.data.toList) (string_bytes_len pat ▸ (hs ▸ h)), List.map_cons]; change false = (asciiLowerByte (strByteAt s i h) == strByteAt pat i (hs ▸ h) && _); rw [Bool.eq_false_iff.2 hm]; rfl
  | case3 i h => rw [List.drop_eq_nil_of_le (as := s.toByteArray.data.toList) (Nat.le_of_not_lt (string_bytes_len s ▸ h)), List.drop_eq_nil_of_le (as := pat.toByteArray.data.toList) (Nat.le_of_not_lt (string_bytes_len pat ▸ (hs ▸ h)))]; rfl

private theorem eqLowerBytes_cons (k pat : String) (b0 : UInt8) (bs : List UInt8) (h : k.utf8ByteSize = pat.utf8ByteSize)
    (hpos : 0 < k.utf8ByteSize) (hpat : 0 < pat.utf8ByteSize := by decide) (hbs : bs = pat.toByteArray.data.toList := by rfl) (hb0 : strByteAt pat 0 hpat = b0 := by rfl) :
    (k.toByteArray.data.toList.map asciiLowerByte == bs) = (asciiLowerByte (strByteAt k 0 hpos) == b0 && eqLowerBytesFrom k pat 1 h) := by
  subst hbs; have heq := (eqLowerBytesFrom_eq k pat 0 h).symm; simp only [List.drop_zero] at heq; rw [heq]
  conv => lhs; unfold eqLowerBytesFrom
  simp only [hpos, ↓reduceDIte, hb0]; cases (asciiLowerByte (strByteAt k 0 hpos) == b0) <;> rfl

private theorem eqBytesAtLoop_eq_startsWith (h n : String) (off i : Nat) (hle : off + n.utf8ByteSize ≤ h.utf8ByteSize) :
    eqBytesAtLoop h n off i hle = Str.listStartsWith (h.toByteArray.data.toList.drop (off + i)) (n.toByteArray.data.toList.drop i) := by
  fun_induction eqBytesAtLoop h n off i hle with
  | case1 i hi hm ih => rw [List.drop_eq_getElem_cons (l := h.toByteArray.data.toList) (string_bytes_len h ▸ (by omega : off + i < h.utf8ByteSize)), List.drop_eq_getElem_cons (l := n.toByteArray.data.toList) (string_bytes_len n ▸ hi)]; change _ = (strByteAt h (off + i) (by omega) == strByteAt n i hi && _); rw [hm, Bool.true_and, show off + i + 1 = off + (i + 1) by omega, ih]
  | case2 i hi hm => rw [List.drop_eq_getElem_cons (l := h.toByteArray.data.toList) (string_bytes_len h ▸ (by omega : off + i < h.utf8ByteSize)), List.drop_eq_getElem_cons (l := n.toByteArray.data.toList) (string_bytes_len n ▸ hi)]; change false = (strByteAt h (off + i) (by omega) == strByteAt n i hi && _); rw [Bool.eq_false_iff.2 hm]; rfl
  | case3 i hi => rw [List.drop_eq_nil_of_le (as := n.toByteArray.data.toList) (Nat.le_of_not_lt (string_bytes_len n ▸ hi))]; simp only [Str.listStartsWith]

@[inline] def isUnsafeUrlByte (b : UInt8) : Bool := b ≤ 32 || b == 127

@[inline] def hasSafeAfterAsciiPrefix (s pat : String) : Bool :=
  if h : pat.utf8ByteSize + 1 ≤ s.utf8ByteSize then
    if eqBytesAtLoop s pat 0 1 (by omega) then
      let b := strByteAt s pat.utf8ByteSize (by omega); b != 47 && b != 92
    else false
  else false

def hasSafeUrlPrefixFast (s : String) : Bool :=
  let sz := s.utf8ByteSize
  if h0 : sz = 0 then false
  else
    let b0 := strByteAt s 0 (by omega)
    if b0 == 47 then
      if h1 : sz = 1 then true else let b1 := strByteAt s 1 (by omega); b1 != 47 && b1 != 92
    else if b0 == 35 || b0 == 63 then true
    else if b0 == 104 then hasSafeAfterAsciiPrefix s "https://" || hasSafeAfterAsciiPrefix s "http://"
    else if b0 == 109 then hasSafeAfterAsciiPrefix s "mailto:"
    else if b0 == 116 then hasSafeAfterAsciiPrefix s "tel:"
    else false

def isSafeUrlFast (s : String) : Bool := hasSafeUrlPrefixFast s && !hasAsciiByte s isUnsafeUrlByte

private theorem firstByte_ne_slash_bslash (c : Char) (b : UInt8) (hb : String.utf8EncodeChar c = b :: rest) :
    (b != 47 && b != 92) = (c != '/' && c != '\\') := by
  change (!(b == UInt8.ofNat '/'.toNat) && !(b == UInt8.ofNat '\\'.toNat)) = (!(c == '/') && !(c == '\\'))
  rw [firstByte_eq_ascii (by decide) b hb, firstByte_eq_ascii (by decide) b hb]

private theorem listStartsWith_utf8_ascii : ∀ (ps cs : List Char), (∀ p ∈ ps, p.toNat ≤ 127) →
    (Str.listStartsWith (cs.flatMap String.utf8EncodeChar) (ps.map fun p => UInt8.ofNat p.toNat) = true ↔ ∃ rest, cs = ps ++ rest)
  | [], cs, _ => ⟨fun _ => ⟨cs, rfl⟩, fun _ => by simp [Str.listStartsWith]⟩
  | _ :: _, [], _ => ⟨(fun h => nomatch h), fun ⟨_, h⟩ => by cases h⟩
  | p :: ps, c :: cs, hps => by
      have hp := hps p List.mem_cons_self
      cases hce : String.utf8EncodeChar c with
      | nil => exact absurd hce (utf8EncodeChar_ne_nil c)
      | cons b bt =>
          simp only [List.flatMap_cons, hce, List.cons_append, List.map_cons, Str.listStartsWith, Bool.and_eq_true, firstByte_eq_ascii hp b hce, beq_iff_eq]
          constructor
          · rintro ⟨rfl, hrest⟩; rw [utf8EncodeChar_le_127 c hp] at hce; cases hce
            obtain ⟨rest, hr⟩ := (listStartsWith_utf8_ascii ps cs fun x hx => hps x (List.mem_cons_of_mem _ hx)).1 hrest
            exact ⟨rest, congrArg (c :: ·) hr⟩
          · rintro ⟨rest, hr⟩; obtain ⟨rfl, hcs⟩ := List.cons.inj hr
            rw [utf8EncodeChar_le_127 c hp] at hce; cases hce
            exact ⟨rfl, (listStartsWith_utf8_ascii ps cs fun x hx => hps x (List.mem_cons_of_mem _ hx)).2 ⟨rest, hcs⟩⟩

private theorem hasSafeAfterAsciiPrefix_iff (s pat : String) (hpat : ∀ c ∈ pat.toList, c.toNat ≤ 127)
    (hpos : 0 < pat.utf8ByteSize) (hposS : 0 < s.utf8ByteSize) (hb0 : strByteAt s 0 hposS = strByteAt pat 0 hpos) :
    hasSafeAfterAsciiPrefix s pat = true ↔ ∃ c rest, s.toList = pat.toList ++ c :: rest ∧ (c != '/' && c != '\\') = true := by
  have hmatch (hle : 0 + pat.utf8ByteSize ≤ s.utf8ByteSize) : eqBytesAtLoop s pat 0 1 hle = true ↔ ∃ rest, s.toList = pat.toList ++ rest := by
    have hstep : eqBytesAtLoop s pat 0 0 hle = eqBytesAtLoop s pat 0 1 hle := by conv => lhs; unfold eqBytesAtLoop; simp only [hpos, ↓reduceDIte, Nat.zero_add, hb0, beq_self_eq_true, ↓reduceIte]
    rw [← hstep, eqBytesAtLoop_eq_startsWith]; simp only [Nat.add_zero, List.drop_zero, string_toByteArray_data, flatMap_utf8_ascii pat.toList hpat]; exact listStartsWith_utf8_ascii pat.toList s.toList hpat
  unfold hasSafeAfterAsciiPrefix; by_cases hle : pat.utf8ByteSize + 1 ≤ s.utf8ByteSize
  · rw [dite_eq_left hle]; cases h1 : eqBytesAtLoop s pat 0 1 (by omega)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨nofun, fun ⟨c, rest, hsl, _⟩ => by have := (hmatch (by omega)).2 ⟨c :: rest, hsl⟩; rw [h1] at this; cases this⟩
    · simp only [↓reduceIte]; obtain ⟨tail, htail⟩ := (hmatch (by omega)).1 h1
      have ⟨c, rest, b, _, hte, hce, hb, _⟩ := splitAt_head_byte ⟨pat.toList, htail, utf8Len_toList pat⟩ (by omega); subst hte; rw [hb, firstByte_ne_slash_bslash c b hce]
      exact ⟨fun hok => ⟨c, rest, htail, hok⟩, fun ⟨_, _, htail', hok⟩ => by cases List.append_cancel_left (htail.symm.trans htail'); exact hok⟩
  · rw [dite_eq_right hle]; exact ⟨nofun, fun ⟨c, _, hsl, _⟩ => by
      have : pat.utf8ByteSize + 1 ≤ s.utf8ByteSize := by rw [← utf8Len_toList s, hsl, utf8Len_append, utf8Len_cons, utf8Len_toList]; have := Char.utf8Size_pos c; omega
      omega⟩

private theorem hasSafeAfter_iff : ∀ (ps cs : List Char),
    hasSafeAfter ps cs = true ↔ ∃ c rest, cs = ps ++ c :: rest ∧ (c != '/' && c != '\\') = true
  | [], [] => ⟨nofun, fun ⟨_, _, h, _⟩ => nomatch h⟩
  | [], c :: rest => ⟨fun h => ⟨c, rest, rfl, h⟩, fun ⟨_, _, h, hok⟩ => by cases h; exact hok⟩
  | _ :: _, [] => ⟨nofun, fun ⟨_, _, h, _⟩ => nomatch h⟩
  | p :: ps, c :: cs => by
      simp only [hasSafeAfter, Bool.and_eq_true, beq_iff_eq, hasSafeAfter_iff ps cs]
      exact ⟨fun ⟨rfl, c', r', hr, hok⟩ => ⟨c', r', congrArg (c :: ·) hr, hok⟩,
             fun ⟨c', r', h, hok⟩ => let ⟨h1, h2⟩ := List.cons.inj h; ⟨h1, c', r', h2, hok⟩⟩

private theorem hasSafeUrlPrefix_other (c : Char) (r : List Char) (h : c ≠ '/' ∧ c ≠ '#' ∧ c ≠ '?' ∧ c ≠ 'h' ∧ c ≠ 'm' ∧ c ≠ 't') : hasSafeUrlPrefix (c :: r) = false := by
  unfold hasSafeUrlPrefix; split <;> first | rfl | (next he => cases (List.cons.inj he).1; rcases h with ⟨h1, h2, h3, h4, h5, h6⟩; first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6)

private theorem hasSafeUrlPrefix_eq_fast (s : String) : hasSafeUrlPrefix s.toList = hasSafeUrlPrefixFast s := by
  unfold hasSafeUrlPrefixFast; dsimp only; split
  · rw [(splitAt_nil_iff (splitAt_zero s)).2 ‹s.utf8ByteSize = 0›.symm]; rfl
  · rename_i h0; have hpos : 0 < s.utf8ByteSize := Nat.pos_of_ne_zero h0
    obtain ⟨c0, rest0, b0, _, hsl, hce0, hb0, _⟩ := splitAt_head_byte (splitAt_zero s) hpos
    have hc0 (t : Char) (ht : t.toNat ≤ 127 := by decide) : b0 = UInt8.ofNat t.toNat ↔ c0 = t := by
      have := firstByte_eq_ascii ht b0 hce0; exact ⟨fun h => beq_iff_eq.1 (this.symm.trans (beq_iff_eq.2 h)), fun h => beq_iff_eq.1 (this.trans (beq_iff_eq.2 h))⟩
    have hpat (pat : String) (ps : List Char) (hp : pat.toList = c0 :: ps) (hpatA : ∀ c ∈ pat.toList, c.toNat ≤ 127 := by decide)
        (hpPos : 0 < pat.utf8ByteSize := by decide) (hb : strByteAt s 0 hpos = strByteAt pat 0 hpPos) :
        hasSafeAfter ps rest0 = hasSafeAfterAsciiPrefix s pat := by
      apply Bool.eq_iff_iff.2; rw [hasSafeAfter_iff, hasSafeAfterAsciiPrefix_iff s pat hpatA hpPos hpos hb, hsl, hp]
      exact ⟨fun ⟨c, r, hr, hok⟩ => ⟨c, r, congrArg (c0 :: ·) hr, hok⟩, fun ⟨c, r, hr, hok⟩ => ⟨c, r, (List.cons.inj hr).2, hok⟩⟩
    rw [hb0, hsl]; split
    · obtain rfl := (hc0 '/').1 (beq_iff_eq.1 ‹_›)
      cases rest0 with
      | nil => simp [show s.utf8ByteSize = 1 by rw [← utf8Len_toList, hsl]; rfl, hasSafeUrlPrefix]
      | cons c1 r1 =>
          have hs1 := splitAt_step_ascii_one (hsl ▸ splitAt_zero s) (by decide); have ⟨hle, _⟩ := splitAt_step_char hs1; have := Char.utf8Size_pos c1; rw [dite_eq_right (by omega)]
          obtain ⟨_, _, b1, _, hcc, hce1, hb1, _⟩ := splitAt_head_byte hs1 (by omega); cases hcc; rw [hb1, firstByte_ne_slash_bslash c1 b1 hce1]; rfl
    · split; · rcases Bool.or_eq_true_iff.1 ‹_› with h | h; (obtain rfl := (hc0 '#').1 (beq_iff_eq.1 h); rfl); (obtain rfl := (hc0 '?').1 (beq_iff_eq.1 h); rfl)
      split; · obtain rfl := (hc0 'h').1 (beq_iff_eq.1 ‹_›); simp only [hasSafeUrlPrefix]
               rw [hpat "https://" ['t', 't', 'p', 's', ':', '/', '/'] rfl (hb := hb0.trans (beq_iff_eq.1 ‹_›)), hpat "http://" ['t', 't', 'p', ':', '/', '/'] rfl (hb := hb0.trans (beq_iff_eq.1 ‹_›))]
      split; · obtain rfl := (hc0 'm').1 (beq_iff_eq.1 ‹_›); exact hpat "mailto:" ['a', 'i', 'l', 't', 'o', ':'] rfl (hb := hb0.trans (beq_iff_eq.1 ‹_›))
      split; · obtain rfl := (hc0 't').1 (beq_iff_eq.1 ‹_›); exact hpat "tel:" ['e', 'l', ':'] rfl (hb := hb0.trans (beq_iff_eq.1 ‹_›))
      exact hasSafeUrlPrefix_other c0 rest0 ⟨fun e => ‹¬ (b0 == 47) = true› (beq_iff_eq.2 ((hc0 '/').2 e)),
        fun e => ‹¬ (b0 == 35 || b0 == 63) = true› (Bool.or_eq_true_iff.2 (.inl (beq_iff_eq.2 ((hc0 '#').2 e)))),
        fun e => ‹¬ (b0 == 35 || b0 == 63) = true› (Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 ((hc0 '?').2 e)))),
        fun e => ‹¬ (b0 == 104) = true› (beq_iff_eq.2 ((hc0 'h').2 e)), fun e => ‹¬ (b0 == 109) = true› (beq_iff_eq.2 ((hc0 'm').2 e)), fun e => ‹¬ (b0 == 116) = true› (beq_iff_eq.2 ((hc0 't').2 e))⟩

@[csimp] theorem isSafeUrl_eq_fast : @isSafeUrl = @isSafeUrlFast := by
  funext s; unfold isSafeUrl isSafeUrlFast; dsimp only; rw [Str.toChars_eq_toList, hasSafeUrlPrefix_eq_fast]; congr 1
  rw [hasAsciiByte_eq_any s isUnsafeUrlByte (!isSafeUrlChar ·)
    (fun b hb => by simp only [isUnsafeUrlByte, u8_ne_ge128 hb 127 (by decide), Bool.or_false, decide_eq_false_iff_not]; exact show ¬ b.toNat ≤ 32 by omega)
    (fun c hc => Bool.eq_iff_iff.2 <| by
      simp only [isUnsafeUrlByte, isSafeUrlChar, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_eq_false_iff_eq, UInt8.le_iff_toNat_le, u8_ofNat_toNat_le_127 hc, show (32 : UInt8).toNat = 32 from rfl]
      exact ⟨fun h => h.elim (fun h => .inl (by omega)) fun h => .inr (by have := congrArg UInt8.toNat h; rw [u8_ofNat_toNat_le_127 hc] at this; exact this),
             fun h => h.elim (fun h => .inl (by omega)) fun h => .inr (u8_eq_of_toNat_eq (by rw [u8_ofNat_toNat_le_127 hc]; exact h))⟩)
    (fun c hgt => by simp only [isSafeUrlChar, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]; omega), not_any_not_eq_all]

structure Url where (raw : String) (safe : isSafeUrl raw = true) deriving DecidableEq, Repr
namespace Url
def root : Url := ⟨"/", rfl⟩
instance : Inhabited Url := ⟨root⟩
instance : ToString Url := ⟨Url.raw⟩
@[simp] theorem isSafe (u : Url) : isSafeUrl u.raw = true := u.safe
def parse? (s : String) : Option Url := if h : isSafeUrl s = true then some ⟨s, h⟩ else none
@[simp] theorem parse?_isSome (s : String) : (parse? s).isSome = isSafeUrl s := by unfold parse?; split <;> rename_i h; rw [h]; rfl; rw [Bool.eq_false_iff.2 h]; rfl
end Url

/-! ## Hex Digit Helpers -/

@[inline] def hexDigitLower (n : Nat) : Char := let d := n % 16; Char.ofNat (if d < 10 then 48 + d else 87 + d)
@[inline] def hexDigitUpper (n : Nat) : Char := let d := n % 16; Char.ofNat (if d < 10 then 48 + d else 55 + d)
@[inline] def hexByteLower (n : UInt8) : UInt8 := let k := n.toUInt32; (if k < 10 then k + 48 else k + 87).toUInt8
@[inline] def unhexNat? (c : Char) : Option Nat := let n := c.toNat; if 48 ≤ n && n ≤ 57 then some (n - 48) else if 97 ≤ n && n ≤ 102 then some (n - 87) else if 65 ≤ n && n ≤ 70 then some (n - 55) else none
@[inline] def unhexByteVal (b : UInt8) : UInt8 :=
  if 48 ≤ b && b ≤ 57 then (b.toUInt32 - 48).toUInt8 else if 97 ≤ b && b ≤ 102 then (b.toUInt32 - 87).toUInt8 else if 65 ≤ b && b ≤ 70 then (b.toUInt32 - 55).toUInt8 else 255
theorem unhexNat?_hexDigitLower {d : Nat} (hd : d < 16) : unhexNat? (hexDigitLower d) = some d := (by decide : ∀ x : Fin 16, unhexNat? (hexDigitLower x.val) = some x.val) ⟨d, hd⟩
theorem unhexNat?_hexDigitUpper {d : Nat} (hd : d < 16) : unhexNat? (hexDigitUpper d) = some d := (by decide : ∀ x : Fin 16, unhexNat? (hexDigitUpper x.val) = some x.val) ⟨d, hd⟩
theorem hexByteLower_utf8_digit (d : Nat) (hd : d < 16) : String.utf8EncodeChar (hexDigitLower d) = [hexByteLower (UInt8.ofNat d)] := (by decide : ∀ x : Fin 16, String.utf8EncodeChar (hexDigitLower x.val) = [hexByteLower (UInt8.ofNat x.val)]) ⟨d, hd⟩
theorem unhexByteVal_spec (b : UInt8) :
    (unhexByteVal b < 16 → b.toNat ≤ 127 ∧ unhexNat? (Char.ofNat b.toNat) = some (unhexByteVal b).toNat) ∧ (b.toNat ≤ 127 → unhexByteVal b ≥ 16 → unhexNat? (Char.ofNat b.toNat) = none) := by
  by_cases hle : b.toNat ≤ 127
  · revert b hle; exact u8_forall_le127 (by decide)
  · have h255 : unhexByteVal b = 255 := by unfold unhexByteVal; simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]; rw [ite_eq_right (fun h => by have : b.toNat ≤ 57 := h.2; omega), ite_eq_right (fun h => by have : b.toNat ≤ 102 := h.2; omega), ite_eq_right (fun h => by have : b.toNat ≤ 70 := h.2; omega)]
    exact ⟨fun h => absurd (h255 ▸ h) (by decide), fun h => absurd h hle⟩

theorem list_takeWhile_eq_self {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = true) → xs.takeWhile p = xs
  | [], _ => rfl
  | x :: xs, h => by simp [h x List.mem_cons_self, list_takeWhile_eq_self p fun y hy => h y (List.mem_cons_of_mem _ hy)]

def containsCloseSeqLoop (afterLt : Bool) : List Char → Bool
  | [] => false | c :: cs => (afterLt && c == '/') || containsCloseSeqLoop (c == '<') cs

def containsCloseSeq (cs : List Char) : Bool := containsCloseSeqLoop false cs

def escapeCloseSeqLoop (afterLt : Bool) : List Char → List Char
  | [] => []
  | c :: cs => if afterLt && c == '/' then '\\' :: '/' :: escapeCloseSeqLoop false cs else c :: escapeCloseSeqLoop (c == '<') cs

def escapeRawText (s : String) : String :=
  if !containsCloseSeq (Str.toChars s) then s else Str.ofListFast (escapeCloseSeqLoop false (Str.toChars s))

def escapeCloseSeqBytesSpec (afterLt : Bool) : List UInt8 → List UInt8
  | [] => []
  | b :: bs => if afterLt && b == 47 then 92 :: 47 :: escapeCloseSeqBytesSpec false bs else b :: escapeCloseSeqBytesSpec (b == 60) bs

@[inline] def copySliceAppend (src : ByteArray) (segStart stop : Nat) (acc : ByteArray) : ByteArray :=
  src.copySlice segStart acc acc.size (stop - segStart) false

def hasCloseSeqStrLoop (s : String) (i : Nat) (afterLt : Bool) : Bool :=
  if h : i < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨i⟩ h
    if afterLt && b == 47 then true else hasCloseSeqStrLoop s (i + 1) (b == 60)
  else false
termination_by s.utf8ByteSize - i
decreasing_by exact Nat.sub_succ_lt_self s.utf8ByteSize i h

def escapeRawBytesLoop (ba : ByteArray) (segStart i : Nat) (afterLt : Bool) (acc : ByteArray) : ByteArray :=
  if h : i < ba.size then
    let b := ba[i]
    if afterLt && b == 47 then escapeRawBytesLoop ba i (i + 1) false ((copySliceAppend ba segStart i acc).push 92)
    else escapeRawBytesLoop ba segStart (i + 1) (b == 60) acc
  else copySliceAppend ba segStart ba.size acc
termination_by ba.size - i
decreasing_by all_goals exact Nat.sub_succ_lt_self ba.size i h

/-- Appends the UTF-8 bytes of `escapeRawText s` directly into `acc` in a single pass. -/
def escapeRawTextBytesInto (acc : ByteArray) (s : String) : ByteArray := escapeRawBytesLoop s.toUTF8 0 0 false acc

inductive Attr (msg : Type) where
  | cls (name : String)
  | attr (key value : String)
  | flag (key : String) (present : Bool)
  | key (k : String)
  | on (event : String) (m : msg)
  | onValue (event : String) (decode : String → msg)
  | localCell (key component : String) (init? : Option String) (props : String) (bubble : String → Option msg)
  | signalBind (name : String)
  | signalAttr (name attr value : String)
  | signalOn (name event : String) (m : msg)

inductive Html (msg : Type) where
  | text (content : String)
  | element (tag : String) (attrs : List (Attr msg)) (children : List (Html msg))

def Attr.empty : Attr msg := .cls ""
abbrev Html.empty : Html msg := .text ""
def Html.ofOption : Option (Html msg) → Html msg | some h => h | none => .text ""
@[simp] theorem toString_string (s : String) : toString s = s := rfl

def Attr.isSignalBind : Attr msg → Bool | .signalBind _ => true | _ => false

def Attr.canonical : Attr msg → Option (Attr msg)
  | .key _ | .signalBind _ => none
  | .signalAttr _ k v      => some (.attr k v)
  | .signalOn _ e m        => some (.on e m)
  | .cls name              => some (.attr "class" name)
  | a                      => some a

private theorem fn_ite {α β : Type _} (f : α → β) (c : Prop) [Decidable c] (a b : α) :
    f (if c then a else b) = if c then f a else f b := by split <;> rfl
private theorem bool_ite_intro {α : Type _} (f : α → Bool) (v : Bool) (c : Prop) [Decidable c] (a b : α)
    (ht : c → f a = v) (hf : ¬c → f b = v) : f (if c then a else b) = v := by by_cases hc : c <;> simp [hc, ht, hf]
private theorem bool_dite_intro {α : Type _} (f : α → Bool) (v : Bool) (c : Prop) [Decidable c]
    (a : c → α) (b : ¬c → α) (ht : ∀ h, f (a h) = v) (hf : ∀ h, f (b h) = v) :
    f (dite c a b) = v := by by_cases hc : c <;> simp [hc, ht, hf]

@[simp] theorem Attr.isSignalBind_ite (c : Prop) [Decidable c] (a b : Attr msg) : (if c then a else b).isSignalBind = if c then a.isSignalBind else b.isSignalBind := fn_ite Attr.isSignalBind c a b
@[simp] theorem Attr.canonical_ite (c : Prop) [Decidable c] (a b : Attr msg) : (if c then a else b).canonical = if c then a.canonical else b.canonical := fn_ite Attr.canonical c a b
@[simp] theorem Option.ite_some {α : Type _} (c : Prop) [Decidable c] (a b : α) :
    (if c then some a else some b) = some (if c then a else b) := (fn_ite some c a b).symm
@[simp] theorem List.filterMap_ite {α β : Type _} (f : α → Option β) (c : Prop) [Decidable c] (a b : List α) :
    (if c then a else b).filterMap f = if c then a.filterMap f else b.filterMap f := fn_ite (List.filterMap f) c a b

instance : Inhabited (Attr msg) := ⟨.cls ""⟩
instance : Inhabited (Html msg) := ⟨.text ""⟩
instance : Coe String (Html msg) := ⟨.text⟩
instance : Coe String (List (Html msg)) := ⟨([·])⟩
instance : Coe Nat (Html msg) := ⟨fun n => .text (toString n)⟩
instance : Coe Int (Html msg) := ⟨fun n => .text (toString n)⟩
instance : Coe Float (Html msg) := ⟨fun n => .text (toString n)⟩
instance : Coe (Option (Html msg)) (Html msg) := ⟨Html.ofOption⟩
instance : Coe (Array (Html msg)) (List (Html msg)) := ⟨Array.toList⟩

def Attr.map (f : α → β) : Attr α → Attr β
  | .cls n => .cls n | .attr k v => .attr k v | .flag k p => .flag k p | .key k => .key k
  | .on e m => .on e (f m) | .onValue e h => .onValue e (f ∘ h)
  | .localCell k c i p b => .localCell k c i p (fun s => (b s).map f)
  | .signalBind n => .signalBind n | .signalAttr n a v => .signalAttr n a v | .signalOn n e m => .signalOn n e (f m)

mutual
  def Html.mapAttrs (f : Attr α → Attr β) : Html α → Html β
    | .text s => .text s | .element tag attrs children => .element tag (attrs.map f) (Html.mapAttrsList f children)
  def Html.mapAttrsList (f : Attr α → Attr β) : List (Html α) → List (Html β)
    | [] => [] | c :: cs => Html.mapAttrs f c :: Html.mapAttrsList f cs
end

def Html.map (f : α → β) : Html α → Html β := Html.mapAttrs (Attr.map f)
def Html.mapChildren (f : α → β) : List (Html α) → List (Html β) := Html.mapAttrsList (Attr.map f)

def Attr.prefixSignal (pfx : String) : Attr msg → Attr msg
  | .signalBind n => .signalBind (pfx ++ n) | .signalAttr n a v => .signalAttr (pfx ++ n) a v
  | .signalOn n e m => .signalOn (pfx ++ n) e m | other => other

def Html.prefixSignals (pfx : String) : Html msg → Html msg := Html.mapAttrs (Attr.prefixSignal pfx)
def Html.prefixSignalsList (pfx : String) : List (Html msg) → List (Html msg) := Html.mapAttrsList (Attr.prefixSignal pfx)

@[inline] def isKeyChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c == ':' || c == '.'
def asciiLowerChar (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def asciiLower (s : String) : String := Str.ofListFast ((Str.toChars s).map asciiLowerChar)
def hasOnPrefix : List Char → Bool | 'o' :: 'n' :: _ => true | _ => false
def isSrcdocChars (cs : List Char) : Bool := cs == ['s', 'r', 'c', 'd', 'o', 'c']
@[simp] theorem isSrcdocChars_of_asciiLower {k : String} (h : asciiLower k = "srcdoc") :
    isSrcdocChars (k.toList.map asciiLowerChar) = true := by
  have := congrArg String.toList h; rw [asciiLower, Str.ofListFast_eq, String.toList_ofList, Str.toChars_eq_toList] at this; rw [this]; rfl
def isSafeRenderedKey (k : String) : Bool :=
  let low := (Str.toChars k).map asciiLowerChar
  !low.isEmpty && !hasOnPrefix low && !isSrcdocChars low
def isSafeAttrName (k : String) : Bool := (Str.toChars k).all isKeyChar && isSafeRenderedKey k

@[inline] def isKeyByte (b : UInt8) : Bool :=
  (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90) || (48 ≤ b && b ≤ 57) || b == 45 || b == 95 || b == 58 || b == 46

theorem allAsciiBytes_isKeyByte (s : String) : allAsciiBytes s isKeyByte = s.toList.all isKeyChar :=
  allAsciiBytes_eq_all s isKeyByte isKeyChar
    (fun b hb => by simp only [isKeyByte, u8_ne_ge128 hb 45 (by decide), u8_ne_ge128 hb 95 (by decide), u8_ne_ge128 hb 58 (by decide), u8_ne_ge128 hb 46 (by decide), Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨.inr (show ¬ b.toNat ≤ 122 by omega), .inr (show ¬ b.toNat ≤ 90 by omega)⟩, .inr (show ¬ b.toNat ≤ 57 by omega)⟩)
    (char_forall_le127 (by decide))
    (fun c hgt => by
      have hne (t : Char) (ht : t.toNat ≤ 127) : (c == t) = false := beq_eq_false_iff_ne.2 fun h => by subst h; omega
      simp only [isKeyChar, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, hne '-' (by decide), hne '_' (by decide), hne ':' (by decide), hne '.' (by decide), Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      change (((¬ (65 ≤ c.toNat ∧ c.toNat ≤ 90)) ∧ (¬ 97 ≤ c.toNat ∨ ¬ c.toNat ≤ 122)) ∧ (¬ 48 ≤ c.toNat ∨ ¬ c.toNat ≤ 57)); omega)

def isSafeRenderedKeyFast (k : String) : Bool :=
  let sz := k.utf8ByteSize
  if h0 : sz = 0 then false
  else if h2 : 2 ≤ sz then
    let b0 := asciiLowerByte (strByteAt k 0 (by omega))
    if b0 == 111 && asciiLowerByte (strByteAt k 1 (by omega)) == 110 then false
    else if h6 : sz = 6 then !(b0 == 115 && eqLowerBytesFrom k "srcdoc" 1 h6) else true
  else true

def isSafeAttrNameFast (k : String) : Bool := allAsciiBytes k isKeyByte && isSafeRenderedKeyFast k

private theorem asciiLowerChar_hi {c : Char} (h : c.toNat > 127) : asciiLowerChar c = c := by
  unfold asciiLowerChar; rw [ite_eq_right]; simp only [Bool.and_eq_true, decide_eq_true_eq]; intro h'; have : c.toNat ≤ 90 := h'.2; omega

private theorem asciiLowerByte_firstByte_eq {c t : Char} (ht : t.toNat ≤ 127) (b : UInt8)
    (hb : String.utf8EncodeChar c = b :: rest) : (asciiLowerByte b == UInt8.ofNat t.toNat) = (asciiLowerChar c == t) := by
  by_cases hc : c.toNat ≤ 127
  · rw [utf8EncodeChar_le_127 c hc] at hb; cases hb
    have ⟨h1, h2⟩ : asciiLowerByte (UInt8.ofNat c.toNat) = UInt8.ofNat (asciiLowerChar c).toNat ∧ (asciiLowerChar c).toNat ≤ 127 := by apply char_forall_le127 _ c hc; decide
    rw [h1]; exact firstByte_eq_ascii ht _ (utf8EncodeChar_le_127 _ h2)
  · have hge := utf8EncodeChar_gt_127 c (by omega) b (hb ▸ .head _)
    rw [show asciiLowerByte b = b by unfold asciiLowerByte; rw [ite_eq_right]; simp only [Bool.and_eq_true, decide_eq_true_eq]; intro h; have : b.toNat ≤ 90 := h.2; omega, asciiLowerChar_hi (by omega)]; exact firstByte_eq_ascii ht b hb

private theorem map_asciiLowerByte_eq_ascii : ∀ (cs ts : List Char), (∀ t ∈ ts, t.toNat ≤ 127) →
    ((cs.flatMap String.utf8EncodeChar).map asciiLowerByte == ts.map (fun t => UInt8.ofNat t.toNat)) = (cs.map asciiLowerChar == ts)
  | [], [], _ | [], _ :: _, _ => rfl
  | c :: _, [], _ => by cases h : String.utf8EncodeChar c with | nil => exact absurd h (utf8EncodeChar_ne_nil c) | cons _ _ => simp [List.flatMap_cons, h]
  | c :: cs, t :: ts, hts => by
      have ht := hts t List.mem_cons_self
      cases hce : String.utf8EncodeChar c with | nil => exact absurd hce (utf8EncodeChar_ne_nil c) | cons b bt =>
        simp only [List.flatMap_cons, hce, List.cons_append, List.map_cons]
        change ((asciiLowerByte b == UInt8.ofNat t.toNat) && _) = ((asciiLowerChar c == t) && _)
        rw [asciiLowerByte_firstByte_eq ht b hce]
        cases hmatch : (asciiLowerChar c == t)
        · simp
        · have hcle : c.toNat ≤ 127 := by by_cases hc : c.toNat ≤ 127; exact hc; rw [asciiLowerChar_hi (by omega), beq_iff_eq] at hmatch; subst hmatch; omega
          rw [utf8EncodeChar_le_127 c hcle] at hce; cases hce; simp only [Bool.true_and]
          exact map_asciiLowerByte_eq_ascii cs ts fun x hx => hts x (List.mem_cons_of_mem _ hx)

@[csimp] theorem isSafeRenderedKey_eq_fast : @isSafeRenderedKey = @isSafeRenderedKeyFast := by
  funext k; unfold isSafeRenderedKey isSafeRenderedKeyFast; dsimp only; rw [Str.toChars_eq_toList]; split
  · rename_i h0; rw [(splitAt_nil_iff (splitAt_zero k)).2 h0.symm]; rfl
  · rename_i h0; obtain ⟨c0, rest0, b0, _, hkl, hce0, hb0, _⟩ := splitAt_head_byte (splitAt_zero k) (Nat.pos_of_ne_zero h0)
    have hsrc : isSrcdocChars ((c0 :: rest0).map asciiLowerChar) = (k.toByteArray.data.toList.map asciiLowerByte == "srcdoc".toByteArray.data.toList) := by
      have hm := map_asciiLowerByte_eq_ascii k.toList ['s', 'r', 'c', 'd', 'o', 'c'] (by decide); rw [← string_toByteArray_data, hkl] at hm; exact hm.symm
    split
    · rename_i h2
      have hon : (asciiLowerByte (strByteAt k 0 (by omega)) == 111 && asciiLowerByte (strByteAt k 1 (by omega)) == 110) = hasOnPrefix ((c0 :: rest0).map asciiLowerChar) := by
        rw [hb0, show (111 : UInt8) = UInt8.ofNat 'o'.toNat from rfl, asciiLowerByte_firstByte_eq (t := 'o') (by decide) b0 hce0]
        cases ho : (asciiLowerChar c0 == 'o')
        · simp only [Bool.false_and, List.map_cons]; cases rest0 with | nil => simp [hasOnPrefix] | cons _ _ => simp only [List.map_cons, hasOnPrefix]; split <;> first | rfl | (next _ _ heq => rw [(List.cons.inj heq).1] at ho; cases ho)
        · have hc0le : c0.toNat ≤ 127 := by by_cases hc : c0.toNat ≤ 127; exact hc; rw [asciiLowerChar_hi (by omega), beq_iff_eq] at ho; subst ho; exact absurd (by decide : 'o'.toNat ≤ 127) hc
          obtain ⟨c1, r1, b1, _, hr0, hce1, hb1, _⟩ := splitAt_head_byte (splitAt_step_ascii_one (hkl ▸ splitAt_zero k) hc0le) (by omega)
          subst hr0; rw [hb1, Bool.true_and, show (110 : UInt8) = UInt8.ofNat 'n'.toNat from rfl, asciiLowerByte_firstByte_eq (t := 'n') (by decide) b1 hce1, List.map_cons, List.map_cons, beq_iff_eq.1 ho]
          cases hn : (asciiLowerChar c1 == 'n'); · simp only [hasOnPrefix]; split <;> first | rfl | (next _ _ heq => rw [(List.cons.inj (List.cons.inj heq).2).1] at hn; cases hn)
          rw [beq_iff_eq.1 hn]; rfl
      rw [hkl, hon]; cases hasOnPrefix ((c0 :: rest0).map asciiLowerChar); rotate_left; · simp
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; split
      · rename_i h6; rw [hsrc, eqLowerBytes_cons k "srcdoc" 115 _ h6 (by omega) (by decide) rfl rfl]; rfl
      · rename_i h6; rw [hsrc, beq_eq_false_iff_ne.2 fun h => h6 (by have := congrArg List.length h; simp only [List.length_map, string_bytes_len] at this; exact this)]; rfl
    · rename_i h2; have hrest : rest0 = [] := by
        have hsz1 : utf8Len (c0 :: rest0) = 1 := by rw [← hkl, utf8Len_toList]; omega
        cases rest0 with | nil => rfl | cons c1 _ => simp only [utf8Len_cons] at hsz1; have := Char.utf8Size_pos c0; have := Char.utf8Size_pos c1; omega
      subst hrest; rw [hkl]; simp [hasOnPrefix, isSrcdocChars]

@[csimp] theorem isSafeAttrName_eq_fast : @isSafeAttrName = @isSafeAttrNameFast := by
  funext k; simp only [isSafeAttrName, isSafeAttrNameFast, Str.toChars_eq_toList, allAsciiBytes_isKeyByte, isSafeRenderedKey_eq_fast]

def isUrlAttrName (k : String) : Bool :=
  let b := k.toByteArray.data.toList.map asciiLowerByte
  match k.utf8ByteSize with
  | 3 => b == [115, 114, 99]
  | 4 => b == [104, 114, 101, 102] || b == [100, 97, 116, 97] || b == [99, 105, 116, 101]
  | 6 => b == [97, 99, 116, 105, 111, 110] || b == [112, 111, 115, 116, 101, 114] || b == [115, 114, 99, 115, 101, 116]
  | 10 => b == [102, 111, 114, 109, 97, 99, 116, 105, 111, 110] || b == [120, 108, 105, 110, 107, 58, 104, 114, 101, 102]
  | _ => false

def isUrlAttrNameFast (k : String) : Bool :=
  let sz := k.utf8ByteSize
  if h : sz = 3 then eqLowerBytesFrom k "src" 0 h
  else if h : sz = 4 then let b0 := asciiLowerByte (strByteAt k 0 (by omega)); if b0 == 104 then eqLowerBytesFrom k "href" 1 h else if b0 == 100 then eqLowerBytesFrom k "data" 1 h else if b0 == 99 then eqLowerBytesFrom k "cite" 1 h else false
  else if h : sz = 6 then let b0 := asciiLowerByte (strByteAt k 0 (by omega)); if b0 == 97 then eqLowerBytesFrom k "action" 1 h else if b0 == 112 then eqLowerBytesFrom k "poster" 1 h else if b0 == 115 then eqLowerBytesFrom k "srcset" 1 h else false
  else if h : sz = 10 then let b0 := asciiLowerByte (strByteAt k 0 (by omega)); if b0 == 102 then eqLowerBytesFrom k "formaction" 1 h else if b0 == 120 then eqLowerBytesFrom k "xlink:href" 1 h else false
  else false

private theorem ite_or2 {x a b : UInt8} {p q : Bool} (hab : a ≠ b := by decide) : ((x == a && p) || (x == b && q)) = (if x == a then p else if x == b then q else false) := by
  by_cases h1 : x = a; · subst h1; simp [beq_eq_false_iff_ne.2 hab]
  rw [beq_eq_false_iff_ne.2 h1]; by_cases h2 : x = b <;> simp [*]
private theorem ite_or3 {x a b c : UInt8} {p q r : Bool} (hab : a ≠ b := by decide) (hac : a ≠ c := by decide) (hbc : b ≠ c := by decide) : ((x == a && p) || (x == b && q) || (x == c && r)) = (if x == a then p else if x == b then q else if x == c then r else false) := by
  by_cases h1 : x = a; · subst h1; simp [beq_eq_false_iff_ne.2 hab, beq_eq_false_iff_ne.2 hac]
  rw [beq_eq_false_iff_ne.2 h1]; simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; exact ite_or2 hbc

@[csimp] theorem isUrlAttrName_eq_fast : @isUrlAttrName = @isUrlAttrNameFast := by
  funext k; unfold isUrlAttrName isUrlAttrNameFast; dsimp only
  by_cases h3 : k.utf8ByteSize = 3; · rw [dite_eq_left h3]; simp only [h3]; exact (eqLowerBytesFrom_eq k "src" 0 h3).symm
  rw [dite_eq_right h3]; by_cases h4 : k.utf8ByteSize = 4
  · rw [dite_eq_left h4]; simp only [h4]; rw [eqLowerBytes_cons k "href" 104 _ h4 (by omega), eqLowerBytes_cons k "data" 100 _ h4 (by omega), eqLowerBytes_cons k "cite" 99 _ h4 (by omega)]; exact ite_or3
  rw [dite_eq_right h4]; by_cases h6 : k.utf8ByteSize = 6
  · rw [dite_eq_left h6]; simp only [h6]; rw [eqLowerBytes_cons k "action" 97 _ h6 (by omega), eqLowerBytes_cons k "poster" 112 _ h6 (by omega), eqLowerBytes_cons k "srcset" 115 _ h6 (by omega)]; exact ite_or3
  rw [dite_eq_right h6]; by_cases h10 : k.utf8ByteSize = 10
  · rw [dite_eq_left h10]; simp only [h10]; rw [eqLowerBytes_cons k "formaction" 102 _ h10 (by omega), eqLowerBytes_cons k "xlink:href" 120 _ h10 (by omega)]; exact ite_or2
  rw [dite_eq_right h10]; split <;> first | rfl | (exfalso; omega)

def Attr.validKeyValue (k v : String) : Bool := isSafeAttrName k && (!isUrlAttrName k || isSafeUrl v)

def Attr.valid : Attr msg → Bool
  | .cls _ | .key _ | .localCell .. | .signalBind _ => true
  | .attr k v | .signalAttr _ k v                   => Attr.validKeyValue k v
  | .flag k _ | .on k _ | .onValue k _ | .signalOn _ k _ => isSafeAttrName k

def Attr.validList : List (Attr msg) → Bool | [] => true | a :: as => a.valid && Attr.validList as
def Attr.isLocalCell : Attr msg → Bool | .localCell .. => true | _ => false
def Attr.hasLocalCell : List (Attr msg) → Bool | [] => false | a :: rest => a.isLocalCell || Attr.hasLocalCell rest

local macro "attr_ctor_simp" tv:ident tl:ident bs:bracketedBinder* " | " a:term " => " vr:term " , " lr:term : command =>
  `(@[simp] theorem $tv $bs* : ($a).valid = $vr := rfl
    @[simp] theorem $tl $bs* : ($a).isLocalCell = $lr := rfl)

section AttrCtorSimp
variable {msg : Type}
attr_ctor_simp Attr.valid_cls Attr.isLocalCell_cls (n : String) | (Attr.cls n : Attr msg) => true , false
attr_ctor_simp Attr.valid_attr Attr.isLocalCell_attr (k v : String) | (Attr.attr k v : Attr msg) => Attr.validKeyValue k v , false
attr_ctor_simp Attr.valid_flag Attr.isLocalCell_flag (k : String) (p : Bool) | (Attr.flag k p : Attr msg) => isSafeAttrName k , false
attr_ctor_simp Attr.valid_key Attr.isLocalCell_key (n : String) | (Attr.key n : Attr msg) => true , false
attr_ctor_simp Attr.valid_on Attr.isLocalCell_on (e : String) (m : msg) | Attr.on e m => isSafeAttrName e , false
attr_ctor_simp Attr.valid_onValue Attr.isLocalCell_onValue (e : String) (f : String → msg) | Attr.onValue e f => isSafeAttrName e , false
attr_ctor_simp Attr.valid_localCell Attr.isLocalCell_localCell (k c : String) (i : Option String) (p : String) (b : String → Option msg) | Attr.localCell k c i p b => true , true
attr_ctor_simp Attr.valid_signalBind Attr.isLocalCell_signalBind (n : String) | (Attr.signalBind n : Attr msg) => true , false
attr_ctor_simp Attr.valid_signalAttr Attr.isLocalCell_signalAttr (n a v : String) | (Attr.signalAttr n a v : Attr msg) => Attr.validKeyValue a v , false
attr_ctor_simp Attr.valid_signalOn Attr.isLocalCell_signalOn (n e : String) (m : msg) | Attr.signalOn n e m => isSafeAttrName e , false
end AttrCtorSimp

def voidTags : List String := ["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"]
def isVoidTag (tag : String) : Bool := voidTags.contains tag

def isVoidTagFast (tag : String) : Bool :=
  match tag.utf8ByteSize with
  | 2 => tag == "br" || tag == "hr" | 3 => tag == "col" || tag == "img" || tag == "wbr"
  | 4 => tag == "area" || tag == "base" || tag == "link" || tag == "meta"
  | 5 => tag == "embed" || tag == "input" || tag == "track" | 6 => tag == "source" | _ => false

def isSafeTagName (tag : String) : Bool := let cs := Str.toChars tag; !cs.isEmpty && cs.all (fun c => c.isAlphanum || c == '-')
def isForbiddenTag (tag : String) : Bool :=
  let b := tag.toByteArray.data.toList.map asciiLowerByte
  match tag.utf8ByteSize with
  | 4 => b == [98, 97, 115, 101]
  | 5 => b == [101, 109, 98, 101, 100]
  | 6 => b == [115, 99, 114, 105, 112, 116] || b == [97, 112, 112, 108, 101, 116] || b == [111, 98, 106, 101, 99, 116]
  | _ => false
def isForbiddenTagFast (tag : String) : Bool :=
  let sz := tag.utf8ByteSize
  if h : sz = 4 then eqLowerBytesFrom tag "base" 0 h
  else if h : sz = 5 then eqLowerBytesFrom tag "embed" 0 h
  else if h : sz = 6 then
    let b0 := asciiLowerByte (strByteAt tag 0 (by omega))
    if b0 == 115 then eqLowerBytesFrom tag "script" 1 h else if b0 == 97 then eqLowerBytesFrom tag "applet" 1 h else if b0 == 111 then eqLowerBytesFrom tag "object" 1 h else false
  else false
@[csimp] theorem isForbiddenTag_eq_fast : @isForbiddenTag = @isForbiddenTagFast := by
  funext tag; unfold isForbiddenTag isForbiddenTagFast; dsimp only
  by_cases h4 : tag.utf8ByteSize = 4; · rw [dite_eq_left h4]; simp only [h4]; exact (eqLowerBytesFrom_eq tag "base" 0 h4).symm
  rw [dite_eq_right h4]; by_cases h5 : tag.utf8ByteSize = 5; · rw [dite_eq_left h5]; simp only [h5]; exact (eqLowerBytesFrom_eq tag "embed" 0 h5).symm
  rw [dite_eq_right h5]; by_cases h6 : tag.utf8ByteSize = 6
  · rw [dite_eq_left h6]; simp only [h6]; rw [eqLowerBytes_cons tag "script" 115 _ h6 (by omega), eqLowerBytes_cons tag "applet" 97 _ h6 (by omega), eqLowerBytes_cons tag "object" 111 _ h6 (by omega)]; exact ite_or3
  rw [dite_eq_right h6]; split <;> first | rfl | (exfalso; omega)
def isStyleTag (tag : String) : Bool :=
  tag.utf8ByteSize == 5 && tag.toByteArray.data.toList.map asciiLowerByte == [115, 116, 121, 108, 101]
def isStyleTagFast (tag : String) : Bool := if h : tag.utf8ByteSize = 5 then eqLowerBytesFrom tag "style" 0 h else false
@[csimp] theorem isStyleTag_eq_fast : @isStyleTag = @isStyleTagFast := by
  funext tag; unfold isStyleTag isStyleTagFast
  by_cases h5 : tag.utf8ByteSize = 5
  · rw [dite_eq_left h5, beq_iff_eq.2 h5, Bool.true_and]; exact (eqLowerBytesFrom_eq tag "style" 0 h5).symm
  · rw [dite_eq_right h5, beq_eq_false_iff_ne.2 h5, Bool.false_and]
def isRawTextTag (tag : String) : Bool :=
  let b := tag.toByteArray.data.toList.map asciiLowerByte
  match tag.utf8ByteSize with
  | 5 => b == [115, 116, 121, 108, 101]
  | 6 => b == [115, 99, 114, 105, 112, 116]
  | _ => false
def isRawTextTagFast (tag : String) : Bool :=
  if h : tag.utf8ByteSize = 5 then eqLowerBytesFrom tag "style" 0 h else if h : tag.utf8ByteSize = 6 then eqLowerBytesFrom tag "script" 0 h else false
@[csimp] theorem isRawTextTag_eq_fast : @isRawTextTag = @isRawTextTagFast := by
  funext tag; unfold isRawTextTag isRawTextTagFast; dsimp only
  by_cases h5 : tag.utf8ByteSize = 5; · rw [dite_eq_left h5]; simp only [h5]; exact (eqLowerBytesFrom_eq tag "style" 0 h5).symm
  rw [dite_eq_right h5]; by_cases h6 : tag.utf8ByteSize = 6; · rw [dite_eq_left h6]; simp only [h6]; exact (eqLowerBytesFrom_eq tag "script" 0 h6).symm
  rw [dite_eq_right h6]; split <;> first | rfl | (exfalso; omega)
def isHeadingTag (tag : String) : Bool :=
  tag.utf8ByteSize == 2 && match tag.toByteArray.data.toList with | [104, b] => 49 ≤ b && b ≤ 54 | _ => false
def closesPTag (tag : String) : Bool :=
  match tag.utf8ByteSize with
  | 1 => tag == "p" | 2 => tag == "dl" || tag == "hr" || tag == "ol" || tag == "ul" || isHeadingTag tag
  | 3 => tag == "div" || tag == "nav" || tag == "pre" | 4 => tag == "form" || tag == "main" || tag == "menu"
  | 5 => tag == "aside" || tag == "table" | 8 => tag == "fieldset" | 10 => tag == "blockquote" || tag == "figcaption"
  | 6 => tag == "figure" || tag == "footer" || tag == "header" || tag == "hgroup" || tag == "search"
  | 7 => tag == "address" || tag == "article" || tag == "details" || tag == "section" | _ => false
def isInteractiveTag (tag : String) : Bool :=
  match tag.utf8ByteSize with
  | 1 => tag == "a" | 5 => tag == "input"
  | 6 => tag == "button" || tag == "select" | 7 => tag == "details" || tag == "summary"
  | 8 => tag == "textarea" | _ => false
def isContextOnlyTag (tag : String) : Bool :=
  match tag.utf8ByteSize with
  | 2 => tag == "li" || tag == "dt" || tag == "dd" || tag == "tr" || tag == "td" || tag == "th"
  | 3 => tag == "col" | 5 => tag == "thead" || tag == "tbody" || tag == "tfoot"
  | 6 => tag == "option" | 7 => tag == "caption" | 8 => tag == "colgroup" || tag == "optgroup" | _ => false

inductive TagMode where | normal | ulOl | dl | table | colgroup | tableSection | tableRow | select | optgroup | option | rawStyle | textarea | svg deriving DecidableEq, Repr
structure HtmlCtx where (mode : TagMode := .normal) (inP interactive inForm : Bool := false) deriving DecidableEq, Repr

def stepHtmlCtx (ctx : HtmlCtx) (tag : String) : Option HtmlCtx :=
  if !isSafeTagName tag || isForbiddenTag tag then none
  else match ctx.mode with
    | .svg => some (if tag == "foreignObject" then {} else { ctx with mode := .svg })
    | .option | .textarea | .rawStyle => none
    | .ulOl => if tag == "li" then some { ctx with mode := .normal, inP := false } else none
    | .dl => if tag == "dt" || tag == "dd" then some { ctx with mode := .normal, inP := false } else none
    | .table => if tag == "caption" then some { ctx with mode := .normal, inP := false } else if tag == "colgroup" then some { ctx with mode := .colgroup, inP := false } else if tag == "thead" || tag == "tbody" || tag == "tfoot" then some { ctx with mode := .tableSection, inP := false } else none
    | .colgroup => if tag == "col" then some { ctx with mode := .normal } else none
    | .tableSection => if tag == "tr" then some { ctx with mode := .tableRow, inP := false } else none
    | .tableRow => if tag == "td" || tag == "th" then some { ctx with mode := .normal, inP := false } else none
    | .select => if tag == "option" then some { ctx with mode := .option } else if tag == "optgroup" then some { ctx with mode := .optgroup } else none
    | .optgroup => if tag == "option" then some { ctx with mode := .option } else none
    | .normal =>
        if isContextOnlyTag tag || (ctx.inP && closesPTag tag) || (ctx.interactive && (isInteractiveTag tag || tag == "label" || tag == "form")) || (ctx.inForm && tag == "form") then none
        else if tag == "svg" then some { ctx with mode := .svg } else if isStyleTag tag then some { ctx with mode := .rawStyle }
        else if tag == "textarea" then some { ctx with mode := .textarea, interactive := true } else if tag == "select" then some { ctx with mode := .select, interactive := true }
        else if tag == "ul" || tag == "ol" then some { ctx with mode := .ulOl } else if tag == "dl" then some { ctx with mode := .dl } else if tag == "table" then some { ctx with mode := .table }
        else some { mode := .normal, inP := ctx.inP || tag == "p" || isHeadingTag tag, interactive := ctx.interactive || tag == "a" || tag == "button" || tag == "summary", inForm := ctx.inForm || tag == "form" }

def validTextIn (ctx : HtmlCtx) (s : String) : Bool := match ctx.mode with | .normal | .option | .textarea | .svg => true | .rawStyle => !containsCloseSeq (Str.toChars s) | _ => s == ""

@[csimp] theorem isVoidTag_eq_fast : @isVoidTag = @isVoidTagFast := by
  funext tag; apply Bool.eq_iff_iff.2; constructor
  · intro h; have hm := List.contains_iff_mem.1 h; simp only [voidTags, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro h; unfold isVoidTagFast at h; split at h <;> (try cases h) <;> simp only [Bool.or_eq_true, beq_iff_eq] at h
    all_goals first | (subst h; rfl) | (rcases h with rfl | rfl <;> rfl) | (rcases h with (rfl | rfl) | rfl <;> rfl) | (rcases h with ((rfl | rfl) | rfl) | rfl <;> rfl)

mutual
  def Html.validIn (ctx : HtmlCtx) : Html msg → Bool
    | .text s => validTextIn ctx s
    | .element tag attrs children =>
        Attr.validList attrs && (!isVoidTag tag || children.isEmpty) && (!Attr.hasLocalCell attrs || children.isEmpty) &&
        match stepHtmlCtx ctx tag with | some childCtx => Html.validListIn childCtx children | none => false
  def Html.validListIn (ctx : HtmlCtx) : List (Html msg) → Bool
    | [] => true | c :: cs => Html.validIn ctx c && Html.validListIn ctx cs
end

def Html.valid (h : Html msg) : Bool := Html.validIn {} h

private theorem Attr.validList_eq_all (as : List (Attr msg)) : Attr.validList as = as.all Attr.valid := by
  induction as with | nil => rfl | cons _ _ ih => simp only [Attr.validList, List.all_cons, ih]
private theorem Attr.hasLocalCell_eq_any (as : List (Attr msg)) : Attr.hasLocalCell as = as.any Attr.isLocalCell := by
  induction as with | nil => rfl | cons _ _ ih => simp only [Attr.hasLocalCell, List.any_cons, ih]
private theorem Html.validListIn_eq_all (ctx : HtmlCtx) (cs : List (Html msg)) : Html.validListIn ctx cs = cs.all (Html.validIn ctx) := by
  induction cs with | nil => rfl | cons _ _ ih => simp only [Html.validListIn, List.all_cons, ih]

@[simp] theorem Attr.valid_empty : (Attr.empty : Attr msg).valid = true := rfl
@[simp] theorem Attr.isLocalCell_empty : (Attr.empty : Attr msg).isLocalCell = false := rfl

private theorem and_true_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl
private theorem or_false_intro {a b : Bool} (ha : a = false) (hb : b = false) : (a || b) = false := by rw [ha, hb]; rfl

local macro "valid_list_simp" ty:term " ; " bs:bracketedBinder* " | " fl:term " , " fp:term " , " eqall:term " , " appLem:term " , " op:term " , " bval:term " , " comb:ident
    " => " tnil:ident tcons:ident tapp:ident tite:ident tci:ident tai:ident tii:ident : command =>
  `(@[simp] theorem $tnil $bs* : $fl ([] : List $ty) = $bval := rfl
    @[simp] theorem $tcons $bs* (a : $ty) (as : List $ty) : $fl (a :: as) = $op ($fp a) ($fl as) := rfl
    @[simp] theorem $tapp $bs* (xs ys : List $ty) : $fl (xs ++ ys) = $op ($fl xs) ($fl ys) :=
      ($eqall (xs ++ ys)).trans (($appLem ..).trans ((congrArg (fun x => $op x _) ($eqall xs).symm).trans (congrArg ($op _) ($eqall ys).symm)))
    @[simp] theorem $tite $bs* (c : Prop) [Decidable c] (a b : $ty) : $fp (if c then a else b) = if c then $fp a else $fp b := fn_ite $fp c a b
    theorem $tci $bs* (a : $ty) (as : List $ty) (ha : $fp a = $bval) (has : $fl as = $bval) : $fl (a :: as) = $bval := $comb ha has
    theorem $tai $bs* (xs ys : List $ty) (hx : $fl xs = $bval) (hy : $fl ys = $bval) : $fl (xs ++ ys) = $bval := ($tapp ..).trans ($comb hx hy)
    theorem $tii $bs* (c : Prop) [Decidable c] (a b : $ty) (ht : c → $fp a = $bval) (hf : ¬c → $fp b = $bval) : $fp (if c then a else b) = $bval := bool_ite_intro $fp $bval c a b ht hf)

section ValidListSimp
variable {msg : Type}
valid_list_simp (Attr msg) ; | Attr.validList , Attr.valid , Attr.validList_eq_all , List.all_append , (· && ·) , true , and_true_intro =>
  Attr.validList_nil Attr.validList_cons Attr.validList_append Attr.valid_ite Attr.validList_cons_intro Attr.validList_append_intro Attr.valid_ite_intro
valid_list_simp (Attr msg) ; | Attr.hasLocalCell , Attr.isLocalCell , Attr.hasLocalCell_eq_any , List.any_append , (· || ·) , false , or_false_intro =>
  Attr.hasLocalCell_nil Attr.hasLocalCell_cons Attr.hasLocalCell_append Attr.isLocalCell_ite Attr.hasLocalCell_cons_eq_false Attr.hasLocalCell_append_eq_false Attr.isLocalCell_ite_eq_false
valid_list_simp (Html msg) ; (ctx : HtmlCtx) | (Html.validListIn ctx) , (Html.validIn ctx) , (Html.validListIn_eq_all ctx) , List.all_append , (· && ·) , true , and_true_intro =>
  Html.validListIn_nil Html.validListIn_cons Html.validListIn_append Html.validIn_ite Html.validListIn_cons_intro Html.validListIn_append_intro Html.validIn_ite_intro
end ValidListSimp

@[simp] theorem Attr.validList_filter_nonkey (xs : List (Attr msg)) : Attr.validList (xs.filter (fun | .key _ => false | _ => true)) = Attr.validList xs := by
  induction xs with | nil => rfl | cons a _ ih => cases a <;> first | exact ih | exact congrArg (_ && ·) ih
@[simp] theorem Attr.hasLocalCell_filter_nonkey (xs : List (Attr msg)) : Attr.hasLocalCell (xs.filter (fun | .key _ => false | _ => true)) = Attr.hasLocalCell xs := by
  induction xs with | nil => rfl | cons a _ ih => cases a <;> first | exact ih | exact congrArg (_ || ·) ih
@[simp] theorem Html.mapAttrsList_isEmpty {α β : Type} (f : Attr α → Attr β) (cs : List (Html α)) : (Html.mapAttrsList f cs).isEmpty = cs.isEmpty := by cases cs <;> rfl

theorem Html.ind {msg : Type} {P : Html msg → Prop} {PL : List (Html msg) → Prop}
    (hText : ∀ s, P (.text s)) (hElem : ∀ t a cs, PL cs → P (.element t a cs)) (hNil : PL []) (hCons : ∀ c cs, P c → PL cs → PL (c :: cs)) :
    (∀ h, P h) ∧ (∀ cs, PL cs) :=
  let hNode : ∀ h, P h := @Html.rec msg P PL hText hElem hNil hCons
  ⟨hNode, fun cs => cs.rec hNil fun c _ ih => hCons c _ (hNode c) ih⟩

private theorem htmlValidIn_mapAttrs {α β : Type} (f : Attr α → Attr β) (hv : ∀ a, (f a).valid = a.valid) (hl : ∀ a, (f a).isLocalCell = a.isLocalCell) :
    (∀ h : Html α, ∀ ctx, Html.validIn ctx (Html.mapAttrs f h) = Html.validIn ctx h) ∧ (∀ cs : List (Html α), ∀ ctx, Html.validListIn ctx (Html.mapAttrsList f cs) = Html.validListIn ctx cs) :=
  Html.ind (fun _ _ => rfl) (fun tag attrs children ih ctx => by
      simp only [Html.mapAttrs, Html.validIn, Attr.validList_eq_all, Attr.hasLocalCell_eq_any, List.all_map, List.any_map, Function.comp_def, hv, hl, Html.mapAttrsList_isEmpty]
      cases stepHtmlCtx ctx tag with | none => rfl | some childCtx => exact congrArg (_ && ·) (ih childCtx))
    (fun _ => rfl) (fun _ _ ihc ihcs ctx => by simp only [Html.mapAttrsList, Html.validListIn, ihc ctx, ihcs ctx])

@[simp] theorem Attr.valid_map {α β : Type} (f : α → β) (a : Attr α) : (Attr.map f a).valid = a.valid := by cases a <;> rfl
@[simp] theorem Attr.isLocalCell_map {α β : Type} (f : α → β) (a : Attr α) : (Attr.map f a).isLocalCell = a.isLocalCell := by cases a <;> rfl
@[simp] theorem Attr.validList_map_attrMap {α β : Type} (f : α → β) (as : List (Attr α)) : Attr.validList (as.map (Attr.map f)) = Attr.validList as := by simp only [Attr.validList_eq_all, List.all_map, Function.comp_def, Attr.valid_map]
@[simp] theorem Attr.hasLocalCell_map_attrMap {α β : Type} (f : α → β) (as : List (Attr α)) : Attr.hasLocalCell (as.map (Attr.map f)) = Attr.hasLocalCell as := by simp only [Attr.hasLocalCell_eq_any, List.any_map, Function.comp_def, Attr.isLocalCell_map]
@[simp] theorem Html.validIn_map {α β : Type} (ctx : HtmlCtx) (f : α → β) (h : Html α) : Html.validIn ctx (Html.map f h) = Html.validIn ctx h := (htmlValidIn_mapAttrs (Attr.map f) (Attr.valid_map f) (Attr.isLocalCell_map f)).1 h ctx
@[simp] theorem Html.validListIn_mapChildren {α β : Type} (ctx : HtmlCtx) (f : α → β) (cs : List (Html α)) : Html.validListIn ctx (Html.mapChildren f cs) = Html.validListIn ctx cs := (htmlValidIn_mapAttrs (Attr.map f) (Attr.valid_map f) (Attr.isLocalCell_map f)).2 cs ctx
@[simp] theorem Attr.valid_prefixSignal {msg : Type} (pfx : String) (a : Attr msg) : (Attr.prefixSignal pfx a).valid = a.valid := by cases a <;> rfl
@[simp] theorem Attr.isLocalCell_prefixSignal {msg : Type} (pfx : String) (a : Attr msg) : (Attr.prefixSignal pfx a).isLocalCell = a.isLocalCell := by cases a <;> rfl
@[simp] theorem Attr.validList_prefixSignal {msg : Type} (pfx : String) (as : List (Attr msg)) : Attr.validList (as.map (Attr.prefixSignal pfx)) = Attr.validList as := by simp only [Attr.validList_eq_all, List.all_map, Function.comp_def, Attr.valid_prefixSignal]
@[simp] theorem Attr.hasLocalCell_prefixSignal {msg : Type} (pfx : String) (as : List (Attr msg)) : Attr.hasLocalCell (as.map (Attr.prefixSignal pfx)) = Attr.hasLocalCell as := by simp only [Attr.hasLocalCell_eq_any, List.any_map, Function.comp_def, Attr.isLocalCell_prefixSignal]
@[simp] theorem Html.validIn_prefixSignals {msg : Type} (ctx : HtmlCtx) (pfx : String) (h : Html msg) : Html.validIn ctx (Html.prefixSignals pfx h) = Html.validIn ctx h := (htmlValidIn_mapAttrs (Attr.prefixSignal pfx) (Attr.valid_prefixSignal pfx) (Attr.isLocalCell_prefixSignal pfx)).1 h ctx
@[simp] theorem Html.validListIn_prefixSignalsList {msg : Type} (ctx : HtmlCtx) (pfx : String) (cs : List (Html msg)) : Html.validListIn ctx (Html.prefixSignalsList pfx cs) = Html.validListIn ctx cs := (htmlValidIn_mapAttrs (Attr.prefixSignal pfx) (Attr.valid_prefixSignal pfx) (Attr.isLocalCell_prefixSignal pfx)).2 cs ctx

@[simp] theorem Html.validListIn_ite (ctx : HtmlCtx) (c : Prop) [Decidable c] (a b : List (Html msg)) : Html.validListIn ctx (if c then a else b) = if c then Html.validListIn ctx a else Html.validListIn ctx b := fn_ite (Html.validListIn ctx) c a b
@[simp] theorem Html.validIn_ofOption (ctx : HtmlCtx) (o : Option (Html msg)) : Html.validIn ctx (Html.ofOption o) = match o with | some h => Html.validIn ctx h | none => validTextIn ctx "" := by cases o <;> rfl
@[simp] theorem Html.validListIn_map {α msg : Type} (ctx : HtmlCtx) (xs : List α) (f : α → Html msg) : Html.validListIn ctx (xs.map f) = xs.all (fun a => Html.validIn ctx (f a)) := by simp [Html.validListIn_eq_all, Function.comp_def]
@[simp] theorem Html.validListIn_toList_map {α msg : Type} (ctx : HtmlCtx) (xs : Array α) (f : α → Html msg) : Html.validListIn ctx (xs.map f).toList = xs.toList.all (fun a => Html.validIn ctx (f a)) := by simp [Array.toList_map]
@[simp] theorem List.all_const_true {α : Type} (xs : List α) : xs.all (fun _ => true) = true := by
  induction xs with | nil => rfl | cons _ _ ih => simp only [List.all_cons, Bool.true_and, ih]

@[simp] theorem validTextIn_normal   (inP inter inForm : Bool) (s : String) : validTextIn ⟨.normal, inP, inter, inForm⟩ s = true := rfl
@[simp] theorem validTextIn_option   (inP inter inForm : Bool) (s : String) : validTextIn ⟨.option, inP, inter, inForm⟩ s = true := rfl
@[simp] theorem validTextIn_textarea (inP inter inForm : Bool) (s : String) : validTextIn ⟨.textarea, inP, inter, inForm⟩ s = true := rfl
@[simp] theorem validTextIn_svg      (inP inter inForm : Bool) (s : String) : validTextIn ⟨.svg, inP, inter, inForm⟩ s = true := rfl
@[simp] theorem validTextIn_rawStyle (inP inter inForm : Bool) (s : String) : validTextIn ⟨.rawStyle, inP, inter, inForm⟩ s = !containsCloseSeq s.toList := by simp [validTextIn, Str.toChars_eq_toList]
@[simp] theorem validTextIn_empty (ctx : HtmlCtx) : validTextIn ctx "" = true := by rcases ctx with ⟨m, _, _, _⟩; cases m <;> rfl
theorem Bool.not_false_or (a b : Bool) (ha : a = false) : (!a || b) = true := by simp [ha]

theorem containsCloseSeqLoop_escapeCloseSeqLoop (cs : List Char) : ∀ (b : Bool), containsCloseSeqLoop b (escapeCloseSeqLoop b cs) = false := by
  induction cs with | nil => intro _; rfl | cons c _ ih => intro b; simp only [escapeCloseSeqLoop]; cases h : (b && c == '/') <;> simpa [containsCloseSeqLoop, h] using ih _
@[simp] theorem containsCloseSeq_escapeRawText (s : String) : containsCloseSeq (escapeRawText s).toList = false := by
  unfold escapeRawText containsCloseSeq; rw [Str.toChars_eq_toList, Str.ofListFast_eq]; by_cases h : containsCloseSeqLoop false s.toList <;> simp [h, containsCloseSeqLoop_escapeCloseSeqLoop]
theorem validTextIn_rawStyle_escape (inP inter inForm : Bool) (s : String) : validTextIn ⟨.rawStyle, inP, inter, inForm⟩ (escapeRawText s) = true := by simp [validTextIn, Str.toChars_eq_toList, containsCloseSeq_escapeRawText]

theorem Html.validIn_element_intro {msg : Type} (ctx childCtx : HtmlCtx) (tag : String) (attrs : List (Attr msg)) (children : List (Html msg))
    (hstep : stepHtmlCtx ctx tag = some childCtx) (hattrs : Attr.validList attrs = true)
    (hvoid : (!isVoidTag tag || children.isEmpty) = true) (hcell : (!Attr.hasLocalCell attrs || children.isEmpty) = true)
    (hkids : Html.validListIn childCtx children = true) : Html.validIn ctx (.element tag attrs children) = true := by simp [Html.validIn, hstep, hattrs, hvoid, hcell, hkids]
theorem Html.validIn_dite_intro {msg : Type} (ctx : HtmlCtx) (c : Prop) [Decidable c] (a : c → Html msg) (b : ¬ c → Html msg)
    (ht : ∀ h : c, Html.validIn ctx (a h) = true) (hf : ∀ h : ¬ c, Html.validIn ctx (b h) = true) :
    Html.validIn ctx (if h : c then a h else b h) = true := bool_dite_intro (Html.validIn ctx) true c a b ht hf
theorem Html.validListIn_ite_intro {msg : Type} (ctx : HtmlCtx) (c : Prop) [Decidable c] (a b : List (Html msg))
    (ht : c → Html.validListIn ctx a = true) (hf : ¬ c → Html.validListIn ctx b = true) : Html.validListIn ctx (if c then a else b) = true := bool_ite_intro (Html.validListIn ctx) true c a b ht hf
theorem Html.validListIn_map_intro {α msg : Type} (ctx : HtmlCtx) (xs : List α) (f : α → Html msg) (hf : ∀ a, Html.validIn ctx (f a) = true) : Html.validListIn ctx (xs.map f) = true := by simp [hf]
theorem Html.validListIn_toList_map_intro {α msg : Type} (ctx : HtmlCtx) (xs : Array α) (f : α → Html msg) (hf : ∀ a, Html.validIn ctx (f a) = true) : Html.validListIn ctx (xs.map f).toList = true := by simp [hf]

def onlySignalBind : List (Attr msg) → Bool
  | [] => false
  | .key _ :: rest => onlySignalBind rest
  | .signalBind _ :: rest => rest.isEmpty
  | .cls _ :: _ | .attr _ _ :: _ | .flag _ _ :: _ | .on _ _ :: _ | .onValue _ _ :: _
  | .localCell _ _ _ _ _ :: _ | .signalAttr _ _ _ :: _ | .signalOn _ _ _ :: _ => false

def mkCanonicalElem (tag : String) (attrs : List (Attr msg)) (cs : List (Html msg)) : Html msg :=
  if tag == "span" && onlySignalBind attrs then match cs with | [c] => c | _ => .element tag (attrs.filterMap Attr.canonical) cs
  else .element tag (attrs.filterMap Attr.canonical) cs

mutual
  def Html.canonical : Html msg → Html msg | .text s => .text s | .element tag attrs cs => mkCanonicalElem tag attrs (Html.canonicalList cs)
  def Html.canonicalList : List (Html msg) → List (Html msg) | [] => [] | c :: cs => Html.canonical c :: Html.canonicalList cs
end

@[simp] theorem onlySignalBind_nil : onlySignalBind ([] : List (Attr msg)) = false := rfl
@[simp] theorem onlySignalBind_signalBind (sig : String) : onlySignalBind ([.signalBind sig] : List (Attr msg)) = true := rfl
@[simp] theorem onlySignalBind_signalBind_cons (sig : String) (rest : List (Attr msg)) : onlySignalBind (.signalBind sig :: rest) = rest.isEmpty := rfl
@[simp] theorem onlySignalBind_key (k : String) (rest : List (Attr msg)) : onlySignalBind (.key k :: rest) = onlySignalBind rest := rfl
@[simp] theorem onlySignalBind_cls (n : String) (rest : List (Attr msg)) : onlySignalBind (.cls n :: rest) = false := rfl
@[simp] theorem onlySignalBind_attr (k v : String) (rest : List (Attr msg)) : onlySignalBind (.attr k v :: rest) = false := rfl
@[simp] theorem onlySignalBind_flag (k : String) (p : Bool) (rest : List (Attr msg)) : onlySignalBind (.flag k p :: rest) = false := rfl
@[simp] theorem onlySignalBind_on (e : String) (m : msg) (rest : List (Attr msg)) : onlySignalBind (.on e m :: rest) = false := rfl
@[simp] theorem onlySignalBind_onValue (e : String) (f : String → msg) (rest : List (Attr msg)) : onlySignalBind (.onValue e f :: rest) = false := rfl
@[simp] theorem onlySignalBind_localCell (k c : String) (i? : Option String) (p : String) (b : String → Option msg) (rest : List (Attr msg)) : onlySignalBind (.localCell k c i? p b :: rest) = false := rfl
@[simp] theorem onlySignalBind_signalAttr (n a v : String) (rest : List (Attr msg)) : onlySignalBind (.signalAttr n a v :: rest) = false := rfl
@[simp] theorem onlySignalBind_signalOn (n e : String) (m : msg) (rest : List (Attr msg)) : onlySignalBind (.signalOn n e m :: rest) = false := rfl
@[simp] theorem mkCanonicalElem_signalBind (sig : String) (c : Html msg) : mkCanonicalElem "span" [.signalBind sig] [c] = c := rfl
@[simp] theorem mkCanonicalElem_not_signal (tag : String) (attrs : List (Attr msg)) (cs : List (Html msg))
    (h : (tag == "span" && onlySignalBind attrs) = false) : mkCanonicalElem tag attrs cs = .element tag (attrs.filterMap Attr.canonical) cs := by simp [mkCanonicalElem, h]
@[simp] theorem Html.canonical_text (s : String) : Html.canonical (.text s : Html msg) = .text s := rfl
@[simp] theorem Html.canonical_element (tag : String) (attrs : List (Attr msg)) (cs : List (Html msg)) :
    Html.canonical (.element tag attrs cs) = mkCanonicalElem tag attrs (Html.canonicalList cs) := rfl
@[simp] theorem Html.canonical_ite (c : Prop) [Decidable c] (a b : Html msg) : Html.canonical (if c then a else b) = if c then Html.canonical a else Html.canonical b := fn_ite Html.canonical c a b
@[simp] theorem Html.canonical_ofOption (o : Option (Html msg)) :
    Html.canonical (Html.ofOption o) = match o with | some h => Html.canonical h | none => .text "" := by cases o <;> rfl
@[simp] theorem Html.canonicalList_nil : Html.canonicalList ([] : List (Html msg)) = [] := rfl
@[simp] theorem Html.canonicalList_cons (c : Html msg) (cs : List (Html msg)) : Html.canonicalList (c :: cs) = Html.canonical c :: Html.canonicalList cs := rfl
theorem Html.canonicalList_eq_map (cs : List (Html msg)) : Html.canonicalList cs = cs.map Html.canonical := by
  induction cs with | nil => rfl | cons _ _ ih => simp only [Html.canonicalList, List.map_cons, ih]
@[simp] theorem Html.canonicalList_append (xs ys : List (Html msg)) : Html.canonicalList (xs ++ ys) = Html.canonicalList xs ++ Html.canonicalList ys := by simp [Html.canonicalList_eq_map]
@[simp] theorem Html.canonicalList_map {α : Type _} (xs : List α) (f : α → Html msg) :
    Html.canonicalList (xs.map f) = xs.map (fun x => Html.canonical (f x)) := by simp [Html.canonicalList_eq_map, Function.comp_def]

/-! ## Fast-Path `@[csimp]` Equivalences & ASCII Byte Helpers -/

private theorem bytes_all_toList {s : String} {p : UInt8 → Bool}
    (hhi : ∀ b : UInt8, b.toNat ≥ 128 → p b = false) (h : s.toByteArray.data.toList.all p = true) :
    (∀ c ∈ s.toList, c.toNat ≤ 127 ∧ p (UInt8.ofNat c.toNat) = true) ∧ s.toByteArray.data.toList = s.toList.map (fun c => UInt8.ofNat c.toNat) := by
  rw [string_toByteArray_data] at h ⊢
  have h1 : ∀ c ∈ s.toList, c.toNat ≤ 127 ∧ p (UInt8.ofNat c.toNat) = true := fun c hc => by
    have hce := List.all_eq_true.1 (List.all_flatMap.symm ▸ h) c hc
    by_cases hle : c.toNat ≤ 127
    · rw [utf8EncodeChar_le_127 c hle] at hce; exact ⟨hle, List.all_eq_true.1 hce _ List.mem_cons_self⟩
    · cases hne : String.utf8EncodeChar c with
      | nil => exact absurd hne (utf8EncodeChar_ne_nil c)
      | cons b _ => exact absurd (List.all_eq_true.1 hce b (hne ▸ List.mem_cons_self)) (by rw [hhi b (utf8EncodeChar_gt_127 c (by omega) b (hne ▸ List.mem_cons_self))]; decide)
  exact ⟨h1, flatMap_utf8_ascii s.toList fun c hc => (h1 c hc).1⟩

@[inline] def isAsciiLowerTagByte (b : UInt8) : Bool := (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || b == 45
@[inline] def isAsciiLowerAttrByte (b : UInt8) : Bool := isAsciiLowerTagByte b || b == 95 || b == 58 || b == 46
def isSafeTagBytes (tag : String) : Bool := let bs := tag.toByteArray.data.toList; !bs.isEmpty && bs.all isAsciiLowerTagByte
def isSafeLowerAttrBytes (k : String) : Bool :=
  let bs := k.toByteArray.data.toList
  !bs.isEmpty && bs.all isAsciiLowerAttrByte && (match bs with | 111 :: 110 :: _ => false | _ => true) && bs != [115, 114, 99, 100, 111, 99]

private theorem isAsciiLowerTagByte_hi (b : UInt8) (hb : b.toNat ≥ 128) : isAsciiLowerTagByte b = false := by
  simp only [isAsciiLowerTagByte, u8_ne_ge128 hb 45 (by decide), Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact ⟨.inr (show ¬ b.toNat ≤ 122 by omega), .inr (show ¬ b.toNat ≤ 57 by omega)⟩
theorem isSafeTagName_of_bytes (tag : String) (h : isSafeTagBytes tag = true) : isSafeTagName tag = true := by
  simp only [isSafeTagBytes, Bool.and_eq_true, Bool.not_eq_true'] at h; have ⟨hc, hmap⟩ := bytes_all_toList isAsciiLowerTagByte_hi h.2
  simp only [isSafeTagName, Str.toChars_eq_toList, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨by cases htl : tag.toList with | nil => rw [htl] at hmap; rw [hmap] at h; cases h.1 | cons _ _ => rfl,
    List.all_eq_true.2 fun c hm => char_forall_le127 (P := fun x => isAsciiLowerTagByte (UInt8.ofNat x.toNat) = true → (x.isAlphanum || x == '-') = true) (by decide) c (hc c hm).1 (hc c hm).2⟩
theorem isSafeAttrName_of_bytes (k : String) (h : isSafeLowerAttrBytes k = true) : isSafeAttrName k = true := by
  simp only [isSafeLowerAttrBytes, Bool.and_eq_true, Bool.not_eq_true'] at h; rcases h with ⟨⟨⟨hne, hall⟩, hnoOn⟩, hnoSrc⟩
  have ⟨hc, hmap⟩ := bytes_all_toList (fun b hb => by simp only [isAsciiLowerAttrByte, isAsciiLowerTagByte_hi b hb, u8_ne_ge128 hb 95 (by decide), u8_ne_ge128 hb 58 (by decide), u8_ne_ge128 hb 46 (by decide)]; rfl) hall
  have hchars : ∀ c ∈ k.toList, isKeyChar c = true ∧ asciiLowerChar c = c := fun c hm =>
    char_forall_le127 (P := fun x => isAsciiLowerAttrByte (UInt8.ofNat x.toNat) = true → isKeyChar x = true ∧ asciiLowerChar x = x) (by decide) c (hc c hm).1 (hc c hm).2
  have hlow : k.toList.map asciiLowerChar = k.toList := by rw [List.map_congr_left fun c hm => (hchars c hm).2, List.map_id']
  simp only [isSafeAttrName, isSafeRenderedKey, Str.toChars_eq_toList, hlow, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨List.all_eq_true.2 fun c hm => (hchars c hm).1, ⟨by cases htl : k.toList with | nil => rw [htl] at hmap; rw [hmap] at hne; cases hne | cons _ _ => rfl, ?_⟩, ?_⟩
  · cases hon : hasOnPrefix k.toList with | false => rfl | true =>
      unfold hasOnPrefix at hon; split at hon; (next _ _ heq => rw [heq, List.map_cons, List.map_cons] at hmap; rw [hmap] at hnoOn; cases hnoOn); cases hon
  · cases hsd : isSrcdocChars k.toList with | false => rfl | true => rw [beq_iff_eq.1 hsd] at hmap; rw [hmap] at hnoSrc; cases hnoSrc

private theorem escapeCloseSeqBytes_hi (xs ys : List UInt8) (hhi : ∀ b ∈ xs, b.toNat ≥ 128) (hne : xs ≠ []) :
    ∀ afterLt, escapeCloseSeqBytesSpec afterLt (xs ++ ys) = xs ++ escapeCloseSeqBytesSpec false ys := by
  induction xs with | nil => exact absurd rfl hne | cons b bs ih =>
    intro afterLt; have hb := hhi b (.head _)
    have h47 : (b == 47) = false := beq_eq_false_iff_ne.2 fun h => by subst h; exact absurd hb (by decide)
    have h60 : (b == 60) = false := beq_eq_false_iff_ne.2 fun h => by subst h; exact absurd hb (by decide)
    simp only [List.cons_append, escapeCloseSeqBytesSpec, h47, h60, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases bs with | nil => rfl | cons _ _ => rw [ih (fun x hx => hhi x (.tail _ hx)) (List.cons_ne_nil _ _) false]

private theorem escapeCloseSeqBytes_flatMap (cs : List Char) :
    ∀ afterLt, escapeCloseSeqBytesSpec afterLt (cs.flatMap String.utf8EncodeChar) = (escapeCloseSeqLoop afterLt cs).flatMap String.utf8EncodeChar := by
  induction cs with | nil => intro _; rfl | cons c _ ih =>
    intro afterLt; simp only [List.flatMap_cons, escapeCloseSeqLoop]
    by_cases hc : c.toNat ≤ 127
    · have h1 := utf8EncodeChar_le_127 c hc
      rw [h1, List.singleton_append, escapeCloseSeqBytesSpec, show (47 : UInt8) = UInt8.ofNat '/'.toNat from rfl, show (60 : UInt8) = UInt8.ofNat '<'.toNat from rfl,
          asciiByte_beq_char c hc '/' (by decide), asciiByte_beq_char c hc '<' (by decide)]
      split <;> simp [List.flatMap_cons, h1, ih] <;> rfl
    · have h47 : (c == '/') = false := beq_eq_false_iff_ne.2 fun h => by subst h; exact absurd (by decide : '/'.toNat ≤ 127) hc
      have h60 : (c == '<') = false := beq_eq_false_iff_ne.2 fun h => by subst h; exact absurd (by decide : '<'.toNat ≤ 127) hc
      rw [escapeCloseSeqBytes_hi _ _ (utf8EncodeChar_gt_127 c (by omega)) (utf8EncodeChar_ne_nil c) afterLt]; simp [h47, h60, List.flatMap_cons, ih]

private theorem escapeCloseSeqLoop_noop : ∀ (cs : List Char) (afterLt : Bool), containsCloseSeqLoop afterLt cs = false → escapeCloseSeqLoop afterLt cs = cs
  | [], _, _ => rfl
  | c :: cs, afterLt, h => by simp only [containsCloseSeqLoop, Bool.or_eq_false_iff] at h; simp only [escapeCloseSeqLoop, h.1, Bool.false_eq_true, ↓reduceIte, escapeCloseSeqLoop_noop cs (c == '<') h.2]

private theorem escapeCloseSeq_utf8 (s : String) : (String.ofList (escapeCloseSeqLoop false s.toList)).toByteArray.data.toList = escapeCloseSeqBytesSpec false s.toByteArray.data.toList := by
  rw [String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray, ← escapeCloseSeqBytes_flatMap, ← string_toByteArray_data]

private theorem copySliceAppend_data (src : ByteArray) (segStart stop : Nat) (acc : ByteArray) (hle : segStart ≤ stop) :
    (copySliceAppend src segStart stop acc).data.toList = acc.data.toList ++ (src.data.toList.drop segStart).take (stop - segStart) := by
  unfold copySliceAppend ByteArray.copySlice; simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  have hlen : acc.size = acc.data.toList.length := Array.length_toList.symm
  have h2 : acc.data.toList.drop (acc.size + min (stop - segStart) (src.data.size - segStart)) = [] := List.drop_eq_nil_of_le (by rw [← hlen]; omega)
  rw [List.drop_zero, Nat.sub_zero, hlen, List.take_length, show segStart + (stop - segStart) - segStart = stop - segStart by omega, ← hlen, h2, List.take_nil, List.append_nil]

private theorem hasCloseSeqStrLoop_false_eq (s : String) (i : Nat) (afterLt : Bool) (hfalse : hasCloseSeqStrLoop s i afterLt = false) :
    escapeCloseSeqBytesSpec afterLt (s.toByteArray.data.toList.drop i) = s.toByteArray.data.toList.drop i := by
  fun_induction hasCloseSeqStrLoop s i afterLt with
  | case1 => cases hfalse
  | case2 i afterLt hi b hmiss ih => rw [List.drop_eq_getElem_cons (string_bytes_len s ▸ hi), escapeCloseSeqBytesSpec, show s.toByteArray.data.toList[i] = b from rfl, ite_eq_right hmiss, ih hfalse]
  | case3 i afterLt hge => rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt (string_bytes_len s ▸ hge))]; rfl

private theorem escapeRawBytesLoop_data (ba : ByteArray) (segStart i : Nat) (afterLt : Bool) (acc : ByteArray) (hle : segStart ≤ i) (hi : i ≤ ba.size) :
    (escapeRawBytesLoop ba segStart i afterLt acc).data.toList =
      acc.data.toList ++ (ba.data.toList.drop segStart).take (i - segStart) ++ escapeCloseSeqBytesSpec afterLt (ba.data.toList.drop i) := by
  fun_induction escapeRawBytesLoop ba segStart i afterLt acc with
  | case1 segStart i afterLt acc hlt b hhit ih =>
      have h47 : b = 47 := beq_iff_eq.1 ((Bool.and_eq_true _ _).mp hhit).2
      rw [ih (by omega) (by omega), ByteArray.push, Array.toList_push, copySliceAppend_data ba segStart i acc hle,
          List.drop_eq_getElem_cons (i := i) (Array.length_toList.symm ▸ hlt), show ba.data.toList[i] = b from rfl,
          escapeCloseSeqBytesSpec, ite_eq_left hhit, show (b :: ba.data.toList.drop (i + 1)).take (i + 1 - i) = [47] by rw [show i + 1 - i = 1 by omega, h47]; rfl]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
  | case2 segStart i afterLt acc hlt b hmiss ih =>
      rw [ih (by omega) (by omega), List.drop_eq_getElem_cons (i := i) (Array.length_toList.symm ▸ hlt), show ba.data.toList[i] = b from rfl, escapeCloseSeqBytesSpec, ite_eq_right hmiss]
      have hlen : i - segStart < (ba.data.toList.drop segStart).length := by rw [List.length_drop, Array.length_toList]; exact Nat.sub_lt_sub_right hle hlt
      rw [show i + 1 - segStart = (i - segStart) + 1 by omega, List.take_succ_eq_append_getElem hlen]
      simp only [List.getElem_drop, show segStart + (i - segStart) = i by omega, List.append_assoc, List.cons_append, List.nil_append]; rfl
  | case3 segStart i afterLt acc hge =>
      obtain rfl : i = ba.size := by omega
      rw [copySliceAppend_data ba segStart ba.size acc hle, List.drop_eq_nil_of_le (i := ba.size) (Array.length_toList.symm ▸ Nat.le_refl _)]; simp only [escapeCloseSeqBytesSpec, List.append_nil]

private theorem escapeRawBytes_eq_spec (s : String) :
    escapeRawBytesLoop s.toUTF8 0 0 false (ByteArray.emptyWithCapacity (s.utf8ByteSize + 8)) = (String.ofList (escapeCloseSeqLoop false s.toList)).toByteArray := by
  apply ByteArray.ext; apply Array.ext'; unfold String.toUTF8
  rw [escapeRawBytesLoop_data s.toByteArray 0 0 false _ (Nat.le_refl _) (Nat.zero_le _), show (ByteArray.emptyWithCapacity (s.utf8ByteSize + 8)).data.toList = [] from rfl, escapeCloseSeq_utf8]; simp

def escapeRawTextFast (s : String) : String :=
  if !hasCloseSeqStrLoop s 0 false then s
  else String.fromUTF8 (escapeRawBytesLoop s.toUTF8 0 0 false (ByteArray.emptyWithCapacity (s.utf8ByteSize + 8))) (by rw [escapeRawBytes_eq_spec]; exact (String.ofList _).isValidUTF8)

@[csimp] theorem escapeRawText_eq_fast : @escapeRawText = @escapeRawTextFast := by
  funext s; rw [show escapeRawText s = String.ofList (escapeCloseSeqLoop false s.toList) by unfold escapeRawText containsCloseSeq; rw [Str.toChars_eq_toList, Str.ofListFast_eq]; cases h : containsCloseSeqLoop false s.toList <;> simp [escapeCloseSeqLoop_noop s.toList false, *]]
  unfold escapeRawTextFast; cases h : hasCloseSeqStrLoop s 0 false
  · simp only [Bool.not_false, ↓reduceIte]; apply String.toByteArray_inj.1; apply ByteArray.ext; apply Array.ext'; rw [escapeCloseSeq_utf8]; simpa only [List.drop_zero] using hasCloseSeqStrLoop_false_eq s 0 false h
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact String.toByteArray_inj.1 (escapeRawBytes_eq_spec s).symm

/-! ## Compile-Time Accessibility (A11y) Predicates & `Html.map` / `Html.canonical` Invariance -/

def Attr.keyVal? {msg : Type} : Attr msg → Option (String × String) | .attr k v | .signalAttr _ k v => some (k, v) | _ => none
private theorem Attr.keyVal?_map {α β : Type} (f : α → β) (a : Attr α) : (Attr.map f a).keyVal? = a.keyVal? := by cases a <;> rfl
private theorem Attr.canonical_case {msg : Type} : (a : Attr msg) →
    (a.canonical = none ∧ a.keyVal? = none) ∨ (∃ n, a = .cls n ∧ a.canonical = some (.attr "class" n)) ∨ (∃ a', a.canonical = some a' ∧ a'.keyVal? = a.keyVal?)
  | .cls _ => .inr (.inl ⟨_, rfl, rfl⟩) | .key _ | .signalBind _ => .inl ⟨rfl, rfl⟩ | .attr .. | .flag .. | .on .. | .onValue .. | .localCell .. | .signalAttr .. | .signalOn .. => .inr (.inr ⟨_, rfl, rfl⟩)
private theorem onlySignalBind_elim {msg : Type} {P : List (Attr msg) → Prop} (hSig : ∀ n, P [.signalBind n]) (hKey : ∀ k rest, onlySignalBind rest = true → P rest → P (.key k :: rest)) :
    ∀ as : List (Attr msg), onlySignalBind as = true → P as
  | [], h => nomatch h
  | a :: rest, h => by
      cases a with
      | key k => exact hKey k rest h (onlySignalBind_elim hSig hKey rest h)
      | signalBind n => cases rest with | nil => exact hSig n | cons _ _ => cases h
      | _ => cases h

def attrValue (key : String) : List (Attr msg) → Option String
  | [] => none | .attr k v :: r | .signalAttr _ k v :: r => if k == key then some v else attrValue key r | _ :: r => attrValue key r
private theorem attrValue_cons (key : String) (a : Attr msg) (r : List (Attr msg)) :
    attrValue key (a :: r) = match a.keyVal? with | some (k, v) => if k == key then some v else attrValue key r | none => attrValue key r := by cases a <;> rfl

def hasAttr (key : String) (as : List (Attr msg)) : Bool := (attrValue key as).isSome
def isNonBlank (s : String) : Bool := (Str.toChars s).any (!·.isWhitespace)
def hasNonBlankAttr (key : String) (as : List (Attr msg)) : Bool := match attrValue key as with | some v => isNonBlank v | none => false

@[simp] theorem attrValue_map {α β : Type} (key : String) (f : α → β) (as : List (Attr α)) : attrValue key (as.map (Attr.map f)) = attrValue key as := by
  induction as with | nil => rfl | cons a _ ih => rw [List.map_cons, attrValue_cons, attrValue_cons, Attr.keyVal?_map, ih]
@[simp] theorem hasAttr_map {α β : Type} (key : String) (f : α → β) (as : List (Attr α)) : hasAttr key (as.map (Attr.map f)) = hasAttr key as := by simp only [hasAttr, attrValue_map]
@[simp] theorem hasNonBlankAttr_map {α β : Type} (key : String) (f : α → β) (as : List (Attr α)) : hasNonBlankAttr key (as.map (Attr.map f)) = hasNonBlankAttr key as := by simp only [hasNonBlankAttr, attrValue_map]

theorem attrValue_canonical {msg : Type} (key : String) (hk : key ≠ "class") (as : List (Attr msg)) : attrValue key (as.filterMap Attr.canonical) = attrValue key as := by
  have hcls : ("class" == key) = false := beq_false_of_ne (Ne.symm hk)
  induction as with | nil => rfl | cons a _ ih =>
    rcases a.canonical_case with ⟨hc, hkv⟩ | ⟨n, rfl, hc⟩ | ⟨a', hc, hkv⟩
    · rw [List.filterMap_cons, hc, attrValue_cons, hkv]; exact ih
    · rw [List.filterMap_cons, hc, attrValue_cons]; change (if "class" == key then some n else _) = _; rw [hcls, ih]; rfl
    · rw [List.filterMap_cons, hc, attrValue_cons, attrValue_cons, hkv, ih]
theorem hasAttr_canonical {msg : Type} (key : String) (hk : key ≠ "class") (as : List (Attr msg)) : hasAttr key (as.filterMap Attr.canonical) = hasAttr key as := by simp only [hasAttr, attrValue_canonical key hk]
theorem hasNonBlankAttr_canonical {msg : Type} (key : String) (hk : key ≠ "class") (as : List (Attr msg)) : hasNonBlankAttr key (as.filterMap Attr.canonical) = hasNonBlankAttr key as := by simp only [hasNonBlankAttr, attrValue_canonical key hk]
theorem attrValue_of_onlySignalBind {msg : Type} (key : String) : ∀ as : List (Attr msg), onlySignalBind as = true → attrValue key as = none := onlySignalBind_elim (fun _ => rfl) (fun _ _ _ ih => ih)

@[simp] def lookupAriaBucket (c : Char) : List (Char × List String) → List String
  | [] => [] | (k, vs) :: rest => if k == c then vs else lookupAriaBucket c rest

abbrev ariaRoleBuckets : List (Char × List String) := [
  ('a', ["alert", "alertdialog", "application", "article"]),
  ('b', ["banner", "blockquote", "button"]),
  ('c', ["caption", "cell", "checkbox", "code", "columnheader", "combobox", "complementary", "contentinfo"]),
  ('d', ["definition", "deletion", "dialog", "directory", "document"]),
  ('e', ["emphasis"]),
  ('f', ["feed", "figure", "form"]),
  ('g', ["generic", "grid", "gridcell", "group"]),
  ('h', ["heading"]),
  ('i', ["img", "insertion"]),
  ('l', ["link", "list", "listbox", "listitem", "log"]),
  ('m', ["main", "marquee", "math", "menu", "menubar", "menuitem", "menuitemcheckbox", "menuitemradio", "meter"]),
  ('n', ["navigation", "none", "note"]),
  ('o', ["option"]),
  ('p', ["paragraph", "presentation", "progressbar"]),
  ('r', ["radio", "radiogroup", "region", "row", "rowgroup", "rowheader"]),
  ('s', ["scrollbar", "search", "searchbox", "separator", "slider", "spinbutton", "status", "strong", "subscript", "superscript", "switch"]),
  ('t', ["tab", "table", "tablist", "tabpanel", "term", "textbox", "time", "timer", "toolbar", "tooltip", "tree", "treegrid", "treeitem"])]

/-- Official WAI-ARIA 1.2 concrete role names (first-character indexed without a multi-arm match splitter). -/
def isValidAriaRole (r : String) : Bool :=
  match Str.toChars r with
  | [] => false
  | c :: _ => (lookupAriaBucket c ariaRoleBuckets).any (· == r)

def attrsValidAriaRoles : List (Attr msg) → Bool
  | [] => true | .attr k v :: r | .signalAttr _ k v :: r => (k != "role" || isValidAriaRole v) && attrsValidAriaRoles r | _ :: r => attrsValidAriaRoles r
private theorem attrsValidAriaRoles_cons (a : Attr msg) (r : List (Attr msg)) :
    attrsValidAriaRoles (a :: r) = match a.keyVal? with | some (k, v) => (k != "role" || isValidAriaRole v) && attrsValidAriaRoles r | none => attrsValidAriaRoles r := by cases a <;> rfl

@[simp] theorem attrsValidAriaRoles_map {α β : Type} (f : α → β) (as : List (Attr α)) : attrsValidAriaRoles (as.map (Attr.map f)) = attrsValidAriaRoles as := by
  induction as with | nil => rfl | cons a _ ih => rw [List.map_cons, attrsValidAriaRoles_cons, attrsValidAriaRoles_cons, Attr.keyVal?_map, ih]
@[simp] theorem attrsValidAriaRoles_canonical {msg : Type} (as : List (Attr msg)) : attrsValidAriaRoles (as.filterMap Attr.canonical) = attrsValidAriaRoles as := by
  induction as with | nil => rfl | cons a _ ih =>
    rcases a.canonical_case with ⟨hc, hkv⟩ | ⟨_, rfl, hc⟩ | ⟨a', hc, hkv⟩
    · rw [List.filterMap_cons, hc, attrsValidAriaRoles_cons, hkv]; exact ih
    · rw [List.filterMap_cons, hc]; change ((true || _) && _) = _; rw [Bool.true_or, Bool.true_and, ih]; rfl
    · rw [List.filterMap_cons, hc, attrsValidAriaRoles_cons, attrsValidAriaRoles_cons, hkv, ih]
private theorem attrsValidAriaRoles_of_onlySignalBind {msg : Type} : ∀ as : List (Attr msg), onlySignalBind as = true → attrsValidAriaRoles as = true := onlySignalBind_elim (fun _ => rfl) (fun _ _ _ ih => ih)

/-- Emit `Attr.attr k v` when `v` is non-empty, or `Attr.empty` when `v == ""`. -/
def Attr.opt {msg : Type} (k v : String) : Attr msg :=
  if v == "" then .empty else .attr k v

@[simp] theorem Attr.opt_map {α β : Type} (f : α → β) (k v : String) :
    (Attr.opt k v : Attr α).map f = Attr.opt k v := by unfold Attr.opt; split <;> rfl
@[simp] theorem Attr.opt_isLocalCell {msg : Type} (k v : String) :
    (Attr.opt k v : Attr msg).isLocalCell = false := by unfold Attr.opt; split <;> rfl
theorem Attr.opt_nonUrl {msg : Type} (k v : String) (h : isSafeAttrName k = true ∧ isUrlAttrName k = false) :
    (Attr.opt k v : Attr msg).valid = true := by
  unfold Attr.opt; split
  · rfl
  · simp only [Attr.valid, Attr.validKeyValue, h.1, h.2, Bool.not_false, Bool.true_or, Bool.and_self]
@[simp] theorem attrValue_opt_ne {msg : Type} (key k v : String) (r : List (Attr msg)) (h : (k == key) = false) :
    attrValue key (Attr.opt k v :: r) = attrValue key r := by
  unfold Attr.opt; split
  · rfl
  · simp only [attrValue, h, Bool.false_eq_true, ↓reduceIte]
@[simp] theorem attrValue_opt_eq {msg : Type} (k v : String) (r : List (Attr msg)) :
    attrValue k (Attr.opt k v :: r) = if v == "" then attrValue k r else some v := by
  unfold Attr.opt; cases h : (v == "")
  · simp only [Bool.false_eq_true, ↓reduceIte, attrValue, beq_self_eq_true]
  · simp only [↓reduceIte]; rfl
@[simp] theorem attrsValidAriaRoles_opt_ne {msg : Type} (k v : String) (r : List (Attr msg)) (h : (k == "role") = false) :
    attrsValidAriaRoles (Attr.opt k v :: r) = attrsValidAriaRoles r := by
  unfold Attr.opt; split
  · rfl
  · simp only [attrsValidAriaRoles, bne, h, Bool.not_false, Bool.true_or, Bool.true_and]

def isFormControlTag (tag : String) : Bool := tag == "input" || tag == "select" || tag == "textarea"
def headingLevel? : String → Option Nat | "h1" => some 1 | "h2" => some 2 | "h3" => some 3 | "h4" => some 4 | "h5" => some 5 | "h6" => some 6 | _ => none
def listNoDups : List String → Bool | [] => true | x :: xs => !xs.contains x && listNoDups xs
@[simp] theorem listNoDups_nil : listNoDups [] = true := rfl
@[simp] theorem listNoDups_singleton (x : String) : listNoDups [x] = true := rfl
@[simp] theorem listNoDups_ite (p : Prop) [Decidable p] (a b : List String) :
    listNoDups (if p then a else b) = if p then listNoDups a else listNoDups b := by split <;> rfl
@[simp] theorem collectIdOpt_eq (v : String) (r : List String) :
    (match (if v = "" then none else some v) with | some x => if x = "" then r else x :: r | none => r) =
    if v = "" then r else v :: r := by
  by_cases h : v = "" <;> simp only [h, ↓reduceIte]
def headingLevelsOrderedFrom (prev : Nat) : List Nat → Bool | [] => true | lvl :: rest => (prev == 0 || lvl ≤ prev + 1) && headingLevelsOrderedFrom lvl rest

/-! ### Unified `Html.fold` Paramorphism & Accessibility Predicates -/

section
variable {msg γ : Type} (onText : String → γ) (onElem : String → List (Attr msg) → List (Html msg) → γ → γ) (nil : γ) (cons : γ → γ → γ)
mutual
  def Html.fold : Html msg → γ | .text s => onText s | .element tag attrs kids => onElem tag attrs kids (Html.foldList kids)
  def Html.foldList : List (Html msg) → γ | [] => nil | c :: cs => cons (Html.fold c) (Html.foldList cs)
end
end

private theorem mkCanonicalElem_cases {msg : Type} (t : String) (a : List (Attr msg)) (cs : List (Html msg)) :
    (t = "span" ∧ onlySignalBind a = true ∧ ∃ c₀, cs = [c₀] ∧ mkCanonicalElem t a (Html.canonicalList cs) = c₀.canonical) ∨
    mkCanonicalElem t a (Html.canonicalList cs) = .element t (a.filterMap Attr.canonical) (Html.canonicalList cs) := by
  unfold mkCanonicalElem; split
  · next h =>
    have ⟨ht, ha⟩ := Bool.and_eq_true_iff.1 h
    cases cs with
    | cons c₀ rest => cases rest with | nil => exact .inl ⟨beq_iff_eq.1 ht, ha, c₀, rfl, rfl⟩ | cons _ _ => exact .inr rfl
    | nil => exact .inr rfl
  · exact .inr rfl

section FoldMap
variable {α β γ : Type} (f : α → β) (onText : String → γ) (onElemα : String → List (Attr α) → List (Html α) → γ → γ) (onElemβ : String → List (Attr β) → List (Html β) → γ → γ) (nil : γ) (cons : γ → γ → γ)
  (hElem : ∀ t a cs r, onElemβ t (a.map (Attr.map f)) (Html.mapChildren f cs) r = onElemα t a cs r)
include hElem
private theorem htmlFold_map_both :
    (∀ h : Html α, Html.fold onText onElemβ nil cons (h.map f) = Html.fold onText onElemα nil cons h) ∧
    (∀ cs : List (Html α), Html.foldList onText onElemβ nil cons (Html.mapChildren f cs) = Html.foldList onText onElemα nil cons cs) :=
  Html.ind (fun _ => rfl) (fun t a cs ih => by change onElemβ t (a.map (Attr.map f)) (Html.mapChildren f cs) (Html.foldList _ _ _ _ (Html.mapChildren f cs)) = _; rw [ih, hElem]; rfl)
    rfl (fun c cs ihc ihcs => by change cons (Html.fold _ _ _ _ (c.map f)) (Html.foldList _ _ _ _ (Html.mapChildren f cs)) = _; rw [ihc, ihcs]; rfl)
theorem Html.fold_map (h : Html α) : Html.fold onText onElemβ nil cons (h.map f) = Html.fold onText onElemα nil cons h := (htmlFold_map_both f onText onElemα onElemβ nil cons hElem).1 h
theorem Html.foldList_map (cs : List (Html α)) : Html.foldList onText onElemβ nil cons (Html.mapChildren f cs) = Html.foldList onText onElemα nil cons cs := (htmlFold_map_both f onText onElemα onElemβ nil cons hElem).2 cs
end FoldMap

section FoldCanon
variable {msg γ : Type} (onText : String → γ) (onElem : String → List (Attr msg) → List (Html msg) → γ → γ) (nil : γ) (cons : γ → γ → γ)
@[simp] theorem Html.fold_text (s : String) : Html.fold onText onElem nil cons (.text s) = onText s := rfl
@[simp] theorem Html.fold_element (tag : String) (attrs : List (Attr msg)) (kids : List (Html msg)) : Html.fold onText onElem nil cons (.element tag attrs kids) = onElem tag attrs kids (Html.foldList onText onElem nil cons kids) := rfl
@[simp] theorem Html.foldList_nil : Html.foldList onText onElem nil cons [] = nil := rfl
@[simp] theorem Html.foldList_cons (c : Html msg) (cs : List (Html msg)) : Html.foldList onText onElem nil cons (c :: cs) = cons (Html.fold onText onElem nil cons c) (Html.foldList onText onElem nil cons cs) := rfl
variable (hUnwrap : ∀ a c₀ r, onlySignalBind a = true → onElem "span" a [c₀] (cons r nil) = r)
  (hElem : ∀ t a cs r, onElem t (a.filterMap Attr.canonical) (Html.canonicalList cs) r = onElem t a cs r)
include hUnwrap hElem
private theorem htmlFold_canonical_both :
    (∀ h : Html msg, Html.fold onText onElem nil cons h.canonical = Html.fold onText onElem nil cons h) ∧
    (∀ cs : List (Html msg), (∀ c ∈ cs, Html.fold onText onElem nil cons c.canonical = Html.fold onText onElem nil cons c) ∧ Html.foldList onText onElem nil cons (Html.canonicalList cs) = Html.foldList onText onElem nil cons cs) :=
  Html.ind (fun _ => rfl) (fun t a cs ih => by
      change Html.fold onText onElem nil cons (mkCanonicalElem t a (Html.canonicalList cs)) = _
      rcases mkCanonicalElem_cases t a cs with ⟨rfl, ha, c₀, rfl, heq⟩ | heq
      · rw [heq, Html.fold, Html.foldList, Html.foldList, hUnwrap a c₀ _ ha]; exact ih.1 c₀ (.head _)
      · rw [heq, Html.fold, Html.fold, ih.2, hElem])
    ⟨(fun _ h => nomatch h), rfl⟩ (fun _ _ ihc ihcs => ⟨fun _ hx => (List.mem_cons.1 hx).elim (· ▸ ihc) (ihcs.1 _), by simp only [Html.canonicalList, Html.foldList, ihc, ihcs.2]⟩)
theorem Html.fold_canonical (h : Html msg) : Html.fold onText onElem nil cons h.canonical = Html.fold onText onElem nil cons h := (htmlFold_canonical_both onText onElem nil cons hUnwrap hElem).1 h
theorem Html.foldList_canonical (cs : List (Html msg)) : Html.foldList onText onElem nil cons (Html.canonicalList cs) = Html.foldList onText onElem nil cons cs := ((htmlFold_canonical_both onText onElem nil cons hUnwrap hElem).2 cs).2
end FoldCanon

section FoldEq
variable {msg γ : Type} (F : Html msg → γ) (FL : List (Html msg) → γ) (onText : String → γ) (onElem : String → List (Attr msg) → List (Html msg) → γ → γ) (nil : γ) (cons : γ → γ → γ)
  (hT : ∀ s, F (.text s) = onText s) (hE : ∀ t a ks, F (.element t a ks) = onElem t a ks (FL ks)) (hN : FL [] = nil) (hC : ∀ c cs, FL (c :: cs) = cons (F c) (FL cs))
include hT hE hN hC
private theorem htmlFold_eq_both : (∀ h, F h = Html.fold onText onElem nil cons h) ∧ (∀ cs, FL cs = Html.foldList onText onElem nil cons cs) :=
  Html.ind hT (fun _ _ _ ih => by rw [hE, Html.fold, ih]) hN (fun _ _ ihc ihcs => by rw [hC, Html.foldList, ihc, ihcs])
theorem Html.fold_eq_node (h : Html msg) : F h = Html.fold onText onElem nil cons h := (htmlFold_eq_both F FL onText onElem nil cons hT hE hN hC).1 h
theorem Html.fold_eq_list (cs : List (Html msg)) : FL cs = Html.foldList onText onElem nil cons cs := (htmlFold_eq_both F FL onText onElem nil cons hT hE hN hC).2 cs
end FoldEq

theorem Html.foldList_all_mapList {α : Type _} {msg : Type} (onText : String → Bool)
    (onElem : String → List (Attr msg) → List (Html msg) → Bool → Bool) (g : α → Html msg) (l : List α) :
    Html.foldList onText onElem true (· && ·) (l.map g) = true ↔ ∀ x ∈ l, Html.fold onText onElem true (· && ·) (g x) = true := by
  induction l with | nil => simp only [List.map_nil, Html.foldList, List.not_mem_nil, false_implies, implies_true] | cons _ _ ih => simp only [List.map_cons, Html.foldList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem Html.allElem_map {α β : Type} (f : α → β) {pα : String → List (Attr α) → List (Html α) → Bool} {pβ : String → List (Attr β) → List (Html β) → Bool}
    (hp : ∀ t a cs, pβ t (a.map (Attr.map f)) (Html.mapChildren f cs) = pα t a cs) (h : Html α) :
    Html.fold (fun _ => true) (fun t a k r => pβ t a k && r) true (· && ·) (h.map f) = Html.fold (fun _ => true) (fun t a k r => pα t a k && r) true (· && ·) h :=
  Html.fold_map f _ _ _ _ _ (fun t a cs _ => by rw [hp t a cs]) h
private theorem Html.allElem_canonical {msg : Type} {p : String → List (Attr msg) → List (Html msg) → Bool}
    (hSpan : ∀ a c₀, onlySignalBind a = true → p "span" a [c₀] = true)
    (hp : ∀ t a cs, p t (a.filterMap Attr.canonical) (Html.canonicalList cs) = p t a cs) (h : Html msg) :
    Html.fold (fun _ => true) (fun t a k r => p t a k && r) true (· && ·) h.canonical = Html.fold (fun _ => true) (fun t a k r => p t a k && r) true (· && ·) h :=
  Html.fold_canonical _ _ _ _ (fun a c₀ _ ha => by rw [hSpan a c₀ ha, Bool.true_and, Bool.and_true]) (fun t a cs _ => by rw [hp t a cs]) h

local macro "html_fold_def" fn:ident flist:ident tmap:ident tcan:ident ty:term " | " onT:term " | " onE:term " | " nil:term " | " cons:term " | " pm:tacticSeq " | " pu:term " | " pc:tacticSeq : command =>
  `(def $fn {msg : Type} : Html msg → $ty := Html.fold ($onT) ($onE) ($nil) ($cons)
    abbrev $flist {msg : Type} : List (Html msg) → $ty := Html.foldList ($onT) ($onE) ($nil) ($cons)
    @[simp] theorem $tmap {α β : Type} (f : α → β) (h : Html α) : $fn (h.map f) = $fn h := Html.fold_map f _ _ _ _ _ (fun _ _ _ _ => by $pm) h
    @[simp] theorem $tcan {msg : Type} (h : Html msg) : $fn (Html.canonical h) = $fn h := Html.fold_canonical _ _ _ _ ($pu) (fun _ _ _ _ => by $pc) h)

html_fold_def Html.hasAccessibleNameChild Html.hasAccessibleNameChildren Html.hasAccessibleNameChild_map Html.hasAccessibleNameChild_canonical Bool
  | isNonBlank | (fun tag attrs _ r => (tag == "img" && hasNonBlankAttr "alt" attrs) || hasNonBlankAttr "aria-label" attrs || hasNonBlankAttr "aria-labelledby" attrs || r) | false | (· || ·)
  | simp only [hasNonBlankAttr_map] | (fun a _ r ha => by simp only [hasNonBlankAttr, attrValue_of_onlySignalBind "aria-label" a ha, attrValue_of_onlySignalBind "aria-labelledby" a ha]; cases r <;> rfl)
  | simp only [hasNonBlankAttr_canonical "alt" (by decide), hasNonBlankAttr_canonical "aria-label" (by decide), hasNonBlankAttr_canonical "aria-labelledby" (by decide)]
@[simp] theorem Html.hasAccessibleNameChildren_map {α β : Type} (f : α → β) (cs : List (Html α)) : Html.hasAccessibleNameChildren (Html.mapChildren f cs) = Html.hasAccessibleNameChildren cs := Html.foldList_map f _ _ _ _ _ (fun _ _ _ _ => by simp only [hasNonBlankAttr_map]) cs
@[simp] theorem Html.hasAccessibleNameChildren_canonical {msg : Type} (cs : List (Html msg)) : Html.hasAccessibleNameChildren (Html.canonicalList cs) = Html.hasAccessibleNameChildren cs :=
  Html.foldList_canonical _ _ _ _ (fun a _ r ha => by simp only [hasNonBlankAttr, attrValue_of_onlySignalBind "aria-label" a ha, attrValue_of_onlySignalBind "aria-labelledby" a ha]; cases r <;> rfl)
    (fun _ _ _ _ => by simp only [hasNonBlankAttr_canonical "alt" (by decide), hasNonBlankAttr_canonical "aria-label" (by decide), hasNonBlankAttr_canonical "aria-labelledby" (by decide)]) cs

def Html.elemHasAccessibleName (attrs : List (Attr msg)) (kids : List (Html msg)) : Bool :=
  hasNonBlankAttr "aria-label" attrs || hasNonBlankAttr "aria-labelledby" attrs || hasNonBlankAttr "title" attrs || Html.hasAccessibleNameChildren kids

html_fold_def Html.containsFormControl Html.containsFormControlList Html.containsFormControl_map Html.containsFormControl_canonical Bool
  | (fun _ => false) | (fun tag _ _ r => isFormControlTag tag || r) | false | (· || ·) | rfl | (fun _ _ r _ => by cases r <;> rfl) | rfl
@[simp] theorem Html.containsFormControlList_map {α β : Type} (f : α → β) (cs : List (Html α)) : Html.containsFormControlList (Html.mapChildren f cs) = Html.containsFormControlList cs := Html.foldList_map f _ _ _ _ _ (fun _ _ _ _ => rfl) cs
@[simp] theorem Html.containsFormControlList_canonical {msg : Type} (cs : List (Html msg)) : Html.containsFormControlList (Html.canonicalList cs) = Html.containsFormControlList cs := Html.foldList_canonical _ _ _ _ (fun _ _ r _ => by cases r <;> rfl) (fun _ _ _ _ => rfl) cs

local macro "a11y_all_elem" step:ident full:ident flist:ident tmap:ident tcan:ident tml:ident alias:ident
    " | " pred:term " | " pm:tacticSeq " | " pspan:term " | " pcan:tacticSeq : command =>
  `(@[simp] def $step {msg : Type} (tag : String) (attrs : List (Attr msg)) (kids : List (Html msg)) (r : Bool) : Bool := $pred tag attrs kids && r
    def $full {msg : Type} : Html msg → Bool := Html.fold (fun _ => true) $step true (· && ·)
    abbrev $flist {msg : Type} : List (Html msg) → Bool := Html.foldList (fun _ => true) $step true (· && ·)
    @[simp] theorem $tmap {α β : Type} (f : α → β) (h : Html α) : $full (h.map f) = $full h := Html.allElem_map f (fun _ _ _ => by $pm) h
    @[simp] theorem $tcan {msg : Type} (h : Html msg) : $full (Html.canonical h) = $full h := Html.allElem_canonical $pspan (fun _ _ _ => by $pcan) h
    theorem $tml {α msg : Type} (g : α → Html msg) (l : List α) : $flist (l.map g) = true ↔ ∀ x ∈ l, $full (g x) = true := Html.foldList_all_mapList _ _ g l
    abbrev $alias {msg : Type} : Html msg → Bool := $full)

a11y_all_elem imgsHaveAltStep Html.imgsHaveAlt Html.imgsHaveAltList Html.imgsHaveAlt_map Html.imgsHaveAlt_canonical Html.imgsHaveAltList_mapList imgsHaveAlt
  | (fun tag attrs _ => tag != "img" || hasAttr "alt" attrs) | simp only [hasAttr_map] | (fun _ _ _ => rfl) | simp only [hasAttr_canonical "alt" (by decide)]
a11y_all_elem buttonsAccessibleStep Html.buttonsAccessible Html.buttonsAccessibleList Html.buttonsAccessible_map Html.buttonsAccessible_canonical Html.buttonsAccessibleList_mapList buttonsAccessible
  | (fun tag attrs kids => !(tag == "button" || tag == "a") || Html.elemHasAccessibleName attrs kids) | simp only [Html.elemHasAccessibleName, hasNonBlankAttr_map, Html.hasAccessibleNameChildren_map] | (fun _ _ _ => rfl)
  | simp only [Html.elemHasAccessibleName, hasNonBlankAttr_canonical "aria-label" (by decide), hasNonBlankAttr_canonical "aria-labelledby" (by decide), hasNonBlankAttr_canonical "title" (by decide), Html.hasAccessibleNameChildren_canonical]
a11y_all_elem validAriaRolesStep Html.validAriaRoles Html.validAriaRolesList Html.validAriaRoles_map Html.validAriaRoles_canonical Html.validAriaRolesList_mapList validAriaRoles
  | (fun _ attrs _ => attrsValidAriaRoles attrs) | exact attrsValidAriaRoles_map _ _ | (fun a _ ha => attrsValidAriaRoles_of_onlySignalBind a ha) | exact attrsValidAriaRoles_canonical _
a11y_all_elem labelsAssociatedStep Html.labelsAssociated Html.labelsAssociatedList Html.labelsAssociated_map Html.labelsAssociated_canonical Html.labelsAssociatedList_mapList labelsAssociated
  | (fun tag attrs kids => tag != "label" || hasNonBlankAttr "for" attrs || Html.containsFormControlList kids) | simp only [hasNonBlankAttr_map, Html.containsFormControlList_map] | (fun _ _ _ => rfl) | simp only [hasNonBlankAttr_canonical "for" (by decide), Html.containsFormControlList_canonical]
a11y_all_elem htmlHasLangStep Html.htmlHasLang Html.htmlHasLangList Html.htmlHasLang_map Html.htmlHasLang_canonical Html.htmlHasLangList_mapList htmlHasLang
  | (fun tag attrs _ => tag != "html" || hasNonBlankAttr "lang" attrs) | simp only [hasNonBlankAttr_map] | (fun _ _ _ => rfl) | simp only [hasNonBlankAttr_canonical "lang" (by decide)]

html_fold_def Html.collectIds Html.collectIdsList Html.collectIds_map Html.collectIds_canonical (List String)
  | (fun _ => []) | (fun _ attrs _ r => match attrValue "id" attrs with | some v => if v.isEmpty then r else v :: r | none => r) | [] | (· ++ ·)
  | simp only [attrValue_map] | (fun a _ _ ha => by simp only [attrValue_of_onlySignalBind "id" a ha, List.append_nil]) | simp only [attrValue_canonical "id" (by decide)]
html_fold_def Html.collectHeadings Html.collectHeadingsList Html.collectHeadings_map Html.collectHeadings_canonical (List Nat)
  | (fun _ => []) | (fun tag _ _ r => match headingLevel? tag with | some lvl => lvl :: r | none => r) | [] | (· ++ ·) | rfl | (fun _ _ _ _ => List.append_nil _) | rfl

def Html.noDuplicateIds (h : Html msg) : Bool := listNoDups (Html.collectIds h)
def Html.headingsOrdered (h : Html msg) : Bool := headingLevelsOrderedFrom 0 (Html.collectHeadings h)
def Html.a11yValid (h : Html msg) : Bool :=
  Html.imgsHaveAlt h && Html.buttonsAccessible h && Html.validAriaRoles h && Html.labelsAssociated h && Html.noDuplicateIds h && Html.headingsOrdered h && Html.htmlHasLang h

@[simp] theorem Html.noDuplicateIds_map {α β : Type} (f : α → β) (h : Html α) : Html.noDuplicateIds (h.map f) = Html.noDuplicateIds h := congrArg listNoDups (Html.collectIds_map f h)
@[simp] theorem Html.noDuplicateIds_canonical {msg : Type} (h : Html msg) : Html.noDuplicateIds (Html.canonical h) = Html.noDuplicateIds h := congrArg listNoDups (Html.collectIds_canonical h)
@[simp] theorem Html.headingsOrdered_map {α β : Type} (f : α → β) (h : Html α) : Html.headingsOrdered (h.map f) = Html.headingsOrdered h := congrArg (headingLevelsOrderedFrom 0) (Html.collectHeadings_map f h)
@[simp] theorem Html.headingsOrdered_canonical {msg : Type} (h : Html msg) : Html.headingsOrdered (Html.canonical h) = Html.headingsOrdered h := congrArg (headingLevelsOrderedFrom 0) (Html.collectHeadings_canonical h)
@[simp] theorem Html.a11yValid_map {α β : Type} (f : α → β) (h : Html α) : Html.a11yValid (h.map f) = Html.a11yValid h := by simp only [Html.a11yValid, Html.imgsHaveAlt_map, Html.buttonsAccessible_map, Html.validAriaRoles_map, Html.labelsAssociated_map, Html.noDuplicateIds_map, Html.headingsOrdered_map, Html.htmlHasLang_map]
@[simp] theorem Html.a11yValid_canonical {msg : Type} (h : Html msg) : Html.a11yValid (Html.canonical h) = Html.a11yValid h := by simp only [Html.a11yValid, Html.imgsHaveAlt_canonical, Html.buttonsAccessible_canonical, Html.validAriaRoles_canonical, Html.labelsAssociated_canonical, Html.noDuplicateIds_canonical, Html.headingsOrdered_canonical, Html.htmlHasLang_canonical]

abbrev noDuplicateIds {msg : Type} : Html msg → Bool := Html.noDuplicateIds
abbrev headingsOrdered {msg : Type} : Html msg → Bool := Html.headingsOrdered
abbrev a11yValid {msg : Type} : Html msg → Bool := Html.a11yValid

/-! ## Core JS-Safe & Kernel-Reducible String Primitives (`Qed.Str`) -/

namespace Str

def splitCharAux (sep : Char) (cur : List Char) (acc : List String) : List Char → List String
  | [] => (ofListFast cur.reverse :: acc).reverse
  | c :: cs => if c == sep then splitCharAux sep [] (ofListFast cur.reverse :: acc) cs else splitCharAux sep (c :: cur) acc cs
def splitChar (s : String) (sep : Char) : List String := splitCharAux sep [] [] (toChars s)

theorem splitCharAux_acc (sep : Char) : ∀ (xs cur : List Char) (acc : List String), splitCharAux sep cur acc xs = acc.reverse ++ splitCharAux sep cur [] xs
  | [], _, _ => by simp only [splitCharAux, List.reverse_cons, List.reverse_nil, List.nil_append]
  | c :: cs, cur, acc => by simp only [splitCharAux]; split; (rw [splitCharAux_acc sep cs [] (_ :: acc), splitCharAux_acc sep cs [] [_], List.reverse_cons, List.reverse_singleton, List.append_assoc]); exact splitCharAux_acc sep cs (c :: cur) acc

theorem splitCharAux_append_not_mem (sep : Char) : ∀ (xs ys cur : List Char) (acc : List String), sep ∉ xs → splitCharAux sep cur acc (xs ++ sep :: ys) = splitCharAux sep [] (String.ofList (cur.reverse ++ xs) :: acc) ys
  | [], _, _, _, _ => by simp only [List.nil_append, splitCharAux, beq_self_eq_true, ↓reduceIte, List.append_nil, ofListFast_eq]
  | c :: xs, ys, cur, acc, hnd => by
      simp only [List.cons_append, splitCharAux, beq_false_of_ne (fun h : c = sep => hnd (h ▸ .head _)), Bool.false_eq_true, ↓reduceIte]
      rw [splitCharAux_append_not_mem sep xs ys (c :: cur) acc (fun hm => hnd (.tail _ hm)), List.reverse_cons, List.append_assoc, List.singleton_append]

theorem splitCharAux_not_mem (sep : Char) : ∀ (xs cur : List Char) (acc : List String), sep ∉ xs → splitCharAux sep cur acc xs = (String.ofList (cur.reverse ++ xs) :: acc).reverse
  | [], _, _, _ => by simp only [splitCharAux, List.append_nil, ofListFast_eq]
  | c :: xs, cur, acc, hnd => by
      simp only [splitCharAux, beq_false_of_ne (fun h : c = sep => hnd (h ▸ .head _)), Bool.false_eq_true, ↓reduceIte]
      rw [splitCharAux_not_mem sep xs (c :: cur) acc (fun hm => hnd (.tail _ hm))]; simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

def parseNatAux (acc : Nat) : List Char → Option Nat | [] => some acc | c :: cs => if '0' ≤ c && c ≤ '9' then parseNatAux (acc * 10 + (c.toNat - 48)) cs else none
def parseNat? (s : String) : Option Nat := match toChars s with | [] => none | cs => parseNatAux 0 cs
def parseInt? (s : String) : Option Int := match toChars s with | [] | ['-'] => none | '-' :: cs => (parseNatAux 0 cs).map (fun n => -(Int.ofNat n)) | cs => (parseNatAux 0 cs).map Int.ofNat

theorem digitChar_ok (d : Fin 10) : ('0' ≤ Nat.digitChar d.val ∧ Nat.digitChar d.val ≤ '9') ∧ (Nat.digitChar d.val).toNat - 48 = d.val ∧ Nat.digitChar d.val ≠ '-' := by revert d; decide
theorem toDigitsCore_ne_nil : ∀ fuel n ds, Nat.toDigitsCore 10 (fuel + 1) n ds ≠ []
  | 0, n, ds => by rw [Nat.toDigitsCore]; by_cases hq : n / 10 = 0 <;> simp [hq, Nat.toDigitsCore]
  | fuel + 1, n, ds => by rw [Nat.toDigitsCore]; by_cases hq : n / 10 = 0 <;> simp [hq, toDigitsCore_ne_nil]

private theorem parseNatAux_digit (acc d : Nat) (hd : d < 10) (ds : List Char) : parseNatAux acc (Nat.digitChar d :: ds) = parseNatAux (acc * 10 + d) ds := by
  have ⟨⟨h1, h2⟩, hval, _⟩ := digitChar_ok ⟨d, hd⟩; simp only [parseNatAux, decide_eq_true h1, decide_eq_true h2, Bool.and_self, ↓reduceIte, hval]

theorem parseNatAux_toDigitsCore : ∀ fuel n ds, n ≤ fuel → parseNatAux 0 (Nat.toDigitsCore 10 (fuel + 1) n ds) = parseNatAux n ds
  | 0, n, _, hn => by obtain rfl : n = 0 := (by omega); rfl
  | fuel + 1, n, ds, hn => by
      rw [Nat.toDigitsCore]; by_cases hq : n / 10 = 0
      · simp only [hq, ↓reduceIte]; rw [parseNatAux_digit 0 (n % 10) (Nat.mod_lt _ (by omega)) ds, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (show n < 10 by omega)]
      · simp only [hq, ↓reduceIte]; rw [parseNatAux_toDigitsCore fuel (n / 10) _ (by omega), parseNatAux_digit (n / 10) (n % 10) (Nat.mod_lt _ (by omega)) ds, Nat.mul_comm (n / 10) 10, Nat.div_add_mod]

private theorem repr_parseNatAux (n : Nat) : ∃ c cs, (Nat.repr n).toList = c :: cs ∧ parseNatAux 0 (c :: cs) = some n := by
  unfold Nat.repr Nat.toDigits; rw [String.toList_ofList]; have h1 := parseNatAux_toDigitsCore n n [] (Nat.le_refl n)
  cases h : Nat.toDigitsCore 10 (n + 1) n [] with | nil => exact absurd h (toDigitsCore_ne_nil n n []) | cons c cs => exact ⟨c, cs, rfl, h ▸ h1⟩

theorem parseNat?_repr (n : Nat) : parseNat? (Nat.repr n) = some n := by obtain ⟨c, cs, hl, hp⟩ := repr_parseNatAux n; unfold parseNat?; rw [toChars_eq_toList, hl]; exact hp

theorem parseInt?_repr (i : Int) : parseInt? (Int.repr i) = some i := by
  cases i with
  | ofNat n =>
      obtain ⟨c, cs, hl, hp⟩ := repr_parseNatAux n; have hnc : c ≠ '-' := fun heq => by subst heq; cases hp
      simp only [Int.repr, parseInt?, toChars_eq_toList, hl]; split; · cases ‹_›
      · exact absurd (List.cons.inj ‹_›).1 hnc
      · exact absurd (List.cons.inj ‹_›).1 hnc
      · rw [hp]; rfl
  | negSucc n => obtain ⟨c, cs, hl, hp⟩ := repr_parseNatAux (n + 1); simp only [Int.repr, parseInt?, toChars_eq_toList, String.toList_append, show "-".toList = ['-'] from rfl, List.cons_append, List.nil_append, hl]; rw [hp]; rfl

theorem nat_toString_digits (n : Nat) : ∀ c ∈ (toString n).toList, '0' ≤ c ∧ c ≤ '9' := by
  have hmem : ∀ m b acc, (∀ y ∈ acc, '0' ≤ y ∧ y ≤ '9') → ∀ y ∈ Nat.toDigitsCore 10 m b acc, '0' ≤ y ∧ y ≤ '9' := fun m => by
    induction m with | zero => exact fun _ _ hacc => hacc | succ _ ih =>
      intro b acc hacc y hy; unfold Nat.toDigitsCore at hy; dsimp only at hy; have hd := (digitChar_ok ⟨b % 10, Nat.mod_lt b (by decide)⟩).1
      split at hy; exact (List.mem_cons.1 hy).elim (· ▸ hd) (hacc y); exact ih (b / 10) _ (fun z hz => (List.mem_cons.1 hz).elim (· ▸ hd) (hacc z)) y hy
  intro c hc; rw [show (toString n).toList = Nat.toDigits 10 n from String.toList_ofList] at hc; exact hmem (n + 1) n [] nofun c hc

private theorem not_digit_of_lt_or_gt {d : Char} (hd : d < '0' ∨ '9' < d) (h1 : '0' ≤ d) (h2 : d ≤ '9') : False := by
  have : 48 ≤ d.toNat := h1; have : d.toNat ≤ 57 := h2; rcases hd with hlt | hgt <;> ((first | have : d.toNat < 48 := hlt | have : 57 < d.toNat := hgt); omega)
theorem nat_toString_not_mem {d : Char} (hd : d < '0' ∨ '9' < d) (n : Nat) : d ∉ (toString n).toList := fun hm => let ⟨h1, h2⟩ := nat_toString_digits n d hm; not_digit_of_lt_or_gt hd h1 h2
private theorem digit_mem_digits {c : Char} (h1 : '0' ≤ c) (h2 : c ≤ '9') : c ∈ ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'] := by
  have h1' : 48 ≤ c.toNat := h1; have h2' : c.toNat ≤ 57 := h2; rw [show c = Char.ofNat (48 + (c.toNat - 48)) by rw [Nat.add_sub_cancel' h1', Char.ofNat_toNat]]
  exact (by decide : ∀ d : Fin 10, Char.ofNat (48 + d.val) ∈ ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9']) ⟨c.toNat - 48, by omega⟩
theorem nat_toString_all {p : Char → Bool} (hp : "0123456789".toList.all p = true) (n : Nat) : (toString n).toList.all p = true :=
  List.all_eq_true.2 fun c hc => let ⟨h1, h2⟩ := nat_toString_digits n c hc; List.all_eq_true.1 hp c (digit_mem_digits h1 h2)
theorem nat_toString_injective {a b : Nat} (h : toString a = toString b) : a = b := Option.some.inj (by have h' : Nat.repr a = Nat.repr b := h; rw [← parseNat?_repr a, ← parseNat?_repr b, h'])
theorem int_toString_chars (i : Int) : ∀ c ∈ (toString i).toList, c = '-' ∨ ('0' ≤ c ∧ c ≤ '9') := by
  cases i with | ofNat n => exact fun c hc => .inr (nat_toString_digits n c hc) | negSucc n =>
    intro c hc; rw [show (toString (Int.negSucc n)).toList = '-' :: (toString (n + 1)).toList from by change ("-" ++ Nat.repr (n + 1)).toList = _; rw [String.toList_append]; rfl] at hc
    exact (List.mem_cons.1 hc).elim .inl fun hm => .inr (nat_toString_digits (n + 1) c hm)
theorem int_toString_not_mem {d : Char} (hd : d ≠ '-' ∧ (d < '0' ∨ '9' < d)) (i : Int) : d ∉ (toString i).toList := fun hm => (int_toString_chars i d hm).elim hd.1 fun ⟨h1, h2⟩ => not_digit_of_lt_or_gt hd.2 h1 h2
theorem int_toString_all {p : Char → Bool} (hp : "-0123456789".toList.all p = true) (i : Int) : (toString i).toList.all p = true :=
  List.all_eq_true.2 fun c hc => (int_toString_chars i c hc).elim (fun heq => List.all_eq_true.1 hp c (heq ▸ .head _)) (fun ⟨h1, h2⟩ => List.all_eq_true.1 hp c (.tail '-' (digit_mem_digits h1 h2)))
theorem int_toString_injective {a b : Int} (h : toString a = toString b) : a = b := Option.some.inj (by have h' : Int.repr a = Int.repr b := h; rw [← parseInt?_repr a, ← parseInt?_repr b, h'])

theorem list_append_sep_inj {α : Type} {d : α} {xs₁ xs₂ ys₁ ys₂ : List α}
    (h₁ : d ∉ xs₁) (h₂ : d ∉ xs₂) (heq : xs₁ ++ d :: ys₁ = xs₂ ++ d :: ys₂) : xs₁ = xs₂ ∧ ys₁ = ys₂ := by
  induction xs₁ generalizing xs₂ with
  | nil => cases xs₂ with | nil => exact ⟨rfl, (List.cons.inj heq).2⟩ | cons _ _ => exact absurd (List.cons.inj heq).1 (fun h => h₂ (h ▸ List.mem_cons_self))
  | cons _ _ ih => cases xs₂ with
      | nil => exact absurd (List.cons.inj heq).1.symm (fun h => h₁ (h ▸ List.mem_cons_self))
      | cons _ _ => have ⟨hab, htl⟩ := List.cons.inj heq; have ⟨has, hys⟩ := ih (fun hm => h₁ (.tail _ hm)) (fun hm => h₂ (.tail _ hm)) htl; exact ⟨hab ▸ has ▸ rfl, hys⟩

theorem str_toString (s : String) : toString s = s := rfl
theorem str_append_left_cancel {p x y : String} (h : p ++ x = p ++ y) : x = y :=
  String.ext (List.append_cancel_left (as := p.toList) (by rw [← String.toList_append, ← String.toList_append, h]))
theorem str_append_right_cancel {s x y : String} (h : x ++ s = y ++ s) : x = y :=
  String.ext (List.append_cancel_right (bs := s.toList) (by rw [← String.toList_append, ← String.toList_append, h]))

theorem str_split_sep_inj {sep a₁ a₂ r₁ r₂ : String} {d : Char}
    (hsep : sep.toList.head? = some d) (h₁ : d ∉ a₁.toList) (h₂ : d ∉ a₂.toList)
    (heq : a₁ ++ (sep ++ r₁) = a₂ ++ (sep ++ r₂)) : a₁ = a₂ ∧ r₁ = r₂ := by
  have htl := congrArg String.toList heq; simp only [String.toList_append] at htl
  cases hsp : sep.toList with
  | nil => rw [hsp] at hsep; cases hsep
  | cons _ _ => rw [hsp] at hsep htl; cases hsep; have ⟨ha, hrest⟩ := list_append_sep_inj h₁ h₂ htl; exact ⟨String.ext ha, String.ext (List.append_cancel_left hrest)⟩

private theorem list_append_ne_of_diff_prefix {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {p₁ p₂ x y : List α}, (p₁.zip p₂).any (fun ab => ab.1 != ab.2) = true → p₁ ++ x = p₂ ++ y → False
  | [], _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, _, _, h, heq => by
      have ⟨hab, htl⟩ := List.cons.inj heq; simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_true, bne_iff_ne] at h
      exact h.elim (· hab) (list_append_ne_of_diff_prefix · htl)

theorem str_append_ne_of_diff_prefix {p₁ p₂ x y : String} (hdiff : (p₁.toList.zip p₂.toList).any (fun ab => ab.1 != ab.2) = true) (heq : p₁ ++ x = p₂ ++ y) : False :=
  list_append_ne_of_diff_prefix hdiff (by simpa [String.toList_append] using congrArg String.toList heq)
theorem str_not_mem_append {a b : String} {d : Char} (ha : d ∉ a.toList) (hb : d ∉ b.toList) : d ∉ (a ++ b).toList := fun hm => (List.mem_append.1 (String.toList_append ▸ hm)).elim ha hb
theorem str_not_mem_of_toList_all {s : String} {p : Char → Bool} {d : Char} (hall : s.toList.all p = true) (hd : p d = false) : d ∉ s.toList := fun hm => Bool.false_ne_true (hd ▸ List.all_eq_true.1 hall d hm)
theorem str_not_mem_of_all {s : String} {p : Char → Bool} {d : Char} (hall : s.all p = true) (hd : p d = false) : d ∉ s.toList := str_not_mem_of_toList_all (String.all_bool_eq ▸ hall) hd
theorem str_not_mem_of_forall {s : String} {P : Char → Prop} {d : Char} (h : ∀ c ∈ s.toList, P c) (hd : ¬ P d) : d ∉ s.toList := fun hm => hd (h d hm)
theorem str_not_mem_of_contains_false {s : String} {d : Char} (h : s.contains d = false) : d ∉ s.toList := by rwa [String.contains_char_eq, decide_eq_false_iff_not] at h
theorem str_not_mem_of_not_contains {s : String} {d : Char} (h : ¬ s.contains d = true) : d ∉ s.toList := by rwa [String.contains_char_eq, decide_eq_true_eq] at h
theorem str_not_mem_of_mem_list {s : String} {xs : List String} {d : Char} (hmem : s ∈ xs) (hall : xs.all (fun x => !x.toList.contains d) = true) : d ∉ s.toList :=
  fun hm => Bool.false_ne_true (((Bool.not_eq_true' _).mp (List.all_eq_true.1 hall s hmem)) ▸ List.contains_iff_mem.2 hm)
theorem str_not_mem_of_mem_array {s : String} {xs : Array String} {d : Char} (hmem : s ∈ xs) (hall : xs.toList.all (fun x => !x.toList.contains d) = true) : d ∉ s.toList := str_not_mem_of_mem_list (Array.mem_def.1 hmem) hall
theorem str_all_of_mem_list {s : String} {xs : List String} {p : Char → Bool} (hmem : s ∈ xs) (hall : xs.all (fun x => x.toList.all p) = true) : s.toList.all p = true := List.all_eq_true.1 hall s hmem
theorem str_all_of_mem_array {s : String} {xs : Array String} {p : Char → Bool} (hmem : s ∈ xs) (hall : xs.toList.all (fun x => x.toList.all p) = true) : s.toList.all p = true := str_all_of_mem_list (Array.mem_def.1 hmem) hall
theorem list_all_mono {α : Type} {p₁ p₂ : α → Bool} {xs : List α} (h : xs.all p₁ = true) (himp : ∀ x, p₁ x = true → p₂ x = true) : xs.all p₂ = true := List.all_eq_true.2 fun x hx => himp x (List.all_eq_true.1 h x hx)
theorem str_length_bounds_of_mem_list {s : String} {xs : List String} {lo hi : Nat} (hmem : s ∈ xs) (hall : xs.all (fun x => decide (lo ≤ x.length ∧ x.length ≤ hi)) = true) : lo ≤ s.length ∧ s.length ≤ hi := of_decide_eq_true (List.all_eq_true.1 hall s hmem)
theorem str_length_bounds_of_mem_array {s : String} {xs : Array String} {lo hi : Nat} (hmem : s ∈ xs) (hall : xs.toList.all (fun x => decide (lo ≤ x.length ∧ x.length ≤ hi)) = true) : lo ≤ s.length ∧ s.length ≤ hi := str_length_bounds_of_mem_list (Array.mem_def.1 hmem) hall

theorem dite_eq_cases.{u} {α : Sort u} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} {v : α} {P : Prop} (heq : (if h : c then t h else e h) = v) (ht : ∀ h : c, t h = v → P) (hf : ∀ h : ¬c, e h = v → P) : P :=
  if h : c then ht h (by rwa [dite_eq_left h] at heq) else hf h (by rwa [dite_eq_right h] at heq)
theorem eq_dite_cases.{u} {α : Sort u} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} {v : α} {P : Prop} (heq : v = (if h : c then t h else e h)) (ht : ∀ h : c, v = t h → P) (hf : ∀ h : ¬c, v = e h → P) : P :=
  dite_eq_cases heq.symm (fun h htv => ht h htv.symm) (fun h hev => hf h hev.symm)
theorem ite_eq_cases.{u} {α : Sort u} {c : Prop} [Decidable c] {t e v : α} {P : Prop} (heq : (if c then t else e) = v) (ht : c → t = v → P) (hf : ¬c → e = v → P) : P :=
  if h : c then ht h (by rwa [ite_eq_left h] at heq) else hf h (by rwa [ite_eq_right h] at heq)
theorem eq_ite_cases.{u} {α : Sort u} {c : Prop} [Decidable c] {t e v : α} {P : Prop} (heq : v = (if c then t else e)) (ht : c → v = t → P) (hf : ¬c → v = e → P) : P :=
  ite_eq_cases heq.symm (fun h htv => ht h htv.symm) (fun h hev => hf h hev.symm)

def splitAsciiLoop (s : @& String) (sepB : UInt8) (pos : Nat) (acc : List String) : List String :=
  let hit := scanByteUntil s (· == sepB) pos
  if h : hit < s.utf8ByteSize then
    splitAsciiLoop s sepB (hit + 1) (String.Pos.Raw.extract s ⟨pos⟩ ⟨hit⟩ :: acc)
  else if pos == 0 && acc.isEmpty then [s]
  else (String.Pos.Raw.extract s ⟨pos⟩ ⟨s.utf8ByteSize⟩ :: acc).reverse
termination_by s.utf8ByteSize - pos
decreasing_by have := scanByteUntil_ge s (· == sepB) pos; omega

def splitCharFast (s : String) (sep : Char) : List String :=
  if sep.toNat ≤ 127 then splitAsciiLoop s (UInt8.ofNat sep.toNat) 0 [] else splitCharAux sep [] [] (toChars s)

private theorem splitAsciiLoop_eq (s : String) (sep : Char) (hsep : sep.toNat ≤ 127) (rem : List Char) (pos : Nat) (acc : List String)
    (hs : SplitAt s pos rem) (h0 : pos = 0 → acc = [] → rem = s.toList) : splitAsciiLoop s (UInt8.ofNat sep.toNat) pos acc = splitCharAux sep [] acc rem := by
  induction hlen : rem.length using Nat.strongRecOn generalizing rem pos acc with | ind _ ih =>
    have ⟨mid, rest, hEq, hmid, hscan, hsRest, hextr, hend⟩ := scanByteUntil_spec s (· == UInt8.ofNat sep.toNat) (· == sep)
      (fun b hb => beq_eq_false_iff_ne.2 fun h => by have := congrArg UInt8.toNat h; rw [u8_ofNat_toNat_le_127 hsep] at this; omega)
      (fun c hc => asciiByte_beq_char c hc sep hsep) (fun c hgt => beq_eq_false_iff_ne.2 fun h => by subst h; omega) rem pos hs
    have hnotMem : sep ∉ mid := fun hm => Bool.false_ne_true (hmid sep hm ▸ beq_self_eq_true sep)
    unfold splitAsciiLoop; rw [hscan]; dsimp only
    rcases hend with ⟨rfl, hendEq⟩ | ⟨c, tl, hlt, rfl, hcle, hqc, _⟩
    · rw [dite_eq_right (by omega), ← hendEq, hextr, hEq, List.append_nil, splitCharAux_not_mem sep mid [] acc hnotMem]
      by_cases hp0 : (pos == 0 && acc.isEmpty) = true
      · rcases Bool.and_eq_true_iff.1 hp0 with ⟨hp, ha⟩; rw [ite_eq_left hp0, List.isEmpty_iff.1 ha, show mid = s.toList by rw [← List.append_nil mid, ← hEq]; exact h0 (beq_iff_eq.1 hp) (List.isEmpty_iff.1 ha)]; simp [String.ofList_toList]
      · rw [ite_eq_right hp0]; simp
    · rw [dite_eq_left hlt, hextr, hEq, beq_iff_eq.1 hqc, splitCharAux_append_not_mem sep mid tl [] acc hnotMem]
      simpa using ih tl.length (by rw [← hlen, hEq, List.length_append, List.length_cons]; omega) tl (pos + utf8Len mid + 1) (String.ofList mid :: acc) (splitAt_step_ascii_one hsRest hcle) (fun _ h => nomatch h) rfl

@[csimp] theorem splitChar_eq_fast : @splitChar = @splitCharFast := by
  funext s sep; unfold splitChar splitCharFast
  by_cases hsep : sep.toNat ≤ 127
  · rw [ite_eq_left hsep, toChars_eq_toList, splitAsciiLoop_eq s sep hsep s.toList 0 [] (splitAt_zero s) fun _ _ => rfl]
  · rw [ite_eq_right hsep]

attribute [irreducible] splitChar

def listContains {α : Type} [BEq α] (needle : List α) : List α → Bool | [] => needle.isEmpty | xs@(_ :: tl) => listStartsWith xs needle || listContains needle tl
def containsBytes (haystack needle : String) : Bool := if needle.utf8ByteSize == 0 then true else listContains needle.toByteArray.data.toList haystack.toByteArray.data.toList

def containsBytesLoop (h n : String) (n0 nLast : UInt8) (nSz hSz : Nat)
    (hn : nSz = n.utf8ByteSize) (hh : hSz = h.utf8ByteSize) (hnPos : 0 < nSz) (i : Nat) : Bool :=
  if hi : i + nSz ≤ hSz then
    if strByteAt h i (by omega) == n0 && strByteAt h (i + nSz - 1) (by omega) == nLast &&
       eqBytesAtLoop h n i 1 (by omega) then true
    else containsBytesLoop h n n0 nLast nSz hSz hn hh hnPos (i + 1)
  else false
termination_by hSz - i
decreasing_by exact Nat.sub_succ_lt_self hSz i (by omega)

def containsBytesFast (haystack needle : String) : Bool :=
  let nSz := needle.utf8ByteSize
  if h0 : nSz = 0 then true
  else let hSz := haystack.utf8ByteSize; if hSz < nSz then false else
    let hnPos : 0 < nSz := Nat.pos_of_ne_zero h0
    containsBytesLoop haystack needle (strByteAt needle 0 hnPos) (strByteAt needle (nSz - 1) (by omega)) nSz hSz rfl rfl hnPos 0

private theorem listStartsWith_getElem {xs ys : List UInt8} (h : listStartsWith xs ys = true) : ∀ k (hk : k < ys.length), ∃ hxk : k < xs.length, xs[k]'hxk = ys[k]'hk := by
  induction ys generalizing xs with
  | nil => intro _ hk; cases hk
  | cons y ys ih => cases xs with | nil => cases h | cons x xs =>
      simp only [listStartsWith, Bool.and_eq_true, beq_iff_eq] at h; intro k hk
      cases k with | zero => exact ⟨Nat.zero_lt_succ _, h.1⟩ | succ k' => obtain ⟨hxk, heq⟩ := ih h.2 k' (Nat.lt_of_succ_lt_succ hk); exact ⟨Nat.succ_lt_succ hxk, heq⟩

private theorem listContains_of_length_lt {xs ys : List UInt8} (hne : ys ≠ []) (hlt : xs.length < ys.length) : listContains ys xs = false := by
  induction xs with
  | nil => cases ys with | nil => exact absurd rfl hne | cons _ _ => rfl
  | cons x xs ih =>
      have hsw : listStartsWith (x :: xs) ys = false := Bool.eq_false_iff.2 fun hsw' => by cases ys with | nil => exact absurd rfl hne | cons _ yt => obtain ⟨hx, _⟩ := listStartsWith_getElem hsw' yt.length (Nat.lt_succ_self _); simp only [List.length_cons] at hlt hx; omega
      simp only [listContains, hsw, Bool.false_or]; exact ih (by simp only [List.length_cons] at hlt; omega)

private theorem containsBytesLoop_eq (h n : String) (hnPos : 0 < n.utf8ByteSize) (i : Nat) :
    containsBytesLoop h n (strByteAt n 0 hnPos) (strByteAt n (n.utf8ByteSize - 1) (by omega)) n.utf8ByteSize h.utf8ByteSize rfl rfl hnPos i = listContains n.toByteArray.data.toList (h.toByteArray.data.toList.drop i) := by
  have hnNe : n.toByteArray.data.toList ≠ [] := fun he => by have hl := congrArg List.length he; rw [string_bytes_len] at hl; change n.utf8ByteSize = 0 at hl; omega
  have hnCons : n.toByteArray.data.toList = strByteAt n 0 hnPos :: n.toByteArray.data.toList.drop 1 := by have hd := List.drop_eq_getElem_cons (i := 0) (string_bytes_len n ▸ hnPos); rw [List.drop_zero] at hd; exact hd
  fun_induction containsBytesLoop h n (strByteAt n 0 hnPos) (strByteAt n (n.utf8ByteSize - 1) (by omega)) n.utf8ByteSize h.utf8ByteSize rfl rfl hnPos i with
  | case1 i hi hhit =>
      have hsw : listStartsWith (h.toByteArray.data.toList.drop i) n.toByteArray.data.toList = true := by
        simp only [Bool.and_eq_true] at hhit; rw [List.drop_eq_getElem_cons (string_bytes_len h ▸ (by omega)), hnCons]
        change (strByteAt h i (by omega) == strByteAt n 0 hnPos && _) = true; rw [hhit.1.1, Bool.true_and, ← eqBytesAtLoop_eq_startsWith h n i 1 (by omega), hhit.2]
      rw [List.drop_eq_getElem_cons (string_bytes_len h ▸ (by omega)), listContains, ← List.drop_eq_getElem_cons (string_bytes_len h ▸ (by omega)), hsw]; rfl
  | case2 i hi hmiss ih =>
      have hsw : listStartsWith (h.toByteArray.data.toList.drop i) n.toByteArray.data.toList = false := Bool.eq_false_iff.2 fun hsw' => hmiss <| by
        obtain ⟨_, h0⟩ := listStartsWith_getElem hsw' 0 (string_bytes_len n ▸ hnPos); obtain ⟨_, hlast⟩ := listStartsWith_getElem hsw' (n.utf8ByteSize - 1) (by rw [string_bytes_len]; omega); simp only [List.getElem_drop, Nat.add_zero] at h0 hlast
        have hlast' : strByteAt h (i + n.utf8ByteSize - 1) (by omega) = strByteAt n (n.utf8ByteSize - 1) (by omega) := (show h.toByteArray.data.toList[i + n.utf8ByteSize - 1]'(by rw [string_bytes_len]; omega) = h.toByteArray.data.toList[i + (n.utf8ByteSize - 1)]'(by rw [string_bytes_len]; omega) by congr 1; omega).trans hlast
        have hrest : eqBytesAtLoop h n i 1 (by omega) = true := by rw [eqBytesAtLoop_eq_startsWith]; rw [List.drop_eq_getElem_cons (string_bytes_len h ▸ (by omega)), hnCons, listStartsWith, Bool.and_eq_true] at hsw'; exact hsw'.2
        simp [beq_iff_eq.2 (show strByteAt h i (by omega) = strByteAt n 0 hnPos from h0), beq_iff_eq.2 hlast', hrest]
      rw [List.drop_eq_getElem_cons (string_bytes_len h ▸ (by omega)), listContains, ← List.drop_eq_getElem_cons (string_bytes_len h ▸ (by omega)), hsw, Bool.false_or, ih]
  | case3 i hi => exact (listContains_of_length_lt hnNe (by rw [List.length_drop, string_bytes_len, string_bytes_len]; omega)).symm

@[csimp] theorem containsBytes_eq_fast : @containsBytes = @containsBytesFast := by
  funext h n; unfold containsBytes containsBytesFast; dsimp only; by_cases h0 : n.utf8ByteSize = 0; · simp [h0]
  rw [dite_eq_right h0, ite_eq_right (by simp [h0])]; split
  · rename_i hlt; exact listContains_of_length_lt (fun he => by have hl := congrArg List.length he; rw [string_bytes_len] at hl; change n.utf8ByteSize = 0 at hl; omega) (by rw [string_bytes_len, string_bytes_len]; exact hlt)
  · simpa only [List.drop_zero] using (containsBytesLoop_eq h n (Nat.pos_of_ne_zero h0) 0).symm

def containsAllBytes (haystack : String) (needles : List String) : Bool := needles.all (containsBytes haystack ·)
def containsNoneBytes (haystack : String) (needles : List String) : Bool := needles.all fun n => if n.utf8ByteSize == 0 then false else !containsBytes haystack n
end Str

/-! ## Pure Constant-Time Byte & String Equality (`Qed.Bytes.ctEq`, `Qed.Str.ctEq`) -/

abbrev Bytes := ByteArray

namespace Bytes
def ctXorDiffLoop (a b : ByteArray) : Nat → UInt8 → UInt8
  | 0, acc => acc
  | rem + 1, acc => let i := a.size - (rem + 1); ctXorDiffLoop a b rem (acc ||| ((if h : i < a.size then a.data[i] else 0) ^^^ (if h : i < b.size then b.data[i] else 0)))

def ctXorDiff (a b : Bytes) : UInt8 := ctXorDiffLoop a b a.size 0
def ctEq (a b : Bytes) : Bool := if a.size == b.size then ctXorDiff a b == 0 else false

theorem uint8_or_eq_zero {x y : UInt8} : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 :=
  ⟨fun h => by
      have hb (i : Nat) : x.toBitVec.getLsbD i = false ∧ y.toBitVec.getLsbD i = false := by
        have hi := congrArg (fun v => v.toBitVec.getLsbD i) h; simp only [UInt8.toBitVec_or, BitVec.getLsbD_or, UInt8.toBitVec_ofNat, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi; exact hi
      exact ⟨UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i _ => (hb i).1.trans BitVec.getLsbD_zero.symm), UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i _ => (hb i).2.trans BitVec.getLsbD_zero.symm)⟩,
   fun ⟨hx, hy⟩ => by subst hx; subst hy; rfl⟩
theorem uint8_xor_eq_zero {x y : UInt8} : (x ^^^ y) = 0 ↔ x = y := ⟨fun h => UInt8.eq_of_toBitVec_eq (BitVec.xor_eq_zero_iff.1 (congrArg UInt8.toBitVec h)), fun h => h ▸ UInt8.eq_of_toBitVec_eq BitVec.xor_self⟩

private theorem ctXorDiffLoop_eq_zero_iff (a b : ByteArray) (hsz : a.size = b.size) :
    ∀ (rem : Nat) (_ : rem ≤ a.size) (acc : UInt8), ctXorDiffLoop a b rem acc = 0 ↔ acc = 0 ∧ ∀ i (hi : i < a.size), a.size - rem ≤ i → a.data[i] = b.data[i]'(by change i < b.size; omega)
  | 0, _, _ => ⟨fun h => ⟨h, fun _ hi hge => by omega⟩, fun ⟨h, _⟩ => h⟩
  | rem + 1, hrem, acc => by
      have hiLt : a.size - (rem + 1) < a.size := (by omega); have hiLtB : a.size - (rem + 1) < b.size := hsz ▸ hiLt
      simp only [ctXorDiffLoop, hiLt, hiLtB, ↓reduceDIte]; rw [ctXorDiffLoop_eq_zero_iff a b hsz rem (by omega), uint8_or_eq_zero, uint8_xor_eq_zero]
      exact ⟨fun ⟨⟨hacc, hcur⟩, hrest⟩ => ⟨hacc, fun i hi hge => if heq : i = a.size - (rem + 1) then heq ▸ hcur else hrest i hi (by omega)⟩,
             fun ⟨hacc, hall⟩ => ⟨⟨hacc, hall (a.size - (rem + 1)) hiLt (Nat.le_refl _)⟩, fun i hi hge => hall i hi (by omega)⟩⟩

theorem ctXorDiff_eq_zero_iff {a b : ByteArray} (hsz : a.size = b.size) : ctXorDiff a b = 0 ↔ a = b := by
  unfold ctXorDiff; rw [ctXorDiffLoop_eq_zero_iff a b hsz a.size (Nat.le_refl _) 0]; simp only [Nat.sub_self, Nat.zero_le, forall_const, true_and]
  exact ⟨fun h => by cases a; cases b; congr 1; exact Array.ext hsz fun i hi1 _ => h i hi1, fun h => h ▸ fun _ _ => rfl⟩

@[simp] theorem ctEq_eq_true_iff (a b : ByteArray) : ctEq a b = true ↔ a = b := by
  unfold ctEq; if hsz : a.size = b.size then simp only [beq_iff_eq.2 hsz, ↓reduceIte, beq_iff_eq]; exact ctXorDiff_eq_zero_iff hsz
  else simp only [beq_false_of_ne hsz, Bool.false_eq_true, ↓reduceIte, false_iff]; exact fun heq => hsz (congrArg ByteArray.size heq)

@[simp] theorem ctEq_eq_beq (a b : ByteArray) : ctEq a b = (a == b) := Bool.eq_iff_iff.2 (by rw [ctEq_eq_true_iff, beq_iff_eq])
end Bytes

namespace Str
def ctEq (a b : String) : Bool := Qed.Bytes.ctEq a.toUTF8 b.toUTF8
@[simp] theorem ctEq_eq_true_iff (a b : String) : ctEq a b = true ↔ a = b := by unfold ctEq; rw [Qed.Bytes.ctEq_eq_true_iff]; exact ⟨String.toByteArray_inj.1, fun h => h ▸ rfl⟩
@[simp] theorem ctEq_eq_beq (a b : String) : ctEq a b = (a == b) := Bool.eq_iff_iff.2 (by rw [ctEq_eq_true_iff, beq_iff_eq])
end Str

@[inline] abbrev _root_.ByteArray.ctEq : ByteArray → ByteArray → Bool := Qed.Bytes.ctEq
@[inline] abbrev _root_.String.ctEq : String → String → Bool := Qed.Str.ctEq
end Qed

end
