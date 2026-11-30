import Qed.Proto.Basic

namespace Qed.Proto

def sliceList (buf : ByteArray) (pos limit : Nat) : List UInt8 := ((bytesToList buf).take limit).drop pos

/-! ## 1. Varint, Fixed32/64 & Prefix-Free Round-Trip Proofs -/

private theorem encodeVarintList_cons (n : Nat) : ∃ b bs, encodeVarintList n = b :: bs := by unfold encodeVarintList; split <;> exact ⟨_, _, rfl⟩

private theorem decodeVarintList_append (n : Nat) (rest : List UInt8) : decodeVarintList (encodeVarintList n ++ rest) = .ok (n, rest) := by
  induction n using Nat.strongRecOn generalizing rest with | ind n ih =>
    unfold encodeVarintList; by_cases hlt : n < 128
    · rw [ite_eq_left hlt, List.singleton_append, decodeVarintList, show (UInt8.ofNat n).toNat = n by simp; omega, ite_eq_left hlt]
    · rw [ite_eq_right hlt, List.cons_append, decodeVarintList, show (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 by simp; omega,
        ite_eq_right (by omega), ih (n / 128) (Nat.div_lt_self (by omega) (by decide)) rest]; exact congrArg (fun k => Except.ok (k, rest)) (by omega)

private theorem decodeLEList_encodeLEList : ∀ (k n : Nat) (rest : List UInt8), decodeLEList k (encodeLEList k n ++ rest) = some (n % 256 ^ k, rest)
  | 0, _, _ => by simp [encodeLEList, decodeLEList, Nat.mod_one]
  | k + 1, n, rest => by
      simp only [encodeLEList, List.cons_append, decodeLEList, decodeLEList_encodeLEList k (n / 256) rest, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      have h2 := Nat.mod_add_div (n % (256 * 256 ^ k)) 256; rw [Nat.mod_mod_of_dvd n (Nat.dvd_mul_right 256 (256 ^ k)), Nat.mod_mul_right_div_self] at h2
      rw [show (UInt8.ofNat (n % 256)).toNat = n % 256 by simp, Nat.pow_succ']; exact h2

private theorem splitExact_append : ∀ (xs rest : List UInt8), splitExact xs.length (xs ++ rest) = some (xs, rest)
  | [], _ => rfl | _ :: xs, rest => by simp [splitExact, splitExact_append xs rest]

theorem decodeFieldList_append {fieldNum : Nat} (hf : 0 < fieldNum) (w : WireVal) (rest : List UInt8) :
    decodeFieldList (encodeFieldList fieldNum w ++ rest) = .ok ((fieldNum, w), rest) := by
  unfold encodeFieldList decodeFieldList; rw [List.append_assoc, decodeVarintList_append]
  have hwt : w.wireType < 8 := by cases w <;> dsimp only [WireVal.wireType] <;> decide
  have hpay : decodePayloadList w.wireType (encodePayloadList w ++ rest) = .ok (w, rest) := by
    cases w with
    | varint _ => simp only [WireVal.wireType, encodePayloadList, decodePayloadList, decodeVarintList_append, Except.map]
    | fixed64 v => simp only [WireVal.wireType, encodePayloadList, decodePayloadList, decodeLEExcept, decodeLEList_encodeLEList, Option.elim_some, Except.map]; rw [Nat.mod_eq_of_lt (show v.toNat < 256 ^ 8 from v.toBitVec.isLt), UInt64.ofNat_toNat]
    | fixed32 v => simp only [WireVal.wireType, encodePayloadList, decodePayloadList, decodeLEExcept, decodeLEList_encodeLEList, Option.elim_some, Except.map]; rw [Nat.mod_eq_of_lt (show v.toNat < 256 ^ 4 from v.toBitVec.isLt), UInt32.ofNat_toNat]
    | bytes b => simp only [WireVal.wireType, encodePayloadList, List.append_assoc, decodePayloadList, decodeVarintList_append, Except.bind, show b.size = (bytesToList b).length from rfl, splitExact_append, Option.elim_some, bytesOfList_bytesToList]
  simp only [Except.bind, Except.map, show (fieldNum * 8 + w.wireType) / 8 = fieldNum by omega, show (fieldNum * 8 + w.wireType) % 8 = w.wireType by omega, beq_eq_false_iff_ne.2 (Nat.ne_of_gt hf), Bool.false_eq_true, ↓reduceIte, hpay]

private theorem decodeFieldsAux_encodeFieldsList : ∀ (fields : List (Nat × WireVal)) (fuel : Nat) (acc : List (Nat × WireVal)),
    (∀ kw ∈ fields, 0 < kw.1) → (encodeFieldsList fields).length ≤ fuel → decodeFieldsAux fuel (encodeFieldsList fields) acc = .ok (acc.reverse ++ fields)
  | [], fuel, _, _, _ => by cases fuel <;> simp only [encodeFieldsList, decodeFieldsAux, List.append_nil]
  | (k, w) :: _, 0, _, _, hfuel => by obtain ⟨_, _, he⟩ := encodeVarintList_cons (k * 8 + w.wireType); simp only [encodeFieldsList, encodeFieldList, he, List.cons_append, List.length_cons] at hfuel; exact nomatch hfuel
  | (k, w) :: rest, f' + 1, acc, hpos, hfuel => by
      obtain ⟨b, bs, he⟩ := encodeVarintList_cons (k * 8 + w.wireType)
      simp only [encodeFieldsList, encodeFieldList, he, List.cons_append, List.length_cons, List.length_append] at hfuel ⊢; simp only [decodeFieldsAux, Except.bind]
      rw [show b :: (bs ++ encodePayloadList w ++ encodeFieldsList rest) = encodeFieldList k w ++ encodeFieldsList rest by simp only [encodeFieldList, he, List.cons_append, List.append_assoc], decodeFieldList_append (hpos (k, w) (.head _))]
      dsimp only; rw [decodeFieldsAux_encodeFieldsList rest f' ((k, w) :: acc) (fun kw hm => hpos kw (.tail _ hm)) (by omega)]; simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem decodeFieldsSpec_encodeFieldsSpec (fields : List (Nat × WireVal)) (hpos : ∀ kw ∈ fields, 0 < kw.1) : decodeFieldsSpec (encodeFieldsSpec fields) = .ok fields := by
  simpa [decodeFieldsSpec, encodeFieldsSpec, ByteArray.size] using decodeFieldsAux_encodeFieldsList fields (encodeFieldsList fields).length [] hpos (Nat.le_refl _)

/-! ## 2. Framing Non-Smuggling, Cursor DoS Bound & Forward Compatibility -/

theorem decodeFrameList_append (payload rest : List UInt8) : decodeFrameList (encodeFrameList payload ++ rest) = .ok (payload, rest) := by
  simp [encodeFrameList, decodeFrameList, List.append_assoc, decodeVarintList_append, Except.bind, splitExact_append]

private theorem bind_eq_ok {x : Except String α} {f : α → Except String β} {b : β} (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩
private theorem map_eq_ok {x : Except String α} {f : α → β} {b : β} (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by cases x with | error _ => cases h | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

private theorem readVarintAt_advances (buf : ByteArray) (pos limit : Nat) {n pos' : Nat} (h : readVarintAt buf pos limit = .ok (n, pos')) : pos < pos' ∧ pos' ≤ limit := by
  induction hfuel : limit - pos generalizing pos n with
  | zero => unfold readVarintAt at h; rw [dite_eq_right (by omega)] at h; cases h
  | succ _ ih =>
      unfold readVarintAt at h; split at h <;> try cases h
      dsimp only at h; split at h; (cases h; omega); obtain ⟨⟨_, _⟩, hr, heq⟩ := map_eq_ok h; cases heq; have := ih (pos + 1) hr (by omega); omega

theorem cursor_strictly_advances (buf : ByteArray) (pos limit : Nat) {fw : Nat × WireVal} {pos' : Nat} (h : readFieldAt buf pos limit = .ok (fw, pos')) : pos < pos' ∧ pos' ≤ limit := by
  obtain ⟨⟨tag, afterTag⟩, htag, h1⟩ := bind_eq_ok h; have := readVarintAt_advances buf pos limit htag; dsimp only at h1; split at h1 <;> try cases h1
  obtain ⟨⟨_, _⟩, hpay, heq⟩ := map_eq_ok h1; cases heq; generalize tag % 8 = wt at hpay
  match wt with
  | 0 => obtain ⟨⟨_, _⟩, hr, heq⟩ := map_eq_ok hpay; cases heq; have := readVarintAt_advances buf afterTag limit hr; omega
  | 1 | 5 => obtain ⟨⟨_, _⟩, hr, heq⟩ := map_eq_ok hpay; cases heq; unfold readFixedAt at hr; split at hr <;> cases hr; omega
  | 2 => obtain ⟨⟨_, _⟩, hr, heq⟩ := bind_eq_ok hpay; have := readVarintAt_advances buf afterTag limit hr; dsimp only at heq; split at heq <;> cases heq; omega
  | 3 | 4 | _ + 6 => cases hpay

theorem skipUnknown_preserves_lookup_prefix (k : Nat) : ∀ (unknown known : List (Nat × WireVal)), (∀ u ∈ unknown, u.1 ≠ k) → lookupField k (unknown ++ known) = lookupField k known
  | [], _, _ => rfl | (uk, uw) :: rest, known, hne => by simp only [List.cons_append, lookupField, beq_eq_false_iff_ne.2 (hne (uk, uw) (.head _)), Bool.false_eq_true, ↓reduceIte, skipUnknown_preserves_lookup_prefix k rest known fun u hu => hne u (.tail _ hu)]
theorem skipUnknown_preserves_lookup_suffix (k : Nat) : ∀ (known unknown : List (Nat × WireVal)), (∀ u ∈ unknown, u.1 ≠ k) → lookupField k (known ++ unknown) = lookupField k known
  | [], unknown, hne => by simpa using skipUnknown_preserves_lookup_prefix k unknown [] hne
  | (kk, _) :: rest, unknown, hne => by cases h : (kk == k) <;> simp only [List.cons_append, lookupField, h, Bool.false_eq_true, ↓reduceIte, skipUnknown_preserves_lookup_suffix k rest unknown hne]
private theorem lookupRepeated_eq_nil_of_ne (k : Nat) : ∀ (unknown : List (Nat × WireVal)), (∀ u ∈ unknown, u.1 ≠ k) → lookupRepeated k unknown = []
  | [], _ => rfl | (uk, uw) :: rest, hne => by simp only [lookupRepeated, beq_eq_false_iff_ne.2 (hne (uk, uw) (.head _)), Bool.false_eq_true, ↓reduceIte, lookupRepeated_eq_nil_of_ne k rest fun u hu => hne u (.tail _ hu)]
theorem skipUnknown_preserves_repeated_suffix (k : Nat) : ∀ (known unknown : List (Nat × WireVal)), (∀ u ∈ unknown, u.1 ≠ k) → lookupRepeated k (known ++ unknown) = lookupRepeated k known
  | [], unknown, hne => lookupRepeated_eq_nil_of_ne k unknown hne
  | (kk, _) :: rest, unknown, hne => by cases h : (kk == k) <;> simp only [List.cons_append, lookupRepeated, h, Bool.false_eq_true, ↓reduceIte, skipUnknown_preserves_repeated_suffix k rest unknown hne]

/-! ## 3. `@[csimp]` Fast Writer & Borrowed-Cursor Equivalence -/

theorem bytesToList_push (b : ByteArray) (x : UInt8) : bytesToList (b.push x) = bytesToList b ++ [x] := by cases b; simp [bytesToList, ByteArray.push]
theorem bytesToList_inj {a b : ByteArray} (h : bytesToList a = bytesToList b) : a = b := by rw [← bytesOfList_bytesToList a, ← bytesOfList_bytesToList b, h]

theorem writeVarint_toList (n : Nat) (buf : ByteArray) : bytesToList (writeVarint buf n) = bytesToList buf ++ encodeVarintList n := by
  induction n using Nat.strongRecOn generalizing buf with | ind n ih =>
    unfold writeVarint encodeVarintList; by_cases hlt : n < 128
    · rw [ite_eq_left hlt, ite_eq_left hlt, bytesToList_push]
    · rw [ite_eq_right hlt, ite_eq_right hlt, ih (n / 128) (Nat.div_lt_self (by omega) (by decide)), bytesToList_push, List.append_assoc]; rfl

theorem writePayload_toList (w : WireVal) (b : ByteArray) : bytesToList (writePayload b w) = bytesToList b ++ encodePayloadList w := by
  cases w with
  | varint n => exact writeVarint_toList n b
  | fixed32 _ | fixed64 _ => simp [writePayload, encodePayloadList, encodeLEList, bytesToList_push, List.append_assoc, Nat.div_div_eq_div_mul]
  | bytes bs => have hw := writeVarint_toList bs.size b; simp only [writePayload, encodePayloadList] at hw ⊢; simp [hw, List.append_assoc]

private theorem writeFieldsLoop_toList : ∀ (fields : List (Nat × WireVal)) (buf : ByteArray), bytesToList (writeFieldsLoop buf fields) = bytesToList buf ++ encodeFieldsList fields
  | [], _ => by simp [writeFieldsLoop, encodeFieldsList]
  | (_, w) :: rest, buf => by
      simp [writeFieldsLoop, encodeFieldsList, encodeFieldList, writeFieldsLoop_toList rest, writePayload_toList, writeVarint_toList, List.append_assoc]

@[csimp] theorem encodeFieldsSpec_eq_fast : @encodeFieldsSpec = @encodeFieldsFast := by
  funext fields; apply bytesToList_inj; simp [encodeFieldsSpec, encodeFieldsFast, writeFieldsLoop_toList, show bytesToList (ByteArray.emptyWithCapacity 64) = [] from rfl]

theorem sliceList_eq_nil {buf : ByteArray} {pos limit : Nat} (h : limit ≤ pos) : sliceList buf pos limit = [] := List.drop_eq_nil_of_le (Nat.le_trans (List.length_take_le limit _) h)
theorem sliceList_full (buf : ByteArray) : sliceList buf 0 buf.size = bytesToList buf := by unfold sliceList; rw [show buf.size = (bytesToList buf).length from rfl, List.take_length, List.drop_zero]
theorem sliceList_cons {buf : ByteArray} {pos limit : Nat} (h : pos < limit ∧ limit ≤ buf.size) : sliceList buf pos limit = (buf[pos]'(by omega)) :: sliceList buf (pos + 1) limit := by
  cases buf with | mk arr => have hlt : pos < (arr.toList.take limit).length := by rw [List.length_take_of_le h.2]; exact h.1
                             unfold sliceList; rw [← List.getElem_cons_drop hlt, List.getElem_take]; rfl

private theorem readVarintAt_eq_spec (buf : ByteArray) (pos limit : Nat) (hlim : limit ≤ buf.size) :
    (readVarintAt buf pos limit).map (fun (n, p') => (n, sliceList buf p' limit)) = decodeVarintList (sliceList buf pos limit) := by
  induction hfuel : limit - pos generalizing pos with
  | zero => unfold readVarintAt; rw [dite_eq_right (by omega), sliceList_eq_nil (by omega)]; rfl
  | succ _ ih =>
      have hcond : pos < limit ∧ limit ≤ buf.size := ⟨by omega, hlim⟩; rw [sliceList_cons hcond]; unfold readVarintAt; rw [dite_eq_left hcond]
      by_cases hb : (buf[pos]'(by omega)).toNat < 128; (simp [decodeVarintList, hb, Except.map])
      simp only [ite_eq_right hb, decodeVarintList, ← ih (pos + 1) (by omega)]; cases readVarintAt buf (pos + 1) limit <;> rfl

private theorem splitExact_sliceList (buf : ByteArray) : ∀ (len pos limit : Nat), pos ≤ limit → limit ≤ buf.size →
    splitExact len (sliceList buf pos limit) = if pos + len ≤ limit then some (sliceList buf pos (pos + len), sliceList buf (pos + len) limit) else none
  | 0, pos, _, hp, _ => by simp [splitExact, hp, sliceList_eq_nil (Nat.le_refl pos)]
  | len + 1, pos, limit, _, hlim => by
      by_cases hlt : pos < limit
      · rw [sliceList_cons ⟨hlt, hlim⟩, splitExact, splitExact_sliceList buf len (pos + 1) limit (by omega) hlim]
        by_cases hfit : pos + 1 + len ≤ limit
        · rw [ite_eq_left hfit, ite_eq_left (by omega), show pos + (len + 1) = pos + 1 + len by omega, sliceList_cons (pos := pos) (limit := pos + 1 + len) ⟨by omega, by omega⟩]; rfl
        · rw [ite_eq_right hfit, ite_eq_right (by omega)]; rfl
      · rw [sliceList_eq_nil (by omega), splitExact, ite_eq_right (by omega)]

private theorem decodeLEList_none_of_lt : ∀ {k : Nat} {xs : List UInt8}, xs.length < k → decodeLEList k xs = none
  | 0, _, h => nomatch h | _ + 1, [], _ => rfl | k + 1, _ :: _, h => by simp [decodeLEList, decodeLEList_none_of_lt (k := k) (by simpa using h)]

private theorem readFixedAt_eq_spec {α : Type} (k : Nat) (hk : 0 < k) (mk : Nat → α) (err : String) {buf : ByteArray} {pos limit : Nat} (hlim : limit ≤ buf.size) (val : pos + k ≤ buf.size → Nat)
    (hval : ∀ h : pos + k ≤ limit ∧ limit ≤ buf.size, decodeLEList k (sliceList buf pos limit) = some (val (by omega), sliceList buf (pos + k) limit)) :
    (readFixedAt k mk err buf pos limit val).map (fun (v, p') => (v, sliceList buf p' limit)) = decodeLEExcept k mk err (sliceList buf pos limit) := by
  unfold readFixedAt; by_cases h : pos + k ≤ limit ∧ limit ≤ buf.size
  · rw [dite_eq_left h, decodeLEExcept, hval h]; rfl
  · have : (sliceList buf pos limit).length ≤ limit - pos := by have := List.length_take_le limit (bytesToList buf); simp [sliceList]; omega
    rw [dite_eq_right h, decodeLEExcept, decodeLEList_none_of_lt (by omega)]; rfl

private theorem map_wire_eq {α : Type} (ctor : α → WireVal) {r : Except String (α × Nat)} {s : Except String (α × List UInt8)} {buf : ByteArray} {limit : Nat}
    (h : r.map (fun (v, p') => (v, sliceList buf p' limit)) = s) : (r.map fun (v, p') => (ctor v, p')).map (fun (w, p') => (w, sliceList buf p' limit)) = s.map fun (v, rem) => (ctor v, rem) := by rw [← h]; cases r <;> rfl

private theorem decodeLEList_4_slice {buf : ByteArray} {pos limit : Nat} (h : pos + 4 ≤ limit ∧ limit ≤ buf.size) :
    decodeLEList 4 (sliceList buf pos limit) = some (readLE4At buf pos (Nat.le_trans h.1 h.2), sliceList buf (pos + 4) limit) := by
  rw [sliceList_cons ⟨by omega, h.2⟩, sliceList_cons ⟨by omega, h.2⟩, sliceList_cons ⟨by omega, h.2⟩, sliceList_cons ⟨by omega, h.2⟩]
  simp only [readLE4At, decodeLEList, Option.map_some, Option.some.injEq, Prod.mk.injEq, Nat.add_assoc, Nat.reduceAdd, and_true]; omega

private theorem readPayloadAt_eq_spec (wt : Nat) (buf : ByteArray) (pos limit : Nat) (hlim : limit ≤ buf.size) :
    (readPayloadAt wt buf pos limit).map (fun (w, p') => (w, sliceList buf p' limit)) = decodePayloadList wt (sliceList buf pos limit) := by
  match wt with
  | 0 => exact map_wire_eq .varint (readVarintAt_eq_spec buf pos limit hlim)
  | 1 => exact map_wire_eq .fixed64 (readFixedAt_eq_spec 8 (by decide) UInt64.ofNat "protobuf: truncated fixed64" hlim _ fun h => by
      have h4b := decodeLEList_4_slice (buf := buf) (pos := pos + 4) (limit := limit) ⟨by omega, h.2⟩
      rw [sliceList_cons ⟨by omega, h.2⟩, sliceList_cons ⟨by omega, h.2⟩, sliceList_cons ⟨by omega, h.2⟩, sliceList_cons ⟨by omega, h.2⟩]
      simp only [decodeLEList, Nat.add_assoc, Nat.reduceAdd, h4b, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true, readLE4At]; omega)
  | 5 => exact map_wire_eq .fixed32 (readFixedAt_eq_spec 4 (by decide) UInt32.ofNat "protobuf: truncated fixed32" hlim _ decodeLEList_4_slice)
  | 2 =>
      simp only [readPayloadAt, decodePayloadList]; rw [← readVarintAt_eq_spec buf pos limit hlim]
      cases hr : readVarintAt buf pos limit with | error _ => rfl | ok lp =>
        rcases lp with ⟨len, afterLen⟩; dsimp only [Except.map, Except.bind]
        rw [splitExact_sliceList buf len afterLen limit (readVarintAt_advances buf pos limit hr).2 hlim]
        by_cases hfit : afterLen + len ≤ limit
        · rw [ite_eq_left hfit, ite_eq_left ⟨hfit, hlim⟩, show buf.extract afterLen (afterLen + len) = bytesOfList (sliceList buf afterLen (afterLen + len)) from bytesToList_inj (by simp only [bytesToList, sliceList, ByteArray.data_extract, Array.toList_extract, List.drop_take])]; rfl
        · rw [ite_eq_right hfit, ite_eq_right (fun h => hfit h.1)]; rfl
  | 3 | 4 | _ + 6 => rfl

theorem readFieldAt_eq_spec (buf : ByteArray) (pos limit : Nat) (hlim : limit ≤ buf.size) :
    (readFieldAt buf pos limit).map (fun (fw, p') => (fw, sliceList buf p' limit)) = decodeFieldList (sliceList buf pos limit) := by
  unfold readFieldAt decodeFieldList; rw [← readVarintAt_eq_spec buf pos limit hlim]
  cases readVarintAt buf pos limit with | error _ => rfl | ok tp =>
    rcases tp with ⟨tag, afterTag⟩; dsimp only [Except.map, Except.bind]
    by_cases hf0 : (tag / 8 == 0) = true; (rw [ite_eq_left hf0, ite_eq_left hf0])
    rw [ite_eq_right hf0, ite_eq_right hf0, ← readPayloadAt_eq_spec (tag % 8) buf afterTag limit hlim]; cases readPayloadAt (tag % 8) buf afterTag limit <;> rfl

private theorem readFieldAt_fast_twoByte {buf : ByteArray} {pos limit : Nat} (h2 : pos + 1 < limit ∧ limit ≤ buf.size)
    {h0 : pos < buf.size} {h1 : pos + 1 < buf.size} (hb0 : buf[pos].toNat < 128) (hb1 : buf[pos + 1].toNat < 128) (hfn : (buf[pos].toNat / 8 != 0) = true) :
    ((buf[pos].toNat % 8 == 0) = true → readFieldAt buf pos limit = .ok ((buf[pos].toNat / 8, .varint buf[pos + 1].toNat), pos + 2)) ∧
    ((buf[pos].toNat % 8 == 2) = true → readFieldAt buf pos limit = if pos + 2 + buf[pos + 1].toNat ≤ limit then .ok ((buf[pos].toNat / 8, .bytes (buf.extract (pos + 2) (pos + 2 + buf[pos + 1].toNat))), pos + 2 + buf[pos + 1].toNat) else .error "protobuf: truncated length-delimited field") := by
  have hv {p} (hp : p < limit ∧ limit ≤ buf.size) (hb : (buf[p]'(Nat.lt_of_lt_of_le hp.1 hp.2)).toNat < 128) : readVarintAt buf p limit = .ok ((buf[p]'(Nat.lt_of_lt_of_le hp.1 hp.2)).toNat, p + 1) := by unfold readVarintAt; rw [dite_eq_left hp, ite_eq_left hb]
  have hv1 := hv ⟨Nat.lt_trans (Nat.lt_succ_self pos) h2.1, h2.2⟩ hb0; have hv2 := hv h2 hb1; have hfn0 : (buf[pos].toNat / 8 == 0) = false := beq_eq_false_iff_ne.2 (bne_iff_ne.1 hfn)
  refine ⟨fun hwt => by simp only [readFieldAt, hv1, Except.bind, hfn0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.1 hwt, readPayloadAt, hv2, Except.map], fun hwt => ?_⟩
  by_cases hle : pos + 2 + buf[pos + 1].toNat ≤ limit <;> simp only [readFieldAt, hv1, Except.bind, hfn0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.1 hwt, readPayloadAt, hv2, hle, h2.2, and_self, false_and, Except.map]

private theorem readFieldsLoop_eq_spec (buf : ByteArray) (fuel pos limit : Nat) (acc : List (Nat × WireVal)) (hp : pos ≤ limit) (hlim : limit ≤ buf.size) :
    readFieldsLoop fuel buf pos limit acc = decodeFieldsAux fuel (sliceList buf pos limit) acc := by
  induction fuel generalizing pos acc with | zero | succ f' ih =>
    by_cases heq : (pos == limit) = true
    · cases beq_iff_eq.1 heq; unfold readFieldsLoop; rw [ite_eq_left heq, sliceList_eq_nil (Nat.le_refl _)]; rfl
    · have hlt : pos < limit := Nat.lt_of_le_of_ne hp (beq_eq_false_iff_ne.1 (Bool.eq_false_iff.2 heq))
      first
      | (unfold readFieldsLoop; rw [ite_eq_right heq, sliceList_cons ⟨hlt, hlim⟩]; rfl)
      | (have hfb : (match readFieldAt buf pos limit with | .error e => .error e | .ok (fw, p') => readFieldsLoop f' buf p' limit (fw :: acc)) = decodeFieldsAux (f' + 1) (sliceList buf pos limit) acc := by
           have hstep := readFieldAt_eq_spec buf pos limit hlim; rw [sliceList_cons ⟨hlt, hlim⟩] at hstep ⊢; unfold decodeFieldsAux; dsimp only [Except.bind]; rw [← hstep]
           cases hrf : readFieldAt buf pos limit with | error _ => rfl | ok fwp => exact ih fwp.2 (fwp.1 :: acc) (cursor_strictly_advances buf pos limit hrf).2
         unfold readFieldsLoop; rw [ite_eq_right heq]; dsimp only
         (split <;> try exact hfb); rename_i h2; (split <;> try exact hfb); rename_i hcond
         rcases Bool.and_eq_true_iff.1 hcond with ⟨hcond1, hwt02⟩
         rcases Bool.and_eq_true_iff.1 hcond1 with ⟨h128, hfn⟩
         rcases Bool.and_eq_true_iff.1 h128 with ⟨hb0, hb1⟩
         have ⟨hvar, hbyt⟩ := readFieldAt_fast_twoByte h2 (of_decide_eq_true hb0) (of_decide_eq_true hb1) hfn
         split
         · rename_i hwt0; rw [← hfb, hvar hwt0]
         · rename_i hnot0
           have hwt2 : (buf[pos].toNat % 8 == 2) = true := (Bool.or_eq_true_iff.1 hwt02).resolve_left hnot0
           rw [← hfb, hbyt hwt2]; split <;> rfl)

@[csimp] theorem decodeFieldsSpec_eq_fast : @decodeFieldsSpec = @decodeFieldsFast := by
  funext buf; unfold decodeFieldsSpec decodeFieldsFast; rw [readFieldsLoop_eq_spec buf buf.size 0 buf.size [] (Nat.zero_le _) (Nat.le_refl _), sliceList_full]

/-! ## 4. Hex `ByteArray` Round-Trip Theorem -/

private theorem decodeHexList_encodeHexList : ∀ (xs : List UInt8), decodeHexList (encodeHexList xs) = some xs
  | [] => rfl
  | b :: bs => by
      have hb : b.toNat < 256 := b.toBitVec.isLt
      have hrec : UInt8.ofNat (b.toNat / 16 * 16 + b.toNat % 16) = b := by rw [show b.toNat / 16 * 16 + b.toNat % 16 = b.toNat by omega]; exact UInt8.ofNat_toNat
      simp only [encodeHexList, decodeHexList, unhexByte, unhexNat?_hexDigitLower (show b.toNat / 16 < 16 by omega),
        unhexNat?_hexDigitLower (show b.toNat % 16 < 16 by omega), Option.bind_some, Option.map_some, hrec, decodeHexList_encodeHexList bs]

theorem decodeHex_encodeHex (b : ByteArray) : decodeHex (encodeHex b) = .ok b := by simp [encodeHex, decodeHex, String.toList_ofList, decodeHexList_encodeHexList]

theorem encodeHex_encode_injective {α : Type} {p : String} (enc : α → ByteArray) (dec : ByteArray → Except String α) (hinv : ∀ x, dec (enc x) = .ok x)
    {a b : α} (h : p ++ encodeHex (enc a) = p ++ encodeHex (enc b)) : a = b := by
  have heq : encodeHex (enc a) = encodeHex (enc b) := String.toList_injective (List.append_cancel_left (as := p.toList) (by simpa [String.toList_append] using congrArg String.toList h))
  have hba : enc a = enc b := by simpa [decodeHex_encodeHex] using congrArg decodeHex heq
  simpa [hinv] using congrArg dec hba

@[csimp] theorem encodeHex_eq_fast : @encodeHex = @encodeHexFast := by
  funext b; apply String.toByteArray_inj.1; exact (encodeHexBytes_eq_toByteArray b).symm

private theorem unhexByteVal_spec : ∀ b : UInt8,
    (unhexByteVal b < 16 → b.toNat ≤ 127 ∧ unhexNat? (Char.ofNat b.toNat) = some (unhexByteVal b).toNat) ∧
    (b.toNat ≤ 127 → unhexByteVal b ≥ 16 → unhexNat? (Char.ofNat b.toNat) = none) := by decide
private theorem hex_shl4_lor_fin : ∀ (hi lo : Fin 16), ((UInt8.ofNat hi.val <<< 4) ||| UInt8.ofNat lo.val) = UInt8.ofNat (hi.val * 16 + lo.val) := by decide
private theorem hex_shl4_lor (hi lo : UInt8) (h1 : hi < 16) (h2 : lo < 16) :
    (hi <<< 4) ||| lo = UInt8.ofNat (hi.toNat * 16 + lo.toNat) := by
  simpa only [UInt8.ofNat_toNat] using hex_shl4_lor_fin ⟨hi.toNat, h1⟩ ⟨lo.toNat, h2⟩
private theorem unhexNat_ascii (c : Char) {n : Nat} (h : unhexNat? c = some n) : c.toNat ≤ 127 ∧ unhexByteVal (UInt8.ofNat c.toNat) = UInt8.ofNat n ∧ n < 16 := by
  unfold unhexNat? at h; dsimp only at h
  have hcheck (hlt : c.toNat ≤ 127) : c.toNat ≤ 127 ∧ unhexByteVal (UInt8.ofNat c.toNat) = UInt8.ofNat n ∧ n < 16 := by
    have hfin : ∀ b : UInt8, b.toNat ≤ 127 → ∀ m, unhexNat? (Char.ofNat b.toNat) = some m → unhexByteVal b = UInt8.ofNat m ∧ m < 16 := by
      intro b hb m hm
      by_cases h16 : unhexByteVal b < 16
      · have hs := (unhexByteVal_spec b).1 h16; rw [hs.2] at hm; cases hm
        exact ⟨UInt8.ofNat_toNat.symm, h16⟩
      · have hs := (unhexByteVal_spec b).2 hb (Nat.le_of_not_lt h16); rw [hs] at hm; cases hm
    have heqc : Char.ofNat (UInt8.ofNat c.toNat).toNat = c := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c.toNat < 256), Char.ofNat_toNat]
    have hle8 : (UInt8.ofNat c.toNat).toNat ≤ 127 := by rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c.toNat < 256)]; exact hlt
    exact ⟨hlt, hfin _ hle8 n (by rwa [heqc])⟩
  split at h
  · rename_i h1; rcases Bool.and_eq_true_iff.1 h1 with ⟨_, h2⟩; exact hcheck (by have := of_decide_eq_true h2; omega)
  · split at h
    · rename_i h1; rcases Bool.and_eq_true_iff.1 h1 with ⟨_, h2⟩; exact hcheck (by have := of_decide_eq_true h2; omega)
    · split at h
      · rename_i h1; rcases Bool.and_eq_true_iff.1 h1 with ⟨_, h2⟩; exact hcheck (by have := of_decide_eq_true h2; omega)
      · cases h

private theorem str_bytes_len_p (s : String) : s.toByteArray.data.toList.length = s.utf8ByteSize := rfl

private theorem utf8_hi_byte_p (c : Char) (hgt : c.toNat > 127) : ∀ b ∈ String.utf8EncodeChar c, b.toNat ≥ 128 := by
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

private theorem utf8_ascii_toList_p {s : String} (hall : ∀ b ∈ s.toByteArray.data.toList, b.toNat ≤ 127) :
    s.toList = s.toByteArray.data.toList.map fun b => Char.ofNat b.toNat := by
  have hba : s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := by
    rw [← String.ofList_toList (s := s), String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray, String.toList_ofList]
  have hc : ∀ c ∈ s.toList, c.toNat ≤ 127 := fun c hm => by
    by_cases h : c.toNat ≤ 127; · exact h
    have hne : String.utf8EncodeChar c ≠ [] := by unfold String.utf8EncodeChar; dsimp only; repeat (split <;> try simp)
    cases he : String.utf8EncodeChar c with
    | nil => exact absurd he hne
    | cons b _ =>
        have := hall b (hba ▸ List.mem_flatMap.2 ⟨c, hm, he ▸ List.mem_cons_self⟩)
        have := utf8_hi_byte_p c (by omega) b (he ▸ List.mem_cons_self); omega
  let rec hmap : ∀ cs : List Char, (∀ c ∈ cs, c.toNat ≤ 127) → (cs.flatMap String.utf8EncodeChar).map (fun b => Char.ofNat b.toNat) = cs
    | [], _ => rfl
    | c :: rest, h => by
        have hle := h c List.mem_cons_self
        have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by unfold String.utf8EncodeChar; dsimp only; exact ite_eq_left (show c.val.toNat ≤ 127 from hle)
        rw [List.flatMap_cons, he, List.singleton_append, List.map_cons, hmap rest fun x hx => h x (List.mem_cons_of_mem _ hx)]
        congr 1; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : c.toNat < 256), Char.ofNat_toNat]
  rw [hba, hmap s.toList hc]

private theorem decodeHexBytesLoop_sound (s : String) (i : Nat) (out res : ByteArray) (hi : i ≤ s.utf8ByteSize)
    (h : decodeHexBytesLoop s i out = some res) :
    (∀ j, i ≤ j → (hj : j < s.utf8ByteSize) → (s.getUTF8Byte ⟨j⟩ hj).toNat ≤ 127) ∧
    ∃ tail, decodeHexList ((s.toByteArray.data.toList.drop i).map fun b => Char.ofNat b.toNat) = some tail ∧
      res.data.toList = out.data.toList ++ tail := by
  induction hrem : s.utf8ByteSize - i using Nat.strongRecOn generalizing i out with
  | ind _ ih =>
      unfold decodeHexBytesLoop at h
      by_cases h2 : i + 1 < s.utf8ByteSize
      · rw [dite_eq_left h2] at h; dsimp only at h
        split at h
        · rename_i hok; rcases Bool.and_eq_true_iff.1 hok with ⟨hhi, hlo⟩
          have hhi' := of_decide_eq_true hhi; have hlo' := of_decide_eq_true hlo
          have hs0 := (unhexByteVal_spec _).1 hhi'; have hs1 := (unhexByteVal_spec _).1 hlo'
          have ⟨hallR, tailR, hdecR, hresR⟩ := ih (s.utf8ByteSize - (i + 2)) (by omega) (i + 2) _ (by omega) h rfl
          have hdrop : s.toByteArray.data.toList.drop i =
              s.getUTF8Byte ⟨i⟩ (show i < s.utf8ByteSize by omega) :: s.getUTF8Byte ⟨i + 1⟩ h2 :: s.toByteArray.data.toList.drop (i + 2) := by
            rw [List.drop_eq_getElem_cons (str_bytes_len_p s ▸ (by omega : i < s.utf8ByteSize)),
                List.drop_eq_getElem_cons (str_bytes_len_p s ▸ h2)]; rfl
          have hbEq := hex_shl4_lor _ _ hhi' hlo'
          refine ⟨fun j hj1 hj2 => ?_, UInt8.ofNat ((unhexByteVal (s.getUTF8Byte ⟨i⟩ (show i < s.utf8ByteSize by omega))).toNat * 16 + (unhexByteVal (s.getUTF8Byte ⟨i + 1⟩ h2)).toNat) :: tailR, ?_, ?_⟩
          · by_cases hge : i + 2 ≤ j
            · exact hallR j hge hj2
            · have : j = i ∨ j = i + 1 := by omega
              rcases this with rfl | rfl; exact hs0.1; exact hs1.1
          · rw [hdrop]; simp only [List.map_cons, decodeHexList, unhexByte, hs0.2, hs1.2, Option.bind_some, Option.map_some, hdecR]
          · simp only [hresR, ByteArray.push, Array.toList_push, hbEq, List.append_assoc, List.singleton_append]
        · cases h
      · rw [dite_eq_right h2] at h
        by_cases heq : i = s.utf8ByteSize
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          refine ⟨fun _ h1 h2 => by omega, [], ?_, by simp⟩
          rw [List.drop_eq_nil_of_le (str_bytes_len_p s ▸ Nat.le_refl _)]; rfl
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem decodeHexList_complete (s : String) (xs : List UInt8) (h : decodeHexList s.toList = some xs) :
    s.utf8ByteSize % 2 = 0 ∧ decodeHexBytesLoop s 0 (ByteArray.emptyWithCapacity (s.utf8ByteSize >>> 1)) = some (bytesOfList xs) := by
  let rec allAscii : ∀ (cs : List Char) (ys : List UInt8), decodeHexList cs = some ys →
      (∀ c ∈ cs, c.toNat ≤ 127) ∧ cs.length % 2 = 0
    | [], _, _ => ⟨(fun _ h => nomatch h), rfl⟩
    | [_], _, h => by cases h
    | hi :: lo :: rest, ys, h => by
        unfold decodeHexList at h
        cases hhi : unhexNat? hi with
        | none => simp [unhexByte, hhi] at h
        | some nh => cases hlo : unhexNat? lo with
          | none => simp [unhexByte, hhi, hlo] at h
          | some nl =>
              simp only [unhexByte, hhi, hlo, Option.bind_some, Option.map_some] at h
              cases hr : decodeHexList rest with
              | none => rw [hr] at h; cases h
              | some tl =>
                  have ⟨ha, hev⟩ := allAscii rest tl hr
                  have ⟨h1, _, _⟩ := unhexNat_ascii hi hhi; have ⟨h2, _, _⟩ := unhexNat_ascii lo hlo
                  exact ⟨fun c hc => by
                    rcases List.mem_cons.1 hc with rfl | h'
                    · exact h1
                    · rcases List.mem_cons.1 h' with rfl | h''
                      · exact h2
                      · exact ha c h'', by simp [List.length_cons]; omega⟩
  have ⟨hasc, heven⟩ := allAscii s.toList xs h
  have hba : s.toByteArray.data.toList = s.toList.map fun c => UInt8.ofNat c.toNat := by
    rw [← String.ofList_toList (s := s), String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray, String.toList_ofList]
    let rec go : ∀ cs : List Char, (∀ c ∈ cs, c.toNat ≤ 127) → cs.flatMap String.utf8EncodeChar = cs.map fun c => UInt8.ofNat c.toNat
      | [], _ => rfl
      | c :: rest, ha => by
          have hle := ha c List.mem_cons_self
          have he : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by unfold String.utf8EncodeChar; dsimp only; exact ite_eq_left (show c.val.toNat ≤ 127 from hle)
          rw [List.flatMap_cons, he, List.singleton_append, List.map_cons, go rest fun x hx => ha x (List.mem_cons_of_mem _ hx)]
    exact go s.toList hasc
  have hlenEq : s.utf8ByteSize = s.toList.length := by rw [← str_bytes_len_p, hba, List.length_map]
  have hloop : ∀ (i : Nat) (ys : List UInt8) (out : ByteArray), i ≤ s.toList.length →
      decodeHexList (s.toList.drop i) = some ys →
      decodeHexBytesLoop s i out = some ⟨out.data ++ ys.toArray⟩ := by
    intro i ys out hi hdec
    induction hrem : s.toList.length - i using Nat.strongRecOn generalizing i ys out with
    | ind _ ih =>
        unfold decodeHexBytesLoop
        by_cases h2 : i + 1 < s.utf8ByteSize
        · rw [dite_eq_left h2]; dsimp only
          have hdrop : s.toList.drop i = (s.toList[i]'(by omega)) :: (s.toList[i + 1]'(by omega)) :: s.toList.drop (i + 2) := by
            rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
          rw [hdrop, decodeHexList] at hdec
          cases hhi : unhexNat? (s.toList[i]'(by omega)) with
          | none => simp [unhexByte, hhi] at hdec
          | some nh => cases hlo : unhexNat? (s.toList[i + 1]'(by omega)) with
            | none => simp [unhexByte, hhi, hlo] at hdec
            | some nl =>
                simp only [unhexByte, hhi, hlo, Option.bind_some, Option.map_some] at hdec
                cases hr : decodeHexList (s.toList.drop (i + 2)) with
                | none => rw [hr] at hdec; cases hdec
                | some tl =>
                    rw [hr] at hdec; cases hdec
                    have hbi : s.getUTF8Byte ⟨i⟩ (show i < s.utf8ByteSize by omega) = UInt8.ofNat (s.toList[i]'(by omega)).toNat := by
                      change s.toByteArray.data.toList[i]'(str_bytes_len_p s ▸ (by omega)) = _
                      simp only [hba, List.getElem_map]
                    have hbi1 : s.getUTF8Byte ⟨i + 1⟩ h2 = UInt8.ofNat (s.toList[i + 1]'(by omega)).toNat := by
                      change s.toByteArray.data.toList[i + 1]'(str_bytes_len_p s ▸ h2) = _
                      simp only [hba, List.getElem_map]
                    have ⟨_, huh, hnh16⟩ := unhexNat_ascii _ hhi
                    have ⟨_, hul, hnl16⟩ := unhexNat_ascii _ hlo
                    rw [hbi, hbi1, huh, hul]
                    have hcond : (decide (UInt8.ofNat nh < 16) && decide (UInt8.ofNat nl < 16)) = true := by
                      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat']
                      change nh % 256 < 16 ∧ nl % 256 < 16; omega
                    rw [ite_eq_left hcond]
                    have hbEq : (UInt8.ofNat nh <<< 4) ||| UInt8.ofNat nl = UInt8.ofNat (nh * 16 + nl) :=
                      hex_shl4_lor_fin ⟨nh, hnh16⟩ ⟨nl, hnl16⟩
                    rw [hbEq, ih (s.toList.length - (i + 2)) (by omega) (i + 2) tl _ (by omega) hr rfl]
                    congr 1; apply ByteArray.ext; apply Array.ext'
                    simp [ByteArray.push]
        · rw [dite_eq_right h2]
          by_cases heq : i = s.utf8ByteSize
          · rw [ite_eq_left (beq_iff_eq.2 heq)]
            rw [List.drop_eq_nil_of_le (by omega)] at hdec; cases hdec
            simp
          · have h1 : s.toList.drop i = [(s.toList[i]'(by omega))] := by
              rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
            rw [h1] at hdec; cases hdec
  refine ⟨by omega, ?_⟩
  have h0 := hloop 0 xs (ByteArray.emptyWithCapacity (s.utf8ByteSize >>> 1)) (Nat.zero_le _) (by simpa using h)
  rw [h0]; congr 1; apply ByteArray.ext; apply Array.ext'
  simp [show (ByteArray.emptyWithCapacity (s.utf8ByteSize >>> 1)).data.toList = [] from rfl]

@[csimp] theorem decodeHex_eq_fast : @decodeHex = @decodeHexFast := by
  funext s; unfold decodeHex decodeHexFast; dsimp only
  cases hspec : decodeHexList s.toList with
  | some xs =>
      have ⟨hev, hloop⟩ := decodeHexList_complete s xs hspec
      have hbit : (s.utf8ByteSize &&& 1 == 0) = true := by
        rw [beq_iff_eq, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact hev
      rw [ite_eq_left hbit, hloop]; rfl
  | none =>
      split
      · cases hfast : decodeHexBytesLoop s 0 (ByteArray.emptyWithCapacity (s.utf8ByteSize >>> 1)) with
        | none => rfl
        | some out =>
            have ⟨hall, tail, hdec, _⟩ := decodeHexBytesLoop_sound s 0 _ out (Nat.zero_le _) hfast
            have hbaAll : ∀ b ∈ s.toByteArray.data.toList, b.toNat ≤ 127 := fun b hb => by
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
              exact hall j (Nat.zero_le _) (str_bytes_len_p s ▸ hj)
            rw [utf8_ascii_toList_p hbaAll] at hspec
            rw [List.drop_zero, hspec] at hdec; cases hdec
      · rfl

end Qed.Proto
