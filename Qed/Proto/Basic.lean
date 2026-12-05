module
prelude
public import Qed.Prelude
public import Qed.Html
import Init.Data.UInt.Lemmas
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.String.Lemmas

@[expose] public section

namespace Qed

namespace Proto

inductive WireVal where
  | varint (n : Nat) | fixed64 (v : UInt64) | bytes (b : ByteArray) | fixed32 (v : UInt32)
deriving Inhabited, BEq

def WireVal.wireType : WireVal → Nat | .varint _ => 0 | .fixed64 _ => 1 | .bytes _ => 2 | .fixed32 _ => 5

def zigzagEncode : Int → Nat | .ofNat n => 2 * n | .negSucc n => 2 * n + 1
def zigzagDecode (n : Nat) : Int := if n % 2 == 0 then .ofNat (n / 2) else .negSucc (n / 2)
theorem zigzagDecode_zigzagEncode (i : Int) : zigzagDecode (zigzagEncode i) = i := by cases i <;> simp [zigzagEncode, zigzagDecode] <;> omega

def encodeVarintWF (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: encodeVarintWF (n / 128)
termination_by n

def encodeVarintFuel : Nat → Nat → List UInt8 :=
  Nat.rec encodeVarintWF fun _ ih n =>
    if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: ih (n / 128)

def encodeVarintList (n : Nat) : List UInt8 := encodeVarintFuel 10 n

private theorem encodeVarintFuel_eq_wf : ∀ (k n : Nat), encodeVarintFuel k n = encodeVarintWF n
  | 0, _ => rfl
  | k + 1, n => by
      change (if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: encodeVarintFuel k (n / 128)) = _
      rw [encodeVarintWF.eq_def, encodeVarintFuel_eq_wf k (n / 128)]

theorem encodeVarintList_eq (n : Nat) :
    encodeVarintList n = if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: encodeVarintList (n / 128) := by
  simp only [encodeVarintList, encodeVarintFuel_eq_wf]; exact encodeVarintWF.eq_def n

def decodeVarintList : List UInt8 → Except String (Nat × List UInt8)
  | [] => .error "protobuf: truncated varint"
  | b :: rest => if b.toNat < 128 then .ok (b.toNat, rest) else (decodeVarintList rest).map fun (hi, rem) => ((b.toNat - 128) + 128 * hi, rem)

def encodeLEList : Nat → Nat → List UInt8 | 0, _ => [] | k + 1, n => UInt8.ofNat (n % 256) :: encodeLEList k (n / 256)
def decodeLEList : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, bs => some (0, bs) | k + 1, b :: bs => (decodeLEList k bs).map fun (hi, rem) => (b.toNat + 256 * hi, rem) | _ + 1, [] => none
@[inline] def decodeLEExcept {α : Type} (k : Nat) (mk : Nat → α) (err : String) (bs : List UInt8) : Except String (α × List UInt8) :=
  (decodeLEList k bs).elim (.error err) fun (n, rest) => .ok (mk n, rest)

abbrev bytesToList (b : ByteArray) : List UInt8 := b.data.toList
abbrev bytesOfList (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
@[simp] theorem bytesOfList_bytesToList (b : ByteArray) : bytesOfList (bytesToList b) = b := by cases b; rfl

def encodePayloadList : WireVal → List UInt8
  | .varint n => encodeVarintList n | .fixed64 v => encodeLEList 8 v.toNat
  | .bytes b => encodeVarintList b.size ++ bytesToList b | .fixed32 v => encodeLEList 4 v.toNat
def encodeFieldList (fieldNum : Nat) (w : WireVal) : List UInt8 := encodeVarintList (fieldNum * 8 + w.wireType) ++ encodePayloadList w
def encodeFieldsList : List (Nat × WireVal) → List UInt8 | [] => [] | (k, w) :: rest => encodeFieldList k w ++ encodeFieldsList rest

def splitExact : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, xs => some ([], xs) | n + 1, x :: xs => (splitExact n xs).map fun (pre, post) => (x :: pre, post) | _ + 1, [] => none

def decodePayloadList : Nat → List UInt8 → Except String (WireVal × List UInt8)
  | 0, bs => (decodeVarintList bs).map fun (n, rem) => (.varint n, rem)
  | 1, bs => (decodeLEExcept 8 UInt64.ofNat "protobuf: truncated fixed64" bs).map fun (v, rem) => (.fixed64 v, rem)
  | 2, bs => (decodeVarintList bs).bind fun (len, afterLen) =>
      (splitExact len afterLen).elim (.error "protobuf: truncated length-delimited field") fun (chunk, rem) => .ok (.bytes (bytesOfList chunk), rem)
  | 5, bs => (decodeLEExcept 4 UInt32.ofNat "protobuf: truncated fixed32" bs).map fun (v, rem) => (.fixed32 v, rem)
  | wt, _ => .error s!"protobuf: unsupported wire type {wt}"

def decodeFieldList (bs : List UInt8) : Except String ((Nat × WireVal) × List UInt8) :=
  (decodeVarintList bs).bind fun (tag, afterTag) =>
    let fieldNum := tag / 8
    if fieldNum == 0 then .error "protobuf: invalid field number 0"
    else (decodePayloadList (tag % 8) afterTag).map fun (w, rem) => ((fieldNum, w), rem)

def decodeFieldsAux : Nat → List UInt8 → List (Nat × WireVal) → Except String (List (Nat × WireVal))
  | _, [], acc => .ok acc.reverse | 0, _ :: _, _ => .error "protobuf: field budget exhausted"
  | fuel + 1, bs, acc => (decodeFieldList bs).bind fun (fw, rem) => decodeFieldsAux fuel rem (fw :: acc)

def encodeFieldsSpec (fields : List (Nat × WireVal)) : ByteArray := bytesOfList (encodeFieldsList fields)
def decodeFieldsSpec (buf : ByteArray) : Except String (List (Nat × WireVal)) := decodeFieldsAux buf.size (bytesToList buf) []

/-! ## High-Throughput Direct `ByteArray` Writer & Borrowed Cursor Decoder (`@[csimp]`) -/

def writeVarint (buf : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then buf.push (UInt8.ofNat n) else writeVarint (buf.push (UInt8.ofNat (n % 128 + 128))) (n / 128)
termination_by n

@[reducible, inline] def writeLE4 (buf : ByteArray) (n : Nat) : ByteArray :=
  (((buf.push (UInt8.ofNat (n % 256))).push (UInt8.ofNat ((n / 256) % 256))).push
    (UInt8.ofNat ((n / 65536) % 256))).push (UInt8.ofNat ((n / 16777216) % 256))

def writePayload (buf : ByteArray) : WireVal → ByteArray
  | .varint n => writeVarint buf n | .fixed64 v => writeLE4 (writeLE4 buf v.toNat) (v.toNat / 4294967296)
  | .bytes b => (writeVarint buf b.size) ++ b | .fixed32 v => writeLE4 buf v.toNat

def writeFieldsLoop (buf : ByteArray) : List (Nat × WireVal) → ByteArray
  | [] => buf | (k, w) :: rest => writeFieldsLoop (writePayload (writeVarint buf (k * 8 + w.wireType)) w) rest
def encodeFieldsFast (fields : List (Nat × WireVal)) : ByteArray := writeFieldsLoop (ByteArray.emptyWithCapacity 64) fields

def readVarintAt (buf : @& ByteArray) (pos limit : Nat) : Except String (Nat × Nat) :=
  if h : pos < limit ∧ limit ≤ buf.size then
    let b := buf[pos]'(Nat.lt_of_lt_of_le h.1 h.2)
    if b.toNat < 128 then .ok (b.toNat, pos + 1)
    else (readVarintAt buf (pos + 1) limit).map fun (hi, pos') => ((b.toNat - 128) + 128 * hi, pos')
  else .error "protobuf: truncated varint"
termination_by limit - pos

def findVarintEnd (buf : @& ByteArray) (pos limit : Nat) (hlim : limit ≤ buf.size) : Option Nat :=
  if h : pos < limit then
    if (buf[pos]'(Nat.lt_of_lt_of_le h hlim)) < 128 then some pos
    else findVarintEnd buf (pos + 1) limit hlim
  else none
termination_by limit - pos

def readVarintSmall (buf : @& ByteArray) (lo hi : Nat) (hhi : hi ≤ buf.size) (acc : Nat) : Nat :=
  if h : lo < hi then
    let i := hi - 1
    let b := buf[i]'(by omega)
    readVarintSmall buf lo i (by omega) (acc * 128 + (b &&& 127).toNat)
  else acc
termination_by hi - lo

def readVarintRange (buf : @& ByteArray) (lo hi : Nat) (hhi : hi ≤ buf.size) (hle : lo ≤ hi) : Nat :=
  if hi - lo ≤ 9 then readVarintSmall buf lo hi hhi 0
  else
    let mid := lo + (hi - lo) / 2
    let loVal := readVarintRange buf lo mid (by omega) (by omega)
    let hiVal := readVarintRange buf mid hi hhi (by omega)
    if hiVal == 0 then loVal else loVal + hiVal * (128 ^ (mid - lo))
termination_by hi - lo
decreasing_by all_goals omega

def readVarintAtFast (buf : @& ByteArray) (pos limit : Nat) : Except String (Nat × Nat) :=
  if h : pos < limit ∧ limit ≤ buf.size then
    let b0 := buf[pos]'(Nat.lt_of_lt_of_le h.1 h.2)
    if b0 < 128 then .ok (b0.toNat, pos + 1)
    else match findVarintEnd buf (pos + 1) limit h.2 with
      | none => .error "protobuf: truncated varint"
      | some endPos =>
          if hEnd : pos ≤ endPos ∧ endPos < limit then
            .ok (readVarintRange buf pos (endPos + 1) (by omega) (by omega), endPos + 1)
          else .error "protobuf: truncated varint"
  else .error "protobuf: truncated varint"

private def varintSliceSpec (buf : ByteArray) (lo hi : Nat) (hhi : hi ≤ buf.size) : Nat :=
  if h : lo < hi then (buf[lo]'(by omega) &&& 127).toNat + 128 * varintSliceSpec buf (lo + 1) hi hhi else 0
termination_by hi - lo

private theorem u8_and_127_eq (b : UInt8) :
    (b &&& 127).toNat = if b.toNat < 128 then b.toNat else b.toNat - 128 := by
  have hlt := b.toNat_lt
  rw [u8_and_mask_toNat b 127 128 7]; split <;> omega

private theorem varintSliceSpec_split (buf : ByteArray) (lo mid hi : Nat) (hhi : hi ≤ buf.size) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    varintSliceSpec buf lo hi hhi = varintSliceSpec buf lo mid (by omega) + varintSliceSpec buf mid hi hhi * 128 ^ (mid - lo) := by
  induction hd : mid - lo generalizing lo with
  | zero =>
      have heq : lo = mid := by omega
      subst heq
      have h0 : varintSliceSpec buf lo lo (by omega) = 0 := by unfold varintSliceSpec; rw [dite_eq_right (Nat.lt_irrefl lo)]
      rw [h0, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
  | succ d ih =>
      have hlm : lo < mid := by omega
      have hlh : lo < hi := by omega
      conv => lhs; unfold varintSliceSpec
      rw [dite_eq_left hlh, ih (lo + 1) (by omega) (by omega)]
      conv => rhs; arg 1; unfold varintSliceSpec
      rw [dite_eq_left hlm, Nat.pow_succ', Nat.add_assoc]
      congr 1; rw [Nat.mul_add]; congr 1; rw [← Nat.mul_assoc, Nat.mul_comm 128, Nat.mul_assoc]

private theorem readVarintSmall_eq (buf : ByteArray) (lo hi : Nat) (hhi : hi ≤ buf.size) (hle : lo ≤ hi) (acc : Nat) :
    readVarintSmall buf lo hi hhi acc = varintSliceSpec buf lo hi hhi + acc * 128 ^ (hi - lo) := by
  induction hd : hi - lo generalizing hi acc with
  | zero =>
      have heq : hi = lo := by omega
      subst heq
      unfold readVarintSmall varintSliceSpec
      rw [dite_eq_right (Nat.lt_irrefl _), dite_eq_right (Nat.lt_irrefl _), Nat.zero_add, Nat.pow_zero, Nat.mul_one]
  | succ d ih =>
      have hlt : lo < hi := by omega
      unfold readVarintSmall; rw [dite_eq_left hlt]; dsimp only
      rw [ih (hi - 1) (by omega) (by omega) _ (by omega)]
      rw [varintSliceSpec_split buf lo (hi - 1) hi hhi (by omega) (by omega)]
      have h1 : varintSliceSpec buf (hi - 1) hi hhi = (buf[hi - 1]'(by omega) &&& 127).toNat := by
        unfold varintSliceSpec; rw [dite_eq_left (by omega)]
        have hnil : varintSliceSpec buf (hi - 1 + 1) hi hhi = 0 := by unfold varintSliceSpec; rw [dite_eq_right (by omega)]
        rw [hnil, Nat.mul_zero, Nat.add_zero]
      rw [h1, show hi - 1 - lo = d by omega, Nat.pow_succ', Nat.add_mul, Nat.add_assoc]
      congr 1; rw [Nat.add_comm]; congr 1; exact Nat.mul_assoc acc 128 _

private theorem readVarintRange_eq (buf : ByteArray) (lo hi : Nat) (hhi : hi ≤ buf.size) (hle : lo ≤ hi) :
    readVarintRange buf lo hi hhi hle = varintSliceSpec buf lo hi hhi := by
  induction hd : hi - lo using Nat.strongRecOn generalizing lo hi with
  | ind d ih =>
      unfold readVarintRange
      by_cases hsm : hi - lo ≤ 9
      · rw [ite_eq_left hsm, readVarintSmall_eq buf lo hi hhi hle 0, Nat.zero_mul, Nat.add_zero]
      · rw [ite_eq_right hsm]; dsimp only
        let mid := lo + (hi - lo) / 2
        have hlo : readVarintRange buf lo mid (by omega) (by omega) = varintSliceSpec buf lo mid (by omega) :=
          ih (mid - lo) (by omega) lo mid (by omega) (by omega) rfl
        have hhi' : readVarintRange buf mid hi hhi (by omega) = varintSliceSpec buf mid hi hhi :=
          ih (hi - mid) (by omega) mid hi hhi (by omega) rfl
        rw [hlo, hhi', varintSliceSpec_split buf lo mid hi hhi (by omega) (by omega)]
        by_cases hz : (varintSliceSpec buf mid hi hhi == 0) = true
        · rw [ite_eq_left hz, beq_iff_eq.1 hz, Nat.zero_mul, Nat.add_zero]
        · rw [ite_eq_right hz]

private theorem findVarintEnd_spec (buf : ByteArray) (pos limit : Nat) (hlim : limit ≤ buf.size) :
    (findVarintEnd buf pos limit hlim = none → readVarintAt buf pos limit = .error "protobuf: truncated varint") ∧
    (∀ endPos, findVarintEnd buf pos limit hlim = some endPos →
      ∃ hEnd : pos ≤ endPos ∧ endPos < limit,
        readVarintAt buf pos limit = .ok (varintSliceSpec buf pos (endPos + 1) (by omega), endPos + 1)) := by
  induction hd : limit - pos generalizing pos with
  | zero =>
      unfold findVarintEnd readVarintAt
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact ⟨fun _ => rfl, fun _ h => (nomatch h)⟩
  | succ d ih =>
      have hlt : pos < limit := by omega
      unfold findVarintEnd readVarintAt
      rw [dite_eq_left hlt, dite_eq_left ⟨hlt, hlim⟩]; dsimp only
      by_cases hb : (buf[pos]'(Nat.lt_of_lt_of_le hlt hlim)) < 128
      · have hbn : (buf[pos]'(Nat.lt_of_lt_of_le hlt hlim)).toNat < 128 := UInt8.lt_iff_toNat_lt.1 hb
        rw [ite_eq_left hb, ite_eq_left hbn]
        refine ⟨fun h => (nomatch h), fun endPos heq => ?_⟩
        cases heq; refine ⟨⟨Nat.le_refl _, hlt⟩, ?_⟩
        congr 1; congr 1
        unfold varintSliceSpec; rw [dite_eq_left (Nat.lt_succ_self pos)]
        have hnil : varintSliceSpec buf (pos + 1) (pos + 1) (by omega) = 0 := by unfold varintSliceSpec; rw [dite_eq_right (Nat.lt_irrefl _)]
        rw [hnil, Nat.mul_zero, Nat.add_zero, u8_and_127_eq, ite_eq_left hbn]
      · have hbn : ¬ (buf[pos]'(Nat.lt_of_lt_of_le hlt hlim)).toNat < 128 := fun h => hb (UInt8.lt_iff_toNat_lt.2 h)
        rw [ite_eq_right hb, ite_eq_right hbn]
        have ⟨ihN, ihS⟩ := ih (pos + 1) (by omega)
        refine ⟨fun hn => by rw [ihN hn]; rfl, fun endPos hs => ?_⟩
        obtain ⟨⟨hle, hend⟩, hok⟩ := ihS endPos hs
        refine ⟨⟨by omega, hend⟩, ?_⟩
        rw [hok]; dsimp only [Except.map]; congr 1; congr 1
        conv => rhs; unfold varintSliceSpec
        rw [dite_eq_left (by omega), u8_and_127_eq, ite_eq_right hbn]

@[csimp] theorem readVarintAt_eq_fast : @readVarintAt = @readVarintAtFast := by
  funext buf pos limit
  unfold readVarintAtFast
  by_cases h : pos < limit ∧ limit ≤ buf.size
  · rw [dite_eq_left h]; dsimp only
    by_cases hb : (buf[pos]'(Nat.lt_of_lt_of_le h.1 h.2)) < 128
    · have hbn : (buf[pos]'(Nat.lt_of_lt_of_le h.1 h.2)).toNat < 128 := UInt8.lt_iff_toNat_lt.1 hb
      rw [ite_eq_left hb]; unfold readVarintAt; rw [dite_eq_left h, ite_eq_left hbn]
    · have hbn : ¬ (buf[pos]'(Nat.lt_of_lt_of_le h.1 h.2)).toNat < 128 := fun h' => hb (UInt8.lt_iff_toNat_lt.2 h')
      rw [ite_eq_right hb]
      have ⟨hN, hS⟩ := findVarintEnd_spec buf (pos + 1) limit h.2
      cases hf : findVarintEnd buf (pos + 1) limit h.2 with
      | none => dsimp only; unfold readVarintAt; rw [dite_eq_left h, ite_eq_right hbn, hN hf]; rfl
      | some endPos =>
          dsimp only
          obtain ⟨⟨hle, hend⟩, hok⟩ := hS endPos hf
          rw [dite_eq_left ⟨by omega, hend⟩, readVarintRange_eq buf pos (endPos + 1) (by omega) (by omega)]
          unfold readVarintAt; rw [dite_eq_left h, ite_eq_right hbn, hok]; dsimp only [Except.map]
          congr 1; congr 1
          conv => rhs; unfold varintSliceSpec
          rw [dite_eq_left (by omega), u8_and_127_eq, ite_eq_right hbn]
  · rw [dite_eq_right h]; unfold readVarintAt; rw [dite_eq_right h]

@[reducible, inline] def readLE4At (buf : @& ByteArray) (pos : Nat) (h : pos + 4 ≤ buf.size) : Nat :=
  (buf[pos]'(by omega)).toNat + 256 * ((buf[pos + 1]'(by omega)).toNat + 256 * ((buf[pos + 2]'(by omega)).toNat + 256 * (buf[pos + 3]'(by omega)).toNat))

@[inline] def readFixedAt {α : Type} (k : Nat) (mk : Nat → α) (err : String) (buf : @& ByteArray) (pos limit : Nat)
    (val : pos + k ≤ buf.size → Nat) : Except String (α × Nat) :=
  if h : pos + k ≤ limit ∧ limit ≤ buf.size then .ok (mk (val (by omega)), pos + k) else .error err

def readPayloadAt (wireType : Nat) (buf : @& ByteArray) (pos limit : Nat) : Except String (WireVal × Nat) :=
  match wireType with
  | 0 => (readVarintAt buf pos limit).map fun (n, p) => (.varint n, p)
  | 1 => (readFixedAt 8 UInt64.ofNat "protobuf: truncated fixed64" buf pos limit fun h =>
      readLE4At buf pos (by omega) + 4294967296 * readLE4At buf (pos + 4) (by omega)).map fun (v, p) => (.fixed64 v, p)
  | 2 => (readVarintAt buf pos limit).bind fun (len, afterLen) =>
      if afterLen + len ≤ limit ∧ limit ≤ buf.size then .ok (.bytes (buf.extract afterLen (afterLen + len)), afterLen + len)
      else .error "protobuf: truncated length-delimited field"
  | 5 => (readFixedAt 4 UInt32.ofNat "protobuf: truncated fixed32" buf pos limit (readLE4At buf pos)).map fun (v, p) => (.fixed32 v, p)
  | wt => .error s!"protobuf: unsupported wire type {wt}"

def readFieldAt (buf : @& ByteArray) (pos limit : Nat) : Except String ((Nat × WireVal) × Nat) :=
  (readVarintAt buf pos limit).bind fun (tag, afterTag) =>
    let fieldNum := tag / 8
    if fieldNum == 0 then .error "protobuf: invalid field number 0"
    else (readPayloadAt (tag % 8) buf afterTag limit).map fun (w, pos') => ((fieldNum, w), pos')

def readFieldsLoop (fuel : Nat) (buf : @& ByteArray) (pos limit : Nat) (acc : List (Nat × WireVal)) : Except String (List (Nat × WireVal)) :=
  if pos == limit then .ok acc.reverse
  else match fuel with
    | 0 => .error "protobuf: field budget exhausted"
    | fuel' + 1 =>
        if h2 : pos + 1 < limit ∧ limit ≤ buf.size then
          let tagB := buf[pos]'(by omega); let b1 := buf[pos + 1]'(by omega); let wt := tagB &&& 7
          if tagB < 128 && b1 < 128 && 8 ≤ tagB && (wt == 0 || wt == 2) then
            let fn := (tagB >>> 3).toNat
            if wt == 0 then readFieldsLoop fuel' buf (pos + 2) limit ((fn, .varint b1.toNat) :: acc)
            else let endPos := pos + 2 + b1.toNat; if endPos ≤ limit then readFieldsLoop fuel' buf endPos limit ((fn, .bytes (buf.extract (pos + 2) endPos)) :: acc) else .error "protobuf: truncated length-delimited field"
          else match readFieldAt buf pos limit with | .error e => .error e | .ok (fw, pos') => readFieldsLoop fuel' buf pos' limit (fw :: acc)
        else match readFieldAt buf pos limit with | .error e => .error e | .ok (fw, pos') => readFieldsLoop fuel' buf pos' limit (fw :: acc)

def decodeFieldsFast (buf : ByteArray) : Except String (List (Nat × WireVal)) := readFieldsLoop buf.size buf 0 buf.size []

/-! ## Field Lookup, Framing & Hex Codec -/

def lookupField (fieldNum : Nat) : List (Nat × WireVal) → Option WireVal
  | [] => none | (k, w) :: rest => if k == fieldNum then some w else lookupField fieldNum rest
def lookupRepeated (fieldNum : Nat) : List (Nat × WireVal) → List WireVal
  | [] => [] | (k, w) :: rest => if k == fieldNum then w :: lookupRepeated fieldNum rest else lookupRepeated fieldNum rest

def encodeFrameList (payload : List UInt8) : List UInt8 := encodeVarintList payload.length ++ payload
def decodeFrameList (bs : List UInt8) : Except String (List UInt8 × List UInt8) :=
  (decodeVarintList bs).bind fun (len, afterLen) => (splitExact len afterLen).elim (.error "protobuf: truncated frame") .ok

@[inline] def unhexByte (hi lo : Char) : Option UInt8 := (unhexNat? hi).bind fun h => (unhexNat? lo).map fun l => UInt8.ofNat (h * 16 + l)
def encodeHexList : List UInt8 → List Char | [] => [] | b :: bs => hexDigitLower (b.toNat / 16) :: hexDigitLower (b.toNat % 16) :: encodeHexList bs
def decodeHexAux : Option Char → List Char → Option (List UInt8)
  | none, [] => some []
  | some _, [] => none
  | none, c :: rest => decodeHexAux (some c) rest
  | some hi, lo :: rest => (unhexByte hi lo).bind fun b => (decodeHexAux none rest).map (b :: ·)

def decodeHexList (cs : List Char) : Option (List UInt8) := decodeHexAux none cs
theorem decodeHexList_nil : decodeHexList [] = some [] := rfl
theorem decodeHexList_singleton (c : Char) : decodeHexList [c] = none := rfl
theorem decodeHexList_cons2 (hi lo : Char) (rest : List Char) :
    decodeHexList (hi :: lo :: rest) = (unhexByte hi lo).bind fun b => (decodeHexList rest).map (b :: ·) := rfl

@[inline] def hexNibbleByte (d : Nat) : UInt8 := UInt8.ofNat (if d < 10 then 48 + d else 87 + d)

def encodeHexBytesList : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
      let n := b.toNat
      hexNibbleByte (n / 16) :: hexNibbleByte (n % 16) :: encodeHexBytesList bs

private theorem hexNibbleByte_le_127 (d : Nat) (hd : d < 16) : (hexNibbleByte d).toNat ≤ 127 := by
  unfold hexNibbleByte; split <;> (rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)

theorem encodeHexBytesList_ascii : ∀ bs : List UInt8, ∀ x ∈ encodeHexBytesList bs, x.toNat ≤ 127
  | [], _, h => nomatch h
  | b :: bs, x, hx => by
      have hb := b.toNat_lt
      simp only [encodeHexBytesList, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hexNibbleByte_le_127 (b.toNat / 16) (by omega)
      · exact hexNibbleByte_le_127 (b.toNat % 16) (by omega)
      · exact encodeHexBytesList_ascii bs x hx

theorem encodeHexBytesList_toChars : ∀ bs : List UInt8,
    (encodeHexBytesList bs).map (fun x => Char.ofNat x.toNat) = encodeHexList bs
  | [] => rfl
  | b :: bs => by
      have hb := b.toNat_lt
      have hchar (d : Nat) (hd : d < 16) : Char.ofNat (hexNibbleByte d).toNat = hexDigitLower d := by
        unfold hexNibbleByte hexDigitLower; dsimp only; rw [Nat.mod_eq_of_lt hd]
        split <;> rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      simp only [encodeHexBytesList, encodeHexList, List.map_cons,
        hchar (b.toNat / 16) (by omega), hchar (b.toNat % 16) (by omega),
        encodeHexBytesList_toChars bs]

@[inline] def unhexNibbleByte (b : UInt8) : Option Nat :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else none

def decodeHexBytesAux : Option Nat → List UInt8 → Option (List UInt8)
  | none, [] => some []
  | some _, [] => none
  | none, b :: rest =>
      match unhexNibbleByte b with
      | some hi => decodeHexBytesAux (some hi) rest
      | none => none
  | some hi, b :: rest =>
      match unhexNibbleByte b with
      | some lo => (decodeHexBytesAux none rest).map (UInt8.ofNat (hi * 16 + lo) :: ·)
      | none => none

def encodeHex (b : ByteArray) : String :=
  Str.ofAsciiBytes (encodeHexBytesList (bytesToList b)) (encodeHexBytesList_ascii (bytesToList b))

theorem encodeHex_eq_ofList (b : ByteArray) : encodeHex b = String.ofList (encodeHexList (bytesToList b)) := by
  rw [encodeHex, Str.ofAsciiBytes_eq_ofList, encodeHexBytesList_toChars]

def decodeHex (s : String) : Except String ByteArray :=
  (decodeHexBytesAux none s.toByteArray.data.toList).elim (.error "invalid hex byte string") (.ok ∘ bytesOfList)

abbrev hexByteLower : UInt8 → UInt8 := Qed.hexByteLower
abbrev unhexByteVal : UInt8 → UInt8 := Qed.unhexByteVal

def encodeHexBytesLoop (b : @& ByteArray) (i : Nat) (acc : ByteArray) : ByteArray :=
  if h : i < b.size then let v := b[i]; encodeHexBytesLoop b (i + 1) ((acc.push (hexByteLower (v >>> 4))).push (hexByteLower (v &&& 15))) else acc
termination_by b.size - i
decreasing_by exact Nat.sub_succ_lt_self b.size i h

private theorem hexByteLower_utf8 (n : UInt8) :
    String.utf8EncodeChar (hexDigitLower (n.toNat / 16)) = [hexByteLower (n >>> 4)] ∧ String.utf8EncodeChar (hexDigitLower (n.toNat % 16)) = [hexByteLower (n &&& 15)] := by
  have := n.toNat_lt
  exact ⟨by rw [hexByteLower_utf8_digit (n.toNat / 16) (by omega), ← u8_shr_toNat n 4 16, UInt8.ofNat_toNat],
         by rw [hexByteLower_utf8_digit (n.toNat % 16) (by omega), ← u8_and_mask_toNat n 15 16 4, UInt8.ofNat_toNat]⟩

theorem encodeHexBytesLoop_data (b : ByteArray) (i : Nat) (acc : ByteArray) :
    (encodeHexBytesLoop b i acc).data.toList = acc.data.toList ++ (encodeHexList (b.data.toList.drop i)).flatMap String.utf8EncodeChar := by
  induction hrem : b.size - i using Nat.strongRecOn generalizing i acc with | ind _ ih =>
    unfold encodeHexBytesLoop; by_cases hi : i < b.size
    · rw [dite_eq_left hi]; dsimp only
      have hdrop : b.data.toList.drop i = b[i] :: b.data.toList.drop (i + 1) := by rw [List.drop_eq_getElem_cons (by simpa using hi)]; rfl
      have hhex := hexByteLower_utf8 b[i]; rw [ih (b.size - (i + 1)) (by omega) (i + 1) _ rfl, hdrop, encodeHexList]
      simp only [ByteArray.push, Array.toList_push, List.flatMap_cons, hhex.1, hhex.2, List.append_assoc, List.cons_append, List.nil_append]
    · rw [dite_eq_right hi, List.drop_eq_nil_of_le (by simpa using (by omega : b.size ≤ i)), encodeHexList, List.flatMap_nil, List.append_nil]

theorem encodeHexBytes_eq_toByteArray (b : ByteArray) : encodeHexBytesLoop b 0 (ByteArray.emptyWithCapacity (b.size * 2)) = (encodeHex b).toByteArray := by
  apply ByteArray.ext; apply Array.ext'
  rw [encodeHexBytesLoop_data, show (ByteArray.emptyWithCapacity (b.size * 2)).data.toList = [] from rfl, List.nil_append, List.drop_zero, encodeHex_eq_ofList, String.toByteArray_ofList, List.utf8Encode, List.data_toByteArray, List.toList_toArray]

def encodeHexFast (b : ByteArray) : String :=
  String.fromUTF8 (encodeHexBytesLoop b 0 (ByteArray.emptyWithCapacity (b.size * 2))) (by rw [encodeHexBytes_eq_toByteArray]; exact (encodeHex b).isValidUTF8)

def decodeHexBytesLoop (s : @& String) (i : Nat) (out : ByteArray) : Option ByteArray :=
  if h : i + 1 < s.utf8ByteSize then
    let hi := unhexByteVal (s.getUTF8Byte ⟨i⟩ (show i < s.utf8ByteSize by omega)); let lo := unhexByteVal (s.getUTF8Byte ⟨i + 1⟩ h)
    if hi < 16 && lo < 16 then decodeHexBytesLoop s (i + 2) (out.push ((hi <<< 4) ||| lo)) else none
  else if i == s.utf8ByteSize then some out else none
termination_by s.utf8ByteSize - i
decreasing_by omega

def decodeHexFast (s : String) : Except String ByteArray :=
  let n := s.utf8ByteSize
  if n &&& 1 == 0 then (decodeHexBytesLoop s 0 (ByteArray.emptyWithCapacity (n >>> 1))).elim (.error "invalid hex byte string") .ok else .error "invalid hex byte string"

end Proto
end Qed

end
