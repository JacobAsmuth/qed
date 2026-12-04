module
prelude
public import Qed.Prelude
public import Qed.Html
import Init.Data.BitVec.Lemmas
import Init.Data.String.Lemmas
import Init.Data.UInt.Lemmas
import Init.Data.Char.Lemmas

@[expose] public section

namespace Qed

class RouteParam (α : Type) where
  toSeg : α → String
  fromSeg : String → Option α
  round_trip : ∀ a, fromSeg (toSeg a) = some a
attribute [simp] RouteParam.round_trip
instance : RouteParam String := ⟨id, some, fun _ => rfl⟩
instance : RouteParam Nat    := ⟨Nat.repr, Str.parseNat?, Str.parseNat?_repr⟩
instance : RouteParam Int    := ⟨Int.repr, Str.parseInt?, Str.parseInt?_repr⟩
@[simp] theorem RouteParam.toSeg_string (s : String) : RouteParam.toSeg s = s := rfl
@[simp] theorem RouteParam.fromSeg_string (s : String) : (RouteParam.fromSeg s : Option String) = some s := rfl

class Router (α : Type) where
  print : α → List String
  parse : List String → Option α
  round_trip : ∀ a, parse (print a) = some a
class LawfulKey (α : Type) where
  toKey : α → String
  injective : ∀ a₁ a₂ : α, toKey a₁ = toKey a₂ → a₁ = a₂
@[reducible] def LawfulKey.ofRouteParam {α : Type} [RouteParam α] : LawfulKey α :=
  ⟨RouteParam.toSeg, fun a₁ a₂ h => Option.some.inj (by rw [← RouteParam.round_trip a₁, h, RouteParam.round_trip])⟩
instance : LawfulKey String := .ofRouteParam
instance : LawfulKey Nat    := .ofRouteParam
instance : LawfulKey Int    := .ofRouteParam
instance : LawfulKey Bool   := ⟨fun | true => "1" | false => "0", fun a₁ a₂ h => by cases a₁ <;> cases a₂ <;> simp_all⟩

abbrev hexDigit (n : UInt8) : Char := hexDigitUpper n.toNat
@[inline] abbrev isUnreservedNat (n : Nat) : Bool :=
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 45 || n == 95 || n == 46 || n == 126
@[inline] def isUnreserved (b : UInt8) : Bool := isUnreservedNat b.toNat
@[inline] def isPctEncodedChar (c : Char) : Bool := isUnreservedNat c.toNat || c.toNat == 37
@[inline] def isSafePathBodyChar (c : Char) : Bool := isSafeUrlChar c && c.toNat != 92
private theorem isPctEncodedChar_hexDigitUpper_fin : ∀ d : Fin 16, isPctEncodedChar (hexDigitUpper d.val) = true := by decide
theorem isPctEncodedChar_hexDigit (n : UInt8) : isPctEncodedChar (hexDigit n) = true := by
  simpa [hexDigit, hexDigitUpper] using isPctEncodedChar_hexDigitUpper_fin ⟨n.toNat % 16, Nat.mod_lt _ (by omega)⟩
theorem unreserved_toNat {b : UInt8} (h : isUnreserved b = true) :
    b.toNat ≤ 126 ∧ b.toNat ≠ 37 ∧ (Char.ofNat b.toNat).toNat = b.toNat := by
  have hb : b.toNat ≤ 126 ∧ b.toNat ≠ 37 := by
    simp only [isUnreserved, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; omega
  exact ⟨hb.1, hb.2, by simp [Char.ofNat, Nat.isValidChar, show b.toNat < 0xd800 by omega, Char.ofNatAux, Char.toNat]⟩
theorem isPctEncodedChar_unreserved {b : UInt8} (h : isUnreserved b = true) : isPctEncodedChar (Char.ofNat b.toNat) = true := by
  simp only [isPctEncodedChar, (unreserved_toNat h).2.2, show isUnreservedNat b.toNat = true from h, Bool.true_or]

def encodeUTF8Loop (bs : ByteArray) (i : Nat) (acc : String) : String :=
  if h : i < bs.size then
    let b := bs[i]
    encodeUTF8Loop bs (i + 1) <| if isUnreserved b then acc.push (Char.ofNat b.toNat)
      else ((acc.push '%').push (hexDigit (b >>> 4))).push (hexDigit (b &&& 0x0F))
  else acc
termination_by bs.size - i
decreasing_by exact Nat.sub_succ_lt_self bs.size i h
theorem encodeUTF8Loop_pct (bs : ByteArray) (i : Nat) (acc : String) (hacc : acc.toList.all isPctEncodedChar = true) :
    (encodeUTF8Loop bs i acc).toList.all isPctEncodedChar = true := by
  fun_induction encodeUTF8Loop bs i acc with
  | case2 => exact hacc
  | case1 i acc _ b ih =>
      apply ih; by_cases hu : isUnreserved b <;>
        simp [hu, String.toList_push, hacc, isPctEncodedChar_unreserved, show isPctEncodedChar '%' = true from rfl, isPctEncodedChar_hexDigit]
def encodeSeg (s : String) : String := encodeUTF8Loop s.toUTF8 0 ""
theorem encodeSeg_pct (s : String) : (encodeSeg s).toList.all isPctEncodedChar = true := encodeUTF8Loop_pct s.toUTF8 0 "" rfl
theorem encodeSeg_safe (s : String) : (encodeSeg s).toList.all isSafePathBodyChar = true :=
  List.all_eq_true.2 fun c hc => by
    have h := List.all_eq_true.1 (encodeSeg_pct s) c hc
    simp only [isPctEncodedChar, isSafePathBodyChar, isSafeUrlChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h ⊢; omega
@[inline] def unhex (c : Char) : Option UInt8 := (unhexNat? c).map UInt8.ofNat
def decodeBytes : List Char → ByteArray → ByteArray
  | '%' :: h :: l :: rest, acc => match unhex h, unhex l with
      | some hi, some lo => decodeBytes rest (acc.push ((hi <<< 4) ||| lo))
      | _, _             => decodeBytes (h :: l :: rest) (acc.push 37)
  | c :: rest, acc => decodeBytes rest (acc ++ c.toString.toUTF8)
  | [], acc => acc
def decodeSeg (s : String) : String := (String.fromUTF8? (decodeBytes s.toList .empty)).getD s

def urlDecodeComponent (s : String) : String :=
  (String.fromUTF8? (decodeBytes (s.toList.map fun c => if c == '+' then ' ' else c) .empty)).getD s

def splitFirstEq : List Char → List Char → String × String
  | [], acc => (String.ofList acc.reverse, "")
  | c :: cs, acc => if c == '=' then (String.ofList acc.reverse, String.ofList cs) else splitFirstEq cs (c :: acc)

def parseQueryParams (q : String) : List (String × String) :=
  let cs := match q.toList with | '?' :: rest => rest | rest => rest
  if cs.isEmpty then [] else (Str.splitCharAux '&' [] [] cs).filterMap fun pair =>
    if pair.isEmpty then none
    else let (k, v) := splitFirstEq pair.toList []; some (urlDecodeComponent k, urlDecodeComponent v)

def encodeFormBody (pairs : List (String × String)) : String :=
  "&".intercalate (pairs.map fun (k, v) => encodeSeg k ++ "=" ++ encodeSeg v)

def lookupClaim (claims : List (String × String)) (name : String) : Option String :=
  (claims.lookup name).orElse fun _ => if name == "verified" then claims.lookup "email_verified" else none

def joinSlash : List String → String
  | [] => "" | [s] => s | s :: ss => s ++ "/" ++ joinSlash ss
theorem joinSlash_all (p : Char → Bool) (hslash : p '/' = true) :
    ∀ (segs : List String), (∀ s ∈ segs, s.toList.all p = true) → (joinSlash segs).toList.all p = true
  | [], _ => rfl
  | [s], hs => hs s (.head _)
  | s₁ :: s₂ :: rest, hs => by
      simp only [joinSlash, String.toList_append, List.all_append, hs s₁ (.head _),
        show "/".toList = ['/'] from rfl, List.all_cons, List.all_nil, hslash, Bool.and_true,
        joinSlash_all p hslash (s₂ :: rest) fun x hx => hs x (.tail _ hx)]
private theorem dropWhile_slash_safe : ∀ (cs : List Char), cs.all isSafePathBodyChar = true →
    hasSafeUrlPrefix ('/' :: cs.dropWhile (· == '/')) = true ∧ ('/' :: cs.dropWhile (· == '/')).all isSafeUrlChar = true
  | [], _ => ⟨rfl, rfl⟩
  | c :: rest, hcs => by
      simp only [List.all_cons, Bool.and_eq_true] at hcs
      cases hslash : (c == '/') with
      | true => simpa only [List.dropWhile, hslash, ↓reduceIte] using dropWhile_slash_safe rest hcs.2
      | false =>
          rcases Bool.and_eq_true_iff.1 hcs.1 with ⟨hcUrl, hcNot92⟩; simp only [List.dropWhile, hslash]
          refine ⟨?_, by simp only [List.all_cons, Bool.and_eq_true, show isSafeUrlChar '/' = true from rfl, hcUrl, true_and,
            List.all_eq_true.2 fun x hx => (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hcs.2 x hx)).1]⟩
          change (c != '/' && c != '\\') = true
          simp only [Bool.and_eq_true, bne, hslash, Bool.not_false, true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
          exact fun h => by subst h; cases hcNot92
def Router.toURL {α} [Router α] (a : α) : String :=
  String.ofList ('/' :: (Str.toChars (joinSlash ((Router.print a).map encodeSeg))).dropWhile (· == '/'))
@[simp] theorem Router.isSafeUrl_toURL {α : Type} [Router α] (a : α) : isSafeUrl (Router.toURL a) = true := by
  unfold Router.toURL isSafeUrl; rw [Str.toChars_ofList, Str.toChars_eq_toList]
  exact Bool.and_eq_true_iff.2 <| dropWhile_slash_safe _ <| joinSlash_all isSafePathBodyChar rfl _ fun s hs => by
    rcases List.mem_map.1 hs with ⟨raw, _, rfl⟩; exact encodeSeg_safe raw
def Router.toUrl {α : Type} [Router α] (a : α) : Url := ⟨Router.toURL a, Router.isSafeUrl_toURL a⟩
def stripQueryAndHash (path : String) : String := String.ofList ((Str.toChars path).takeWhile fun c => c != '#' && c != '?')
def splitSlash (s : String) : List String := Str.splitChar s '/'
def Router.fromURL {α} [Router α] (path : String) : Option α :=
  Router.parse (((splitSlash (stripQueryAndHash path)).filter (· ≠ "")).map decodeSeg)

class ToHref (α : Type) where toUrl : α → Url
def ToHref.toHref {α : Type} [ToHref α] (v : α) : String := (ToHref.toUrl v).raw
instance : ToHref Url := ⟨id⟩
instance [Router R] : ToHref R := ⟨Router.toUrl⟩
instance {R : Type} [Router R] : CoeTC R Url := ⟨Router.toUrl⟩
@[simp] theorem ToHref.toUrl_url (u : Url) : ToHref.toUrl u = u := rfl
@[simp] theorem ToHref.toHref_url (u : Url) : ToHref.toHref u = u.raw := rfl
@[simp] theorem ToHref.toHref_route {R : Type} [Router R] (r : R) : ToHref.toHref r = Router.toURL r := rfl
@[simp] theorem ToHref.isSafeUrl_toHref {α : Type} [ToHref α] (v : α) : isSafeUrl (ToHref.toHref v) = true := (ToHref.toUrl v).safe

/-- URL or path destination accepted by redirects, `head: canonical`, and auth `returnTo` helpers.
    Accepts `String`, `Qed.Url`, or any typed `router` value via `ToHref`. -/
structure HrefTarget where
  raw : String
deriving Inhabited, DecidableEq, Repr

namespace HrefTarget
def root : HrefTarget := ⟨"/"⟩
instance : Coe String HrefTarget := ⟨HrefTarget.mk⟩
instance {α : Type} [ToHref α] : CoeTC α HrefTarget := ⟨fun a => ⟨ToHref.toHref a⟩⟩
end HrefTarget

private theorem unhex_hexDigit (n : UInt8) (hn : n.toNat < 16) : unhex (hexDigit n) = some n := by
  simp only [unhex, hexDigit, Option.map_eq_some_iff]; exact ⟨n.toNat, unhexNat?_hexDigitUpper hn, UInt8.ofNat_toNat⟩
private theorem bitvec8_nibbles (x : BitVec 8) :
    (((x >>> 4) <<< 4) ||| (x &&& 0x0F#8) = x) ∧ (x >>> 4#8).toNat < 16 ∧ (x &&& 0x0F#8).toNat < 16 := by
  have hlt := x.isLt
  refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_, by change (x >>> 4).toNat < 16; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega, ?_⟩
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
    by_cases h4 : i < 4
    · have h0f : (0x0F#8).getLsbD i = true := by have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by omega); rcases hi4 with rfl | rfl | rfl | rfl <;> rfl
      simp only [decide_eq_true hi, decide_eq_true h4, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or, h0f, Bool.and_true]
    · have h0f : (0x0F#8).getLsbD i = false := by have hi4 : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := (by omega); rcases hi4 with rfl | rfl | rfl | rfl <;> rfl
      simp only [decide_eq_true hi, decide_eq_false h4, Bool.not_false, Bool.and_true, Bool.true_and, show 4 + (i - 4) = i by omega, h0f, Bool.and_false, Bool.or_false]
  · simp only [BitVec.toNat_and, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
private theorem encodeUTF8Loop_toList (bs : ByteArray) (i : Nat) :
    ∀ acc, (encodeUTF8Loop bs i acc).toList = acc.toList ++ (encodeUTF8Loop bs i "").toList := by
  induction hfuel : bs.size - i generalizing i with
  | zero => intro acc; rw [encodeUTF8Loop.eq_1 (acc := acc), encodeUTF8Loop.eq_1 (acc := "")]; simp only [show ¬ i < bs.size by omega, ↓reduceDIte, String.toList_empty, List.append_nil]
  | succ _ ih =>
      intro acc; have h : i < bs.size := by omega
      rw [encodeUTF8Loop.eq_1 (acc := acc), encodeUTF8Loop.eq_1 (acc := ""), dite_eq_left h, dite_eq_left h]
      by_cases hu : isUnreserved bs[i] <;>
        (simp only [hu, Bool.false_eq_true, ↓reduceIte]; conv => rhs; rw [ih (i + 1) (by omega)]
         rw [ih (i + 1) (by omega)]; simp only [String.toList_push, String.toList_empty, List.nil_append, List.append_assoc])
private theorem decodeBytes_unreserved {b : UInt8} (hu : isUnreserved b = true) (rest : List Char) (acc : ByteArray) :
    decodeBytes (Char.ofNat b.toNat :: rest) acc = decodeBytes rest (acc.push b) := by
  have ⟨hle, hne37, htn⟩ := unreserved_toNat hu
  have hne : Char.ofNat b.toNat ≠ '%' := fun h => hne37 (htn ▸ congrArg Char.toNat h)
  have hstep : decodeBytes (Char.ofNat b.toNat :: rest) acc = decodeBytes rest (acc ++ (Char.ofNat b.toNat).toString.toUTF8) := by
    rw [decodeBytes.eq_def]; split
    · next _ _ _ he => exact absurd (List.cons.inj he).1 hne
    · next _ _ _ he => cases List.cons.inj he with | intro h1 h2 => rw [h1, h2]
    · next he => cases he
  have hutf : (Char.ofNat b.toNat).toString.toUTF8 = ByteArray.mk #[b] := by
    apply ByteArray.ext; change (String.ofList [Char.ofNat b.toNat]).toByteArray.data = #[b]
    rw [String.toByteArray_ofList, List.utf8Encode_singleton, String.utf8EncodeChar]
    simp only [show (Char.ofNat b.toNat).val.toNat = b.toNat from htn, show b.toNat ≤ 127 by omega, ↓reduceIte, UInt8.ofNat_toNat]; rfl
  rw [hstep, hutf]; congr 1; exact ByteArray.ext (by simp [ByteArray.push])
private theorem decodeBytes_encodeUTF8Loop (bs : ByteArray) (i : Nat) :
    ∀ (acc : ByteArray), i ≤ bs.size →
      (decodeBytes (encodeUTF8Loop bs i "").toList acc).data.toList = acc.data.toList ++ bs.data.toList.drop i := by
  induction hfuel : bs.size - i generalizing i with
  | zero => intro acc hi; obtain rfl : i = bs.size := (by omega); rw [encodeUTF8Loop.eq_1, dite_eq_right (Nat.lt_irrefl _)]; simp [List.drop_eq_nil_iff, decodeBytes]
  | succ _ ih =>
      intro acc hi; have hlt : i < bs.size := (by omega)
      have hdrop : bs.data.toList.drop i = bs[i] :: bs.data.toList.drop (i + 1) := (List.getElem_cons_drop (by simpa using hlt)).symm
      suffices h : decodeBytes (encodeUTF8Loop bs i "").toList acc = decodeBytes (encodeUTF8Loop bs (i + 1) "").toList (acc.push bs[i]) by
        rw [h, ih (i + 1) (by omega) (acc.push bs[i]) (by omega), hdrop]; simp [ByteArray.push, List.append_assoc]
      rw [encodeUTF8Loop.eq_1 (acc := ""), dite_eq_left hlt, encodeUTF8Loop_toList]
      by_cases hu : isUnreserved bs[i]
      · simp only [hu, ↓reduceIte, String.toList_push, String.toList_empty, List.nil_append, List.singleton_append]; exact decodeBytes_unreserved hu _ _
      · have ⟨hrecBV, hhiLt, hloLt⟩ := bitvec8_nibbles bs[i].toBitVec
        simp only [hu, Bool.false_eq_true, ↓reduceIte, String.toList_push, String.toList_empty, List.nil_append, List.cons_append]
        rw [decodeBytes.eq_def]
        simp only [unhex_hexDigit (bs[i] >>> 4) hhiLt, unhex_hexDigit (bs[i] &&& 0x0F) hloLt]
        exact congrArg (fun x => decodeBytes _ (acc.push x)) (UInt8.eq_of_toBitVec_eq hrecBV)
@[simp] theorem decodeSeg_encodeSeg (s : String) : decodeSeg (encodeSeg s) = s := by
  have hdata := decodeBytes_encodeUTF8Loop s.toUTF8 0 .empty (Nat.zero_le _); simp only [List.drop_zero, ByteArray.empty] at hdata
  have hba : decodeBytes (encodeSeg s).toList .empty = s.toUTF8 := ByteArray.ext (congrArg List.toArray (by simpa [encodeSeg] using hdata))
  rw [decodeSeg, hba, String.toUTF8, String.fromUTF8?, dite_eq_left s.isValidUTF8]; rfl

private theorem isPctEncodedChar_props {c : Char} (h : isPctEncodedChar c = true) : c ≠ '/' ∧ c ≠ '?' ∧ c ≠ '#' := by
  simp only [isPctEncodedChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;> simp at h
private theorem not_slash_of_pct {cs : List Char} (hp : cs.all isPctEncodedChar = true) : '/' ∉ cs := fun hm =>
  (isPctEncodedChar_props (List.all_eq_true.1 hp '/' hm)).1 rfl
private theorem splitSlash_joinSlash : ∀ (segs : List String),
    (∀ s ∈ segs, s ≠ "" ∧ s.toList.all isPctEncodedChar = true) → (Str.splitCharAux '/' [] [] (joinSlash segs).toList).filter (· ≠ "") = segs
  | [], _ => rfl
  | [s], hs => by
      have ⟨hne, hp⟩ := hs s (.head _)
      rw [joinSlash, Str.splitCharAux_not_mem '/' s.toList [] [] (not_slash_of_pct hp)]
      simp [String.ofList_toList, hne]
  | s₁ :: s₂ :: rest, hs => by
      have ⟨hne1, hp1⟩ := hs s₁ (.head _)
      rw [show (joinSlash (s₁ :: s₂ :: rest)).toList = s₁.toList ++ ('/' :: (joinSlash (s₂ :: rest)).toList) by simp [joinSlash, String.toList_append],
        Str.splitCharAux_append_not_mem '/' s₁.toList _ [] [] (not_slash_of_pct hp1),
        Str.splitCharAux_acc '/' _ [] _]
      simp only [List.reverse_nil, List.nil_append, String.ofList_toList, List.reverse_singleton, List.singleton_append,
        List.filter_cons, decide_eq_true hne1, ↓reduceIte]
      exact congrArg (s₁ :: ·) (splitSlash_joinSlash (s₂ :: rest) fun x hx => hs x (.tail _ hx))
theorem Router.fromURL_toURL {α : Type} [Router α] (a : α) (hne : ∀ s ∈ Router.print a, s ≠ "") :
    Router.fromURL (Router.toURL a) = some a := by
  unfold Router.fromURL Router.toURL splitSlash Str.splitChar stripQueryAndHash; simp only [Str.toChars_eq_toList, String.toList_ofList]
  let segs := (Router.print a).map encodeSeg
  have hnonempty : ∀ s ∈ segs, s ≠ "" ∧ s.toList.all isPctEncodedChar = true := fun s hs => by
    rcases List.mem_map.1 hs with ⟨raw, hraw, rfl⟩
    exact ⟨fun h => hne raw hraw (by rw [← decodeSeg_encodeSeg raw, h]; rfl), encodeSeg_pct raw⟩
  have hdrop : (joinSlash segs).toList.dropWhile (· == '/') = (joinSlash segs).toList := by
    cases hxs : segs with | nil => rfl | cons x xs =>
      have ⟨hxne, hxpct⟩ := hnonempty x (by simp [hxs])
      cases hxl : x.toList with
      | nil => exact absurd (by simpa [String.ofList_toList] using congrArg String.ofList hxl) hxne
      | cons c _ =>
          have hc := beq_eq_false_iff_ne.2 (isPctEncodedChar_props (List.all_eq_true.1 hxpct c (by simp [hxl]))).1
          cases xs <;> simp [joinSlash, String.toList_append, hxl, hc]
  have hall : (joinSlash segs).toList.all (fun c => c != '#' && c != '?') = true :=
    joinSlash_all _ rfl _ fun s hs => List.all_eq_true.2 fun c hc => by
      have ⟨_, hq, hh⟩ := isPctEncodedChar_props (List.all_eq_true.1 (hnonempty s hs).2 c hc); simp [bne_iff_ne, hq, hh]
  rw [hdrop, List.takeWhile_cons, ite_eq_left (by decide : ('/' != '#' && '/' != '?') = true),
    list_takeWhile_eq_self _ fun c hc => List.all_eq_true.1 hall c hc,
    show Str.splitCharAux '/' [] [] ('/' :: (joinSlash segs).toList) = "" :: Str.splitCharAux '/' [] [] (joinSlash segs).toList by
      simp only [Str.splitCharAux, beq_self_eq_true, ↓reduceIte]; rw [Str.splitCharAux_acc]; rfl]
  simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, splitSlash_joinSlash _ hnonempty]
  simp [segs, List.map_map, Function.comp_def, decodeSeg_encodeSeg, Router.round_trip]
theorem Router.canonical_reparse {α : Type} [Router α] (segs : List String) (a : α) (_h : Router.parse segs = some a) :
    Router.parse (Router.print a) = some a := Router.round_trip a
end Qed

end
