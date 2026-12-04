module
prelude
public import Qed.Prelude
public import Qed.Collection
import Init.Data.String.Lemmas
import Init.Data.List.Sublist
import Init.Data.Nat.ToString
import all Init.Data.Repr
import all Init.Data.String.Compare
import all Init.Data.ByteArray.Lex

@[expose] public section

namespace Qed

class InvTarget (α : Type) (Model : outParam Type) where proj : α → Model
instance {Model : Type} : InvTarget Model Model := ⟨id⟩
instance {Model β : Type} : InvTarget (Model × β) Model := ⟨Prod.fst⟩
@[simp] theorem InvTarget.proj_id {Model : Type} (m : Model) : InvTarget.proj m = m := rfl
@[simp] theorem InvTarget.proj_fst {Model β : Type} (p : Model × β) : InvTarget.proj p = p.1 := rfl

theorem str_append_congr_left (a : String) {x y : String} (h : x = y) : a ++ x = a ++ y := congrArg (a ++ ·) h
theorem str_append_congr_right (b : String) {x y : String} (h : x = y) : x ++ b = y ++ b := congrArg (· ++ b) h
theorem toString_qedVal_eq {α : Type} [ToString α] (x : α) : toString (Qed.Lang.QedVal.val x) = toString x := rfl
theorem str_all_toList_of_all {s : String} {p : Char → Bool} (h : s.all p = true) : s.toList.all p = true := String.all_bool_eq ▸ h
theorem str_all_bool_eq (s : String) (p : Char → Bool) : s.all p = s.toList.all p := String.all_bool_eq
theorem str_toList_append (a b : String) : (a ++ b).toList = a.toList ++ b.toList := String.toList_append
theorem char_le_def {a b : Char} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
theorem char_lt_def {a b : Char} : a < b ↔ a.val < b.val := Iff.rfl
abbrev strDiffPrefix (a b : String) : Bool := (a.toList.zip b.toList).any fun ab => ab.1 != ab.2
abbrev strMemLenCheck (lo hi : Nat) (x : String) : Bool := decide (lo ≤ x.length ∧ x.length ≤ hi)
abbrev strNotContainsChar (d : Char) (x : String) : Bool := !x.toList.contains d

/-! `O(n)` structural `List`-backed `cbv` equations for `String`, `Array`, and `ByteArray`
    combinators that otherwise run `Nat.brecOn`, `O(i)` `List.getElem`, `List.concat`, or
    `WellFounded.Nat.fix` in the kernel (`+300 MB` to `+4 GB` at 400 elements). -/
@[cbv_eval] theorem cbv_str_map (f : Char → Char) (s : String) :
    String.map f s = String.ofList (s.toList.map f) :=
  String.toList_injective (by simp only [String.toList_map, String.toList_ofList])
private theorem intercalateLoop_toList (sep acc : String) : ∀ (ss : List String),
    (Qed.Str.intercalateLoop sep acc ss).toList = acc.toList ++ (ss.flatMap fun s => sep.toList ++ s.toList)
  | [] => by simp [Qed.Str.intercalateLoop]
  | s :: ss => by simp [Qed.Str.intercalateLoop, intercalateLoop_toList, String.toList_append, List.append_assoc]

private theorem list_intercalate_cons (sep x : List Char) : ∀ (xs : List (List Char)),
    List.intercalate sep (x :: xs) = x ++ xs.flatMap (fun s => sep ++ s)
  | [] => by simp [List.intercalate, List.intersperse]
  | y :: ys => by
      have ih := list_intercalate_cons sep y ys
      simp only [List.intercalate, List.intersperse, List.flatten_cons, List.flatMap_cons, List.append_assoc] at ih ⊢
      rw [ih]

@[cbv_eval] theorem cbv_str_intercalate (sep : String) (ss : List String) :
    sep.intercalate ss = Qed.Str.intercalate sep ss := by
  apply String.toList_injective
  cases ss with
  | nil => simp [Qed.Str.intercalate]
  | cons s ss =>
      simp only [String.toList_intercalate, Qed.Str.intercalate, intercalateLoop_toList, List.map_cons,
        list_intercalate_cons, List.flatMap_map]
@[cbv_eval] theorem cbv_str_raw_extract (s : String) (b e : String.Pos.Raw) :
    String.Pos.Raw.extract s b e = if b.byteIdx ≥ e.byteIdx then "" else String.ofList (String.Pos.Raw.extract.go₁ s.toList 0 b e) := rfl
@[cbv_eval] theorem cbv_array_range (n : Nat) :
    Array.range n = Array.mk (List.range n) := Array.ext' Array.toList_range
@[cbv_eval] theorem cbv_array_map {α β : Type u} (f : α → β) (xs : Array α) :
    xs.map f = Array.mk (xs.toList.map f) := Array.ext' Array.toList_map
theorem cbv_array_filter {α : Type u} (p : α → Bool) (xs : Array α) :
    xs.filter p 0 xs.size = Array.mk (xs.toList.filter p) := Array.ext' Array.toList_filter
@[cbv_eval] theorem cbv_array_reverse {α : Type u} (xs : Array α) :
    xs.reverse = Array.mk xs.toList.reverse := Array.ext' Array.toList_reverse
@[cbv_eval] theorem cbv_array_eraseIdx {α : Type u} (xs : Array α) (i : Nat) (h : i < xs.size) :
    xs.eraseIdx i h = Array.mk (xs.toList.eraseIdx i) := Array.ext' Array.toList_eraseIdx
@[cbv_eval] theorem cbv_array_extract {α : Type u} (xs : Array α) (b e : Nat) :
    xs.extract b e = Array.mk ((xs.toList.drop b).take (e - b)) :=
  Array.ext' (by simp only [Array.toList_extract, List.take_drop])
theorem cbv_array_foldl {α β : Type u} (f : β → α → β) (init : β) (xs : Array α) :
    xs.foldl f init 0 xs.size = xs.toList.foldl f init := (Array.foldl_toList f).symm
theorem cbv_array_any {α : Type u} (p : α → Bool) (xs : Array α) :
    xs.any p 0 xs.size = xs.toList.any p := Array.any_toList.symm
theorem cbv_array_all {α : Type u} (p : α → Bool) (xs : Array α) :
    xs.all p 0 xs.size = xs.toList.all p := Array.all_toList.symm
@[cbv_eval] theorem cbv_array_foldl_start_stop {α β : Type u} (f : β → α → β) (init : β) (xs : Array α) (start stop : Nat) :
    xs.foldl f init start stop = ((xs.toList.drop start).take (stop - start)).foldl f init := by
  rw [Array.foldl_eq_foldlM, Array.foldlM_start_stop, ← Array.foldl_eq_foldlM, ← Array.foldl_toList]
  simp only [Array.toList_extract, List.take_drop]
private theorem list_foldl_push_filter {α : Type u} (p : α → Bool) :
    ∀ (l : List α) (acc : Array α), l.foldl (fun acc a => if p a then acc.push a else acc) acc = Array.mk (acc.toList ++ l.filter p)
  | [], acc => by simp
  | a :: as, acc => by
      simp only [List.foldl_cons, List.filter_cons]
      cases h : p a <;> simp [list_foldl_push_filter p as]
@[cbv_eval] theorem cbv_array_filter_start_stop {α : Type u} (p : α → Bool) (xs : Array α) (start stop : Nat) :
    xs.filter p start stop = Array.mk (((xs.toList.drop start).take (stop - start)).filter p) := by
  unfold Array.filter
  rw [cbv_array_foldl_start_stop, list_foldl_push_filter]
  simp
@[cbv_eval] theorem cbv_array_any_start_stop {α : Type u} (p : α → Bool) (xs : Array α) (start stop : Nat) :
    xs.any p start stop = ((xs.toList.drop start).take (stop - start)).any p := by
  apply Bool.eq_iff_iff.mpr
  rw [Array.any_iff_exists, List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hlo, hhi, hp⟩
    refine ⟨xs[i], ?_, hp⟩
    rw [List.mem_iff_getElem]
    refine ⟨i - start, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, Array.length_toList]; omega
    · simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList]
      have heq : start + (i - start) = i := by omega
      simp [heq]
  · rintro ⟨a, ha, hp⟩
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨j, hj, rfl⟩
    simp only [List.length_take, List.length_drop, Array.length_toList] at hj
    refine ⟨start + j, by omega, by omega, by omega, ?_⟩
    simpa [List.getElem_take, List.getElem_drop] using hp
@[cbv_eval] theorem cbv_array_all_start_stop {α : Type u} (p : α → Bool) (xs : Array α) (start stop : Nat) :
    xs.all p start stop = ((xs.toList.drop start).take (stop - start)).all p := by
  rw [Array.all_eq_not_any_not, cbv_array_any_start_stop, List.all_eq_not_any_not]
@[cbv_eval] theorem cbv_array_contains {α : Type u} [BEq α] (xs : Array α) (a : α) :
    xs.contains a = xs.toList.any (fun x => a == x) := Array.any_toList.symm
@[cbv_eval] theorem cbv_byteArray_extract (a : ByteArray) (b e : Nat) :
    a.extract b e = ByteArray.mk (Array.mk ((a.data.toList.drop b).take (e - b))) := by
  apply ByteArray.ext; apply Array.ext'
  simp only [ByteArray.data_extract, Array.toList_extract, List.take_drop]

def cbvDigitChar : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

def cbvNatToDigits : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      let acc' := cbvDigitChar (n % 10) :: acc
      let n' := n / 10
      if n' = 0 then acc' else cbvNatToDigits fuel n' acc'

private theorem cbvDigitChar_eq (d : Nat) (h : d < 10) : cbvDigitChar d = d.digitChar := by
  match d with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl

private theorem cbvNatToDigits_eq (fuel n : Nat) (acc : List Char) :
    cbvNatToDigits fuel n acc = Nat.toDigitsCore 10 fuel n acc := by
  induction fuel generalizing n acc with
  | zero => rfl
  | succ f ih =>
      unfold cbvNatToDigits Nat.toDigitsCore
      rw [cbvDigitChar_eq (n % 10) (Nat.mod_lt n (by decide))]
      by_cases h : n / 10 = 0
      · simp [h]
      · simp [h, ih]

@[cbv_eval] theorem cbv_nat_repr (n : Nat) :
    Nat.repr n = String.ofList (cbvNatToDigits (n + 1) n []) := by
  rw [cbvNatToDigits_eq]; rfl

@[cbv_eval] theorem cbv_string_startsWith (s pat : String) :
    s.startsWith pat = (Qed.Str.toChars pat).isPrefixOf (Qed.Str.toChars s) := by
  rw [Qed.Str.toChars_eq_toList, Qed.Str.toChars_eq_toList]
  cases h : s.startsWith pat
  · cases hp : pat.toList.isPrefixOf s.toList
    · rfl
    · exact absurd (List.isPrefixOf_iff_prefix.mp hp) (String.startsWith_string_eq_false_iff.mp h)
  · exact (List.isPrefixOf_iff_prefix.mpr (String.startsWith_string_iff.mp h)).symm

@[cbv_eval] theorem cbv_string_all_bool (s : String) (p : Char → Bool) :
    s.all p = (Qed.Str.toChars s).all p := by
  rw [String.all_bool_eq, Qed.Str.toChars_eq_toList]

def listUInt8Lt : List UInt8 → List UInt8 → Bool
  | [], [] => false | [], _ :: _ => true | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then listUInt8Lt as bs else decide (a < b)

private theorem listUInt8Lt_iff (xs ys : List UInt8) : listUInt8Lt xs ys = true ↔ List.Lex (· < ·) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact ⟨by simp [listUInt8Lt], fun h => by cases h⟩
    | cons y ys => exact ⟨fun _ => List.Lex.nil, fun _ => rfl⟩
  | cons x xs ih => cases ys with
    | nil => exact ⟨by simp [listUInt8Lt], fun h => by cases h⟩
    | cons y ys =>
        simp only [listUInt8Lt]
        by_cases hxy : x = y
        · subst hxy
          simp only [beq_self_eq_true, ↓reduceIte, ih ys]
          exact ⟨List.Lex.cons, fun h => by cases h with | cons h' => exact h' | rel hlt => exact absurd hlt (Nat.lt_irrefl _)⟩
        · have hb : (x == y) = false := beq_false_of_ne hxy
          rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          exact ⟨List.Lex.rel, fun h => by cases h with | rel hlt => exact hlt | cons _ => exact absurd rfl hxy⟩

private theorem str_lt_iff_listUInt8Lt (a b : String) :
    a < b ↔ listUInt8Lt a.toByteArray.data.toList b.toByteArray.data.toList = true := by
  rw [← String.toByteArray_lt_toByteArray_iff, ← ByteArray.data_lt_data, listUInt8Lt_iff]
  rfl

theorem cbv_string_lt_eq_true (a b : String) (h : listUInt8Lt a.toByteArray.data.toList b.toByteArray.data.toList = true) :
    (a < b) = True :=
  propext ⟨fun _ => trivial, fun _ => (str_lt_iff_listUInt8Lt a b).mpr h⟩

theorem cbv_string_lt_eq_false (a b : String) (h : listUInt8Lt a.toByteArray.data.toList b.toByteArray.data.toList = false) :
    (a < b) = False :=
  propext ⟨(fun hlt => by have ht := (str_lt_iff_listUInt8Lt a b).mp hlt; rw [h] at ht; cases ht), False.elim⟩

theorem cbv_string_le_eq_true (a b : String) (h : listUInt8Lt b.toByteArray.data.toList a.toByteArray.data.toList = false) :
    (a ≤ b) = True :=
  propext ⟨fun _ => trivial, fun _ hlt => by have ht := (str_lt_iff_listUInt8Lt b a).mp hlt; rw [h] at ht; cases ht⟩

theorem cbv_string_le_eq_false (a b : String) (h : listUInt8Lt b.toByteArray.data.toList a.toByteArray.data.toList = true) :
    (a ≤ b) = False :=
  propext ⟨fun hle => hle ((str_lt_iff_listUInt8Lt b a).mpr h), False.elim⟩

end Qed

end
