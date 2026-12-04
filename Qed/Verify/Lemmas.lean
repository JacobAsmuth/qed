import Qed.Collection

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
abbrev strDiffPrefix (a b : String) : Bool := (a.toList.zip b.toList).any fun ab => ab.1 != ab.2
abbrev strMemLenCheck (lo hi : Nat) (x : String) : Bool := decide (lo ≤ x.length ∧ x.length ≤ hi)
abbrev strNotContainsChar (d : Char) (x : String) : Bool := !x.toList.contains d

/-! `O(n)` structural `List`-backed `cbv` equations for `String`, `Array`, and `ByteArray`
    combinators that otherwise run `Nat.brecOn`, `O(i)` `List.getElem`, `List.concat`, or
    `WellFounded.Nat.fix` in the kernel (`+300 MB` to `+4 GB` at 400 elements). -/
@[cbv_eval] theorem cbv_str_map (f : Char → Char) (s : String) :
    String.map f s = String.ofList (s.toList.map f) :=
  String.toList_injective (by simp only [String.toList_map, String.toList_ofList])
@[cbv_eval] theorem cbv_str_intercalate (sep : String) (ss : List String) :
    sep.intercalate ss = String.ofList (sep.toList.intercalate (ss.map String.toList)) :=
  Qed.Str.str_intercalate_eq sep ss
@[cbv_eval] theorem cbv_str_raw_extract (s : String) (b e : String.Pos.Raw) :
    String.Pos.Raw.extract s b e = if b.byteIdx ≥ e.byteIdx then "" else String.ofList (String.Pos.Raw.extract.go₁ s.toList 0 b e) := rfl
@[cbv_eval] theorem cbv_array_range (n : Nat) :
    Array.range n = Array.mk (List.range n) := Array.ext' Array.toList_range
@[cbv_eval] theorem cbv_array_map {α β : Type u} (f : α → β) (xs : Array α) :
    xs.map f = Array.mk (xs.toList.map f) := Array.ext' Array.toList_map
@[cbv_eval] theorem cbv_array_filter {α : Type u} (p : α → Bool) (xs : Array α) :
    xs.filter p 0 xs.size = Array.mk (xs.toList.filter p) := Array.ext' Array.toList_filter
@[cbv_eval] theorem cbv_array_reverse {α : Type u} (xs : Array α) :
    xs.reverse = Array.mk xs.toList.reverse := Array.ext' Array.toList_reverse
@[cbv_eval] theorem cbv_array_eraseIdx {α : Type u} (xs : Array α) (i : Nat) (h : i < xs.size) :
    xs.eraseIdx i h = Array.mk (xs.toList.eraseIdx i) := Array.ext' Array.toList_eraseIdx
@[cbv_eval] theorem cbv_array_extract {α : Type u} (xs : Array α) (b e : Nat) :
    xs.extract b e = Array.mk ((xs.toList.drop b).take (e - b)) :=
  Array.ext' (by simp only [Array.toList_extract, List.take_drop])
@[cbv_eval] theorem cbv_array_foldl {α β : Type u} (f : β → α → β) (init : β) (xs : Array α) :
    xs.foldl f init 0 xs.size = xs.toList.foldl f init := (Array.foldl_toList f).symm
@[cbv_eval] theorem cbv_array_any {α : Type u} (p : α → Bool) (xs : Array α) :
    xs.any p 0 xs.size = xs.toList.any p := Array.any_toList.symm
@[cbv_eval] theorem cbv_array_all {α : Type u} (p : α → Bool) (xs : Array α) :
    xs.all p 0 xs.size = xs.toList.all p := Array.all_toList.symm
@[cbv_eval] theorem cbv_array_contains {α : Type u} [BEq α] (xs : Array α) (a : α) :
    xs.contains a = xs.toList.any (fun x => a == x) := Array.any_toList.symm
@[cbv_eval] theorem cbv_byteArray_extract (a : ByteArray) (b e : Nat) :
    a.extract b e = ByteArray.mk (Array.mk ((a.data.toList.drop b).take (e - b))) := by
  apply ByteArray.ext; apply Array.ext'
  simp only [ByteArray.data_extract, Array.toList_extract, List.take_drop]

end Qed
