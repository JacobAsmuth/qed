module
prelude
public import Qed.Prelude
public import Qed.Html
public import Qed.Router.Basic
public import Qed.Json.Lawful
import Init.Data.String.Lemmas
import all Init.Data.Repr

@[expose] public section

namespace Qed

/-! ## JS-Safe Pure String Helpers (`Qed.Str`)

All functions in `Qed.Str` use structural/fuel recursion on `List Char` with no
`String.Slice` patterns or `Std.Iter` loops, so they pass `qedjs --verify-env`
and work identically in browser JS and native Lean. -/

namespace Str

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def dropWhileWs : List Char → List Char
  | [] => []
  | c :: cs => if isWs c then dropWhileWs cs else c :: cs

def trimLeft (s : String) : String := String.ofList (dropWhileWs (toChars s))
def trimRight (s : String) : String := String.ofList (dropWhileWs (toChars s).reverse).reverse
def trim (s : String) : String := String.ofList (dropWhileWs (dropWhileWs (toChars s)).reverse).reverse

def toLower (s : String) : String := String.ofList ((toChars s).map Char.toLower)
def toUpper (s : String) : String := String.ofList ((toChars s).map Char.toUpper)

def startsWith (s pfx : String) : Bool := listStartsWith (toChars s) (toChars pfx)
def endsWith (s sfx : String) : Bool := listStartsWith (toChars s).reverse (toChars sfx).reverse
def contains (haystack needle : String) : Bool :=
  if needle.isEmpty then true else listContains (toChars needle) (toChars haystack)

def containsCI (haystack needle : String) : Bool :=
  contains (toLower haystack) (toLower needle)

/-- Pure SQL `LIKE` pattern matcher (`%` wildcard, `_` single char, `!` escape). -/
def likeMatch (pat str : List Char) : Nat → Bool
  | 0 => false
  | fuel + 1 => match pat, str with
      | [], [] => true
      | '!' :: p :: ps, c :: cs => p == c && likeMatch ps cs fuel
      | '%' :: ps, [] => likeMatch ps [] fuel
      | '%' :: ps, _ :: cs => likeMatch ps str fuel || likeMatch ('%' :: ps) cs fuel
      | '_' :: ps, _ :: cs => likeMatch ps cs fuel
      | p :: ps, c :: cs => p == c && likeMatch ps cs fuel
      | _, _ => false

def like (s pat : String) : Bool :=
  let pcs := toChars pat; let scs := toChars s
  likeMatch pcs scs (pcs.length + scs.length + 2)

def ilike (s pat : String) : Bool :=
  like (toLower s) (toLower pat)

def take (s : String) (n : Nat) : String := String.ofList ((toChars s).take n)
def drop (s : String) (n : Nat) : String := String.ofList ((toChars s).drop n)

def truncate (s : String) (maxLen : Nat) (ellipsis : String := "...") : String :=
  if charLen s ≤ maxLen then s
  else if maxLen ≤ charLen ellipsis then take s maxLen
  else take s (maxLen - charLen ellipsis) ++ ellipsis

def splitAux (sep : List Char) (sepLen : Nat) (cur : List Char) (acc : List String) : Nat → List Char → List String
  | 0, xs => (String.ofList (cur.reverse ++ xs) :: acc).reverse
  | _, [] => (String.ofList cur.reverse :: acc).reverse
  | fuel + 1, xs@(c :: cs) =>
      if listStartsWith xs sep then splitAux sep sepLen [] (String.ofList cur.reverse :: acc) fuel (xs.drop sepLen)
      else splitAux sep sepLen (c :: cur) acc fuel cs

def split (s sep : String) : List String :=
  if sep.isEmpty then [s]
  else match toChars sep with
    | [c] => splitChar s c
    | sepCs => let scs := toChars s; splitAux sepCs sepCs.length [] [] (scs.length + 1) scs

def replace (s old new : String) : String :=
  if old.isEmpty then s else intercalate new (split s old)

private theorem dropWhileWs_length_le : ∀ cs : List Char, (dropWhileWs cs).length ≤ cs.length
  | [] => Nat.le_refl 0
  | c :: cs => by unfold dropWhileWs; split; exact Nat.le_trans (dropWhileWs_length_le cs) (Nat.le_succ _); exact Nat.le_refl _

theorem take_length (s : String) (n : Nat) : (take s n).length = min s.length n := by simp only [take, String.length_ofList, List.length_take, toChars_eq_toList, String.length_toList]; exact Nat.min_comm _ _
theorem take_length_le (s : String) (n : Nat) : (take s n).length ≤ n := by rw [take_length]; exact Nat.min_le_right _ _
theorem drop_length (s : String) (n : Nat) : (drop s n).length = s.length - n := by simp only [drop, String.length_ofList, List.length_drop, toChars_eq_toList, String.length_toList]
theorem trimLeft_length_le (s : String) : (trimLeft s).length ≤ s.length := by simpa only [trimLeft, String.length_ofList, toChars_eq_toList, String.length_toList] using dropWhileWs_length_le s.toList
theorem trimRight_length_le (s : String) : (trimRight s).length ≤ s.length := by simpa only [trimRight, String.length_ofList, List.length_reverse, toChars_eq_toList, String.length_toList] using dropWhileWs_length_le s.toList.reverse
theorem trim_length_le (s : String) : (trim s).length ≤ s.length := by
  have : (dropWhileWs (dropWhileWs s.toList).reverse).reverse.length ≤ s.toList.length := by
    rw [List.length_reverse]; exact Nat.le_trans (dropWhileWs_length_le _) (by rw [List.length_reverse]; exact dropWhileWs_length_le _)
  simpa only [trim, String.length_ofList, toChars_eq_toList, String.length_toList] using this
theorem toLower_length (s : String) : (toLower s).length = s.length := by simp only [toLower, String.length_ofList, List.length_map, toChars_eq_toList, String.length_toList]
theorem toUpper_length (s : String) : (toUpper s).length = s.length := by simp only [toUpper, String.length_ofList, List.length_map, toChars_eq_toList, String.length_toList]
theorem truncate_length (s : String) (maxLen : Nat) (ellipsis : String := "...") :
    (truncate s maxLen ellipsis).length = min s.length maxLen := by
  unfold truncate; simp only [charLen_eq_length]; split; · omega
  · split; · exact take_length s maxLen
    · rw [String.length_append, take_length]; omega

-- Prevent `Meta.whnf`/`isDefEq` from unfolding string helper internals during DB `where` / invariant proofs
-- while keeping kernel `decide +kernel` working.
attribute [irreducible] trimLeft trimRight trim toLower toUpper contains containsCI take drop truncate split replace

end Str

def padZero (w : Nat) (s : String) : String :=
  let len := Str.charLen s
  if len < w then String.ofList (List.replicate (w - len) '0') ++ s else s
def padNat (w n : Nat) : String := padZero w (Nat.repr n)
def pad2 (n : Nat) : String := padNat 2 n
def fmtYmd (y : Int) (m d : Nat) : String :=
  (if y < 0 then "-" ++ padNat 4 y.natAbs else padNat 4 y.toNat) ++ "-" ++ pad2 m ++ "-" ++ pad2 d

def isLeapYear (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0
def daysInMonth (year : Int) : Nat → Nat | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31 | 4 | 6 | 9 | 11 => 30 | 2 => if isLeapYear year then 29 else 28 | _ => 0

structure Date where
  year : Int
  month : Nat
  day : Nat
  ok : 1 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧ day ≤ daysInMonth year month

namespace Date
def mk? (year : Int) (month day : Nat) : Option Date :=
  if h : 1 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧ day ≤ daysInMonth year month then some ⟨year, month, day, h⟩ else none
def parse? (s : String) : Option Date :=
  match Str.splitChar s '-' with
  | [y, m, d] => do mk? ((← Str.parseNat? y) : Int) (← Str.parseNat? m) (← Str.parseNat? d)
  | ["", y, m, d] => do
      let yn ← Str.parseNat? y
      if yn == 0 then none else mk? (-(Int.ofNat yn)) (← Str.parseNat? m) (← Str.parseNat? d)
  | _ => none
protected def toString (d : Date) : String := fmtYmd d.year d.month d.day
instance : ToString Date := ⟨Date.toString⟩
@[reducible] instance : Coe Date (Html msg) := ⟨fun d => .text (toString d)⟩
def before (a b : Date) : Bool := a.year < b.year || (a.year == b.year && (a.month < b.month || (a.month == b.month && a.day < b.day)))

section RoundTripProof
private theorem parseNatAux_repZero : ∀ k xs, Str.parseNatAux 0 (List.replicate k '0' ++ xs) = Str.parseNatAux 0 xs
  | 0, _ => rfl
  | k + 1, xs => by simp only [List.replicate_succ, List.cons_append, Str.parseNatAux]; exact parseNatAux_repZero k xs

private theorem padNat_noDash (w n : Nat) : '-' ∉ (padNat w n).toList := by
  unfold padNat padZero; dsimp only; have hdig : '-' ∉ (Nat.repr n).toList := Str.nat_toString_not_mem (by decide) n
  split
  · rw [String.toList_append, String.toList_ofList, List.mem_append]
    exact fun h => h.elim (fun hr => by cases List.eq_of_mem_replicate hr) hdig
  · exact hdig

private theorem parseNat?_padNat (w n : Nat) : Str.parseNat? (padNat w n) = some n := by
  have hrep (k : Nat) : Str.parseNat? (String.ofList (List.replicate k '0') ++ Nat.repr n) = some n := by
    unfold Str.parseNat? Nat.repr Nat.toDigits; rw [Str.toChars_eq_toList, String.toList_append, String.toList_ofList, String.toList_ofList]
    have hne := Str.toDigitsCore_ne_nil n n []
    cases hEq : List.replicate k '0' ++ Nat.toDigitsCore 10 (n + 1) n [] with
    | nil => exact absurd (List.append_eq_nil_iff.1 hEq).2 hne
    | cons _ _ => dsimp only; rw [← hEq, parseNatAux_repZero, Str.parseNatAux_toDigitsCore n n [] (Nat.le_refl n)]; rfl
  unfold padNat padZero; dsimp only; split
  · exact hrep _
  · exact Str.parseNat?_repr n

private theorem splitChar_sep (s : String) (a : String) (ha : '-' ∉ a.toList) :
    Str.splitChar (a ++ "-" ++ s) '-' = a :: Str.splitChar s '-' := by
  unfold Str.splitChar; rw [Str.toChars_eq_toList, Str.toChars_eq_toList]
  rw [show (a ++ "-" ++ s).toList = a.toList ++ '-' :: s.toList by simp [String.toList_append, List.append_assoc],
      Str.splitCharAux_append_not_mem '-' a.toList s.toList [] [] ha, Str.splitCharAux_acc,
      List.reverse_nil, List.nil_append, String.ofList_toList]
  rfl

private theorem splitChar_single (a : String) (ha : '-' ∉ a.toList) : Str.splitChar a '-' = [a] := by
  unfold Str.splitChar; rw [Str.toChars_eq_toList, Str.splitCharAux_not_mem '-' a.toList [] [] ha, List.reverse_nil, List.nil_append, String.ofList_toList]; rfl

private theorem splitChar_ymd (a b c : String) (ha : '-' ∉ a.toList) (hb : '-' ∉ b.toList) (hc : '-' ∉ c.toList) :
    Str.splitChar (a ++ "-" ++ b ++ "-" ++ c) '-' = [a, b, c] := by
  rw [show a ++ "-" ++ b ++ "-" ++ c = a ++ "-" ++ (b ++ "-" ++ c) by simp only [String.append_assoc],
      splitChar_sep _ a ha, splitChar_sep _ b hb, splitChar_single c hc]

theorem parse?_toString (d : Date) : Date.parse? (Date.toString d) = some d := by
  cases d with | mk yr mo dy hok =>
  unfold Date.toString fmtYmd pad2 Date.parse?
  have hmo := padNat_noDash 2 mo; have hdy := padNat_noDash 2 dy
  cases yr with
  | ofNat n =>
      have hnn : ¬(Int.ofNat n < 0) := Int.not_lt.2 (Int.natCast_nonneg n)
      simp only [hnn, ↓reduceIte]
      rw [splitChar_ymd _ _ _ (padNat_noDash 4 (Int.ofNat n).toNat) hmo hdy]
      have htn : (Int.ofNat n).toNat = n := rfl
      simp only [htn, parseNat?_padNat, Bind.bind, Option.bind, Date.mk?]
      exact dite_eq_left hok
  | negSucc k =>
      have hneg : Int.negSucc k < 0 := Int.negSucc_lt_zero k
      simp only [hneg, ↓reduceIte]
      have hpre : "-" ++ padNat 4 (Int.negSucc k).natAbs ++ "-" ++ padNat 2 mo ++ "-" ++ padNat 2 dy =
          "" ++ "-" ++ (padNat 4 (Int.negSucc k).natAbs ++ "-" ++ padNat 2 mo ++ "-" ++ padNat 2 dy) := by
        simp only [String.empty_append, String.append_assoc]
      rw [hpre, splitChar_sep _ "" (by simp), splitChar_ymd _ _ _ (padNat_noDash 4 _) hmo hdy]
      have hna : (Int.negSucc k).natAbs = k + 1 := rfl
      have hnegEq : -(Int.ofNat (k + 1)) = Int.negSucc k := rfl
      simp only [hna, parseNat?_padNat, Bind.bind, Option.bind, Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, hnegEq, Date.mk?]
      exact dite_eq_left hok
end RoundTripProof
end Date

instance : RouteParam Date := ⟨Date.toString, Date.parse?, Date.parse?_toString⟩
instance : LawfulKey Date := .ofRouteParam

instance : Inhabited Date := ⟨⟨1970, 1, 1, by decide⟩⟩
instance : BEq Date := ⟨fun a b => a.year == b.year && a.month == b.month && a.day == b.day⟩
instance : LawfulBEq Date where
  eq_of_beq {a b} h := by cases a; cases b; simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  rfl := by simp [BEq.beq]
instance : DecidableEq Date := fun a b => decidable_of_iff ((a == b) = true) beq_iff_eq
instance : Repr Date := ⟨fun d _ => repr (Date.toString d)⟩
instance : LT Date := ⟨fun a b => a.before b = true⟩
instance : LE Date := ⟨fun a b => b.before a = false⟩
instance (a b : Date) : Decidable (a < b) := inferInstanceAs (Decidable (a.before b = true))
instance (a b : Date) : Decidable (a ≤ b) := inferInstanceAs (Decidable (b.before a = false))
instance : ToJson Date := ⟨fun d => .str d.toString⟩
instance : FromJson Date := ⟨fun j => j.str?.elim (.error "expected a date string") fun s => (Date.parse? s).elim (.error "expected a date (YYYY-MM-DD)") .ok⟩
instance : LawfulJson Date where
  fromJson_toJson d := by simp [toJson, fromJson, Json.str?, Date.parse?_toString]
instance : NonNullJson Date := ⟨nofun⟩

/-! ## JS-Safe Pure UTC Time Formatting (`Qed.Time`) -/

namespace Time

structure UtcParts where
  year   : Int
  month  : Nat
  day    : Nat
  hour   : Nat
  minute : Nat
  second : Nat
deriving Repr, BEq, DecidableEq

/-- Convert Unix epoch seconds to UTC calendar components (Howard Hinnant's civil-from-days). -/
def fromUnixSec (sec : Nat) : UtcParts :=
  let days : Int := Int.ofNat (sec / 86400)
  let rem := sec % 86400
  let hour := rem / 3600
  let minute := (rem % 3600) / 60
  let second := rem % 60
  let z := days + 719468
  let era := if z ≥ 0 then z / 146097 else (z - 146096) / 146097
  let doe := (z - era * 146097).toNat
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := Int.ofNat yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let yr := if m ≤ 2 then y + 1 else y
  { year := yr, month := m, day := d, hour, minute, second }

def formatDateUtc (sec : Nat) : String :=
  let p := fromUnixSec sec; fmtYmd p.year p.month p.day

def formatIsoUtc (sec : Nat) : String :=
  let p := fromUnixSec sec; s!"{fmtYmd p.year p.month p.day}T{pad2 p.hour}:{pad2 p.minute}:{pad2 p.second}Z"

def formatUtc (sec : Nat) : String :=
  let p := fromUnixSec sec; s!"{fmtYmd p.year p.month p.day} {pad2 p.hour}:{pad2 p.minute} UTC"

def formatDuration (sec : Nat) : String :=
  if sec < 60 then s!"{sec}s"
  else if sec < 3600 then
    let m := sec / 60; let r := sec % 60
    if r == 0 then s!"{m}m" else s!"{m}m {r}s"
  else
    let h := sec / 3600; let m := (sec % 3600) / 60
    if m == 0 then s!"{h}h" else s!"{h}h {m}m"

def formatRelative (nowSec thenSec : Nat) : String :=
  if thenSec ≥ nowSec then "just now"
  else
    let diff := nowSec - thenSec
    if diff < 60 then "just now"
    else if diff < 3600 then s!"{diff / 60}m ago"
    else if diff < 86400 then s!"{diff / 3600}h ago"
    else if diff < 86400 * 30 then s!"{diff / 86400}d ago"
    else formatDateUtc thenSec

end Time

/-! ## Pure PostgreSQL-Native Types (`Timestamp`, `Uuid`, `Vector`) & Query Helpers -/

def Str.parseFloat? (s : String) : Option Float :=
  let t := Str.trim s
  if t.isEmpty then none
  else match Json.parse t with
    | .ok (.num n) =>
        let mag := Float.ofScientific n.mantissa.natAbs (n.exponent < 0) n.exponent.natAbs
        some (if n.mantissa < 0 then -mag else mag)
    | _ => none

def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := Int.ediv y' 400
  let yoe := (y' - era * 400).toNat
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + Int.ofNat doe - 719468

def civilFromDays (days : Int) : Int × Nat × Nat :=
  let z := days + 719468
  let era := Int.ediv z 146097
  let doe := (z - era * 146097).toNat
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := Int.ofNat yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let yr := if m ≤ 2 then y + 1 else y
  (yr, m, d)

def Date.weekday (d : Date) : Nat :=
  (Int.emod (daysFromCivil d.year d.month d.day + 4) 7).toNat

theorem Date.weekday_lt_seven (d : Date) : d.weekday < 7 := by
  unfold Date.weekday
  have h0 : 0 ≤ Int.emod (daysFromCivil d.year d.month d.day + 4) 7 := Int.emod_nonneg _ (by decide)
  have h7 : Int.emod (daysFromCivil d.year d.month d.day + 4) 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  omega

/-- Non-negative time duration with millisecond precision (`500ms`, `30s`, `5m`, `2h`, `7d`). -/
structure Duration where
  ms : Nat
deriving Inhabited, DecidableEq, BEq, Repr

namespace Duration
@[inline] def ofMs  (n : Nat) : Duration := ⟨n⟩
@[inline] def ofSec (n : Nat) : Duration := ⟨n * 1000⟩
@[inline] def ofMin (n : Nat) : Duration := ⟨n * 60000⟩
@[inline] def ofHr  (n : Nat) : Duration := ⟨n * 3600000⟩
@[inline] def ofDay (n : Nat) : Duration := ⟨n * 86400000⟩
@[inline] def sec   (d : Duration) : Nat := d.ms / 1000
@[inline] def min   (d : Duration) : Nat := d.ms / 60000
@[inline] def hr    (d : Duration) : Nat := d.ms / 3600000
@[inline] def day   (d : Duration) : Nat := d.ms / 86400000

def toString (d : Duration) : String :=
  if d.ms == 0 then "0ms"
  else if d.ms % 86400000 == 0 then s!"{d.ms / 86400000}d"
  else if d.ms % 3600000 == 0  then s!"{d.ms / 3600000}h"
  else if d.ms % 60000 == 0    then s!"{d.ms / 60000}m"
  else if d.ms % 1000 == 0     then s!"{d.ms / 1000}s"
  else s!"{d.ms}ms"

instance : ToString Duration := ⟨Duration.toString⟩
instance : Ord Duration := ⟨fun a b => compare a.ms b.ms⟩
instance : LT Duration := ⟨fun a b => a.ms < b.ms⟩
instance : LE Duration := ⟨fun a b => a.ms ≤ b.ms⟩
instance (a b : Duration) : Decidable (a < b) := inferInstanceAs (Decidable (a.ms < b.ms))
instance (a b : Duration) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.ms ≤ b.ms))
instance : Add Duration := ⟨fun a b => ⟨a.ms + b.ms⟩⟩
instance : Sub Duration := ⟨fun a b => ⟨a.ms - b.ms⟩⟩
instance : HMul Nat Duration Duration := ⟨fun k d => ⟨k * d.ms⟩⟩
instance : HMul Duration Nat Duration := ⟨fun d k => ⟨d.ms * k⟩⟩
instance : HDiv Duration Nat Duration := ⟨fun d k => ⟨d.ms / k⟩⟩
instance : OfNat Duration 0 := ⟨⟨0⟩⟩
instance : ToJson Duration := .ofEquiv Duration.ms
instance : FromJson Duration := .ofRetract (fun (n : Nat) => Except.ok ⟨n⟩)
instance : LawfulJson Duration := .ofRetract Duration.ms (fun n => .ok ⟨n⟩) (fun ⟨_⟩ => rfl)
instance : NonNullJson Duration := ⟨fun d => NonNullJson.toJson_ne_null d.ms⟩

@[ext] theorem ext {a b : Duration} (h : a.ms = b.ms) : a = b := by cases a; cases b; cases h; rfl
@[simp] theorem ofMs_ms (n : Nat) : (ofMs n).ms = n := rfl
@[simp] theorem ofSec_ms (n : Nat) : (ofSec n).ms = n * 1000 := rfl
@[simp] theorem ofMin_ms (n : Nat) : (ofMin n).ms = n * 60000 := rfl
@[simp] theorem ofHr_ms (n : Nat) : (ofHr n).ms = n * 3600000 := rfl
@[simp] theorem ofDay_ms (n : Nat) : (ofDay n).ms = n * 86400000 := rfl
@[simp] theorem add_def (a b : Duration) : a + b = ⟨a.ms + b.ms⟩ := rfl
@[simp] theorem sub_def (a b : Duration) : a - b = ⟨a.ms - b.ms⟩ := rfl
@[simp] theorem mul_left_def (k : Nat) (d : Duration) : k * d = ⟨k * d.ms⟩ := rfl
@[simp] theorem mul_right_def (d : Duration) (k : Nat) : d * k = ⟨d.ms * k⟩ := rfl
@[simp] theorem div_def (d : Duration) (k : Nat) : d / k = ⟨d.ms / k⟩ := rfl
@[simp] theorem le_iff (a b : Duration) : a ≤ b ↔ a.ms ≤ b.ms := Iff.rfl
@[simp] theorem lt_iff (a b : Duration) : a < b ↔ a.ms < b.ms := Iff.rfl
@[simp] theorem sec_ofSec (n : Nat) : (ofSec n).sec = n := Nat.mul_div_cancel n (by decide)
end Duration

/-- UTC timestamp with microsecond precision (maps to PostgreSQL `TIMESTAMPTZ`). -/
structure Timestamp where
  epochMicros : Int
deriving Inhabited, DecidableEq, BEq, Repr

namespace Timestamp
def fromEpochSeconds (secs : Int) : Timestamp := ⟨secs * 1000000⟩
def fromEpochMillis (ms : Int) : Timestamp := ⟨ms * 1000⟩
def fromEpochMicros (us : Int) : Timestamp := ⟨us⟩
def toEpochSeconds (t : Timestamp) : Int := Int.ediv t.epochMicros 1000000
def toEpochMillis (t : Timestamp) : Int := Int.ediv t.epochMicros 1000
def addSeconds (t : Timestamp) (secs : Int) : Timestamp := ⟨t.epochMicros + secs * 1000000⟩
def addMillis (t : Timestamp) (ms : Int) : Timestamp := ⟨t.epochMicros + ms * 1000⟩
def add (t : Timestamp) (d : Duration) : Timestamp := ⟨t.epochMicros + Int.ofNat (d.ms * 1000)⟩
def sub (t : Timestamp) (d : Duration) : Timestamp := ⟨t.epochMicros - Int.ofNat (d.ms * 1000)⟩
def diffSeconds (a b : Timestamp) : Int := Int.tdiv (a.epochMicros - b.epochMicros) 1000000

def toIsoString (t : Timestamp) : String :=
  let totalSec := Int.ediv t.epochMicros 1000000
  let micros := (Int.emod t.epochMicros 1000000).toNat
  let days := Int.ediv totalSec 86400
  let rem := (Int.emod totalSec 86400).toNat
  let (yr, mo, dy) := civilFromDays days
  let hh := rem / 3600; let mm := (rem % 3600) / 60; let ss := rem % 60
  let frac := if micros == 0 then "" else "." ++ padNat 6 micros
  s!"{fmtYmd yr mo dy}T{pad2 hh}:{pad2 mm}:{pad2 ss}{frac}Z"

def parseTzOffsetSec? (s : String) : Option Int :=
  match Str.toChars s with
  | ['Z'] | ['z'] | [] => some 0
  | sgn :: rest =>
      if sgn != '+' && sgn != '-' then none
      else
        let mult : Int := if sgn == '+' then 1 else -1
        let tail := String.ofList rest
        match Str.splitChar tail ':' with
        | [hs] =>
            let hlen := Str.charLen hs
            if hlen == 2 then (Str.parseNat? hs).map fun h => mult * Int.ofNat (h * 3600)
            else if hlen == 4 then do
              let h ← Str.parseNat? (Str.take hs 2); let m ← Str.parseNat? (Str.drop hs 2)
              some (mult * Int.ofNat (h * 3600 + m * 60))
            else none
        | [hs, ms] => do
            let h ← Str.parseNat? hs; let m ← Str.parseNat? ms
            some (mult * Int.ofNat (h * 3600 + m * 60))
        | [hs, ms, ss] => do
            let h ← Str.parseNat? hs; let m ← Str.parseNat? ms; let sec ← Str.parseNat? ss
            some (mult * Int.ofNat (h * 3600 + m * 60 + sec))
        | _ => none

def parseFracMicros? (s : String) : Option Nat :=
  if s.isEmpty then some 0
  else
    let len := Str.charLen s
    let six := if len >= 6 then Str.take s 6 else s ++ String.ofList (List.replicate (6 - len) '0')
    Str.parseNat? six

def splitTimeAndTz (s : String) : String × String :=
  let rec go : List Char → List Char → String × String
    | [], acc => (String.ofList acc.reverse, "")
    | c :: rest, acc =>
        if c == 'Z' || c == 'z' || c == '+' || c == '-' then
          (String.ofList acc.reverse, String.ofList (c :: rest))
        else go rest (c :: acc)
  go (Str.toChars s) []

def fromDateTime (d : Date) (hour minute : Nat) (tzOffsetMin : Int := 0) : Timestamp :=
  let hh := min hour 23; let mm := min minute 59
  let secs := daysFromCivil d.year d.month d.day * 86400 + Int.ofNat (hh * 3600 + mm * 60) - tzOffsetMin * 60
  ⟨secs * 1000000⟩

def toDateTimeParts (t : Timestamp) (tzOffsetMin : Int := 0) : Date × Nat × Nat :=
  let totalSec := Int.ediv t.epochMicros 1000000 + tzOffsetMin * 60
  let days := Int.ediv totalSec 86400
  let rem := (Int.emod totalSec 86400).toNat
  let c := civilFromDays days
  ((Date.mk? c.1 c.2.1 c.2.2).getD default, rem / 3600, (rem % 3600) / 60)

def toLocalInput (t : Timestamp) (tzOffsetMin : Int := 0) : String :=
  let (d, hh, mm) := t.toDateTimeParts tzOffsetMin
  s!"{d}T{pad2 hh}:{pad2 mm}"

theorem toDateTimeParts_bounds (t : Timestamp) (tzOffsetMin : Int := 0) :
    (t.toDateTimeParts tzOffsetMin).2.1 < 24 ∧ (t.toDateTimeParts tzOffsetMin).2.2 < 60 := by
  dsimp only [toDateTimeParts]
  have h0 : 0 ≤ Int.emod (Int.ediv t.epochMicros 1000000 + tzOffsetMin * 60) 86400 := Int.emod_nonneg _ (by decide)
  have h1 : Int.emod (Int.ediv t.epochMicros 1000000 + tzOffsetMin * 60) 86400 < 86400 := Int.emod_lt_of_pos _ (by decide)
  omega

/-- Parse ISO-8601 (`2026-11-28T12:34:56.789Z`), HTML5 `datetime-local` (`2026-11-28T12:34`),
    or PostgreSQL `TIMESTAMPTZ` (`2026-11-28 12:34:56.789+00`) strings. -/
def parse? (raw : String) : Option Timestamp := do
  let t := Str.trim raw
  let (datePart, timeTzPart) ←
    match Str.splitChar t 'T' with
    | [d, r] => some (d, r)
    | _ => match Str.splitChar t 't' with
      | [d, r] => some (d, r)
      | _ => match Str.splitChar t ' ' with
        | [d, r] => some (d, r)
        | _ => none
  let d ← Date.parse? datePart
  let (timeFrac, tzStr) := splitTimeAndTz timeTzPart
  let (hmsPart, fracStr) := match Str.splitChar timeFrac '.' with
    | [a] => (a, "")
    | [a, b] => (a, b)
    | _ => ("", "")
  let (hh, mm, sc) ← match Str.splitChar hmsPart ':' with
    | [hs, ms] => do
        let hh ← Str.parseNat? hs; let mm ← Str.parseNat? ms
        some (hh, mm, 0)
    | [hs, ms, ss] => do
        let hh ← Str.parseNat? hs; let mm ← Str.parseNat? ms; let sc ← Str.parseNat? ss
        some (hh, mm, sc)
    | _ => none
  guard (hh < 24 && mm < 60 && sc < 60)
  let us ← parseFracMicros? fracStr
  let tzOff ← parseTzOffsetSec? tzStr
  let days := daysFromCivil d.year d.month d.day
  let secs := days * 86400 + Int.ofNat (hh * 3600 + mm * 60 + sc) - tzOff
  some ⟨secs * 1000000 + Int.ofNat us⟩

instance : ToString Timestamp := ⟨Timestamp.toIsoString⟩
instance : Ord Timestamp := ⟨fun a b => compare a.epochMicros b.epochMicros⟩
instance : LT Timestamp := ⟨fun a b => a.epochMicros < b.epochMicros⟩
instance : LE Timestamp := ⟨fun a b => a.epochMicros ≤ b.epochMicros⟩
instance (a b : Timestamp) : Decidable (a < b) := inferInstanceAs (Decidable (a.epochMicros < b.epochMicros))
instance (a b : Timestamp) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.epochMicros ≤ b.epochMicros))
instance : ToJson Timestamp := ⟨fun t => .str t.toIsoString⟩
instance : FromJson Timestamp := ⟨fun
  | .str s => (Timestamp.parse? s).elim (.error s!"invalid Timestamp '{s}'") .ok
  | .num n => n.toInt?.elim (.error "expected integer microseconds for Timestamp") fun i => .ok ⟨i⟩
  | _ => .error "expected ISO-8601 timestamp string"⟩
instance : NonNullJson Timestamp := ⟨nofun⟩
end Timestamp

/-- Canonical lowercase RFC 4122 / 9562 UUID (`xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx`, PostgreSQL `UUID`). -/
def isLowerHexChar (c : Char) : Bool :=
  let n := c.toNat; (48 ≤ n && n ≤ 57) || (97 ≤ n && n ≤ 102)

def isValidUuid (s : String) : Bool :=
  let cs := Str.toChars s
  cs.length == 36 &&
  (cs.zipIdx.all fun (c, i) =>
    if i == 8 || i == 13 || i == 18 || i == 23 then c == '-' else isLowerHexChar c)

structure Uuid where
  raw   : String
  valid : isValidUuid raw = true
deriving DecidableEq

namespace Uuid
def nil : Uuid := ⟨"00000000-0000-0000-0000-000000000000", by decide⟩

def parse? (s : String) : Option Uuid :=
  let norm := Str.toLower (Str.trim s)
  if h : isValidUuid norm = true then some ⟨norm, h⟩ else none

def byteHex2 (b : UInt8) : List Char :=
  [hexDigitLower (b.toNat / 16), hexDigitLower (b.toNat % 16)]

def formatUuidBytes (bs : List UInt8) : String :=
  let rec go : Nat → List UInt8 → List Char
    | _, [] => []
    | i, b :: rest =>
        let dash := if i == 4 || i == 6 || i == 8 || i == 10 then ['-'] else []
        dash ++ byteHex2 b ++ go (i + 1) rest
  String.ofList (go 0 (bs.take 16))

def fromRaw16 (bs : ByteArray) : Uuid :=
  let padded := (List.range 16).map fun i => if h : i < bs.size then bs[i]'h else 0
  let s := formatUuidBytes padded
  if h : isValidUuid s = true then ⟨s, h⟩ else nil

/-- Pure RFC 4122 UUIDv4 constructor from 16 random bytes. -/
def fromBytesV4 (bs : ByteArray) : Uuid :=
  let getB (i : Nat) : UInt8 := if h : i < bs.size then bs[i]'h else 0
  let bytes := (List.range 16).map fun i =>
    let b := getB i
    if i == 6 then (b &&& 0x0F) ||| 0x40
    else if i == 8 then (b &&& 0x3F) ||| 0x80
    else b
  let s := formatUuidBytes bytes
  if h : isValidUuid s = true then ⟨s, h⟩ else nil

/-- Pure RFC 9562 UUIDv7 constructor from 48-bit Unix epoch milliseconds and 10 random bytes. -/
def fromTimeAndBytesV7 (nowMs : UInt64) (bs : ByteArray) : Uuid :=
  let ms := nowMs.toNat
  let getR (i : Nat) : UInt8 := if h : i < bs.size then bs[i]'h else 0
  let b0 := UInt8.ofNat ((ms / 1099511627776) % 256)
  let b1 := UInt8.ofNat ((ms / 4294967296) % 256)
  let b2 := UInt8.ofNat ((ms / 16777216) % 256)
  let b3 := UInt8.ofNat ((ms / 65536) % 256)
  let b4 := UInt8.ofNat ((ms / 256) % 256)
  let b5 := UInt8.ofNat (ms % 256)
  let b6 := (getR 0 &&& 0x0F) ||| 0x70
  let b7 := getR 1
  let b8 := (getR 2 &&& 0x3F) ||| 0x80
  let bytes := [b0, b1, b2, b3, b4, b5, b6, b7, b8, getR 3, getR 4, getR 5, getR 6, getR 7, getR 8, getR 9]
  let s := formatUuidBytes bytes
  if h : isValidUuid s = true then ⟨s, h⟩ else nil

private theorem list_map_eq_self {α : Type} (f : α → α) : ∀ (xs : List α), (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by rw [List.map_cons, h x (List.mem_cons_self ..), list_map_eq_self f xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem uuid_char_ok {s : String} (h : isValidUuid s = true) (c : Char) (hc : c ∈ s.toList) :
    c = '-' ∨ isLowerHexChar c = true := by
  unfold isValidUuid at h
  simp only [Str.toChars_eq_toList, Bool.and_eq_true, List.all_eq_true] at h
  have ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  have hmem : (c, i) ∈ s.toList.zipIdx := by
    have := List.getElem_mem (l := s.toList.zipIdx) (n := i) (by simp [hi])
    simpa [hci] using this
  have hok := h.2 (c, i) hmem
  dsimp only at hok
  split at hok
  · exact Or.inl (by simpa using hok)
  · exact Or.inr hok

private theorem trim_isValidUuid {s : String} (h : isValidUuid s = true) : Str.trim s = s := by
  have hnoWs : ∀ c ∈ s.toList, Str.isWs c = false := by
    intro c hc
    rcases uuid_char_ok h c hc with rfl | hhex
    · rfl
    · unfold Str.isWs
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (intro heq; subst heq; exact absurd hhex (by decide))
  have hdrop : ∀ l : List Char, (∀ c ∈ l, Str.isWs c = false) → Str.dropWhileWs l = l
    | [], _ => rfl
    | c :: cs, hall => by unfold Str.dropWhileWs; simp [hall c (List.mem_cons_self ..)]
  unfold Str.trim
  rw [Str.toChars_eq_toList, hdrop s.toList hnoWs, hdrop s.toList.reverse (fun c hc => hnoWs c (List.mem_reverse.1 hc)), List.reverse_reverse, String.ofList_toList]

private theorem toLower_isValidUuid {s : String} (h : isValidUuid s = true) : Str.toLower s = s := by
  have hfix : ∀ c ∈ s.toList, c.toLower = c := by
    intro c hc
    rcases uuid_char_ok h c hc with rfl | hhex
    · rfl
    · unfold isLowerHexChar at hhex
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hhex
      cases c with | mk val valid =>
        have hnotU : ¬ (val ≥ 65 ∧ val ≤ 90) := by
          simp only [Char.toNat] at hhex
          intro ⟨ha, hb⟩
          have ha' : 65 ≤ val.toNat := ha; have hb' : val.toNat ≤ 90 := hb
          omega
        unfold Char.toLower; simp [hnotU]
  unfold Str.toLower
  rw [Str.toChars_eq_toList, list_map_eq_self Char.toLower s.toList hfix, String.ofList_toList]

theorem parse?_raw (u : Uuid) : Uuid.parse? u.raw = some u := by
  unfold Uuid.parse?
  rw [trim_isValidUuid u.valid, toLower_isValidUuid u.valid]
  simp [u.valid]

instance : Inhabited Uuid := ⟨nil⟩
instance : Repr Uuid := ⟨fun u _ => repr u.raw⟩
instance : ToString Uuid := ⟨(·.raw)⟩
instance : Ord Uuid := ⟨fun a b => compare a.raw b.raw⟩
instance : LT Uuid := ⟨fun a b => a.raw < b.raw⟩
instance : LE Uuid := ⟨fun a b => a.raw ≤ b.raw⟩
instance (a b : Uuid) : Decidable (a < b) := inferInstanceAs (Decidable (a.raw < b.raw))
instance (a b : Uuid) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.raw ≤ b.raw))
instance : RouteParam Uuid := ⟨(·.raw), Uuid.parse?, Uuid.parse?_raw⟩
instance : LawfulKey Uuid := .ofRouteParam
def parseUuidJson (s : String) : Except String Uuid :=
  (Uuid.parse? s).elim (.error s!"invalid UUID '{s}'") .ok
theorem parseUuidJson_raw (u : Uuid) : parseUuidJson u.raw = .ok u := by
  simp [parseUuidJson, Uuid.parse?_raw]
instance : ToJson Uuid := .ofEquiv Uuid.raw
instance : FromJson Uuid := .ofRetract parseUuidJson
instance : LawfulJson Uuid := .ofRetract Uuid.raw parseUuidJson parseUuidJson_raw
instance : NonNullJson Uuid := ⟨nofun⟩
end Uuid

/-- Fixed-dimension float vector (`Vector(N)`, maps to PostgreSQL `pgvector` `VECTOR(N)`). -/
structure Vector (n : Nat) where
  data : Array Float
  hlen : data.size = n

namespace Vector
def zeros (n : Nat) : Vector n := ⟨Array.replicate n 0.0, by simp⟩
def ofArray? {n : Nat} (xs : Array Float) : Option (Vector n) :=
  if h : xs.size = n then some ⟨xs, h⟩ else none

def ofList? {n : Nat} (xs : List Float) : Option (Vector n) := ofArray? xs.toArray

protected def toString {n : Nat} (v : Vector n) : String :=
  "[" ++ Str.intercalate "," (v.data.toList.map toString) ++ "]"

def parse? {n : Nat} (raw : String) : Option (Vector n) :=
  let t := Str.trim raw
  if !(t.startsWith "[" && t.endsWith "]") then none
  else
    let inner := Str.trim (Str.drop (Str.take t (Str.charLen t - 1)) 1)
    let parts := if inner.isEmpty then [] else Str.splitChar inner ','
    match parts.mapM Str.parseFloat? with
    | some fs => ofArray? fs.toArray
    | none => none

def dotAux {n : Nat} (a b : Vector n) (i : Nat) (acc : Float) : Float :=
  if h : i < n then
    dotAux a b (i + 1) (acc + a.data[i]'(a.hlen.symm ▸ h) * b.data[i]'(b.hlen.symm ▸ h))
  else acc
termination_by n - i

def sqDiffAux {n : Nat} (a b : Vector n) (i : Nat) (acc : Float) : Float :=
  if h : i < n then
    let d := a.data[i]'(a.hlen.symm ▸ h) - b.data[i]'(b.hlen.symm ▸ h)
    sqDiffAux a b (i + 1) (acc + d * d)
  else acc
termination_by n - i

def dot {n : Nat} (a b : Vector n) : Float := dotAux a b 0 0.0
def norm {n : Nat} (a : Vector n) : Float := Float.sqrt (dot a a)
/-- Euclidean (L2) distance (matches `pgvector` `<->`). -/
def l2Distance {n : Nat} (a b : Vector n) : Float := Float.sqrt (sqDiffAux a b 0 0.0)
/-- Negative inner product (matches `pgvector` `<#>` so smaller is closer). -/
def innerProduct {n : Nat} (a b : Vector n) : Float := -(dot a b)
/-- Cosine distance `1 - cos(a, b)` (matches `pgvector` `<=>`). -/
def cosineDistance {n : Nat} (a b : Vector n) : Float :=
  let denom := norm a * norm b
  if denom == 0.0 then 1.0 else 1.0 - (dot a b) / denom

instance {n : Nat} : Inhabited (Vector n) := ⟨zeros n⟩
instance {n : Nat} : BEq (Vector n) := ⟨fun a b => a.data == b.data⟩
instance {n : Nat} : ToString (Vector n) := ⟨Vector.toString⟩
instance {n : Nat} : Repr (Vector n) := ⟨fun v _ => repr v.toString⟩
instance {n : Nat} : ToJson (Vector n) := ⟨fun v => toJson v.data⟩
instance {n : Nat} : FromJson (Vector n) := ⟨fun j => do
  let xs : Array Float ← fromJson j
  match ofArray? (n := n) xs with
  | some v => .ok v
  | none => .error s!"expected Vector({n}), got length {xs.size}"⟩
instance {n : Nat} : NonNullJson (Vector n) := ⟨nofun⟩
end Vector

/-! ## Pure JSONB, Array, Full-Text Search & Trigram Query Helpers -/

namespace Json
def getText (j : Json) (key : String) : Option String := j.strAt? key
def hasKey (j : Json) (key : String) : Bool := (j.get? key).isSome

def containsAux : Nat → Json → Json → Bool
  | 0, _, _ => false
  | fuel + 1, a, b =>
      match a, b with
      | .obj ma, .obj mb =>
          mb.all fun (k, vb) =>
            match ma.foldl (fun acc kv => if kv.1 == k then some kv.2 else acc) none with
            | some va => containsAux fuel va vb
            | none => false
      | .arr ea, .arr eb => eb.all fun vb => ea.any fun va => containsAux fuel va vb
      | .null, .null => true
      | .bool x, .bool y => x == y
      | .num x, .num y => x == y
      | .str x, .str y => x == y
      | _, _ => false

def contains (j sub : Json) : Bool := containsAux 64 j sub

def beqAux : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _, .null, .null => true
  | _, .bool x, .bool y => x == y
  | _, .num x, .num y => x == y
  | _, .str x, .str y => x == y
  | fuel + 1, .arr xs, .arr ys =>
      xs.length == ys.length && (xs.zip ys).all fun (a, b) => beqAux fuel a b
  | fuel + 1, .obj xs, .obj ys =>
      xs.length == ys.length && (xs.zip ys).all fun ((k1, v1), (k2, v2)) => k1 == k2 && beqAux fuel v1 v2
  | _, _, _ => false

instance : BEq Json := ⟨beqAux 64⟩
end Json

namespace Str
def isWordChar (c : Char) : Bool :=
  let n := c.toNat
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)

def tokenizeWordsAux : List Char → List Char → List String → List String
  | [], cur, acc => (if cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse
  | c :: rest, cur, acc =>
      if isWordChar c then tokenizeWordsAux rest (c.toLower :: cur) acc
      else if cur.isEmpty then tokenizeWordsAux rest [] acc
      else tokenizeWordsAux rest [] (String.ofList cur.reverse :: acc)

def tokenizeWords (s : String) : List String := tokenizeWordsAux (toChars s) [] []

/-- Pure approximation of PostgreSQL `to_tsvector @@ websearch_to_tsquery` for `example` tests. -/
def ftsMatch (doc query : String) : Bool :=
  let qWords := tokenizeWords query
  if qWords.isEmpty then false
  else
    let dWords := tokenizeWords doc
    qWords.all fun qw => dWords.any fun dw => dw == qw || startsWith dw qw

def ftsRank (doc query : String) : Float :=
  let qWords := tokenizeWords query
  if qWords.isEmpty then 0.0
  else
    let dWords := tokenizeWords doc
    let hits := qWords.foldl (init := 0) fun acc qw =>
      if dWords.any (fun dw => dw == qw || startsWith dw qw) then acc + 1 else acc
    Float.ofNat hits / Float.ofNat qWords.length

def trigramsOfWordAux : List Char → List String → List String
  | a :: b :: c :: rest, acc => trigramsOfWordAux (b :: c :: rest) (String.ofList [a, b, c] :: acc)
  | _, acc => acc

def trigramsOf (s : String) : List String :=
  let raw := (tokenizeWords s).flatMap fun w => trigramsOfWordAux ([' ', ' '] ++ toChars w ++ [' ']) []
  raw.foldl (init := []) fun acc tg => if acc.contains tg then acc else tg :: acc

/-- Pure PostgreSQL `pg_trgm` `similarity(a, b)` (Jaccard similarity of padded word trigrams). -/
def similar (a b : String) : Float :=
  let ta := trigramsOf a
  let tb := trigramsOf b
  if ta.isEmpty && tb.isEmpty then 0.0
  else
    let inter := ta.foldl (init := 0) fun acc tg => if tb.contains tg then acc + 1 else acc
    let union := ta.length + tb.length - inter
    if union == 0 then 0.0 else Float.ofNat inter / Float.ofNat union

inductive RxAtom where
  | any | lit (c : Char) | digit | word | space | cls (neg : Bool) (ranges : List (Char × Char)) | grp (alts : List (List (RxAtom × Char)))
abbrev RxSeq := List (RxAtom × Char)

def isDigitC (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57
def isSpaceC (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'
def isWordC (c : Char) : Bool := isWordChar c || c == '_'

def parseRxCls : List Char → List (Char × Char) → List (Char × Char) × List Char
  | [], acc => (acc, [])
  | ']' :: rest, acc => (acc, rest)
  | '\\' :: c :: rest, acc => parseRxCls rest ((c, c) :: acc)
  | a :: '-' :: b :: rest, acc => if b == ']' then ((a, a) :: ('-', '-') :: acc, rest) else parseRxCls rest ((a, b) :: acc)
  | c :: rest, acc => parseRxCls rest ((c, c) :: acc)

def parseRx (fuel : Nat) (cs : List Char) : List RxSeq × List Char :=
  match fuel with
  | 0 => ([[]], [])
  | f + 1 =>
      let rec goSeq (cur : RxSeq) (alts : List RxSeq) : Nat → List Char → List RxSeq × List Char
        | 0, rest => ((cur.reverse :: alts).reverse, rest)
        | _, [] => ((cur.reverse :: alts).reverse, [])
        | _, ')' :: rest => ((cur.reverse :: alts).reverse, rest)
        | g + 1, '|' :: rest => goSeq [] (cur.reverse :: alts) g rest
        | g + 1, c :: rest =>
            let (atom, r1) : RxAtom × List Char := match c with
              | '.' => (.any, rest)
              | '\\' => match rest with
                  | 'd' :: r => (.digit, r) | 'w' :: r => (.word, r) | 's' :: r => (.space, r)
                  | x :: r => (.lit x, r) | [] => (.lit '\\', [])
              | '[' => match rest with
                  | '^' :: r => let (rs, r') := parseRxCls r []; (.cls true rs, r')
                  | r => let (rs, r') := parseRxCls r []; (.cls false rs, r')
              | '(' => let (sub, r') := parseRx f rest; (.grp sub, r')
              | x => (.lit x, rest)
            let (q, r2) := match r1 with
              | '*' :: r => ('*', r) | '+' :: r => ('+', r) | '?' :: r => ('?', r) | _ => ('1', r1)
            goSeq ((atom, q) :: cur) alts g r2
      goSeq [] [] (cs.length + 1) cs

def atomMatch (ci : Bool) (c : Char) : RxAtom → Bool
  | .any => c != '\n'
  | .lit x => if ci then c.toLower == x.toLower else c == x
  | .digit => isDigitC c | .word => isWordC c | .space => isSpaceC c
  | .cls neg rs =>
      let c' := if ci then c.toLower else c
      let hit := rs.any fun (lo, hi) =>
        let lo' := if ci then lo.toLower else lo; let hi' := if ci then hi.toLower else hi
        lo'.toNat ≤ c'.toNat && c'.toNat ≤ hi'.toNat
      if neg then !hit else hit
  | .grp _ => false

def matchSeq (ci anchorEnd : Bool) : Nat → RxSeq → List Char → Bool
  | 0, _, _ => false
  | _, [], cs => if anchorEnd then cs.isEmpty else true
  | f + 1, (a, q) :: rest, cs =>
      let matchOne (s : List Char) : List (List Char) := match a with
        | .grp alts =>
            let rec tryG (gFuel : Nat) (seq : RxSeq) (inp : List Char) : List (List Char) :=
              match gFuel, seq with
              | 0, _ => []
              | _, [] => [inp]
              | gf + 1, (ga, gq) :: gr =>
                  let step1 (x : List Char) : List (List Char) := match x with | c :: t => if atomMatch ci c ga then [t] else [] | [] => []
                  match gq with
                  | '1' => (step1 inp).flatMap (tryG gf gr)
                  | '?' => tryG gf gr inp ++ (step1 inp).flatMap (tryG gf gr)
                  | '*' => tryG gf gr inp ++ (step1 inp).flatMap (tryG gf ((ga, '*') :: gr))
                  | '+' => (step1 inp).flatMap (tryG gf ((ga, '*') :: gr))
                  | _ => []
            alts.flatMap fun al => tryG f al s
        | _ => match s with | c :: t => if atomMatch ci c a then [t] else [] | [] => []
      match q with
      | '1' => (matchOne cs).any (matchSeq ci anchorEnd f rest)
      | '?' => matchSeq ci anchorEnd f rest cs || (matchOne cs).any (matchSeq ci anchorEnd f rest)
      | '*' => matchSeq ci anchorEnd f rest cs || (matchOne cs).any fun t => if t.length < cs.length then matchSeq ci anchorEnd f ((a, '*') :: rest) t else false
      | '+' => (matchOne cs).any fun t => if t.length < cs.length then matchSeq ci anchorEnd f ((a, '*') :: rest) t else false
      | _ => false

def regexTest (ci : Bool) (s pat : String) : Bool :=
  let pcs0 := toChars pat
  let (anchorStart, pcs1) := match pcs0 with | '^' :: r => (true, r) | _ => (false, pcs0)
  let (anchorEnd, pcs2) := match pcs1.reverse with | '$' :: r => (true, r.reverse) | _ => (false, pcs1)
  let (alts, _) := parseRx 16 pcs2
  let scs := toChars s
  let fuel := scs.length * 4 + pcs2.length * 4 + 32
  let checkAt (inp : List Char) : Bool := alts.any fun seq => matchSeq ci anchorEnd fuel seq inp
  if anchorStart then checkAt scs
  else
    let rec scan : List Char → Bool
      | [] => checkAt []
      | xs@(_ :: t) => checkAt xs || scan t
    scan scs

/-- Pure POSIX regex match (`~` in PostgreSQL) for `example` tests. -/
def regexMatch (s pat : String) : Bool := regexTest false s pat
/-- Case-insensitive POSIX regex match (`~*` in PostgreSQL) for `example` tests. -/
def iregexMatch (s pat : String) : Bool := regexTest true s pat
end Str

class AbsDiff (α : Type) where
  absDiff : α → α → Nat

@[inline] def absDiff {α : Type} [AbsDiff α] (a b : α) : Nat := AbsDiff.absDiff a b
@[inline] instance : AbsDiff Nat := ⟨fun a b => if a ≥ b then a - b else b - a⟩
@[inline] instance : AbsDiff Int := ⟨fun a b => (a - b).natAbs⟩
@[simp] theorem absDiff_nat (a b : Nat) : absDiff a b = if a ≥ b then a - b else b - a := rfl
@[simp] theorem absDiff_int (a b : Int) : absDiff a b = (a - b).natAbs := rfl

class QedCaseConv (α : Type) where
  toLower : α → α
  toUpper : α → α

@[inline] instance : QedCaseConv String := ⟨Qed.Str.toLower, Qed.Str.toUpper⟩
@[inline] instance : QedCaseConv Char := ⟨Char.toLower, Char.toUpper⟩
@[simp] theorem QedCaseConv.toLower_string (s : String) : QedCaseConv.toLower s = Qed.Str.toLower s := rfl
@[simp] theorem QedCaseConv.toUpper_string (s : String) : QedCaseConv.toUpper s = Qed.Str.toUpper s := rfl
@[simp] theorem QedCaseConv.toLower_char (c : Char) : QedCaseConv.toLower c = Char.toLower c := rfl
@[simp] theorem QedCaseConv.toUpper_char (c : Char) : QedCaseConv.toUpper c = Char.toUpper c := rfl

end Qed

@[inline] abbrev String.trim : String → String := Qed.Str.trim
@[inline] abbrev String.trimLeft : String → String := Qed.Str.trimLeft
@[inline] abbrev String.trimRight : String → String := Qed.Str.trimRight
@[inline] abbrev String.containsCI : String → String → Bool := Qed.Str.containsCI
@[inline] def String.truncate (s : String) (maxLen : Nat) (ellipsis : String := "...") : String := Qed.Str.truncate s maxLen ellipsis
@[inline] abbrev String.like : String → String → Bool := Qed.Str.like
@[inline] abbrev String.ilike : String → String → Bool := Qed.Str.ilike
@[inline] abbrev String.«matches» : String → String → Bool := Qed.Str.regexMatch
@[inline] abbrev String.imatches : String → String → Bool := Qed.Str.iregexMatch
@[inline] def String.search (doc query : String) (_lang : String := "english") : Bool := Qed.Str.ftsMatch doc query
@[inline] def String.searchRank (doc query : String) (_lang : String := "english") : Float := Qed.Str.ftsRank doc query
@[inline] abbrev String.similar : String → String → Float := Qed.Str.similar
@[inline] def Array.containsAll {α : Type} [BEq α] (xs sub : Array α) : Bool := sub.all (xs.contains ·)
@[inline] def Array.overlaps {α : Type} [BEq α] (xs ys : Array α) : Bool := xs.any (ys.contains ·)

end
