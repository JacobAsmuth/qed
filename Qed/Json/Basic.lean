module
prelude
public import Qed.Prelude
public import Qed.Html
import Init.Data.BitVec.Lemmas
import Init.Data.String.Lemmas
import Init.Data.UInt.Lemmas
import Init.Data.Char.Lemmas
public meta import Init.Data.ToString.Name

@[expose] public section

namespace Qed

structure JsonNumber where (mantissa : Int) (exponent : Int := 0) deriving Repr, BEq, DecidableEq, Inhabited

def JsonNumber.toInt? (n : JsonNumber) : Option Int :=
  if n.exponent == 0 then some n.mantissa
  else if 0 < n.exponent then
    let e := n.exponent.toNat
    if e ≤ 100 then some (n.mantissa * (10 ^ e)) else none
  else
    let e := (-n.exponent).toNat
    if e ≤ 100 then
      let d : Int := 10 ^ e
      if n.mantissa % d == 0 then some (n.mantissa / d) else none
    else none

inductive Json where | null | bool (b : Bool) | num (n : JsonNumber) | str (s : String) | arr (elems : List Json) | obj (members : List (String × Json)) deriving Inhabited

theorem Json.obj_ne_null (ms : List (String × Json)) : Json.obj ms ≠ .null := nofun

namespace Json
mutual
  def depth : Json → Nat | .arr es => 1 + maxArr es | .obj ms => 1 + maxObj ms | _ => 0
  def maxArr : List Json → Nat | [] => 0 | e :: es => Nat.max (depth e) (maxArr es)
  def maxObj : List (String × Json) → Nat | [] => 0 | (_, v) :: ms => Nat.max (depth v) (maxObj ms)
end
theorem maxArr_le_iff {k : Nat} : ∀ {es : List Json}, maxArr es ≤ k ↔ ∀ e ∈ es, depth e ≤ k
  | [] => by simp only [maxArr, Nat.zero_le, List.not_mem_nil, false_implies, implies_true]
  | _ :: es => by simp only [maxArr, Nat.max_le, maxArr_le_iff (es := es), List.mem_cons, forall_eq_or_imp]
theorem maxObj_le_iff {k : Nat} : ∀ {ms : List (String × Json)}, maxObj ms ≤ k ↔ ∀ kv ∈ ms, depth kv.2 ≤ k
  | [] => by simp only [maxObj, Nat.zero_le, List.not_mem_nil, false_implies, implies_true]
  | (_, _) :: ms => by simp only [maxObj, Nat.max_le, maxObj_le_iff (ms := ms), List.mem_cons, forall_eq_or_imp]
end Json

def isWs (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def skipWs : List Char → List Char | c :: cs => if isWs c then skipWs cs else c :: cs | [] => []
def takeDigits : List Char → List Char × List Char | c :: cs => if isDigit c then let (ds, r) := takeDigits cs; (c :: ds, r) else ([], c :: cs) | [] => ([], [])
def digitsToInt (ds : List Char) : Int := (ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0 : Nat)
abbrev hexVal : Char → Option Nat := unhexNat?
def hex4 (a b c d : Char) : Option Nat := do return (((← hexVal a) * 16 + (← hexVal b)) * 16 + (← hexVal c)) * 16 + (← hexVal d)
def unescape : Char → Option Char | '"' => some '"' | '\\' => some '\\' | '/' => some '/' | 'n' => some '\n' | 'r' => some '\r' | 't' => some '\t' | 'b' => some (Char.ofNat 8) | 'f' => some (Char.ofNat 12) | _ => none

/-- Single-step structural JSON string parser (avoids multi-step `List.brecOn` nested `List.below`
    motives that blow up exponentially under `by decide` on `s.toList`). -/
def parseStrStep (st accHex : Nat) (hexOk : Bool) (acc : List Char) :
    List Char → Except String (String × List Char)
  | [] => match st with
      | 0 | 1 => .error "unterminated string"
      | _ => .error "invalid escape"
  | c :: rest => match st with
      | 0 =>
          if c == '"' then .ok (Str.ofListFast acc.reverse, rest)
          else if c == '\\' then parseStrStep 1 0 true acc rest
          else parseStrStep 0 0 true (c :: acc) rest
      | 1 =>
          if c == 'u' then parseStrStep 2 0 true acc rest
          else (unescape c).elim (.error "invalid escape") fun ch => parseStrStep 0 0 true (ch :: acc) rest
      | 2 | 3 | 4 =>
          let (ok', h') := match hexVal c with | some d => (hexOk, accHex * 16 + d) | none => (false, 0)
          parseStrStep (st + 1) h' ok' acc rest
      | _ =>
          match hexOk, hexVal c with
          | true, some d => parseStrStep 0 0 true (Char.ofNat (accHex * 16 + d) :: acc) rest
          | _, _ => .error "invalid \\u escape"

def parseStrAux (acc : List Char) (cs : List Char) : Except String (String × List Char) :=
  parseStrStep 0 0 true acc cs
def parseStr (cs : List Char) : Except String (String × List Char) := parseStrAux [] cs

theorem parseStrAux_quote (acc rest : List Char) :
    parseStrAux acc ('"' :: rest) = .ok (String.ofList acc.reverse, rest) := by
  simp only [parseStrAux, parseStrStep, beq_self_eq_true, ↓reduceIte, Str.ofListFast_eq]

theorem parseStrAux_plain_char (acc : List Char) (c : Char) (rest : List Char) (h1 : c ≠ '"') (h2 : c ≠ '\\') :
    parseStrAux acc (c :: rest) = parseStrAux (c :: acc) rest := by
  conv => lhs; unfold parseStrAux parseStrStep
  simp only [beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2, Bool.false_eq_true, ↓reduceIte]; rfl

theorem parseStrAux_u4 (acc : List Char) (a b c d : Char) (r : List Char) :
    parseStrAux acc ('\\' :: 'u' :: a :: b :: c :: d :: r) =
    (hex4 a b c d).elim (.error "invalid \\u escape") fun n => parseStrAux (Char.ofNat n :: acc) r := by
  have stepHex (st h : Nat) (ok : Bool) (ch : Char) (tl : List Char) (hst : st = 2 ∨ st = 3 ∨ st = 4) :
      parseStrStep st h ok acc (ch :: tl) =
        match hexVal ch with
        | some v => parseStrStep (st + 1) (h * 16 + v) ok acc tl
        | none => parseStrStep (st + 1) 0 false acc tl := by
    rcases hst with rfl | rfl | rfl <;> (conv => lhs; unfold parseStrStep) <;> cases hexVal ch <;> rfl
  have hfalse4 (h : Nat) (ch1 ch2 : Char) (tl : List Char) : parseStrStep 4 h false acc (ch1 :: ch2 :: tl) = .error "invalid \\u escape" := by
    rw [stepHex 4 h false ch1 (ch2 :: tl) (.inr (.inr rfl))]; cases hexVal ch1 <;> rfl
  have h0 : parseStrAux acc ('\\' :: 'u' :: a :: b :: c :: d :: r) = parseStrStep 2 0 true acc (a :: b :: c :: d :: r) := rfl
  rw [h0, stepHex 2 0 true a _ (.inl rfl)]
  cases ha : hexVal a with
  | none =>
      dsimp only; rw [stepHex 3 0 false b _ (.inr (.inl rfl))]
      cases hexVal b <;> (dsimp only; rw [hfalse4]; unfold hex4; simp [ha])
  | some da =>
      dsimp only; rw [Nat.zero_mul, Nat.zero_add, stepHex 3 da true b _ (.inr (.inl rfl))]
      cases hb : hexVal b with
      | none => dsimp only; rw [hfalse4]; unfold hex4; simp [ha, hb]
      | some db =>
          dsimp only; rw [stepHex 4 (da * 16 + db) true c _ (.inr (.inr rfl))]
          cases hc : hexVal c with
          | none => dsimp only; unfold hex4; simp [ha, hb, hc]; rfl
          | some dc =>
              dsimp only; conv => lhs; unfold parseStrStep
              cases hd : hexVal d with
              | none => unfold hex4; simp [ha, hb, hc, hd]
              | some dd => unfold hex4; simp [ha, hb, hc, hd]; rfl

@[inline] def parseSigned (allowPlus : Bool) (cs : List Char) : Int × List Char × List Char :=
  let (sgn, cs1) : Int × List Char := match cs with | c :: r => if c == '-' then (-1, r) else if allowPlus && c == '+' then (1, r) else (1, cs) | [] => (1, [])
  let (ds, rest) := takeDigits cs1; (sgn, ds, rest)
def parseFrac : List Char → List Char × List Char | c :: r => if c == '.' then takeDigits r else ([], c :: r) | [] => ([], [])
def parseExp : List Char → Int × List Char | c :: r => if c == 'e' || c == 'E' then let (sgn, eds, r2) := parseSigned true r; (sgn * digitsToInt eds, r2) else (0, c :: r) | [] => (0, [])
def parseNum (cs : List Char) : Except String (JsonNumber × List Char) :=
  let (sgn, intDs, cs2) := parseSigned false cs
  if intDs.isEmpty then .error "expected a number"
  else let (fracDs, cs3) := parseFrac cs2; let (expVal, cs4) := parseExp cs3; .ok (⟨sgn * digitsToInt (intDs ++ fracDs), expVal - (fracDs.length : Int)⟩, cs4)

def parseLit : List Char → Except String (Json × List Char)
  | 'n' :: 'u' :: 'l' :: 'l' :: r => .ok (.null, r) | 't' :: 'r' :: 'u' :: 'e' :: r => .ok (.bool true, r)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => .ok (.bool false, r) | _ => .error "unexpected character"

@[inline] def parseContainer {α : Type} (close : Char) (empty : Json) (wrap : α → Json) (parseItems : Nat → List Char → Except String (α × List Char)) : Nat → List Char → Except String (Json × List Char)
  | 0, _ => .error "maximum depth exceeded"
  | b + 1, r => match skipWs r with | [] => .error "unexpected end of input" | c :: r' => if c == close then .ok (empty, r') else (parseItems b (c :: r')).map fun (xs, r'') => (wrap xs, r'')
@[inline] def parseSep {α : Type} (close : Char) (err : String) (step : List Char → Except String (α × List Char)) (rec : List Char → Except String (List α × List Char)) (cs : List Char) : Except String (List α × List Char) :=
  (step cs).bind fun (v, r) => match skipWs r with | [] => .error err | c :: r' => if c == ',' then (rec (skipWs r')).map fun (vs, r'') => (v :: vs, r'') else if c == close then .ok ([v], r') else .error err
@[inline] def parseMember (pVal : List Char → Except String (Json × List Char)) (cs : List Char) : Except String ((String × Json) × List Char) :=
  match skipWs cs with | '"' :: r => (parseStr r).bind fun (k, r1) => (match skipWs r1 with | ':' :: r2 => (pVal (skipWs r2)).map fun (v, r3) => ((k, v), r3) | _ => .error "expected ':'") | _ => .error "expected string key"

mutual
  def parseVal : Nat → Nat → List Char → Except String (Json × List Char)
    | 0, _, _ => .error "out of fuel"
    | fuel + 1, budget, cs => match skipWs cs with
      | [] => .error "unexpected end of input"
      | c :: r =>
          if c == '"' then (parseStr r).map fun (s, r') => (.str s, r')
          else if c == '[' then parseContainer ']' (.arr []) .arr (parseElems fuel) budget r
          else if c == '{' then parseContainer '}' (.obj []) .obj (parseMembers fuel) budget r
          else if c == '-' || isDigit c then (parseNum (c :: r)).map fun (n, r') => (.num n, r')
          else parseLit (c :: r)
  def parseElems : Nat → Nat → List Char → Except String (List Json × List Char)
    | 0, _, _ => .error "out of fuel" | fuel + 1, budget, cs => parseSep ']' "expected ',' or ']'" (parseVal fuel budget) (parseElems fuel budget) cs
  def parseMembers : Nat → Nat → List Char → Except String (List (String × Json) × List Char)
    | 0, _, _ => .error "out of fuel" | fuel + 1, budget, cs => parseSep '}' "expected ',' or '}'" (parseMember (parseVal fuel budget)) (parseMembers fuel budget) cs
end

def parseSlow (s : String) (maxDepth : Nat := 64) : Except String Json := let cs := Str.toChars s; (parseVal (cs.length + 1) maxDepth cs).bind fun (j, r) => if (skipWs r).isEmpty then .ok j else .error "trailing characters"
def parse (s : String) (maxDepth : Nat := 64) : Except String Json := let cs := Str.toChars s; (parseVal (cs.length + 1) maxDepth cs).bind fun (j, r) => if (skipWs r).isEmpty then .ok j else .error "trailing characters"
abbrev Json.parse (s : String) (maxDepth : Nat := 64) : Except String Json := Qed.parse s maxDepth
abbrev toHexDigit : Nat → Char := hexDigitLower
def hexEscapeL (n : Nat) : List Char := ['\\', 'u', toHexDigit (n / 4096 % 16), toHexDigit (n / 256 % 16), toHexDigit (n / 16 % 16), toHexDigit (n % 16)]
def escapeCharL : Char → List Char
  | '"' => ['\\', '"'] | '\\' => ['\\', '\\'] | '\n' => ['\\', 'n'] | '\r' => ['\\', 'r'] | '\t' => ['\\', 't']
  | c => if c.toNat < 0x20 then hexEscapeL c.toNat else [c]
def Json.renderStrL (s : String) : List Char := '"' :: ((Str.toChars s).flatMap escapeCharL ++ ['"'])

def natDigitsWF (n : Nat) (acc : List Char) : List Char :=
  let acc' := Char.ofNat ('0'.toNat + n % 10) :: acc; if n < 10 then acc' else natDigitsWF (n / 10) acc'
termination_by n
decreasing_by omega

def natDigitsFuel : Nat → Nat → List Char → List Char :=
  Nat.rec natDigitsWF fun _ ih n acc =>
    let acc' := Char.ofNat ('0'.toNat + n % 10) :: acc; if n < 10 then acc' else ih (n / 10) acc'

def natDigitsAux (n : Nat) (acc : List Char) : List Char := natDigitsFuel 20 n acc

private theorem natDigitsFuel_eq_wf : ∀ (k n : Nat) (acc : List Char), natDigitsFuel k n acc = natDigitsWF n acc
  | 0, _, _ => rfl
  | k + 1, n, acc => by
      change (let acc' := Char.ofNat ('0'.toNat + n % 10) :: acc; if n < 10 then acc' else natDigitsFuel k (n / 10) acc') = _
      rw [natDigitsWF.eq_def]; dsimp only; rw [natDigitsFuel_eq_wf k (n / 10)]

theorem natDigitsAux_eq (n : Nat) (acc : List Char) :
    natDigitsAux n acc = (let acc' := Char.ofNat ('0'.toNat + n % 10) :: acc; if n < 10 then acc' else natDigitsAux (n / 10) acc') := by
  simp only [natDigitsAux, natDigitsFuel_eq_wf]; exact natDigitsWF.eq_def n acc

def intCharsL (i : Int) : List Char := (if i < 0 then ['-'] else []) ++ natDigitsAux i.natAbs []
def Json.renderNumL (n : JsonNumber) : List Char := intCharsL n.mantissa ++ (if n.exponent == 0 then [] else 'e' :: intCharsL n.exponent)

namespace Json
mutual
  def renderL : Json → List Char
    | .null => ['n', 'u', 'l', 'l'] | .bool true => ['t', 'r', 'u', 'e'] | .bool false => ['f', 'a', 'l', 's', 'e']
    | .num n => renderNumL n | .str s => renderStrL s
    | .arr es => '[' :: (renderElemsL es ++ [']']) | .obj ms => '{' :: (renderMembersL ms ++ ['}'])
  def renderElemsL : List Json → List Char
    | [] => []
    | e :: es => match es with | [] => renderL e | _ :: _ => renderL e ++ ',' :: renderElemsL es
  def renderMembersL : List (String × Json) → List Char
    | [] => []
    | (k, v) :: ms => match ms with | [] => renderStrL k ++ ':' :: renderL v | _ :: _ => renderStrL k ++ ':' :: (renderL v ++ ',' :: renderMembersL ms)
end
def render (j : Json) : String := Str.ofListFast (renderL j)

/-! ### High-Throughput Direct UTF-8 JSON Renderer (`@[csimp]`) -/

@[inline] def needsJsonEscape (c : Char) : Bool := c == '"' || c == '\\' || c.toNat < 0x20
@[inline] def needsJsonEscapeByte (b : UInt8) : Bool := b ≤ 92 && (b < 32 || b == 34 || b == 92)
@[inline] def isStrStopChar (c : Char) : Bool := c == '"' || c == '\\'
@[inline] def isStrStopByte (b : UInt8) : Bool := b == 34 || b == 92

def appendEscapedByte (acc : String) (b : UInt8) : String :=
  if b == 34 then acc ++ "\\\"" else if b == 92 then acc ++ "\\\\"
  else if b == 10 then acc ++ "\\n" else if b == 13 then acc ++ "\\r" else if b == 9 then acc ++ "\\t"
  else let d := b.toNat; ((acc ++ "\\u00").push (toHexDigit (d / 16))).push (toHexDigit (d % 16))

def renderStrEscLoop (s : @& String) (pos : Nat) (acc : String) : String :=
  let hit := scanByteUntil s needsJsonEscapeByte pos
  if h : hit < s.utf8ByteSize then
    renderStrEscLoop s (hit + 1) (appendEscapedByte (if pos < hit then acc ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨hit⟩ else acc) (s.getUTF8Byte ⟨hit⟩ h))
  else if pos == 0 then acc ++ s else if pos < hit then acc ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨hit⟩ else acc
termination_by s.utf8ByteSize - pos
decreasing_by have := scanByteUntil_ge s needsJsonEscapeByte pos; omega

@[inline] def renderStrAcc (s : @& String) (acc : String) : String :=
  if s.utf8ByteSize == 0 then acc ++ "\"\"" else (renderStrEscLoop s 0 (acc.push '"')).push '"'
def pushNatAcc (n : Nat) (acc : String) : String :=
  if n < 10 then acc.push (Char.ofNat ('0'.toNat + n)) else (pushNatAcc (n / 10) acc).push (Char.ofNat ('0'.toNat + n % 10))
termination_by n
decreasing_by omega
def pushIntAcc (i : Int) (acc : String) : String := pushNatAcc i.natAbs (if i < 0 then acc.push '-' else acc)
def renderNumAcc (n : JsonNumber) (acc : String) : String :=
  let acc1 := pushIntAcc n.mantissa acc; if n.exponent == 0 then acc1 else pushIntAcc n.exponent (acc1.push 'e')

mutual
  def renderAcc (acc : String) : Json → String
    | .null => acc ++ "null" | .bool true => acc ++ "true" | .bool false => acc ++ "false"
    | .num n => renderNumAcc n acc | .str s => renderStrAcc s acc
    | .arr es => (renderElemsAcc (acc.push '[') es).push ']' | .obj ms => (renderMembersAcc (acc.push '{') ms).push '}'
  def renderElemsAcc (acc : String) : List Json → String
    | [] => acc
    | e :: es => match es with | [] => renderAcc acc e | _ :: _ => renderElemsAcc ((renderAcc acc e).push ',') es
  def renderMembersAcc (acc : String) : List (String × Json) → String
    | [] => acc
    | (k, v) :: ms => match ms with | [] => renderAcc ((renderStrAcc k acc).push ':') v | _ :: _ => renderMembersAcc ((renderAcc ((renderStrAcc k acc).push ':') v).push ',') ms
end
def renderFast (j : Json) : String := renderAcc "" j

private theorem flatMap_escapeCharL_of_none : ∀ cs : List Char, (∀ c ∈ cs, needsJsonEscape c = false) → cs.flatMap escapeCharL = cs
  | [], _ => rfl
  | c :: cs, h => by
      have hc := h c List.mem_cons_self
      simp only [needsJsonEscape, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hc
      have he : escapeCharL c = [c] := by unfold escapeCharL; split <;> first | exact absurd rfl hc.1.1 | exact absurd rfl hc.1.2 | (exfalso; apply hc.2; decide) | exact ite_eq_right hc.2
      simp only [List.flatMap_cons, he, flatMap_escapeCharL_of_none cs fun x hx => h x (List.mem_cons_of_mem _ hx), List.singleton_append]

private theorem appendEscapedByte_spec (c : Char) (hc : c.toNat ≤ 127) (hne : needsJsonEscape c = true) (acc : String) :
    appendEscapedByte acc (UInt8.ofNat c.toNat) = acc ++ String.ofList (escapeCharL c) := by
  have happ (b : UInt8) : appendEscapedByte acc b = acc ++ appendEscapedByte "" b := by
    unfold appendEscapedByte; repeat (split; · rfl)
    rw [str_push_eq, str_push_eq, str_push_eq, str_push_eq]; simp only [String.empty_append, String.append_assoc]
  rw [happ]; exact congrArg (acc ++ ·) (char_forall_le127 (P := fun x => needsJsonEscape x = true → appendEscapedByte "" (UInt8.ofNat x.toNat) = String.ofList (escapeCharL x)) (by decide) c hc hne)

private theorem renderStrEscLoop_eq (s : String) (cs : List Char) (pos : Nat) (acc : String) (hs : SplitAt s pos cs) (h0 : pos = 0 → cs = s.toList) :
    renderStrEscLoop s pos acc = acc ++ String.ofList (cs.flatMap escapeCharL) := by
  have hlo (c : Char) (hc : c.toNat ≤ 127) : needsJsonEscapeByte (UInt8.ofNat c.toNat) = needsJsonEscape c := by
    rw [needsJsonEscapeByte, needsJsonEscape, show (34 : UInt8) = UInt8.ofNat '"'.toNat from rfl, show (92 : UInt8) = UInt8.ofNat '\\'.toNat from rfl, asciiByte_beq_char c hc '"' (by decide), asciiByte_beq_char c hc '\\' (by decide)]
    apply Bool.eq_iff_iff.2; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, u8_ofNat_toNat_le_127 hc, show (32 : UInt8).toNat = 32 from rfl, show (UInt8.ofNat '\\'.toNat).toNat = 92 from rfl]
    exact ⟨fun ⟨_, h⟩ => by rcases h with (h | rfl) | rfl; exact .inr h; exact .inl (.inl rfl); exact .inl (.inr rfl), fun h => by rcases h with (rfl | rfl) | h; exact ⟨by decide, .inl (.inr rfl)⟩; exact ⟨by decide, .inr rfl⟩; exact ⟨by omega, .inl (.inl h)⟩⟩
  induction hlen : cs.length using Nat.strongRecOn generalizing cs pos acc with | ind _ ih =>
    have ⟨mid, rest, hEq, hmid, hscan, hsRest, hextr, hend⟩ := scanByteUntil_spec s needsJsonEscapeByte needsJsonEscape
      (fun b hb => by simp only [needsJsonEscapeByte, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact .inl (show ¬ b.toNat ≤ 92 by omega)) hlo
      (fun c hgt => by simp only [needsJsonEscape, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; refine ⟨⟨?_, ?_⟩, by omega⟩ <;> (rintro rfl; exact absurd hgt (by decide))) cs pos hs
    have hseg : (if pos < pos + utf8Len mid then acc ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨pos + utf8Len mid⟩ else acc) = acc ++ String.ofList mid := by
      cases mid with | nil => simp only [utf8Len_nil, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte, String.ofList_nil, String.append_empty] | cons c _ => have := Char.utf8Size_pos c; rw [ite_eq_left (by simp only [utf8Len_cons]; omega), hextr]
    unfold renderStrEscLoop; rw [hscan]; dsimp only
    rcases hend with ⟨rfl, hendEq⟩ | ⟨c, tl, hlt, rfl, hcle, hqc, hb⟩
    · rw [dite_eq_right (by omega), hEq, List.append_nil, flatMap_escapeCharL_of_none mid hmid]
      split; · rw [show mid = s.toList by rw [← List.append_nil mid, ← hEq]; exact h0 (beq_iff_eq.1 ‹_›), String.ofList_toList]
      exact hseg
    · rw [dite_eq_left hlt, hseg, show s.getUTF8Byte ⟨pos + utf8Len mid⟩ hlt = UInt8.ofNat c.toNat from hb,
          ih tl.length (by rw [← hlen, hEq, List.length_append, List.length_cons]; omega) tl (pos + utf8Len mid + 1) _ (splitAt_step_ascii_one hsRest hcle) (fun _ => by omega) rfl,
          appendEscapedByte_spec c hcle hqc, str_append_ofList, str_append_ofList, hEq, List.flatMap_append, List.flatMap_cons, flatMap_escapeCharL_of_none mid hmid]

private theorem renderStrAcc_eq (s acc : String) : renderStrAcc s acc = acc ++ String.ofList (renderStrL s) := by
  unfold renderStrAcc renderStrL; rw [Str.toChars_eq_toList]
  by_cases h0 : (s.utf8ByteSize == 0) = true
  · rw [ite_eq_left h0, (splitAt_nil_iff (splitAt_zero s)).2 (beq_iff_eq.1 h0).symm]; rfl
  · rw [ite_eq_right h0, renderStrEscLoop_eq s s.toList 0 _ (splitAt_zero s) fun _ => rfl, str_wrap_ofList]

theorem natDigitsAux_append (n : Nat) : ∀ acc : List Char, natDigitsAux n acc = natDigitsAux n [] ++ acc := by
  induction n using Nat.strongRecOn with | _ n ih =>
    intro acc; rw [natDigitsAux_eq (acc := acc), natDigitsAux_eq (acc := [])]
    by_cases h : n < 10; · simp only [ite_eq_left h, List.singleton_append]
    simp only [ite_eq_right h]; rw [ih (n / 10) (by omega), ih (n / 10) (by omega) [_], List.append_assoc, List.singleton_append]

private theorem renderNumAcc_eq (n : JsonNumber) (acc : String) : renderNumAcc n acc = acc ++ String.ofList (renderNumL n) := by
  have hnat (m : Nat) : ∀ a : String, pushNatAcc m a = a ++ String.ofList (natDigitsAux m []) := by
    induction m using Nat.strongRecOn with | _ m ih =>
      intro a; unfold pushNatAcc; rw [natDigitsAux_eq]; dsimp only
      by_cases h10 : m < 10; · rw [ite_eq_left h10, ite_eq_left h10, Nat.mod_eq_of_lt h10]; exact str_push_eq ..
      rw [ite_eq_right h10, ite_eq_right h10, ih (m / 10) (by omega), str_push_eq, str_append_ofList, ← natDigitsAux_append]
  have hint (i : Int) (a : String) : pushIntAcc i a = a ++ String.ofList (intCharsL i) := by unfold pushIntAcc intCharsL; split <;> rw [hnat]; exact str_push_ofList ..; rfl
  unfold renderNumAcc renderNumL; split <;> simp only [hint]; rw [List.append_nil]; rw [str_push_ofList, str_append_ofList]

mutual
  private theorem renderAcc_eq (acc : String) : ∀ j, renderAcc acc j = acc ++ String.ofList (renderL j)
    | .null => rfl | .bool b => by cases b <;> rfl | .num n => renderNumAcc_eq n acc | .str s => renderStrAcc_eq s acc
    | .arr es => by unfold renderAcc renderL; rw [renderElemsAcc_eq]; exact str_wrap_ofList ..
    | .obj ms => by unfold renderAcc renderL; rw [renderMembersAcc_eq]; exact str_wrap_ofList ..
  private theorem renderElemsAcc_eq (acc : String) : ∀ es, renderElemsAcc acc es = acc ++ String.ofList (renderElemsL es)
    | [] => by simp only [renderElemsAcc, renderElemsL, String.ofList_nil, String.append_empty] | [e] => renderAcc_eq acc e
    | e :: x :: xs => by rw [renderElemsAcc.eq_3, renderElemsL.eq_3]; rw [renderElemsAcc_eq, renderAcc_eq, str_push_ofList, str_append_ofList]
  private theorem renderMembersAcc_eq (acc : String) : ∀ ms, renderMembersAcc acc ms = acc ++ String.ofList (renderMembersL ms)
    | [] => by simp only [renderMembersAcc, renderMembersL, String.ofList_nil, String.append_empty]
    | [(k, v)] => by dsimp only [renderMembersAcc, renderMembersL]; rw [renderAcc_eq, renderStrAcc_eq, str_push_ofList, str_append_ofList]
    | (k, v) :: m :: ms => by rw [renderMembersAcc.eq_3, renderMembersL.eq_3]; rw [renderMembersAcc_eq, renderAcc_eq, renderStrAcc_eq, str_push_ofList, str_push_ofList, str_append_ofList, str_append_ofList, List.cons_append]
end
@[csimp] theorem render_eq_renderFast : @Json.render = @Json.renderFast := by funext j; symm; unfold render renderFast; rw [Str.ofListFast_eq, renderAcc_eq, String.empty_append]
@[cbv_eval] theorem renderFast_eq (j : Json) : j.renderFast = j.render := (congrFun render_eq_renderFast j).symm

/-! ### High-Throughput Direct UTF-8 Byte-Cursor JSON Parser (`@[csimp]`) -/

@[inline] def isWsByte (b : UInt8) : Bool := b ≤ 32 && (b == 32 || b == 10 || b == 9 || b == 13)
@[inline] def isDigitByte (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
@[inline] def unescapeJsonByte : UInt8 → Option Char
  | 34 => some '"' | 92 => some '\\' | 47 => some '/' | 110 => some '\n'
  | 114 => some '\r' | 116 => some '\t' | 98 => some (Char.ofNat 8) | 102 => some (Char.ofNat 12) | _ => none

def skipWsLoop (s : @& String) (pos : Nat) : Nat :=
  if h : pos < s.utf8ByteSize then if isWsByte (strByteAt s pos h) then skipWsLoop s (pos + 1) else pos else pos
termination_by s.utf8ByteSize - pos
decreasing_by exact Nat.sub_succ_lt_self s.utf8ByteSize pos h

@[inline] def skipWsFast (s : @& String) (pos : Nat) : Nat :=
  if nextByte s pos > 32 then pos else skipWsLoop s pos

def parseDigitsFast (s : @& String) (pos val cnt : Nat) : Nat × Nat × Nat :=
  if h : pos < s.utf8ByteSize then
    let b := strByteAt s pos h; if isDigitByte b then parseDigitsFast s (pos + 1) (val * 10 + (b.toUInt32 - 48).toNat) (cnt + 1) else (val, cnt, pos)
  else (val, cnt, pos)
termination_by s.utf8ByteSize - pos
decreasing_by exact Nat.sub_succ_lt_self s.utf8ByteSize pos h

@[inline] def parseSignFast (allowPlus : Bool) (s : @& String) (pos : Nat) : Int × Nat :=
  let b := nextByte s pos; if b == 45 then (-1, pos + 1) else if allowPlus && b == 43 then (1, pos + 1) else (1, pos)
@[inline] def parseFracFast (s : @& String) (pos val : Nat) : Nat × Nat × Nat :=
  if nextByte s pos == 46 then parseDigitsFast s (pos + 1) val 0 else (val, 0, pos)
@[inline] def parseExpFast (s : @& String) (pos : Nat) : Int × Nat :=
  let eb := nextByte s pos
  if eb == 101 || eb == 69 then let (eSgn, pE1) := parseSignFast true s (pos + 1); let (eMag, _, pE2) := parseDigitsFast s pE1 0 0; (eSgn * (eMag : Int), pE2) else (0, pos)
def parseNumFast (s : @& String) (pos : Nat) : Option (JsonNumber × Nat) :=
  let (sgn, pos1) := parseSignFast false s pos; let (val1, cnt1, pos2) := parseDigitsFast s pos1 0 0
  if cnt1 == 0 then none
  else let (val2, fracCnt, pos3) := parseFracFast s pos2 val1; let (expVal, pos4) := parseExpFast s pos3; some (⟨sgn * (val2 : Int), expVal - (fracCnt : Int)⟩, pos4)

def parseStrEscLoop (s : @& String) (pos : Nat) (acc : String) : Option (String × Nat) :=
  let hit := scanByteUntil s isStrStopByte pos
  if h : hit < s.utf8ByteSize then
    let acc1 := if pos < hit then acc ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨hit⟩ else acc
    if s.getUTF8Byte ⟨hit⟩ h == 34 then some (acc1, hit + 1)
    else let eb := nextByte s (hit + 1)
      if eb == 117 then
        let d0 := unhexByteVal (nextByte s (hit + 2)); let d1 := unhexByteVal (nextByte s (hit + 3))
        let d2 := unhexByteVal (nextByte s (hit + 4)); let d3 := unhexByteVal (nextByte s (hit + 5))
        if d0 < 16 && d1 < 16 && d2 < 16 && d3 < 16 then
          parseStrEscLoop s (hit + 6) (acc1.push (Char.ofNat (((d0.toNat * 16 + d1.toNat) * 16 + d2.toNat) * 16 + d3.toNat)))
        else none
      else match unescapeJsonByte eb with | some ch => parseStrEscLoop s (hit + 2) (acc1.push ch) | none => none
  else none
termination_by s.utf8ByteSize - pos
decreasing_by all_goals (have := scanByteUntil_ge s isStrStopByte pos; omega)

@[inline] def parseStrFast (s : @& String) (pos : Nat) : Option (String × Nat) :=
  let hit := scanByteUntil s isStrStopByte pos
  if nextByte s hit == 34 then some (String.Pos.Raw.extract s ⟨pos⟩ ⟨hit⟩, hit + 1) else if hit < s.utf8ByteSize then parseStrEscLoop s pos "" else none

def parseLitFast (s : @& String) (pos : Nat) : Option (Json × Nat) :=
  let b0 := nextByte s pos
  if b0 == 110 && nextByte s (pos + 1) == 117 && nextByte s (pos + 2) == 108 && nextByte s (pos + 3) == 108 then some (.null, pos + 4)
  else if b0 == 116 && nextByte s (pos + 1) == 114 && nextByte s (pos + 2) == 117 && nextByte s (pos + 3) == 101 then some (.bool true, pos + 4)
  else if b0 == 102 && nextByte s (pos + 1) == 97 && nextByte s (pos + 2) == 108 && nextByte s (pos + 3) == 115 && nextByte s (pos + 4) == 101 then some (.bool false, pos + 5)
  else none

@[inline] def parseContainerFast {α : Type} (closeB : UInt8) (empty : Json) (wrap : List α → Json)
    (pItems : Nat → Nat → List α → Option (List α × Nat)) (s : @& String) : Nat → Nat → Option (Json × Nat)
  | 0, _ => none
  | b' + 1, pos =>
      let p1 := skipWsFast s pos
      if nextByte s p1 == closeB then some (empty, p1 + 1)
      else match pItems b' p1 [] with | some (xs, p2) => some (wrap xs, p2) | none => none

@[inline] def parseSepTailFast {α : Type} (closeB : UInt8) (rec : Nat → List α → Option (List α × Nat))
    (s : @& String) (v : α) (acc : List α) (p1 : Nat) : Option (List α × Nat) :=
  let p2 := skipWsFast s p1; let b := nextByte s p2
  if b == 44 then rec (p2 + 1) (v :: acc) else if b == closeB then some ((v :: acc).reverse, p2 + 1) else none

mutual
  def parseValFast (s : @& String) : Nat → Nat → Nat → Option (Json × Nat)
    | 0, _, _ => none
    | fuel + 1, budget, pos =>
        let p0 := skipWsFast s pos; let b := nextByte s p0
        if b == 34 then match parseStrFast s (p0 + 1) with | some (sv, p1) => some (.str sv, p1) | none => none
        else if b == 91 then parseContainerFast 93 (.arr []) .arr (parseElemsFast s fuel) s budget (p0 + 1)
        else if b == 123 then parseContainerFast 125 (.obj []) .obj (parseMembersFast s fuel) s budget (p0 + 1)
        else if b == 45 || isDigitByte b then match parseNumFast s p0 with | some (n, p1) => some (.num n, p1) | none => none
        else parseLitFast s p0
  def parseElemsFast (s : @& String) : Nat → Nat → Nat → List Json → Option (List Json × Nat)
    | 0, _, _, _ => none
    | fuel + 1, budget, pos, acc => match parseValFast s fuel budget pos with
        | some (v, p1) => parseSepTailFast 93 (parseElemsFast s fuel budget) s v acc p1 | none => none
  def parseMembersFast (s : @& String) : Nat → Nat → Nat → List (String × Json) → Option (List (String × Json) × Nat)
    | 0, _, _, _ => none
    | fuel + 1, budget, pos, acc =>
        let p0 := skipWsFast s pos
        if nextByte s p0 == 34 then match parseStrFast s (p0 + 1) with
          | none => none
          | some (k, p1) => let p2 := skipWsFast s p1; if nextByte s p2 == 58 then match parseValFast s fuel budget (p2 + 1) with | some (v, p3) => parseSepTailFast 125 (parseMembersFast s fuel budget) s (k, v) acc p3 | none => none else none
        else none
end

def parseFast (s : String) (maxDepth : Nat := 64) : Except String Json :=
  match parseValFast s (s.utf8ByteSize + 1) maxDepth 0 with | some (j, pos') => if skipWsFast s pos' == s.utf8ByteSize then .ok j else parseSlow s maxDepth | none => parseSlow s maxDepth

private theorem isDigitByte_bounds {b : UInt8} (h : isDigitByte b = true) : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by simp only [isDigitByte, Bool.and_eq_true, decide_eq_true_eq] at h; exact h
private theorem unescapeJsonByte_spec {b : UInt8} {ch : Char} (h : unescapeJsonByte b = some ch) : 0 < b.toNat ∧ b.toNat ≤ 127 ∧ Char.ofNat b.toNat ≠ 'u' ∧ unescape (Char.ofNat b.toNat) = some ch := by
  unfold unescapeJsonByte at h; split at h <;> cases h <;> exact ⟨by decide, by decide, by decide, rfl⟩
private theorem skipWs_len_le : ∀ cs : List Char, (skipWs cs).length ≤ cs.length
  | [] => Nat.le_refl 0 | _ :: cs => by unfold skipWs; split; exact Nat.le_trans (skipWs_len_le cs) (Nat.le_succ _); exact Nat.le_refl _
private theorem skipWs_idemp : ∀ cs : List Char, skipWs (skipWs cs) = skipWs cs
  | [] => rfl | c :: cs => by cases hw : isWs c <;> simp only [skipWs, hw, Bool.false_eq_true, ↓reduceIte]; exact skipWs_idemp cs
private theorem parseVal_skipWs (f b : Nat) (cs : List Char) : parseVal f b (skipWs cs) = parseVal f b cs := by cases f; rfl; unfold parseVal; rw [skipWs_idemp]
private theorem parseElems_skipWs (f b : Nat) (cs : List Char) : parseElems f b (skipWs cs) = parseElems f b cs := by cases f; rfl; unfold parseElems parseSep; rw [parseVal_skipWs]
private theorem parseMembers_skipWs (f b : Nat) (cs : List Char) : parseMembers f b (skipWs cs) = parseMembers f b cs := by cases f; rfl; unfold parseMembers parseSep parseMember; rw [skipWs_idemp]

private theorem splitAt_ascii_pred {s : String} {pos : Nat} {cs : List Char} {p : UInt8 → Bool} {q : Char → Bool}
    (hs : SplitAt s pos cs) (hlt : pos < s.utf8ByteSize)
    (hhi : ∀ b : UInt8, b.toNat ≥ 128 → p b = false) (hlo : ∀ c : Char, c.toNat ≤ 127 → p (UInt8.ofNat c.toNat) = q c) (hqhi : ∀ c : Char, c.toNat > 127 → q c = false) :
    (p (strByteAt s pos hlt) = true → ∃ rest, cs = Char.ofNat (strByteAt s pos hlt).toNat :: rest ∧ (strByteAt s pos hlt).toNat ≤ 127 ∧ q (Char.ofNat (strByteAt s pos hlt).toNat) = true ∧ SplitAt s (pos + 1) rest) ∧
    (¬ p (strByteAt s pos hlt) = true → ∃ c rest, cs = c :: rest ∧ q c = false) := by
  refine ⟨fun hp => ?_, fun hmiss => ?_⟩
  · have hle : (strByteAt s pos hlt).toNat ≤ 127 := by by_cases h : (strByteAt s pos hlt).toNat ≤ 127; exact h; rw [hhi _ (by omega)] at hp; cases hp
    obtain ⟨rest, hcs, hs1⟩ := splitAt_step_ascii hs hlt hle
    exact ⟨rest, hcs, hle, by rw [← hlo _ (by rw [char_ofNat_toNat_le_127 hle]; exact hle), char_ofNat_toNat_le_127 hle, UInt8.ofNat_toNat]; exact hp, hs1⟩
  · obtain ⟨c, rest, b, _, hcs, he, hb, _⟩ := splitAt_head_byte hs hlt; refine ⟨c, rest, hcs, ?_⟩
    by_cases hc : c.toNat ≤ 127; · rw [utf8EncodeChar_le_127 c hc] at he; cases he; rw [← hlo c hc, ← hb]; exact Bool.eq_false_iff.2 hmiss
    exact hqhi c (by omega)

private theorem skipWsFast_eq_loop (s : String) (pos : Nat) : skipWsFast s pos = skipWsLoop s pos := by
  unfold skipWsFast; split; rotate_left; · rfl
  rename_i hgt; unfold skipWsLoop; split; rotate_left; · rfl
  rename_i hlt; unfold nextByte at hgt; rw [dite_eq_left hlt] at hgt
  rw [show isWsByte (strByteAt s pos hlt) = false by simp only [isWsByte, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact .inl (Nat.not_le.2 hgt)]; rfl

private theorem skipWsFast_spec (s : String) (pos : Nat) (cs : List Char) (hs : SplitAt s pos cs) : SplitAt s (skipWsFast s pos) (skipWs cs) := by
  rw [skipWsFast_eq_loop]
  have hhi (b : UInt8) (hb : b.toNat ≥ 128) : isWsByte b = false := by simp only [isWsByte, Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact .inl (show ¬ b.toNat ≤ 32 by omega)
  have hlo (c : Char) (hc : c.toNat ≤ 127) : isWsByte (UInt8.ofNat c.toNat) = isWs c := by
    rw [isWsByte, isWs, show (32 : UInt8) = UInt8.ofNat ' '.toNat from rfl, show (10 : UInt8) = UInt8.ofNat '\n'.toNat from rfl, show (9 : UInt8) = UInt8.ofNat '\t'.toNat from rfl, show (13 : UInt8) = UInt8.ofNat '\r'.toNat from rfl,
        asciiByte_beq_char c hc ' ' (by decide), asciiByte_beq_char c hc '\n' (by decide), asciiByte_beq_char c hc '\t' (by decide), asciiByte_beq_char c hc '\r' (by decide)]
    apply Bool.eq_iff_iff.2; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, UInt8.le_iff_toNat_le, u8_ofNat_toNat_le_127 hc]
    exact ⟨And.right, fun h => ⟨by rcases h with ((rfl | rfl) | rfl) | rfl <;> decide, h⟩⟩
  have hqhi (c : Char) (hgt : c.toNat > 127) : isWs c = false := by simp only [isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> (rintro rfl; exact absurd hgt (by decide))
  fun_induction skipWsLoop s pos generalizing cs with
  | case1 pos hlt hws ih => obtain ⟨rest, rfl, _, hwsC, hs1⟩ := (splitAt_ascii_pred hs hlt hhi hlo hqhi).1 hws; rw [skipWs, hwsC, ite_eq_left rfl]; exact ih rest hs1
  | case2 pos hlt hmiss => obtain ⟨c, rest, rfl, hnot⟩ := (splitAt_ascii_pred hs hlt hhi hlo hqhi).2 hmiss; rw [skipWs, hnot, ite_eq_right Bool.false_ne_true]; exact hs
  | case3 pos hge => obtain rfl := (splitAt_nil_iff hs).2 (by have := splitAt_le hs; omega); exact hs

private theorem parseDigitsFast_spec (s : String) (pos val cnt : Nat) (cs : List Char) (hs : SplitAt s pos cs) :
    (parseDigitsFast s pos val cnt).1 = (takeDigits cs).1.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) val ∧
    (parseDigitsFast s pos val cnt).2.1 = cnt + (takeDigits cs).1.length ∧ SplitAt s (parseDigitsFast s pos val cnt).2.2 (takeDigits cs).2 := by
  have hhi (b : UInt8) (hb : b.toNat ≥ 128) : isDigitByte b = false := by simp only [isDigitByte, Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; change ¬ b.toNat ≤ 57; omega
  have hlo (c : Char) (hc : c.toNat ≤ 127) : isDigitByte (UInt8.ofNat c.toNat) = isDigit c := Bool.eq_iff_iff.2 <| by simp only [isDigitByte, isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, u8_ofNat_toNat_le_127 hc]; rfl
  have hqhi (c : Char) (hgt : c.toNat > 127) : isDigit c = false := by simp only [isDigit, Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; change ¬ c.toNat ≤ 57; omega
  fun_induction parseDigitsFast s pos val cnt generalizing cs with
  | case1 pos val cnt hlt b hdig ih =>
      obtain ⟨rest, rfl, hle, hdigC, hs1⟩ := (splitAt_ascii_pred hs hlt hhi hlo hqhi).1 hdig
      have hsub : (b.toUInt32 - 48).toNat = b.toNat - 48 := by rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 (by rw [UInt8.toNat_toUInt32]; exact (isDigitByte_bounds hdig).1)), UInt8.toNat_toUInt32]; rfl
      have hrec := ih rest hs1; rw [hsub] at hrec; rw [takeDigits, hdigC, ite_eq_left rfl]; dsimp only
      rw [List.foldl_cons, char_ofNat_toNat_le_127 hle, hsub]; exact ⟨hrec.1, by simp [hrec.2.1]; omega, hrec.2.2⟩
  | case2 pos val cnt hlt b hmiss => obtain ⟨c, rest, rfl, hnd⟩ := (splitAt_ascii_pred hs hlt hhi hlo hqhi).2 hmiss; rw [takeDigits, hnd, ite_eq_right Bool.false_ne_true]; exact ⟨rfl, by simp, hs⟩
  | case3 pos val cnt hge => obtain rfl := (splitAt_nil_iff hs).2 (by have := splitAt_le hs; omega); exact ⟨rfl, by simp [takeDigits], hs⟩

private theorem takeDigits_len_le : ∀ cs : List Char, (takeDigits cs).1.length + (takeDigits cs).2.length = cs.length
  | [] => rfl | _ :: cs => by unfold takeDigits; split; (have := takeDigits_len_le cs; simp; omega); simp
private theorem stepAsc {s : String} {p : Nat} {cs : List Char} (t : Char) (hs : SplitAt s p cs) (hb : (nextByte s p == UInt8.ofNat t.toNat) = true)
    (ht : t.toNat ≤ 127 := by decide) (ht0 : t.toNat ≠ 0 := by decide) : ∃ r, cs = t :: r ∧ SplitAt s (p + 1) r := (splitAt_nextByte_eq hs ht ht0).1 hb
private theorem stepNe {s : String} {pos : Nat} {c : Char} {r : List Char} (t : Char) (hs : SplitAt s pos (c :: r))
    (hne : ¬ (nextByte s pos == UInt8.ofNat t.toNat) = true) (ht : t.toNat ≤ 127 := by decide) (ht0 : t.toNat ≠ 0 := by decide) :
    (c == t) = false := beq_eq_false_iff_ne.2 fun h => hne ((splitAt_nextByte_eq hs ht ht0).2 ⟨r, h ▸ rfl, splitAt_step_ascii_one hs (h ▸ ht)⟩)

private theorem parseSignFast_spec (allowPlus : Bool) (s : String) (p : Nat) (xs : List Char) (hxs : SplitAt s p xs) :
    ∃ xs1, SplitAt s (parseSignFast allowPlus s p).2 xs1 ∧ xs1.length ≤ xs.length ∧ (parseSigned allowPlus xs).1 = (parseSignFast allowPlus s p).1 ∧ (parseSigned allowPlus xs).2 = takeDigits xs1 := by
  unfold parseSignFast; dsimp only; split
  · obtain ⟨r, rfl, hs1⟩ := stepAsc '-' hxs ‹_›; exact ⟨r, hs1, Nat.le_succ _, rfl, rfl⟩
  · split
    · rcases Bool.and_eq_true_iff.1 ‹_› with ⟨hap, hb43⟩; obtain ⟨r, rfl, hs1⟩ := stepAsc '+' hxs hb43; exact ⟨r, hs1, Nat.le_succ _, by simp [parseSigned, hap], by simp [parseSigned, hap]⟩
    · refine ⟨xs, hxs, Nat.le_refl _, ?_⟩
      cases xs with | nil => exact ⟨rfl, rfl⟩ | cons c r =>
        simp [parseSigned, stepNe '-' hxs ‹_›, show (allowPlus && (c == '+')) = false by cases allowPlus; rfl; exact stepNe '+' hxs (by simpa only [Bool.true_and] using ‹_›)]

private theorem parseFracFast_spec (s : String) (pos val : Nat) (xs : List Char) (hxs : SplitAt s pos xs) :
    (parseFracFast s pos val).1 = (parseFrac xs).1.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) val ∧
    (parseFracFast s pos val).2.1 = (parseFrac xs).1.length ∧ SplitAt s (parseFracFast s pos val).2.2 (parseFrac xs).2 ∧ (parseFrac xs).2.length ≤ xs.length := by
  unfold parseFracFast; split
  · obtain ⟨r, rfl, hs1⟩ := stepAsc '.' hxs ‹_›; have hD := parseDigitsFast_spec s (pos + 1) val 0 r hs1; have := takeDigits_len_le r
    rw [parseFrac, beq_self_eq_true, ite_eq_left rfl]; exact ⟨hD.1, by simpa only [Nat.zero_add] using hD.2.1, hD.2.2, by simp only [List.length_cons]; omega⟩
  · rw [show parseFrac xs = ([], xs) by cases xs with | nil => rfl | cons c r => simp only [parseFrac, stepNe '.' hxs ‹_›, Bool.false_eq_true, ↓reduceIte]]; exact ⟨rfl, rfl, hxs, Nat.le_refl _⟩

private theorem parseExpFast_spec (s : String) (pos : Nat) (xs : List Char) (hxs : SplitAt s pos xs) :
    (parseExpFast s pos).1 = (parseExp xs).1 ∧ SplitAt s (parseExpFast s pos).2 (parseExp xs).2 ∧ (parseExp xs).2.length ≤ xs.length := by
  unfold parseExpFast; dsimp only; split
  · rename_i he; obtain ⟨c, r, rfl, hcE, hs1⟩ : ∃ c r, xs = c :: r ∧ (c == 'e' || c == 'E') = true ∧ SplitAt s (pos + 1) r := by
      rcases Bool.or_eq_true_iff.1 he with h1 | h1; (obtain ⟨r, hr, hs1⟩ := stepAsc 'e' hxs h1; exact ⟨'e', r, hr, rfl, hs1⟩); (obtain ⟨r, hr, hs1⟩ := stepAsc 'E' hxs h1; exact ⟨'E', r, hr, rfl, hs1⟩)
    have ⟨xs1, hsE1, hlenE1, heSgnEq, htdEEq⟩ := parseSignFast_spec true s (pos + 1) r hs1
    have hDE := parseDigitsFast_spec s (parseSignFast true s (pos + 1)).2 0 0 xs1 hsE1; have := takeDigits_len_le xs1
    rw [parseExp, hcE, ite_eq_left rfl]; dsimp only
    exact ⟨by rw [heSgnEq, show (parseSigned true r).2.1 = (takeDigits xs1).1 from congrArg Prod.fst htdEEq, digitsToInt, hDE.1],
      by rw [show (parseSigned true r).2.2 = (takeDigits xs1).2 from congrArg Prod.snd htdEEq]; exact hDE.2.2,
      by rw [show (parseSigned true r).2.2 = (takeDigits xs1).2 from congrArg Prod.snd htdEEq, List.length_cons]; omega⟩
  · rename_i he; rw [show parseExp xs = (0, xs) by cases xs with | nil => rfl | cons c r => simp only [parseExp, stepNe 'e' hxs fun h => he (Bool.or_eq_true_iff.2 (.inl h)), stepNe 'E' hxs fun h => he (Bool.or_eq_true_iff.2 (.inr h)), Bool.or_false, Bool.false_eq_true, ↓reduceIte]]; exact ⟨rfl, hxs, Nat.le_refl _⟩

private theorem parseNumFast_sound (s : String) (pos : Nat) (cs : List Char) (n : JsonNumber) (pos' : Nat) (hs : SplitAt s pos cs) (h : parseNumFast s pos = some (n, pos')) :
    ∃ rest, SplitAt s pos' rest ∧ rest.length + 1 ≤ cs.length ∧ parseNum cs = .ok (n, rest) := by
  unfold parseNumFast at h; dsimp only at h; have ⟨cs1, hs1, hlen1, hsgnEq, htd1Eq⟩ := parseSignFast_spec false s pos cs hs
  let p1 := (parseSignFast false s pos).2; let d1 := parseDigitsFast s p1 0 0
  have hD1 := parseDigitsFast_spec s p1 0 0 cs1 hs1; have := takeDigits_len_le cs1; split at h; cases h; rename_i hne0; cases h
  have hcntPos : 0 < (takeDigits cs1).1.length := by have h1 : d1.2.1 ≠ 0 := fun e => hne0 (beq_iff_eq.2 e); have h2 := hD1.2.1; change d1.2.1 = _ at h2; omega
  have hF := parseFracFast_spec s d1.2.2 d1.1 (takeDigits cs1).2 hD1.2.2
  have hE := parseExpFast_spec s (parseFracFast s d1.2.2 d1.1).2.2 (parseFrac (takeDigits cs1).2).2 hF.2.2.1
  refine ⟨(parseExp (parseFrac (takeDigits cs1).2).2).2, hE.2.1, by omega, ?_⟩
  unfold parseNum; dsimp only; have hp1b := congrArg Prod.fst htd1Eq; have hp1c := congrArg Prod.snd htd1Eq
  have hneEmpty : (parseSigned false cs).2.1.isEmpty = false := by rw [hp1b]; cases htd : (takeDigits cs1).1; rw [htd] at hcntPos; cases hcntPos; rfl
  rw [hneEmpty, ite_eq_right Bool.false_ne_true, hsgnEq, hp1b, hp1c, digitsToInt, List.foldl_append, ← hD1.1, ← hF.1, ← hF.2.1, ← hE.1]

private theorem parseStrAux_plain : ∀ (mid rest acc : List Char), (∀ c ∈ mid, isStrStopChar c = false) → parseStrAux acc (mid ++ rest) = parseStrAux (mid.reverse ++ acc) rest
  | [], _, _, _ => rfl
  | c :: mid, rest, acc, h => by
      have hc := h c List.mem_cons_self; simp only [isStrStopChar, Bool.or_eq_false_iff] at hc
      rw [List.cons_append]; conv => lhs; unfold parseStrAux parseStrStep
      rw [hc.1, hc.2, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      exact (parseStrAux_plain mid rest (c :: acc) fun x hx => h x (List.mem_cons_of_mem _ hx)).trans (by rw [List.reverse_cons, List.append_assoc, List.singleton_append])
private theorem parseStrAux_esc_ne_u (acc : List Char) (e : Char) (r : List Char) (hne : e ≠ 'u') :
    parseStrAux acc ('\\' :: e :: r) = (unescape e).elim (.error "invalid escape") fun ch => parseStrAux (ch :: acc) r := by
  conv => lhs; unfold parseStrAux parseStrStep; dsimp only; unfold parseStrStep; dsimp only
  simp only [beq_eq_false_iff_ne.2 hne, Bool.false_eq_true, ↓reduceIte]; rfl
private theorem isStrStopByte_hi (b : UInt8) (hb : b.toNat ≥ 128) : isStrStopByte b = false := by
  simp only [isStrStopByte, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> (rintro rfl; exact absurd hb (by decide))
private theorem isStrStopByte_lo (c : Char) (hc : c.toNat ≤ 127) : isStrStopByte (UInt8.ofNat c.toNat) = isStrStopChar c := by
  simp only [isStrStopByte, isStrStopChar, show (34 : UInt8) = UInt8.ofNat '"'.toNat from rfl, show (92 : UInt8) = UInt8.ofNat '\\'.toNat from rfl, asciiByte_beq_char c hc '"' (by decide), asciiByte_beq_char c hc '\\' (by decide)]
private theorem isStrStopChar_hi (c : Char) (hgt : c.toNat > 127) : isStrStopChar c = false := by
  simp only [isStrStopChar, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> (rintro rfl; exact absurd hgt (by decide))
private theorem stepHexByte {s : String} {pos : Nat} {cs : List Char} (hs : SplitAt s pos cs) (h16 : unhexByteVal (nextByte s pos) < 16) :
    ∃ r, cs = Char.ofNat (nextByte s pos).toNat :: r ∧ SplitAt s (pos + 1) r ∧ hexVal (Char.ofNat (nextByte s pos).toNat) = some (unhexByteVal (nextByte s pos)).toNat := by
  have ⟨hle, hhex⟩ := (unhexByteVal_spec _).1 h16
  have hpos : 0 < (nextByte s pos).toNat := by by_cases h0 : (nextByte s pos) = 0; rw [h0] at h16; exact absurd h16 (by decide); have : (nextByte s pos).toNat ≠ 0 := fun hz => h0 (u8_eq_of_toNat_eq hz); omega
  obtain ⟨r, hcs, hs'⟩ := splitAt_nextByte_pos hs hpos hle; exact ⟨r, hcs, hs', hhex⟩

private theorem parseStrEscLoop_sound (s : String) (pos : Nat) (cs accL : List Char) (res : String) (pos' : Nat)
    (hs : SplitAt s pos cs) (h : parseStrEscLoop s pos (String.ofList accL.reverse) = some (res, pos')) :
    ∃ rest, SplitAt s pos' rest ∧ rest.length + 1 ≤ cs.length ∧ parseStrAux accL cs = .ok (res, rest) := by
  induction hlen : cs.length using Nat.strongRecOn generalizing pos cs accL with | ind _ ih =>
    unfold parseStrEscLoop at h; have ⟨mid, rest, hcsEq, hmidNo, hscan, hsRest, hextr, hend⟩ := scanByteUntil_spec s isStrStopByte isStrStopChar isStrStopByte_hi isStrStopByte_lo isStrStopChar_hi cs pos hs; simp only [hscan] at h
    rcases hend with ⟨rfl, hendEq⟩ | ⟨c, tl, hlt, rfl, hcle, hqc, hb⟩
    · rw [dite_eq_right (by omega)] at h; cases h
    · rw [dite_eq_left hlt, show s.getUTF8Byte ⟨pos + utf8Len mid⟩ hlt = UInt8.ofNat c.toNat from hb] at h
      have hacc1 : (if pos < pos + utf8Len mid then String.ofList accL.reverse ++ String.Pos.Raw.extract s ⟨pos⟩ ⟨pos + utf8Len mid⟩ else String.ofList accL.reverse) = String.ofList (mid.reverse ++ accL).reverse := by
        rw [List.reverse_append, List.reverse_reverse]; cases mid with | nil => simp only [utf8Len_nil, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte, List.append_nil] | cons c0 _ => have := Char.utf8Size_pos c0; rw [ite_eq_left (by simp only [utf8Len_cons]; omega), hextr, ← String.ofList_append]
      have hpush (xs : List Char) (ch : Char) : (String.ofList xs.reverse).push ch = String.ofList (ch :: xs).reverse := by rw [str_push_eq, ← String.ofList_append, List.reverse_cons]
      rw [hacc1] at h; have hstep1 := splitAt_step_ascii_one hsRest hcle; have hplain := parseStrAux_plain mid (c :: tl) accL hmidNo
      split at h
      · rename_i h34; cases h; obtain rfl : c = '"' := beq_iff_eq.1 ((asciiByte_beq_char c hcle '"' (by decide)).symm.trans h34)
        exact ⟨tl, hstep1, by rw [← hlen, hcsEq, List.length_append, List.length_cons]; omega, by rw [hcsEq, hplain, parseStrAux, parseStrStep]; simp [Str.ofListFast_eq]⟩
      · rename_i h34; obtain rfl : c = '\\' := by have h2 : (c == '"') = false := Bool.eq_false_iff.2 fun ht => h34 ((asciiByte_beq_char c hcle '"' (by decide)).trans ht); simp only [isStrStopChar, h2, Bool.false_or] at hqc; exact beq_iff_eq.1 hqc
        split at h
        · rename_i h117; split at h; rotate_left; · cases h
          rename_i hhex; simp only [Bool.and_eq_true, decide_eq_true_eq] at hhex; obtain ⟨tl1, rfl, hs2⟩ := stepAsc 'u' hstep1 h117
          obtain ⟨tl2, rfl, hs3, hx0⟩ := stepHexByte hs2 hhex.1.1.1; obtain ⟨tl3, rfl, hs4, hx1⟩ := stepHexByte hs3 hhex.1.1.2
          obtain ⟨tl4, rfl, hs5, hx2⟩ := stepHexByte hs4 hhex.1.2; obtain ⟨tl5, rfl, hs6, hx3⟩ := stepHexByte hs5 hhex.2; rw [hpush] at h
          have ⟨outRest, hsOut, hlenOut, hauxOut⟩ := ih tl5.length (by rw [← hlen, hcsEq, List.length_append]; simp only [List.length_cons]; omega) (pos + utf8Len mid + 6) tl5 _ hs6 h rfl
          exact ⟨outRest, hsOut, by rw [← hlen, hcsEq, List.length_append]; simp only [List.length_cons]; omega, by rw [hcsEq, hplain, parseStrAux_u4]; simp only [hex4, hx0, hx1, hx2, hx3, bind, Option.bind, pure, Option.elim]; exact hauxOut⟩
        · cases hesc : unescapeJsonByte (nextByte s (pos + utf8Len mid + 1)) with | none => rw [hesc] at h; cases h | some ch =>
            rw [hesc] at h; dsimp only at h; have ⟨hposE, hleE, hneU, hescSpec⟩ := unescapeJsonByte_spec hesc
            obtain ⟨tl1, rfl, hs2⟩ := splitAt_nextByte_pos hstep1 hposE hleE; rw [hpush] at h
            have ⟨outRest, hsOut, hlenOut, hauxOut⟩ := ih tl1.length (by rw [← hlen, hcsEq, List.length_append]; simp only [List.length_cons]; omega) (pos + utf8Len mid + 2) tl1 _ hs2 h rfl
            exact ⟨outRest, hsOut, by rw [← hlen, hcsEq, List.length_append]; simp only [List.length_cons]; omega, by rw [hcsEq, hplain, parseStrAux_esc_ne_u _ _ _ hneU, hescSpec]; exact hauxOut⟩

private theorem parseStrFast_sound (s : String) (pos : Nat) (cs : List Char) (res : String) (pos' : Nat) (hs : SplitAt s pos cs) (h : parseStrFast s pos = some (res, pos')) :
    ∃ rest, SplitAt s pos' rest ∧ rest.length + 1 ≤ cs.length ∧ parseStr cs = .ok (res, rest) := by
  unfold parseStrFast at h; dsimp only at h; have ⟨mid, rest, hcsEq, hmidNo, hscan, hsRest, hextr, _⟩ := scanByteUntil_spec s isStrStopByte isStrStopChar isStrStopByte_hi isStrStopByte_lo isStrStopChar_hi cs pos hs; rw [hscan] at h; split at h
  · cases h; obtain ⟨tl, rfl, hs1⟩ := stepAsc '"' hsRest ‹_›
    exact ⟨tl, hs1, by rw [hcsEq, List.length_append, List.length_cons]; omega, by rw [parseStr, hcsEq, parseStrAux_plain mid ('"' :: tl) [] hmidNo, parseStrAux, parseStrStep, List.append_nil, List.reverse_reverse, hextr]; simp [Str.ofListFast_eq]⟩
  · split at h; exact parseStrEscLoop_sound s pos cs [] res pos' hs h; cases h

private theorem step4 {s : String} {p : Nat} {cs : List Char} (c0 c1 c2 c3 : Char) (hs : SplitAt s p cs)
    (hb : (nextByte s p == UInt8.ofNat c0.toNat && nextByte s (p + 1) == UInt8.ofNat c1.toNat && nextByte s (p + 2) == UInt8.ofNat c2.toNat && nextByte s (p + 3) == UInt8.ofNat c3.toNat) = true)
    (hc : c0.toNat ≤ 127 ∧ c0.toNat ≠ 0 ∧ c1.toNat ≤ 127 ∧ c1.toNat ≠ 0 ∧ c2.toNat ≤ 127 ∧ c2.toNat ≠ 0 ∧ c3.toNat ≤ 127 ∧ c3.toNat ≠ 0 := by decide) :
    ∃ r, cs = c0 :: c1 :: c2 :: c3 :: r ∧ SplitAt s (p + 4) r := by
  simp only [Bool.and_eq_true] at hb; obtain ⟨_, rfl, s1⟩ := stepAsc c0 hs hb.1.1.1 hc.1 hc.2.1; obtain ⟨_, rfl, s2⟩ := stepAsc c1 s1 hb.1.1.2 hc.2.2.1 hc.2.2.2.1
  obtain ⟨_, rfl, s3⟩ := stepAsc c2 s2 hb.1.2 hc.2.2.2.2.1 hc.2.2.2.2.2.1; obtain ⟨r, rfl, s4⟩ := stepAsc c3 s3 hb.2 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2; exact ⟨r, rfl, s4⟩

private theorem parseLitFast_sound (s : String) (pos : Nat) (cs : List Char) (j : Json) (pos' : Nat) (hs : SplitAt s pos cs) (h : parseLitFast s pos = some (j, pos')) :
    ∃ rest c0 r0, cs = c0 :: r0 ∧ (c0 = 'n' ∨ c0 = 't' ∨ c0 = 'f') ∧ SplitAt s pos' rest ∧ rest.length + 4 ≤ cs.length ∧ parseLit cs = .ok (j, rest) := by
  unfold parseLitFast at h; dsimp only at h
  split at h; · cases h; obtain ⟨r, rfl, sr⟩ := step4 'n' 'u' 'l' 'l' hs ‹_›; exact ⟨r, 'n', _, rfl, .inl rfl, sr, by simp, rfl⟩
  split at h; · cases h; obtain ⟨r, rfl, sr⟩ := step4 't' 'r' 'u' 'e' hs ‹_›; exact ⟨r, 't', _, rfl, .inr (.inl rfl), sr, by simp, rfl⟩
  split at h; · cases h; rcases Bool.and_eq_true_iff.1 ‹_› with ⟨h4, b4⟩; obtain ⟨_, rfl, s4⟩ := step4 'f' 'a' 'l' 's' hs h4; obtain ⟨r5, rfl, s5⟩ := stepAsc 'e' s4 b4; exact ⟨r5, 'f', _, rfl, .inr (.inr rfl), s5, by simp, rfl⟩
  cases h

abbrev ValSound {α : Type} (s : String) (cs : List Char) (v : α) (pos' k : Nat) (spec : Nat → List Char → Except String (α × List Char)) : Prop :=
  ∃ rest, SplitAt s pos' rest ∧ rest.length + k ≤ cs.length ∧ ∀ f, cs.length - rest.length ≤ f → spec f cs = .ok (v, rest)
abbrev AccSound {α : Type} (s : String) (cs : List Char) (acc xs : List α) (pos' : Nat) (spec : Nat → List Char → Except String (List α × List Char)) : Prop :=
  ∃ tail, xs = acc.reverse ++ tail ∧ ValSound s cs tail pos' 2 spec

private theorem parseContainerFast_sound {α : Type} (s : String) (closeC : Char) (empty : Json) (wrap : List α → Json)
    (pItemsFast : Nat → Nat → List α → Option (List α × Nat)) (pItems : Nat → Nat → List Char → Except String (List α × List Char))
    (ihItems : ∀ budget pos cs acc xs pos', SplitAt s pos cs → pItemsFast budget pos acc = some (xs, pos') → AccSound s cs acc xs pos' (fun f => pItems f budget))
    (budget pos : Nat) (r0 : List Char) (j : Json) (pos' : Nat) (hs1 : SplitAt s pos r0)
    (h : parseContainerFast (UInt8.ofNat closeC.toNat) empty wrap pItemsFast s budget pos = some (j, pos'))
    (hClose : closeC.toNat ≤ 127 := by decide) (hClose0 : closeC.toNat ≠ 0 := by decide) :
    ValSound s r0 j pos' 1 (fun f => parseContainer closeC empty wrap (pItems f) budget) := by
  cases budget with | zero => cases h | succ b' =>
    unfold parseContainerFast at h; dsimp only at h; have hs2 := skipWsFast_spec s pos r0 hs1; have hws1Len := skipWs_len_le r0
    split at h
    · cases h; obtain ⟨rest, hws1Eq, hsRest⟩ := stepAsc closeC hs2 ‹_› hClose hClose0; rw [hws1Eq, List.length_cons] at hws1Len
      exact ⟨rest, hsRest, by omega, fun f _ => by unfold parseContainer; dsimp only; rw [hws1Eq]; simp⟩
    · cases hp : pItemsFast b' (skipWsFast s pos) [] with | none => rw [hp] at h; cases h | some xp =>
        rcases xp with ⟨xs, p2⟩; rw [hp] at h; cases h
        have ⟨t, hte, rest, hsRest, hlenR, hspec⟩ := ihItems b' _ (skipWs r0) [] xs pos' hs2 hp; rw [List.reverse_nil, List.nil_append] at hte; subst hte
        cases hws1Eq : skipWs r0 with | nil => rw [hws1Eq, List.length_nil] at hlenR; omega | cons c1 r1 =>
          have hneC := stepNe closeC (hws1Eq ▸ hs2) ‹_› hClose hClose0
          exact ⟨rest, hsRest, by omega, fun f hf => by dsimp only; unfold parseContainer; dsimp only; rw [hws1Eq]; dsimp only; rw [hneC, ite_eq_right Bool.false_ne_true, ← hws1Eq, show pItems f b' (skipWs r0) = _ from hspec f (by omega)]; rfl⟩

private theorem parseSepTail_sound {α : Type} (s : String) (closeC : Char) (err : String) (v : α) (acc xs : List α) (p1 pos' : Nat) (cs cs1 : List Char)
    (stepSpec : Nat → List Char → Except String (α × List Char)) (recSpec : Nat → List Char → Except String (List α × List Char)) (recFast : Nat → List α → Option (List α × Nat))
    (hstep : ∀ f' c, recSpec (f' + 1) c = parseSep closeC err (stepSpec f') (recSpec f') c) (hrecSkip : ∀ f c, recSpec f (skipWs c) = recSpec f c)
    (hs1 : SplitAt s p1 cs1) (hlen1 : cs1.length + 1 ≤ cs.length) (hvSpec : ∀ f, cs.length - cs1.length ≤ f → stepSpec f cs = .ok (v, cs1))
    (ihRec : ∀ pos cs' acc' xs' p', SplitAt s pos cs' → recFast pos acc' = some (xs', p') → AccSound s cs' acc' xs' p' recSpec)
    (h : parseSepTailFast (UInt8.ofNat closeC.toNat) recFast s v acc p1 = some (xs, pos'))
    (hClose : closeC.toNat ≤ 127 := by decide) (hClose0 : closeC.toNat ≠ 0 := by decide) (hneC : closeC ≠ ',' := by decide) :
    AccSound s cs acc xs pos' recSpec := by
  unfold parseSepTailFast at h; dsimp only at h; have hs2 := skipWsFast_spec s p1 cs1 hs1; have hwsLen := skipWs_len_le cs1
  split at h
  · obtain ⟨r2, hwsEq, hs3⟩ := stepAsc ',' hs2 ‹_›; rw [hwsEq, List.length_cons] at hwsLen
    have ⟨tailR, hxsEq, rest, hsRest, hlenR, hspecR⟩ := ihRec _ r2 (v :: acc) xs pos' hs3 h
    exact ⟨v :: tailR, by rw [hxsEq, List.reverse_cons, List.append_assoc, List.singleton_append], rest, hsRest, by omega, fun f hf => by
      cases f with | zero => omega | succ f' => rw [hstep]; unfold parseSep; rw [hvSpec f' (by omega)]; dsimp only [Except.bind]; rw [hwsEq]; simp only [beq_self_eq_true, ↓reduceIte, hrecSkip, hspecR f' (by omega), Except.map]⟩
  · split at h; rotate_left; · cases h
    cases h; obtain ⟨rest, hwsEq, hsRest⟩ := stepAsc closeC hs2 ‹_› hClose hClose0; rw [hwsEq, List.length_cons] at hwsLen
    exact ⟨[v], by simp, rest, hsRest, by omega, fun f hf => by
      cases f with | zero => omega | succ f' => rw [hstep]; unfold parseSep; rw [hvSpec f' (by omega)]; dsimp only [Except.bind]; rw [hwsEq]; simp only [beq_eq_false_iff_ne.2 hneC, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]⟩

private theorem numStart_char_props {b : UInt8} (hnum : (b == 45 || isDigitByte b) = true) :
    0 < b.toNat ∧ b.toNat ≤ 127 ∧ (let c0 := Char.ofNat b.toNat; (c0 == '"') = false ∧ (c0 == '[') = false ∧ (c0 == '{') = false ∧ (c0 == '-' || isDigit c0) = true) := by
  have hr : b.toNat = 45 ∨ (48 ≤ b.toNat ∧ b.toNat ≤ 57) := (Bool.or_eq_true_iff.1 hnum).elim (fun h => .inl (by rw [beq_iff_eq.1 h]; rfl)) (fun h => .inr (isDigitByte_bounds h))
  have hc : (Char.ofNat b.toNat).toNat = b.toNat := char_ofNat_toNat_le_127 (by omega)
  have hne (t : Char) (ht : t.toNat ≠ 45 ∧ (t.toNat < 48 ∨ 57 < t.toNat)) : (Char.ofNat b.toNat == t) = false := beq_eq_false_iff_ne.2 fun h => by have := congrArg Char.toNat h; omega
  refine ⟨by omega, by omega, hne '"' (by decide), hne '[' (by decide), hne '{' (by decide), Bool.or_eq_true_iff.2 (hr.elim (fun h => .inl (beq_iff_eq.2 (Char.ext (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hc.trans h)))))) (fun h => .inr (by simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq]; change 48 ≤ (Char.ofNat b.toNat).toNat ∧ (Char.ofNat b.toNat).toNat ≤ 57; omega)))⟩

private theorem parseFast_sound_all (s : String) (fuel : Nat) :
    (∀ budget pos cs j pos', SplitAt s pos cs → parseValFast s fuel budget pos = some (j, pos') → ValSound s cs j pos' 1 (fun f => parseVal f budget)) ∧
    (∀ budget pos cs acc xs pos', SplitAt s pos cs → parseElemsFast s fuel budget pos acc = some (xs, pos') → AccSound s cs acc xs pos' (fun f => parseElems f budget)) ∧
    (∀ budget pos cs acc ms pos', SplitAt s pos cs → parseMembersFast s fuel budget pos acc = some (ms, pos') → AccSound s cs acc ms pos' (fun f => parseMembers f budget)) := by
  induction fuel with
  | zero => exact ⟨(fun _ _ _ _ _ _ h => by unfold parseValFast at h; cases h), (fun _ _ _ _ _ _ _ h => by unfold parseElemsFast at h; cases h), (fun _ _ _ _ _ _ _ h => by unfold parseMembersFast at h; cases h)⟩
  | succ fuel' ih =>
      obtain ⟨ihV, ihE, ihM⟩ := ih; refine ⟨?_, ?_, ?_⟩
      · intro budget pos cs j pos' hs h; unfold parseValFast at h; dsimp only at h; have hs0 := skipWsFast_spec s pos cs hs; have hwsLen := skipWs_len_le cs
        split at h
        · obtain ⟨r0, hwsEq, hs1⟩ := stepAsc '"' hs0 ‹_›; rw [hwsEq, List.length_cons] at hwsLen
          cases hp : parseStrFast s (skipWsFast s pos + 1) with | none => rw [hp] at h; cases h | some sp =>
            rcases sp with ⟨sv, p1⟩; rw [hp] at h; cases h; have ⟨rest, hsRest, hlenR, hspec⟩ := parseStrFast_sound s _ r0 sv pos' hs1 hp
            exact ⟨rest, hsRest, by omega, fun f hf => by cases f with | zero => omega | succ _ => dsimp only; unfold parseVal; rw [hwsEq]; simp only [beq_self_eq_true, ↓reduceIte, hspec, Except.map]⟩
        · split at h
          · obtain ⟨r0, hwsEq, hs1⟩ := stepAsc '[' hs0 ‹_›; rw [hwsEq, List.length_cons] at hwsLen
            have ⟨rest, hsRest, hlenR, hspec⟩ := parseContainerFast_sound s ']' (.arr []) .arr (parseElemsFast s fuel') parseElems ihE budget _ r0 j pos' hs1 h
            exact ⟨rest, hsRest, by omega, fun f hf => by cases f with | zero => omega | succ f' => dsimp only; unfold parseVal; rw [hwsEq]; dsimp only; rw [show ('[' == '"') = false from rfl, beq_self_eq_true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]; exact hspec f' (by omega)⟩
          · split at h
            · obtain ⟨r0, hwsEq, hs1⟩ := stepAsc '{' hs0 ‹_›; rw [hwsEq, List.length_cons] at hwsLen
              have ⟨rest, hsRest, hlenR, hspec⟩ := parseContainerFast_sound s '}' (.obj []) .obj (parseMembersFast s fuel') parseMembers ihM budget _ r0 j pos' hs1 h
              exact ⟨rest, hsRest, by omega, fun f hf => by cases f with | zero => omega | succ f' => dsimp only; unfold parseVal; rw [hwsEq]; dsimp only; rw [show ('{' == '"') = false from rfl, show ('{' == '[') = false from rfl, beq_self_eq_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]; exact hspec f' (by omega)⟩
            · split at h
              · rename_i hnum; cases hp : parseNumFast s (skipWsFast s pos) with | none => rw [hp] at h; cases h | some np =>
                  rcases np with ⟨nv, p1⟩; rw [hp] at h; cases h; have ⟨hposB, hleB, hc⟩ := numStart_char_props hnum; obtain ⟨r0, hwsEq, _⟩ := splitAt_nextByte_pos hs0 hposB hleB
                  have ⟨rest, hsRest, hlenR, hspec⟩ := parseNumFast_sound s (skipWsFast s pos) (skipWs cs) nv pos' hs0 hp
                  exact ⟨rest, hsRest, by omega, fun f hf => by cases f with | zero => omega | succ _ => dsimp only; unfold parseVal; rw [hwsEq]; dsimp only; rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, ← hwsEq, hspec]; rfl⟩
              · have ⟨rest, c0, r0, hwsEq, hcLit, hsRest, hlenR, hspec⟩ := parseLitFast_sound s (skipWsFast s pos) (skipWs cs) j pos' hs0 h
                exact ⟨rest, hsRest, by omega, fun f hf => by cases f with | zero => omega | succ _ => dsimp only; unfold parseVal; rw [hwsEq]; dsimp only; rcases hcLit with rfl | rfl | rfl <;> (rw [show (_ == '"') = false from rfl, show (_ == '[') = false from rfl, show (_ == '{') = false from rfl, show (_ == '-' || isDigit _) = false from rfl, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ← hwsEq]; exact hspec)⟩
      · intro budget pos cs acc xs pos' hs h; unfold parseElemsFast at h; cases hv : parseValFast s fuel' budget pos with | none => rw [hv] at h; cases h | some vp =>
          rcases vp with ⟨v, p1⟩; rw [hv] at h; have ⟨cs1, hs1, hlen1, hvSpec⟩ := ihV budget pos cs v p1 hs hv
          exact parseSepTail_sound s ']' "expected ',' or ']'" v acc xs p1 pos' cs cs1 (fun f => parseVal f budget) (fun f => parseElems f budget) (parseElemsFast s fuel' budget) (fun _ _ => rfl) (fun f => parseElems_skipWs f budget) hs1 hlen1 hvSpec (ihE budget) h
      · intro budget pos cs acc ms pos' hs h; unfold parseMembersFast at h; dsimp only at h; have hs0 := skipWsFast_spec s pos cs hs; have hws0Len := skipWs_len_le cs
        split at h; rotate_left; · cases h
        obtain ⟨r0, hws0Eq, hs1⟩ := stepAsc '"' hs0 ‹_›; rw [hws0Eq, List.length_cons] at hws0Len
        cases hk : parseStrFast s (skipWsFast s pos + 1) with | none => rw [hk] at h; cases h | some kp =>
          rcases kp with ⟨k, p1⟩; rw [hk] at h; dsimp only at h; have ⟨cs1, hs2, hlenK, hkSpec⟩ := parseStrFast_sound s _ r0 k p1 hs1 hk; have hs3 := skipWsFast_spec s p1 cs1 hs2; have hws1Len := skipWs_len_le cs1
          split at h; rotate_left; · cases h
          obtain ⟨r2, hws1Eq, hs4⟩ := stepAsc ':' hs3 ‹_›; rw [hws1Eq, List.length_cons] at hws1Len
          cases hv : parseValFast s fuel' budget (skipWsFast s p1 + 1) with | none => rw [hv] at h; cases h | some vp =>
            rcases vp with ⟨v, p3⟩; rw [hv] at h; have ⟨cs3, hs6, hlenV, hvSpec⟩ := ihV budget _ r2 v p3 hs4 hv
            exact parseSepTail_sound s '}' "expected ',' or '}'" (k, v) acc ms p3 pos' cs cs3 (fun f => parseMember (parseVal f budget)) (fun f => parseMembers f budget) (parseMembersFast s fuel' budget)
              (fun _ _ => rfl) (fun f => parseMembers_skipWs f budget) hs6 (by omega)
              (fun f hf => by simp only [parseMember, hws0Eq, hkSpec, Except.bind, hws1Eq, parseVal_skipWs, hvSpec f (by omega), Except.map]) (ihM budget) h

end Json

abbrev parseFast (s : String) (maxDepth : Nat := 64) : Except String Json := Json.parseFast s maxDepth

@[csimp] theorem parse_eq_parseFast : @Qed.parse = @Qed.parseFast := by
  funext s maxDepth; unfold parseFast Json.parseFast
  cases h : Json.parseValFast s (s.utf8ByteSize + 1) maxDepth 0 with | none => rfl | some jp =>
    rcases jp with ⟨j, pos'⟩; dsimp only; split; rotate_left; · rfl
    rename_i hend; have ⟨rest, hsRest, _, hspec⟩ := (Json.parseFast_sound_all s (s.utf8ByteSize + 1)).1 maxDepth 0 s.toList j pos' (splitAt_zero s) h
    have hnil := (splitAt_nil_iff (Json.skipWsFast_spec s pos' rest hsRest)).2 (beq_iff_eq.1 hend)
    unfold parse; dsimp only; rw [Str.toChars_eq_toList, show parseVal (s.toList.length + 1) maxDepth s.toList = _ from hspec (s.toList.length + 1) (by omega)]; dsimp only [Except.bind]; rw [hnil]; rfl
@[cbv_eval] theorem Json.parseFast_eq (s : String) (maxDepth : Nat) : Json.parseFast s maxDepth = Json.parse s maxDepth :=
  (congrFun (congrFun parse_eq_parseFast s) maxDepth).symm

def takeDigitsAcc (acc : List Char) : List Char → List Char × List Char
  | c :: cs => if isDigit c then takeDigitsAcc (c :: acc) cs else (acc.reverse, c :: cs)
  | [] => (acc.reverse, [])

private theorem takeDigitsAcc_eq : ∀ (cs acc : List Char), takeDigitsAcc acc cs = (acc.reverse ++ (takeDigits cs).1, (takeDigits cs).2)
  | [], acc => by simp [takeDigitsAcc, takeDigits]
  | c :: cs, acc => by
      unfold takeDigitsAcc takeDigits
      cases hd : isDigit c
      · simp
      · simp only [↓reduceIte, takeDigitsAcc_eq cs (c :: acc)]
        cases takeDigits cs with
        | mk ds r => simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

def takeDigitsFast (cs : List Char) : List Char × List Char := takeDigitsAcc [] cs

@[csimp] theorem takeDigits_eq_fast : @takeDigits = @takeDigitsFast := by
  funext cs; simp [takeDigitsFast, takeDigitsAcc_eq]

mutual
  def parseValAcc : Nat → Nat → List Char → Except String (Json × List Char)
    | 0, _, _ => .error "out of fuel"
    | fuel + 1, budget, cs => match skipWs cs with
      | [] => .error "unexpected end of input"
      | c :: r =>
          if c == '"' then (parseStr r).map fun (s, r') => (.str s, r')
          else if c == '[' then
            match budget with
            | 0 => .error "maximum depth exceeded"
            | b + 1 => match skipWs r with
              | [] => .error "unexpected end of input"
              | c' :: r' => if c' == ']' then .ok (.arr [], r') else (parseElemsAcc fuel b (c' :: r') []).map fun (xs, r'') => (.arr xs, r'')
          else if c == '{' then
            match budget with
            | 0 => .error "maximum depth exceeded"
            | b + 1 => match skipWs r with
              | [] => .error "unexpected end of input"
              | c' :: r' => if c' == '}' then .ok (.obj [], r') else (parseMembersAcc fuel b (c' :: r') []).map fun (ms, r'') => (.obj ms, r'')
          else if c == '-' || isDigit c then (parseNum (c :: r)).map fun (n, r') => (.num n, r')
          else parseLit (c :: r)
  def parseElemsAcc : Nat → Nat → List Char → List Json → Except String (List Json × List Char)
    | 0, _, _, _ => .error "out of fuel"
    | fuel + 1, budget, cs, acc =>
        match parseValAcc fuel budget cs with
        | .error e => .error e
        | .ok (v, r) => match skipWs r with
          | [] => .error "expected ',' or ']'"
          | c :: r' =>
              if c == ',' then parseElemsAcc fuel budget (skipWs r') (v :: acc)
              else if c == ']' then .ok ((v :: acc).reverse, r')
              else .error "expected ',' or ']'"
  def parseMembersAcc : Nat → Nat → List Char → List (String × Json) → Except String (List (String × Json) × List Char)
    | 0, _, _, _ => .error "out of fuel"
    | fuel + 1, budget, cs, acc =>
        match parseMember (parseValAcc fuel budget) cs with
        | .error e => .error e
        | .ok (kv, r) => match skipWs r with
          | [] => .error "expected ',' or '}'"
          | c :: r' =>
              if c == ',' then parseMembersAcc fuel budget (skipWs r') (kv :: acc)
              else if c == '}' then .ok ((kv :: acc).reverse, r')
              else .error "expected ',' or '}'"
end

def parseSlowAcc (s : String) (maxDepth : Nat := 64) : Except String Json :=
  let cs := Str.toChars s
  match parseValAcc (cs.length + 1) maxDepth cs with
  | .error e => .error e
  | .ok (j, r) => if (skipWs r).isEmpty then .ok j else .error "trailing characters"

private theorem parseValAcc_eq_all (fuel : Nat) :
    (∀ budget cs, parseValAcc fuel budget cs = parseVal fuel budget cs) ∧
    (∀ budget cs acc, parseElemsAcc fuel budget cs acc = (parseElems fuel budget cs).map fun (xs, r) => (acc.reverse ++ xs, r)) ∧
    (∀ budget cs acc, parseMembersAcc fuel budget cs acc = (parseMembers fuel budget cs).map fun (ms, r) => (acc.reverse ++ ms, r)) := by
  induction fuel with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ f ih =>
      obtain ⟨ihV, ihE, ihM⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro budget cs; unfold parseValAcc parseVal
        cases skipWs cs with
        | nil => rfl
        | cons c r =>
            dsimp only
            by_cases h1 : (c == '"') = true; · rw [ite_eq_left h1, ite_eq_left h1]
            rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : (c == '[') = true
            · rw [ite_eq_left h2, ite_eq_left h2]
              cases budget with
              | zero => rfl
              | succ b =>
                  unfold parseContainer; dsimp only; cases skipWs r with
                  | nil => rfl
                  | cons c' r' =>
                      dsimp only; by_cases hcl : (c' == ']') = true
                      · rw [ite_eq_left hcl, ite_eq_left hcl]
                      · rw [ite_eq_right hcl, ite_eq_right hcl, ihE]
                        cases parseElems f b (c' :: r') with
                        | error _ => rfl
                        | ok xsr => rcases xsr with ⟨xs, r''⟩; rfl
            rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : (c == '{') = true
            · rw [ite_eq_left h3, ite_eq_left h3]
              cases budget with
              | zero => rfl
              | succ b =>
                  unfold parseContainer; dsimp only; cases skipWs r with
                  | nil => rfl
                  | cons c' r' =>
                      dsimp only; by_cases hcl : (c' == '}') = true
                      · rw [ite_eq_left hcl, ite_eq_left hcl]
                      · rw [ite_eq_right hcl, ite_eq_right hcl, ihM]
                        cases parseMembers f b (c' :: r') with
                        | error _ => rfl
                        | ok msr => rcases msr with ⟨ms, r''⟩; rfl
            rw [ite_eq_right h3, ite_eq_right h3]
      · intro budget cs acc; unfold parseElemsAcc parseElems parseSep
        rw [ihV]; cases parseVal f budget cs with
        | error _ => rfl
        | ok vr =>
            rcases vr with ⟨v, r⟩; dsimp only [Except.bind]
            cases skipWs r with
            | nil => rfl
            | cons c r' =>
                dsimp only
                by_cases hcom : (c == ',') = true
                · rw [ite_eq_left hcom, ite_eq_left hcom, ihE]
                  cases parseElems f budget (skipWs r') with
                  | error _ => rfl
                  | ok vsr => rcases vsr with ⟨vs, r''⟩; simp only [Except.map, List.reverse_cons, List.append_assoc, List.singleton_append]
                · rw [ite_eq_right hcom, ite_eq_right hcom]
                  by_cases hcl : (c == ']') = true
                  · rw [ite_eq_left hcl, ite_eq_left hcl]; simp only [Except.map, List.reverse_cons]
                  · rw [ite_eq_right hcl, ite_eq_right hcl]; rfl
      · intro budget cs acc; unfold parseMembersAcc parseMembers parseSep
        rw [show parseValAcc f budget = parseVal f budget from funext (ihV budget)]
        cases parseMember (parseVal f budget) cs with
        | error _ => rfl
        | ok kvr =>
            rcases kvr with ⟨kv, r⟩; dsimp only [Except.bind]
            cases skipWs r with
            | nil => rfl
            | cons c r' =>
                dsimp only
                by_cases hcom : (c == ',') = true
                · rw [ite_eq_left hcom, ite_eq_left hcom, ihM]
                  cases parseMembers f budget (skipWs r') with
                  | error _ => rfl
                  | ok msr => rcases msr with ⟨ms, r''⟩; simp only [Except.map, List.reverse_cons, List.append_assoc, List.singleton_append]
                · rw [ite_eq_right hcom, ite_eq_right hcom]
                  by_cases hcl : (c == '}') = true
                  · rw [ite_eq_left hcl, ite_eq_left hcl]; simp only [Except.map, List.reverse_cons]
                  · rw [ite_eq_right hcl, ite_eq_right hcl]; rfl

@[csimp] theorem parseSlow_eq_acc : @parseSlow = @parseSlowAcc := by
  funext s maxDepth; unfold parseSlow parseSlowAcc; dsimp only
  rw [(parseValAcc_eq_all _).1]
  cases parseVal ((Str.toChars s).length + 1) maxDepth (Str.toChars s) with
  | error _ => rfl
  | ok jr => rcases jr with ⟨j, r⟩; rfl

instance : Repr Json where reprPrec j _ := Std.Format.text j.render

def Json.bool? : Json → Option Bool                   | .bool b => some b | _ => none
def Json.str?  : Json → Option String                 | .str s  => some s | _ => none
def Json.num?  : Json → Option JsonNumber             | .num n  => some n | _ => none
def Json.arr?  : Json → Option (List Json)            | .arr es => some es | _ => none
def Json.obj?  : Json → Option (List (String × Json)) | .obj ms => some ms | _ => none
def Json.object (entries : Array (String × Json)) : Json := .obj entries.toList
def Json.array  (entries : Array Json) : Json := .arr entries.toList
@[noinline] def Json.field (j : Json) (key : String) : Except String Json :=
  match j with | .obj ms => (ms.foldl (fun acc kv => if kv.1 == key then some kv.2 else acc) none).elim (.error s!"missing key '{key}'") .ok | _ => .error "expected an object"
@[noinline] def Json.get? (j : Json) (key : String) : Option Json := (j.field key).toOption
def Json.strAt? (j : Json) (k : String) : Option String := (j.get? k).bind (·.str?)
def Json.strAtD (j : Json) (k : String) (d : String := "") : String := (j.strAt? k).getD d
def Json.boolAt? (j : Json) (k : String) : Option Bool := (j.get? k).bind (·.bool?)
def Json.natAt? (j : Json) (k : String) : Option Nat := (j.get? k).bind (·.num?) |>.bind fun n => n.toInt?.bind fun i => if 0 ≤ i then some i.toNat else none
def Json.arrAt (j : Json) (k : String) : List Json := ((j.get? k).bind (·.arr?)).getD []
/-- Walks a dot-separated path (object keys and numeric array indices, e.g. `"choices.0.delta.content"`). -/
def Json.atPath (j : Json) (path : String) : Option Json :=
  (Str.splitChar path '.').foldlM (init := j) fun cur seg => match cur with | .arr es => (Str.parseNat? seg).bind (es[·]?) | .obj _ => cur.get? seg | _ => none
def Json.pathStr? (j : Json) (path : String) : Option String := (j.atPath path).bind (·.str?)
def Json.path? (raw : String) (path : String) : Option Json := (Json.parse raw).toOption.bind (·.atPath path)
def Json.pathStr (raw : String) (path : String) (default : String := "") : String := ((Json.path? raw path).bind (·.str?)).getD default

class ToJson (α : Type) where toJson : α → Json
class FromJson (α : Type) where fromJson : Json → Except String α
export ToJson (toJson)
export FromJson (fromJson)

instance : ToJson Unit := ⟨fun _ => .arr []⟩
instance : FromJson Unit := ⟨fun | .arr [] => .ok () | _ => .error "expected []"⟩
instance : ToJson Json := ⟨id⟩
instance : FromJson Json := ⟨.ok⟩
instance : ToJson JsonNumber := ⟨.num⟩
instance : FromJson JsonNumber := ⟨fun j => j.num?.elim (.error "expected a number") .ok⟩
instance : ToJson Bool := ⟨.bool⟩
instance : FromJson Bool := ⟨fun j => j.bool?.elim (.error "expected a boolean") .ok⟩
instance : ToJson String := ⟨.str⟩
instance : FromJson String := ⟨fun j => j.str?.elim (.error "expected a string") .ok⟩
instance : ToJson Int := ⟨fun i => .num ⟨i, 0⟩⟩
instance : FromJson Int := ⟨fun | .num n => n.toInt?.elim (.error "expected an integer") .ok | _ => .error "expected an integer"⟩
instance : ToJson Nat := ⟨fun n => .num ⟨(n : Int), 0⟩⟩
instance : FromJson Nat := ⟨fun | .num n => n.toInt?.elim (.error "expected an integer") fun m => if 0 ≤ m then .ok m.toNat else .error "expected a non-negative integer" | _ => .error "expected a natural number"⟩
instance : ToJson Float := ⟨fun f => (Json.parse (toString f)).toOption.getD (.num ⟨0, 0⟩)⟩
instance : FromJson Float := ⟨fun
  | .num n =>
      if n.exponent.natAbs ≤ 400 then
        let mag := Float.ofScientific n.mantissa.natAbs (n.exponent < 0) n.exponent.natAbs
        .ok (if n.mantissa < 0 then -mag else mag)
      else .error "float exponent out of range"
  | _ => .error "expected a number"⟩
section
variable {α β : Type}
instance [ToJson α] : ToJson (List α) := ⟨fun xs => .arr (xs.map toJson)⟩
instance [FromJson α] : FromJson (List α) := ⟨fun | .arr es => es.mapM fromJson | _ => .error "expected an array"⟩
instance [ToJson α] : ToJson (Array α) := ⟨fun xs => .arr (xs.toList.map toJson)⟩
instance [FromJson α] : FromJson (Array α) := ⟨fun j => (fromJson j : Except String (List α)).map List.toArray⟩
instance [ToJson α] : ToJson (Option α) := ⟨fun a => a.elim .null toJson⟩
instance [FromJson α] : FromJson (Option α) := ⟨fun | .null => .ok none | j => (fromJson j : Except String α).map some⟩
instance [ToJson α] [ToJson β] : ToJson (α × β) := ⟨fun (a, b) => .arr [toJson a, toJson b]⟩
instance [FromJson α] [FromJson β] : FromJson (α × β) := ⟨fun | .arr [ja, jb] => (fromJson ja).bind fun a => (fromJson jb).map (a, ·) | _ => .error "expected a 2-element array"⟩
instance [ToJson α] [ToJson β] : ToJson (Sum α β) := ⟨fun | .inl a => .arr [.num ⟨0, 0⟩, toJson a] | .inr b => .arr [.num ⟨1, 0⟩, toJson b]⟩
instance [FromJson α] [FromJson β] : FromJson (Sum α β) := ⟨fun | .arr [.num ⟨0, 0⟩, ja] => (fromJson ja : Except String α).map .inl | .arr [.num ⟨1, 0⟩, jb] => (fromJson jb : Except String β).map .inr | _ => .error "expected a tagged sum array"⟩
end

class FromJsonField (α : Type) where fromField : Json → String → Except String α
export FromJsonField (fromField)
@[noinline, nospecialize] def fromFieldVal [FromJson α] (key : String) (v : Json) : Except String α :=
  match (fromJson v : Except String α) with | .ok a => .ok a | .error e => .error s!"{key}: {e}"
instance (priority := low) [FromJson α] : FromJsonField α where fromField j key := (j.field key).bind (fromFieldVal key)
instance [FromJson α] : FromJsonField (Option α) where
  fromField j key := match j.get? key with | none | some .null => .ok none | some v => (fromFieldVal key v).map some

@[noinline, nospecialize] def jsonObjFromField {α : Type} [FromJsonField α] (j : Json) (k : String) : Except String α := fromField j k
@[noinline, nospecialize] def jsonObjToJson {α : Type} [ToJson α] (v : α) : Json := toJson v

declare_syntax_cat jsonObjField
syntax ident (" := " term)? : jsonObjField
syntax "json_obj_codec% " (&"private ")? ident " [" jsonObjField,* "]" (" validate " term)? : command

macro_rules
  | `(json_obj_codec% $[private%$p?]? $ty:ident [$fs:jsonObjField,*] $[validate $val?:term]?) => do
      let rows ← fs.getElems.mapM fun f => do
        let `(jsonObjField| $id:ident $[:= $d?:term]?) := f | Lean.Macro.throwUnsupported
        let k := Lean.Syntax.mkStrLit id.getId.eraseMacroScopes.toString
        let decVal ← match d? with | some d => `((← Qed.jsonObjFromField (α := Option _) j $k).getD $d) | none => `(← Qed.jsonObjFromField j $k)
        pure (← `(($k, Qed.jsonObjToJson v.$id)), id, decVal)
      let encItems := rows.map (·.1); let decFields := rows.map (·.2.1); let decVals := rows.map (·.2.2)
      let toFnId := Lean.mkIdentFrom ty (ty.getId ++ `_toJsonCodec); let fromFnId := Lean.mkIdentFrom ty (ty.getId ++ `_fromJsonCodec)
      let recExpr ← `(({ $[$decFields:ident := $decVals:term],* } : $ty))
      let fromBody ← match val? with | some vfn => `(do let r := $recExpr; let () ← ($vfn:term) r; return r) | none => `(do return $recExpr)
      let mkInst (cls body : Lean.TSyntax `term) (low : Bool := false) :=
        if low then `(command| $[private%$p?]? instance (priority := low) : $cls := ⟨$body⟩) else `(command| $[private%$p?]? instance : $cls := ⟨$body⟩)
      return Lean.mkNullNode #[
        ← `(command| @[noinline] $[private%$p?]? def $toFnId (v : $ty) : Qed.Json := Qed.Json.obj [$[$encItems:term],*]),
        ← `(command| @[noinline] $[private%$p?]? def $fromFnId (j : Qed.Json) : Except String $ty := $fromBody),
        ← mkInst (← `(Qed.ToJson $ty)) toFnId, ← mkInst (← `(Qed.FromJson $ty)) fromFnId,
        ← mkInst (← `(Repr $ty)) (← `(fun (v : $ty) _ => Std.Format.text (Qed.Json.render ($toFnId v)))) (low := true)]

end Qed

end
