module
prelude
public import Qed
public import QedTests.SyntaxChecksCore
public import QedTests.SyntaxChecksVerify
import QedTests.CheckHelper

@[expose] public section
open Qed

namespace SyntaxChecks

/-! ## Grammar Simplification: Contextual Keywords, Unified `schema`, and `prove:` Everywhere -/

/-- Documented schema proving previously reserved Qed keywords are usable as field names. -/
schema ContextualKwFields:
  schema    : String = "public"
  style     : String = "default"
  theme     : String = "light"
  server    : String = "api"
  database  : String = "main"
  router    : String = "root"
  deploy    : String = "prod"
  external  : String = "ext"
  fullstack : String = "web"
  component : String = "app"
  keyframes : String = "fade"
  invariant : String = "ok"
  holds_in  : String = "v"
  assuming  : String = "p"

fn contextualKwParams(schema: String, style: String, theme: String, server: String, database: String, router: String) -> String:
  example allJoined: contextualKwParams("s", "st", "th", "sv", "db", "rt") == "s:st:th:sv:db:rt"
  return f"{schema}:{style}:{theme}:{server}:{database}:{router}"

structure OpaquePlainVal where (n : Nat) deriving DecidableEq, Repr, Inhabited

schema PlainNonCodecSchema:
  tag : String = "ok"
  raw : OpaquePlainVal

def encStep (n : Nat) : Nat := n + 7
def decStep (n : Nat) : Except String Nat := if n >= 7 then .ok (n - 7) else .error "small"

field StepIn  : Nat where x => x <= 50
field StepOut : Nat where y => y <= 57

fn manualEncodeStep(x: StepIn) -> StepOut:
  return StepOut.make(encStep(x), qedRaw%(by have h := x.ok; simp only [StepOut.Valid, StepIn.Valid, encStep, Qed.Lang.QedVal.val_id] at h ⊢; omega))

fn manualDecodeStep(y: Nat) -> Except String StepIn:
  return StepIn.parse(decStep(y)?)

/-- Documented top-level invariant with explicit `prove:` block. -/
invariant manualStepRoundtrip: all x : StepIn: manualDecodeStep(manualEncodeStep(x)) == .ok(x)
  prove:
    intro x
    simp only [manualDecodeStep, manualEncodeStep, encStep, decStep, StepIn.parse, Qed.Field.parse, StepIn.Valid]
    have h7 : 7 ≤ x.val + 7 := Nat.le_add_left 7 x.val
    simp only [h7, ↓reduceIte, Qed.Lang.qedUnwrapExc_ok, Nat.add_sub_cancel]
    exact dite_eq_left x.ok

/-- Documented top-level invariant with explicit `prove:` block. -/
invariant topLevelManualProve: 2 + 2 == 4
  prove:
    rfl

check_decls [contextualKwParams_example_allJoined, manualStepRoundtrip, topLevelManualProve]
example : (default : ContextualKwFields).schema = "public" ∧ (default : ContextualKwFields).router = "root" ∧
    (default : PlainNonCodecSchema).tag = "ok" := ⟨rfl, rfl, rfl⟩

/-! ## Remaining Expected Syntax: `elif`/`elif let`, `for (k, v)`, `.1`/`.2`, Compound Assigns, `any x:`, `field` `example`/`rejects`, `///` & `private` Parity -/

fn exprElifDemo(n: Nat) -> String:
  example z: exprElifDemo(0) == "zero"
  example s: exprElifDemo(5) == "small"
  example m: exprElifDemo(42) == "medium"
  example l: exprElifDemo(100) == "large"
  return if n == 0: "zero"
    elif n < 10: "small"
    elif n < 100: "medium"
    else: "large"

fn exprElifLetDemo(a: Nat?, b: Nat?, flag: Bool) -> Nat:
  example hitA: exprElifLetDemo(some(3), some(7), true) == 3
  example hitB: exprElifLetDemo(none, some(7), true) == 70
  example hitFlag: exprElifLetDemo(none, none, true) == 42
  example hitElse: exprElifLetDemo(none, none, false) == 0
  return if let some(x) = a: x
    elif let some(y) = b: y * 10
    elif flag: 42
    else: 0

fn stmtIfLetElifDemo(a: Nat?, b: Nat?, flag: Bool) -> Nat:
  example sA: stmtIfLetElifDemo(some(4), none, false) == 5
  example sB: stmtIfLetElifDemo(none, some(6), false) == 12
  example sF: stmtIfLetElifDemo(none, none, true) == 99
  example sE: stmtIfLetElifDemo(none, none, false) == 0
  if let some(x) = a:
    return x + 1
  elif let some(y) = b:
    return y * 2
  elif flag:
    return 99
  else:
    return 0

fn sumTuplePairs(pairs: (Nat, Nat)[]) -> Nat:
  ensures result >= pairs.size
  example twoPairs: sumTuplePairs([(1, 2), (3, 4)]) == 12
  let mut acc : Nat = 0
  for (a, b) in pairs:
    invariant acc >= seen.length
    acc += a + b + 1
  return acc

fn sumNestedTuples(xs: (Nat, (Nat, Nat))[]) -> Nat:
  example oneTriple: sumNestedTuples([(1, (2, 3)), (10, (20, 30))]) == 66
  let mut acc : Nat = 0
  for (a, (b, c)) in xs:
    acc += a + b + c
  return acc

fn tupleProjDemo(p: (Nat, (String, Nat))) -> Nat:
  ensures result == p.1 + p.2.2 + p.2.1.length
  example sampleProj: tupleProjDemo((5, ("abc", 7))) == 15
  return p.1 + p.2.2 + p.2.1.length

fn compoundAssignDemo(start: Nat) -> Nat:
  example runAll: compoundAssignDemo(3) == 16
  let mut x : Nat = start
  x *= 4
  x /= 2
  x %= 5
  x <<= 3
  x |= 5
  x &= 15
  x ^= 1
  x >>= 1
  x *= 2 + 1
  x -= 2
  return x

/-- Documented component exercising JSX `elif`/`elif let`, statement `if let`/`elif`, and compound assignments. -/
component ElifAndCompoundComp:
  state mode : Nat = 0
  state sel : String? = none
  state val : Nat = 2
  action step(optA: Nat?, optB: Nat?):
    if let some(a) = optA:
      val *= a
    elif let some(b) = optB:
      val |= b
    elif mode == 1:
      val <<= 1
    else:
      val ^= 3
  view:
    <div>
      {if mode == 0:
        <button onClick={val *= 2}>double</button>
      elif let some(label) = sel:
        <span>{label}</span>
      elif mode == 1:
        <p>one</p>
      else:
        <p>other</p>}
    </div>

/-- Documented private top-level invariant with unbounded `any` quantifier. -/
private invariant existsWitnessInv: any x: Nat: x == 42
  prove:
    exact ⟨42, rfl⟩

/-- Documented private field with inline `example` and `rejects`. -/
private field TagCode : String
  where s => s.length >= 2 and s.length <= 8
  example okTag: "abc"
  rejects tooShort: "x"
  rejects tooLong: "123456789"

/-- Documented private router. -/
private router PrivatePageRoute:
  home = "/"
  item(id: Nat) = "/items/:id"

/-- Documented private refined codec using `field`, `fn`, and `invariant`. -/
private field PrivateShiftIn  : Nat where x => x <= 100
private field PrivateShiftOut : Nat where y => y <= 101

private fn privateShiftEnc(x: PrivateShiftIn) -> PrivateShiftOut:
  return x + 1

private fn privateShiftDec(y: Nat) -> Except String PrivateShiftIn:
  if y == 0: return .error("zero")
  return PrivateShiftIn.parse(y - 1)

private fn clampShiftIn(n: Nat) -> PrivateShiftIn:
  if n > 100: return 100
  return n

private invariant privateShiftRoundtrip:
  all x : PrivateShiftIn: privateShiftDec(privateShiftEnc(x)) == .ok(x)

-- Pure `fn` `?` unwrap on `Option` (including local `x?`, `Except`->`Option`, and inside `for`)
fn pureOptUnwrapDemo(a: Nat?, b: Except String Nat, xs: Nat?[]) -> Nat?:
  example okSum: pureOptUnwrapDemo(some(10), .ok(5), [some(1), some(2)]) == some(18)
  example noneParam: pureOptUnwrapDemo(none, .ok(5), [some(1)]) == none
  example errParam: pureOptUnwrapDemo(some(10), .error("bad"), [some(1)]) == none
  example noneInLoop: pureOptUnwrapDemo(some(10), .ok(5), [some(1), none]) == none
  let mut total = a? + b?
  for elem in xs:
    total += elem?
  return some(total)

-- Explicit `Field.make` with harvested `Field.ok` facts
private fn explicitMakeShift(x: PrivateShiftIn) -> PrivateShiftOut?:
  return some(PrivateShiftOut.make(x + 1))

expect_err "operator `?` is only supported in functions returning `T?`, `T!`, or `Except`" in
fn badUnwrapInPlainFn(x: Nat?) -> Nat:
  return (x)?

expect_err "operator `?` cannot be used inside a lambda, quantifier, or nested expression branch" in
fn badUnwrapInLam(xs: Nat?[]) -> Nat[]?:
  return some(xs.map(x => (x)?))

expect_err "Invariant `badQuantInv` failed" in
private invariant badQuantInv:
  all x : PrivateShiftIn: privateShiftEnc(x).val == x.val

/-- Documented private view invariant. -/
private invariant privateElifHasDiv: hasTag("div") holds_in ElifAndCompoundComp.view

check_decls [exprElifDemo_example_z, exprElifDemo_example_s, exprElifDemo_example_m, exprElifDemo_example_l,
  exprElifLetDemo_example_hitA, exprElifLetDemo_example_hitB, exprElifLetDemo_example_hitFlag, exprElifLetDemo_example_hitElse,
  stmtIfLetElifDemo_example_sA, stmtIfLetElifDemo_example_sB, stmtIfLetElifDemo_example_sF, stmtIfLetElifDemo_example_sE,
  sumTuplePairs_ensures, sumTuplePairs_example_twoPairs, sumNestedTuples_example_oneTriple,
  tupleProjDemo_ensures, tupleProjDemo_example_sampleProj, compoundAssignDemo_example_runAll,
  existsWitnessInv, TagCode.okTag, TagCode.satisfiable, TagCode.rejects_tooShort, TagCode.rejects_tooLong,
  PrivatePageRoute.round_trip, privateShiftRoundtrip, clampShiftIn,
  pureOptUnwrapDemo_example_okSum, pureOptUnwrapDemo_example_noneParam, pureOptUnwrapDemo_example_errParam, pureOptUnwrapDemo_example_noneInLoop,
  explicitMakeShift, roomFrameRoundtrip, decodeRoomFrame_example_roundtrip, privateElifHasDiv]

expect_err "Field `BadExField` example `bad` failed `where` constraint" in
  field BadExField : Nat
    where n => n >= 10
    example bad: 5

expect_err "Field `BadRejField` `rejects bad` failed" in
  field BadRejField : Nat
    where n => n >= 10
    rejects bad: 20

expect_err "any x, x + 1 = 0" in
  invariant badAnyDiag: any x: Nat: x + 1 == 0

/-! ## Grammar Polish: Trailing Commas, Single-Line/Unit `fn`, Quantifier & Lambda Tuples, Record Compound Updates, Component `let ... else` -/

fn oneLineDouble(x: Nat,) -> Nat: return x * 2
fn implicitUnitNoop(_x: Nat): pass
fn implicitUnitEarly(flag: Bool):
  if flag: return
  pass

schema RecUpdBox:
  a : Nat
  b : Nat
  c : Nat

fn recordCompoundUpdate(box: RecUpdBox,) -> RecUpdBox:
  ensures result.a == box.a + 2 and result.b == box.b * 3
  example updOk:
    recordCompoundUpdate({ a = 4, b = 5, c = 2, },) == { a = 6, b = 15, c = 6, }
  return { box with a += 2, b *= 3, c |= 4, }

fn trailingAndTupleQuantDemo(pairs: (Nat, Nat,)[],) -> Nat[]:
  ensures all (k, v) in pairs: k + v >= k
  example mapFilterPairs:
    trailingAndTupleQuantDemo([(1, 2,), (5, 3,), (2, 10,),]) == [3, 12,]
  let ok = all (k, v) in pairs: k + v >= 0
  let hasBig = any (_, v) in pairs: v >= 10
  if not ok and not hasBig: return []
  return pairs.filter(((k, v)) => k < v).map(((k, v): (Nat, Nat)) => k + v)

component GuardLetElseComp:
  state selected : Nat? = none
  state total : Nat = 0
  action addSelected(bonus: Nat,):
    let some(v) = selected else: return
    total += v + bonus
  action clearIfEmpty():
    let some(_) = selected else return
    selected = none
  example guardMiss: .addSelected(5,) -> total == 0
  example guardHit:
    with state = { selected = some(7,), total = 1, }
    .addSelected(3,)
    expect total == 11
  view: <div><span>{total}</span></div>

check_decls [recordCompoundUpdate_ensures, recordCompoundUpdate_example_updOk,
  trailingAndTupleQuantDemo_ensures, trailingAndTupleQuantDemo_example_mapFilterPairs,
  GuardLetElseComp.guardMiss, GuardLetElseComp.guardHit]

example : oneLineDouble 21 = 42 ∧ implicitUnitNoop 1 = () ∧ implicitUnitEarly true = () := ⟨rfl, rfl, rfl⟩

expect_err "requires a base record" in
  fn badRecCompoundNoBase() -> RecUpdBox:
    return { a += 1, b = 2, c = 3 }

expect_err "guard `let ... = ... else` branch in component action must `return` on all paths" in
  component BadCompLetElse:
    state x : Nat? = none
    state y : Nat = 0
    action go():
      let some(v) = x else:
        y = 1
      y = v
    view: <span>{y}</span>

/-! ## Schema Cross-Field Invariants, Record Updates, Fact Harvesting & Pure `fn` `requires` -/

schema InvRangeNoDef:
  lo : Nat
  hi : Nat
  invariant ordered: lo <= hi
  example sample: lo = 1, hi = 5
  rejects inverted: lo = 5, hi = 1

schema InvPosRange:
  lo : Nat = 1 where lo >= 1
  hi : Nat = 10 where hi <= 100
  invariant ordered: lo <= hi

schema InvCtxRange(cap: Nat):
  lo : Nat
  hi : Nat where hi <= cap
  invariant ordered: lo <= hi

fn invMakeNoDef() -> InvRangeNoDef:
  return InvRangeNoDef(lo = 2, hi = 5)

fn invMakeSymbolic(a: Nat, b: Nat) -> InvRangeNoDef:
  requires a <= b
  ensures result.lo == a and result.hi == b
  return InvRangeNoDef(lo = a, hi = b)

fn invWiden(r: InvRangeNoDef) -> InvRangeNoDef:
  ensures result.lo == r.lo and result.hi == r.hi + 1
  return { r with hi = r.hi + 1 }

fn invShift(r: InvRangeNoDef) -> InvRangeNoDef:
  ensures result.lo == r.lo + 1 and result.hi == r.hi + 1
  return { r with lo += 1, hi += 1 }

fn invShrinkSafe(r: InvRangeNoDef) -> InvRangeNoDef:
  if r.lo < r.hi: return { r with hi = r.hi - 1 }
  return r

fn invReconstructAndCall(r: InvRangeNoDef) -> InvRangeNoDef:
  let widened = InvRangeNoDef(lo = r.lo, hi = r.hi + 1)
  return invMakeSymbolic(widened.lo, widened.hi)

fn invSpan(r: InvRangeNoDef) -> Nat:
  ensures r.lo + result == r.hi
  return r.hi - r.lo

fn invHiIsPos(r: InvPosRange) -> Nat:
  ensures result >= 1
  return r.hi

fn invWidenPos(r: InvPosRange) -> InvPosRange:
  if r.hi < 100: return { r with hi = r.hi + 1 }
  return r

fn invBumpCtx(r: InvCtxRange 50) -> InvCtxRange 50:
  if r.hi < 50: return { r with hi = r.hi + 1 }
  return r

component InvRangeComp:
  state r : InvPosRange = InvPosRange(lo = 1, hi = 10)
  action grow:
    if r.hi < 100: r.hi += 1
  invariant hiPos: r.hi >= 1
  example grew: .grow -> r.hi == 11
  view: <span>{r.lo}-{r.hi}</span>

server InvRangeSrv:
  state r : InvPosRange = InvPosRange(lo = 1, hi = 10)
  invariant hiPos: r.hi >= 1
  rpc grow() -> InvPosRange:
    if r.hi < 100: r.hi += 1
    return r

check_decls [InvRangeNoDef.sample, InvRangeNoDef.satisfiable, InvRangeNoDef.rejects_inverted,
  InvPosRange.satisfiable, invMakeSymbolic_ensures, invWiden_ensures, invShift_ensures,
  invSpan_ensures, invHiIsPos_ensures, InvRangeComp.hiPos, InvRangeComp.grew]

example : LawfulJson InvRangeNoDef × LawfulProto InvRangeNoDef × DecidableEq InvRangeNoDef ×
    Repr InvRangeNoDef × Inhabited InvPosRange :=
  (inferInstance, inferInstance, inferInstance, inferInstance, inferInstance)

example : invMakeNoDef.hi = 5 ∧ (invMakeSymbolic 3 9).lo = 3 ∧
    (InvRangeNoDef.parse { lo := "2", hi := "7" }).isSome = true ∧
    (InvRangeNoDef.parse { lo := "7", hi := "2" }).isNone = true ∧
    fromJson (α := InvRangeNoDef) (toJson InvRangeNoDef.sample) = .ok InvRangeNoDef.sample ∧
    Proto.decode (α := InvRangeNoDef) (Proto.encode InvRangeNoDef.sample) = .ok InvRangeNoDef.sample :=
  ⟨rfl, rfl, by decide, by decide, LawfulJson.fromJson_toJson _, Proto.decode_encode _⟩

expect_err "is unsatisfiable: contradictory `where` / `invariant` constraints" in
  schema BadImpossibleInv:
    lo : Nat
    hi : Nat
    invariant impossible: lo < hi, hi < lo

expect_err "is unsatisfiable: contradictory `where` / `invariant` constraints" in
  schema BadConflictWhereInv:
    lo : Nat where lo >= 10
    hi : Nat where hi <= 5
    invariant ordered: lo <= hi

expect_err "default values failed `invariant`" in
  schema BadDefaultsInv:
    lo : Nat = 10
    hi : Nat = 5
    invariant ordered: lo <= hi

expect_err "could not synthesize default value for field '_inv'" in
  fn badInvLit() -> InvRangeNoDef:
    return InvRangeNoDef(lo = 5, hi = 1)

expect_err "could not synthesize default value for field '_inv'" in
  fn badInvShrink(r: InvRangeNoDef) -> InvRangeNoDef:
    return { r with hi = r.hi - 1 }

expect_err "could not synthesize default value for parameter '_hReq'" in
  fn badInvReqCall() -> InvRangeNoDef:
    return invMakeSymbolic(5, 1)

/-! ## Grammar Ergonomics & Explicitness Checks (Spacing, Nested `let mut`, Component `for`/`mut fn`/`catch err:`) -/

schema ErgoSubBox:
  x : Nat = 0
schema ErgoMutBox:
  a    : Nat = 0
  sub  : ErgoSubBox = ErgoSubBox(x = 1)
  xs   : Nat[] = []
  dict : {String: Nat} = {}

fn compactSyntaxFn(xs: Nat[])->Nat[]:
  return xs.map(x=>x + 1)

fn compactTupleLam(ps: (Nat, Nat)[])->Nat[]:
  return ps.map(((a, b))=>a + b)

fn nestedLetMutPure(n: Nat) -> (Nat, Nat, Nat[], Nat?, Nat[]):
  let mut box = ErgoMutBox(a = n, sub = ErgoSubBox(x = 2), xs = [10, 20], dict = {"k": 7})
  box.a += 3
  box.sub.x = 9
  box.xs.push(30)
  box.xs[0] = 99
  box.xs[1] += 5
  box.dict["m"] = 42
  box.dict.remove("k")
  for i in range(0, 3):
    box.a += i
  let mut grid : Nat[][] = [[1, 2], [3, 4]]
  grid[0][1] = 88
  let mut boxes : ErgoSubBox[] = [ErgoSubBox(x = 1), ErgoSubBox(x = 2)]
  boxes[1].x += 10
  return (box.a + box.sub.x + boxes[1].x, grid[0][1]? ?? 0, box.xs, box.dict["m"], compactSyntaxFn([1, 2]))

fn nestedMutInvRange(r: InvRangeNoDef) -> InvRangeNoDef:
  let mut cur = r
  cur.hi += 5
  return cur

example :
    compactSyntaxFn #[1, 2, 3] = #[2, 3, 4] ∧
    compactTupleLam #[(1, 2), (3, 4)] = #[3, 7] ∧
    nestedLetMutPure 10 = (37, 88, #[99, 25, 30], some 42, #[2, 3]) ∧
    (nestedMutInvRange (InvRangeNoDef.mk 2 5 (by decide))).hi = 10 := by decide +kernel

bad_fn "cannot mutate `box.a` in pure `fn badImmutField`; `box` is immutable (declare it with `let mut box = ...` to mutate its fields or elements)"
  badImmutField(box: ErgoMutBox) -> ErgoMutBox : box.a += 1 || return box
bad_fn "Array index `5` could be out of bounds"
  badMutOob() -> Nat[] : let mut xs = [1, 2] || xs[5] = 9 || return xs

server SimpleEchoSrv:
  rpc echo(s: String) -> String: return s
  rpc optVal(x: Nat) -> Nat?: return some(x)
  rpc tagged(x: Nat) -> Nat!:
    if x == 0: return fail(.zero, "zero")
    return x

component PureUnitFnComp:
  prop label : String = "ok"
  fn noop(): pass
  view: <span>{label}</span>

component LoopAndCatchComp:
  state total : Nat = 0
  state items : Nat[] = []
  state box   : ErgoMutBox = {}
  state err   : String = ""
  mut fn addOne():
    total += 1
  action sumFiltered(xs: Nat[]):
    let mut acc = 0
    let mut lb = ErgoSubBox(x = 1)
    for x in xs:
      if x == 0: continue
      if x > 100: break
      acc += x
      lb.x += 1
      total += x
      items.push(x)
      box.a += 1
    total += acc + lb.x
  action findEarly(xs: Nat[]):
    let mut seen = 0
    for x in xs:
      seen += 1
      total += x
      if total >= 10: return
    total += seen
  action nestedGrid(rows: Nat, cols: Nat):
    for r in range(0, rows):
      for c in range(0, cols):
        total += r + c
  action runSimpleCatch(s: String):
    let res = await SimpleEchoSrv.echo(s) catch e:
      err = e
    err = res
  action bumpHelper: addOne()
  example loopWorks: .sumFiltered([0, 3, 5, 200, 99]) -> total == 19 and items == [3, 5] and box.a == 2
  example earlyRetWorks: .findEarly([4, 7, 50]) -> total == 11
  example nestedLoopWorks: .nestedGrid(2, 3) -> total == 9
  view: <div><span>{total}</span><span>{err}</span></div>

bad_comp "`mut fn badRet` mutates component state and cannot declare `-> ReturnType`" BadMutFnRet : state n : Nat = 0 || mut fn badRet() -> Nat: return n || view: <span>{n}</span>
bad_comp "cannot mutate component field `n` inside pure `fn forgotMut`; declare it `mut fn forgotMut(...):`" BadForgotMut : state n : Nat = 0 || fn forgotMut(): n += 1 || view: <span>{n}</span>
bad_comp "cannot call `mut fn bump` inside pure `fn badCaller`; declare it `mut fn badCaller(...):`" BadPureCallsMut : state n : Nat = 0 || mut fn bump(): n += 1 || fn badCaller(): bump() || view: <span>{n}</span>
bad_comp "cannot emit event `ping` inside pure `fn badEmit`; declare it `mut fn badEmit(...):`" BadPureEmits : state n : Nat = 0 || event ping() || fn badEmit(): ping.emit() || view: <span>{n}</span>
bad_comp "`await SimpleEchoSrv.tagged(...)` has multiple error/empty outcomes (.zero, .failed); use `catch:` with explicit `case` arms" BadCatchSingleTagged : state err : String = "" || action go: let _ = await SimpleEchoSrv.tagged(1) catch e: err = e || view: <span>{err}</span>
bad_comp "`await SimpleEchoSrv.optVal(...)` has multiple error/empty outcomes (.none, .failed); use `catch:` with explicit `case` arms" BadCatchSingleOpt : state err : String = "" || action go: let _ = await SimpleEchoSrv.optVal(1) catch e: err = e || view: <span>{err}</span>
bad_comp "`break` can only be used inside a `for` loop" BadCompBreakOutside : state n : Nat = 0 || action go: break || view: <span>{n}</span>
bad_comp "`await` inside a `for` loop is not supported in client components" BadCompAwaitInFor : state n : Nat = 0 || action go: for i in range(0, 2): let _ = await SimpleEchoSrv.echo("a") catch _: pass || view: <span>{n}</span>
expect_err "loop `invariant` clauses are only supported in pure `fn` functions" in
component BadCompLoopInv:
  state n : Nat = 0
  action go:
    for i in range(0, 2):
      invariant n >= 0
      n += i
  view: <span>{n}</span>
bad_comp "`let mut n` shadows component field `n`" BadCompLetMutShadow : state n : Nat = 0 || action go: let mut n = 1; n += 1 || view: <span>{n}</span>
bad_comp "cannot perform side effects, emit events, or call `mut fn` inside a `for` loop" BadCompEmitInFor : state n : Nat = 0 || event ping() || action go: for i in range(0, 2): ping.emit() || view: <span>{n}</span>

const defaultCacheTtl : Duration = 15m

fn doubleDuration(d: Duration) -> Duration:
  ensures result == 2 * d
  match d:
    case 0ms: return 0ms
    case _: return d + d

schema CachePolicySchema:
  id     : hidden(String)
  hidden : Bool
  ttl    : Duration where 1s <= ttl, ttl <= 24h
  example shortCache: id = "c1", hidden = false, ttl = 5m
  rejects tooLong from shortCache: ttl = 7d

database DurationColDb:
  local "dur_col_test"
  table timers:
    id  : Nat      primary_key
    ttl : Duration where 1s <= ttl, ttl <= 7d
    policy read, write requires true
    example t1: id = 1, ttl = 5m
    rejects tBad from t1: ttl = 8d

invariant durationArithmeticOk:
  1m + 30s == 90s,
  2 * 5m == 10m,
  1h - 15m == 45m,
  (500ms).ms == 500,
  (7d).day == 7,
  (2h).sec == 7200,
  toString(500ms) == "500ms",
  toString(7d) == "7d",
  defaultCacheTtl == 15m,
  doubleDuration(30s) == 1m,
  Timestamp.fromEpochSeconds(100).add(5s) == Timestamp.fromEpochSeconds(105),
  Timestamp.fromEpochSeconds(100).sub(10s) == Timestamp.fromEpochSeconds(90)

example : Qed.LawfulJson Qed.Duration × Qed.LawfulProto Qed.Duration := (inferInstance, inferInstance)

bad_schema "`json(T)` is not a schema codec" BadSchemaJsonArr : tags : json(String[])
bad_schema "`json(T)` is not a schema codec" BadSchemaJsonStr : id : json(String)

/-! ## Smaller Rough-Edge Regression Suite -/

-- 1. Named arguments on user `fn` calls (all-named, mixed positional + named, default params, struct literals, Prop contracts)
fn namedCalc(a: Nat, b: Nat = 10, c: Nat = 100) -> Nat:
  return a + b * 2 + c * 3

fn namedPred(x: Nat, floor: Nat = 5) -> Bool:
  return x >= floor

fn namedCalcCaller(x: Nat) -> Nat:
  ensures namedPred(x = result, floor = 50)
  let r1 = namedCalc(1, c = 2)
  let r2 = namedCalc(a = x, c = 1)
  return r1 + r2

-- 2. Multiline `return\n  expr` + bare `return` followed by statement
fn multilineReturnFn(x: Nat) -> Nat:
  if x == 0:
    return
      10 + 20
  return
    x + 1

fn bareReturnUnitFn(flag: Bool) -> Unit:
  if flag:
    return
  let _ = 1
  return

-- 3. Pure `fn` `let-else` termination checks
fn pureLetElseLoop(xs: Nat?[]) -> Nat:
  let mut total = 0
  for x in xs:
    let some(v) = x else continue
    total += v
  return total

expect_err "guard `let ... = ... else` branch must `return`, `break`, or `continue` on all paths" in
  fn badPureLetElseInFor(xs: Nat?[]) -> Nat:
    let mut total = 0
    for x in xs:
      let some(v) = x else:
        total += 1
      total += v
    return total

expect_err "guard `let ... = ... else` branch must `return` on all paths" in
  fn badPureLetElseUnit(x: Nat?) -> Unit:
    let some(v) = x else:
      let _ = 1
    let _ = v

-- 4. `router` preserves explicit param order, rejects duplicate params & out-of-order partial annotations
router ReorderedRoute:
  * home = "/"
  post(slug: String, id: Nat) = "/posts/:id/:slug"
  pair(second: String, first: String) = "/:first/:second"

expect_err "duplicate parameter `id` on route `dup`" in
  router BadDupRouteParam:
    dup(id: Nat, id: String) = "/:id"

expect_err "lists partial parameter types out of URL path order" in
  router BadPartialOrderRoute:
    view(b: Nat, a: String) = "/:a/:mid/:b"

-- 5. `component`: `route` type inference, `head:` top-level check, `key` preserving container defaults, `onKeyDown`/`onKeyUp`, multi-child `<Await>`
component InferredRouteComp:
  route = ReorderedRoute.home
  state lastKey : String = ""
  state items   : Resource String[] = .ok(["a", "b"])
  action onDown(k: String): lastKey = k
  action onUp(k: String): lastKey = k
  view:
    <div>
      <input onKeyDown={.onDown} onKeyUp={.onUp}/>
      <Await of={items} as={xs}>
        <h2>Items</h2>
        <ul>{for x in xs: <li key={x}>{x}</li>}</ul>
      </Await>
      <Await of={items} as={xs}> <span>{xs.size}</span> </Await>
      <ul><Await of={items} as={xs} loading={<li>Loading</li>} failed={<li>Failed</li>}>{for x in xs: <li key={x}>{x}</li>}</Await></ul>
    </div>

component NamedInferredRouteComp:
  route page = ReorderedRoute.post("hi", 7)
  view: <span>{page.toPath}</span>

component KeyedWithAutoDefaults:
  state id   : Nat
  state tags : String[]
  state note : String?
  key id
  view: <div><span>{id}</span><span>{tags.size}</span></div>

expect_err "could not infer `route` type from initializer" in
  component BadAmbiguousRouteComp:
    route = .home
    view: <div/>

expect_err "`head:` is only supported on top-level mountable components" in
  component BadNonTopHeadComp:
    prop title : String
    head:
      title title
    view: <h1>{title}</h1>

expect_err "<Await> with multiple children requires `as={val}`" in
  def badAwaitMultiNoAs (_r : Resource Nat) : List (Html Unit) :=
    <Await of={_r}><span>a</span><span>b</span></Await>

expect_err "<Await> requires at least one child element" in
  def badAwaitEmpty (_r : Resource Nat) : Html Unit :=
    <Await of={_r} as={x}></Await>

invariant roughEdgesOk:
  namedCalc(1, c = 2) == 27,
  namedCalc(a = 3, c = 1) == 26,
  namedCalc(c = 1, a = 3, b = 2) == 10,
  namedCalcCaller(5) == 55,
  multilineReturnFn(0) == 30,
  multilineReturnFn(4) == 5,
  pureLetElseLoop([some(2), none, some(5)]) == 7,
  ReorderedRoute.post("hello", 42).toPath == "/posts/42/hello",
  ReorderedRoute.fromPath("/posts/42/hello") == some(ReorderedRoute.post("hello", 42)),
  ReorderedRoute.pair("two", "one").toPath == "/one/two",
  ReorderedRoute.fromPath("/one/two") == some(ReorderedRoute.pair("two", "one")),
  NamedInferredRouteComp.init.page == ReorderedRoute.post("hi", 7),
  ({ id = 9 } : KeyedWithAutoDefaults.State).tags == [] and ({ id = 9 } : KeyedWithAutoDefaults.State).note == none

example : (match InferredRouteComp.view InferredRouteComp.init with
    | .element "div" _ [
        .element "input" [_, _] [],
        .element "h2" [] [.text "Items"],
        .element "ul" [] [.element "li" _ [.text "a"], .element "li" _ [.text "b"]],
        .element "span" [] [.text "2"],
        .element "ul" [] [.element "li" _ [.text "a"], .element "li" _ [.text "b"]]] => true
    | _ => false) = true := by cbv

-- Regression tests for O(N) router parse, hygienic segment vars, and Schema.Draft LawfulBEq/DecidableEq
router WideCheckRouter:
  home = ""
  r1 = "r1"
  r2 = "r2"
  r3 = "r3"
  r4 = "r4"
  r5 = "r5"
  r6 = "r6"
  r7 = "r7"
  r8 = "r8"
  r9 = "r9"
  r10 = "r10"
  r11 = "r11"
  r12 = "r12"
  r13 = "r13"
  r14 = "r14"
  r15 = "r15"
  item(_seg0: String) = "items/:_seg0"
  post(id: Nat) = "posts/:id"
  pair(_qseg_0: String, _qseg_1: Nat) = "p/:_qseg_0/:_qseg_1"

example : WideCheckRouter.parse ["posts", "notanumber"] = none := by decide
example : WideCheckRouter.parse ["items", "abc"] = some (.item "abc") := by decide
example : WideCheckRouter.parse ["p", "hello", "42"] = some (.pair "hello" 42) := by decide
def wideDraftDecEqCheck (d : Wide24Schema.Draft) : Bool := if d = Wide24Schema.Draft.empty then true else false
theorem wideDraftLawfulBeqCheck (a b : Wide24Schema.Draft) (h : (a == b) = true) : a = b := eq_of_beq h

check_decls [PureUnitFnComp.view, LoopAndCatchComp.app_view_eq, CachePolicySchema.shortCache, DurationColDb.timers.t1, durationArithmeticOk,
  namedCalcCaller_ensures, InferredRouteComp.app_view_eq, NamedInferredRouteComp.app_view_eq, roughEdgesOk,
  WideCheckRouter.round_trip, wideDraftDecEqCheck, wideDraftLawfulBeqCheck]
end SyntaxChecks

end
