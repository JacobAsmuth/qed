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
  holdsIn  : String = "v"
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
private invariant privateElifHasDiv: hasTag("div") holdsIn ElifAndCompoundComp.view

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
      return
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
bad_comp "`await SimpleEchoSrv.tagged(...)` has multiple error outcomes (.zero, .failed); use `catch:` with explicit `case` arms" BadCatchSingleTagged : state err : String = "" || action go: let _ = await SimpleEchoSrv.tagged(1) catch e: err = e; return || view: <span>{err}</span>
bad_comp "the `catch` block must either `return` on all paths or end with a fallback value expression" BadCatchNoReturn : state err : String = "" || action go: let _ = await SimpleEchoSrv.echo("a") catch e: err = e || view: <span>{err}</span>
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
    id  : Nat      primaryKey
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
  action onHover(tag: String): lastKey = tag
  view:
    <div onMouseOver={.onHover("mo")} onMouseOut={.onHover("mout")} onMouseEnter={.onHover("me")} onMouseLeave={.onHover("ml")}
      onPointerOver={.onHover("po")} onPointerOut={.onHover("pout")} onPointerEnter={.onHover("pe")} onPointerLeave={.onHover("pl")}>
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

/-! ## Ergonomics Overhaul Checks (JSX Lambdas, Footguns, Component `let`, `style=`, Unified `catch`, `String` Methods) -/

style ergTheme:
  color accent = #1d4ed8
style ergBase:
  padding: 4px 8px
style ergActive:
  background-color: ergTheme.accent
  color: #ffffff

-- 1. JSX event handler lambdas + pure `ev.emit(...)`
component ErgPureControls:
  prop label : String
  bind picked : Nat?
  event onAction(tag : String)
  let upper = label.trim().toUpper()
  fn greet() -> String:
    return f"Hi {upper}"
  view:
    <div>
      <button class="e1" onClick={onAction.emit(upper)}>{greet()}</button>
      <button class="e2" onClick={() => onAction.emit("zero")}>Z</button>
      <input class="e3" onInput={v => onAction.emit(v.trim())}/>
      <button class="e4" onClick={() => picked = some(7)}>Pick7</button>
      <button class="e5" onClick={() => picked = none}>Clear</button>
      <input class="e6" onInput={raw => picked = raw.toNat?}/>
    </div>

component ErgLambdaComp:
  state count : Nat    = 0
  state note  : String = ""
  event changed(n : Nat)
  action reset:
    count = 0
    note = ""
  view:
    <div>
      {/* JSX comment ignored at compile time */}
      <button class="inc" onClick={() => count += 1; note = "inc"}>+</button>
      <button class="rst" onClick={() => .reset}>R</button>
      <button class="em" onClick={() => changed.emit(count)}>E</button>
      <input class="in1" onInput={v => note = v.trim()}/>
      <input class="in2" onChange={raw => count = raw.length; note = raw.toUpper()}/>
      <input class="in3" onInput={v => note = v; changed.emit(v.length)}/>
      <span onPointerOver={() => note = "hover"} onPointerLeave={() => note = ""}>{count}:{note}</span>
    </div>

-- 2. Footguns rejected + positive HTML/JSX ergonomics
expect_err "`className` is not an HTML attribute in Qed; use `class=\"...\"`" in def badClassName : Html Unit := <div className="x">hi</div>
expect_err "`htmlFor` is not an HTML attribute in Qed; use standard HTML `for=\"...\"`" in def badHtmlFor : Html Unit := <label htmlFor="a">hi</label>
expect_err "`ariaRole` was removed; use standard HTML `role=\"...\"`" in def badAriaRole : Html Unit := <div ariaRole="alert">hi</div>
expect_err "bare attribute splices (`{...}`) are not supported in Qed" in def badBareStyleSplice : Html Unit := <div {ergBase}>hi</div>
expect_err "unsafe URL literal `\"javascript:alert(1)\"` in `src`" in def badStaticJsSrc : Html Unit := <img src="javascript:alert(1)" alt="x"/>
expect_err "unsafe URL literal `\"//evil.example/post\"` in `action`" in def badStaticProtoAction : Html Unit := <form action="//evil.example/post"/>

def ergStaticUrlsView : Html Unit :=
  <div>
    {/* leading comment */}
    <a href="/docs">Docs</a>
    <a href="#top">Top</a>
    <a href="https://example.com">Ext</a>
    <img src="/logo.png" alt="Logo"/>
    <form action="/submit"><button type="submit">Go</button></form>
    {/* trailing comment */}
  </div>

def ergOptAttrsView (ext : Bool) (optTitle optId : Option String) (optSty : Option Style) (rawCss : String) : Html Unit :=
  <a href="/x"
    target={"_blank" if ext}
    rel={"noopener" if ext}
    title={optTitle}
    id={if let some(k) = optId: k}
    style={[ergBase, ergActive if ext, optSty, rawCss]}>
    {/* inline comment */}Link
  </a>

-- 3. Component-level `let` bindings + fine-grained lifting + invariants/examples
component ErgDerivedComp:
  state draft : String = "  hello  "
  state items : Nat[]  = [1, 2]
  let cleaned = draft.trim()
  let canSave : Bool = not cleaned.isEmpty
  let (itemCount, label) = (items.size, cleaned.toUpper())
  fn summary() -> String:
    return f"{label} ({itemCount})"
  action pushIfValid:
    if canSave:
      items.push(cleaned.length)
      draft = ""
  invariant nonNegItems: itemCount >= 2
  example pushWorks: .pushIfValid -> items == [1, 2, 5] and draft == ""
  view:
    <section>
      <span testId="sum" style={ergActive if canSave else ergBase}>{summary()}</span>
      {<p>ready</p> if canSave else <p>empty</p>}
      <ul>{for n in items: <li key={n}>{n}</li>}</ul>
    </section>
  invariant sumPresent: hasTestId("sum")

component ErgDerivedStyled:
  state draft : String = ""
  let canSave = not draft.trim().isEmpty
  view:
    <span testId="sum" style={ergActive if canSave else ergBase}>{draft}</span>
  invariant sumStyled: testIdHasOneOf("sum", [ergActive, ergBase])

bad_comp "component-level `let` bindings are derived values and cannot be `mut`" BadCompLetMut :
  state n : Nat = 0 || let mut x = n + 1 || view: <span>{x}</span>
bad_comp "`doubled` is a derived `let` binding and cannot be assigned" BadAssignLetAction :
  state n : Nat = 0 || let doubled = n * 2 || action go: doubled = 5 || view: <span>{doubled}</span>
bad_comp "`doubled` is a derived `let` binding and cannot be assigned" BadAssignLetJsx :
  state n : Nat = 0 || let doubled = n * 2 || view: <button onClick={() => doubled = 5}>{doubled}</button>
bad_comp "duplicate declaration name `n`" BadDupLetName :
  state n : Nat = 0 || let n = 1 || view: <span>{n}</span>
bad_comp "pure components cannot combine a `bind` assignment and `.emit(...)`" BadPureBindAndEmit :
  bind v : Nat || event ping() || view: <button onClick={() => v = 1; ping.emit()}>x</button>

-- 4. Component `style=` forwarding (pure, hoisted stateful, collection, Schema.Form) + explicit `prop style` bypass
component FwdPureBtn:
  prop label : String
  view: <button type="button">{label}</button>

component FwdHoistedBox:
  state clicks : Nat = 0
  action inc: clicks += 1
  view: <div class="hoisted"><button onClick={.inc}>{clicks}</button></div>

component FwdRow:
  state id : Nat
  state text : String
  key id
  view: <span class="row">{text}</span>

component ExplicitStyleProp:
  prop style : String = ""
  view: <div data-custom-style={style}>ok</div>

component StyleForwardShowcase:
  collection rows : FwdRow
  state active : Bool = true
  state saved : Ticket?
  action toggle: active = not active
  view:
    <main style="margin: 0">
      <FwdPureBtn label="One" style={ergBase}/>
      <FwdPureBtn label="Two" style={[ergBase, ergActive if active]}/>
      <FwdHoistedBox style={ergBase}/>
      <ExplicitStyleProp style="passed-as-prop"/>
      <Ticket.Form style={ergBase} onSubmit={t => saved = some(t)}/>
      <div>{for r in rows: <FwdRow state={r} style={ergBase}/>}</div>
    </main>

enum KvEntry:
  kv(k: String, v: Nat)

enum ParseCode:
  empty
  tooBig(limit: Nat)

fn parseCodeNum(s: String) -> Except ParseCode Nat:
  if s.isEmpty: return .error(.empty)
  let n = Str.parseNat?(s) catch _: return .error(.tooBig(99))
  if n > 50: return .error(.tooBig(50))
  return .ok(n)

-- 5. Unified client `catch` semantics (explicit return, fallback values, `case none:`, single-arm on `T?`, bare `await ... catch`)
component UnifiedCatchComp:
  state num : Nat = 0
  state msg : String = ""
  fn parseOrZero(s: String) -> Nat:
    let n = Str.parseNat?(s) catch _: 0
    return n
  action runFallbackSingle(s: String):
    let res = await SimpleEchoSrv.echo(s) catch e:
      msg = f"err:{e}"
      "fallback"
    msg = f"{msg}|{res}"
  action runFallbackTagged(n: Nat):
    let res = await SimpleEchoSrv.tagged(n) catch:
      case .zero:
        msg = "was-zero"
        100
      case .failed(e):
        msg = e
        200
    num = res + 1
  action runOptCaseNone(n: Nat):
    let res = await SimpleEchoSrv.optVal(n) catch:
      case none:
        msg = "empty"
        return
      case .failed(e):
        msg = e
        return
    num = res
  action runOptSingleCatch(n: Nat):
    let res? = await SimpleEchoSrv.optVal(n) catch e:
      msg = e
      return
    match res?:
      case some(v): num = v
      case none: msg = "got-none"
  action runBareSingle(s: String):
    await SimpleEchoSrv.echo(s) catch e:
      msg = f"bare:{e}"
      return
    msg = "bare-ok"
  action runBareTagged(n: Nat):
    await SimpleEchoSrv.tagged(n) catch:
      case .zero:
        msg = "bare-zero"
        return
      case .failed(e):
        msg = e
        return
    num = n + 10
  action runBarePredict(s: String):
    await SimpleEchoSrv.echo(s) predict s
      onConfirm: num += 1
      catch e:
        msg = e
        return
    msg = "pred-ok"
  action runBareSwallow(s: String):
    await SimpleEchoSrv.echo(s) catch _: ()
    msg = "continued"
  action addKv(entries: KvEntry[]):
    for .kv(_, v) in entries:
      num += v
  action setParsed(s: String):
    num = parseOrZero(s)
  example fallbackSingleErr:
    .runFallbackSingle("hi")
    on SimpleEchoSrv.echo => error("down")
    expect msg == "err:down|fallback"
  example fallbackTaggedZero:
    .runFallbackTagged(0)
    on SimpleEchoSrv.tagged => error(.zero)
    expect msg == "was-zero" and num == 101
  example optCaseNoneWorks:
    .runOptCaseNone(0)
    on SimpleEchoSrv.optVal => ok(none)
    expect msg == "empty" and num == 0
  example optSingleNoneWorks:
    .runOptSingleCatch(0)
    on SimpleEchoSrv.optVal => ok(none)
    expect msg == "got-none" and num == 0
  example optSingleSomeWorks:
    .runOptSingleCatch(5)
    on SimpleEchoSrv.optVal => ok(some(5))
    expect num == 5 and msg == ""
  example bareSingleErr:
    .runBareSingle("x")
    on SimpleEchoSrv.echo => error("boom")
    expect msg == "bare:boom"
  example bareSingleOk:
    .runBareSingle("x")
    on SimpleEchoSrv.echo => ok("x")
    expect msg == "bare-ok"
  example bareTaggedZero:
    .runBareTagged(0)
    on SimpleEchoSrv.tagged => error(.zero)
    expect msg == "bare-zero" and num == 0
  example bareSwallowErr:
    .runBareSwallow("x")
    on SimpleEchoSrv.echo => error("ignored")
    expect msg == "continued"
  example compKvForWorks: .addKv([.kv("a", 4), .kv("b", 9)]) -> num == 13
  example compPureCatchWorks: .setParsed("17") -> num == 17
  view: <div><span>{num}:{msg}</span><button onClick={await SimpleEchoSrv.echo("hi") catch e: msg = e; return}>go</button></div>

bad_comp "use `case none:` (without a leading dot) instead of `case .none:` in `catch:`" BadCatchDotNone :
  state msg : String = "" ||
  action go:
    let _ = await SimpleEchoSrv.optVal(1) catch:
      case .none: msg = "n"; return
      case .failed(e): msg = e; return
  || view: <span>{msg}</span>

bad_comp "`catch` arms on a `predict` `await` run after rollback and must end with `return`" BadPredictCatchFallback :
  state msg : String = "" ||
  action go:
    let r = await SimpleEchoSrv.echo("a") predict "a" catch _: "fb"
    msg = r
  || view: <span>{msg}</span>

bad_comp "the `catch` block must either `return` on all paths or end with a fallback value expression" BadBareCatchNoReturn :
  state msg : String = "" ||
  action go:
    await SimpleEchoSrv.echo("a") catch e:
      msg = e
  || view: <span>{msg}</span>

bad_comp "cannot mutate component field `num` inside pure `fn badCatchMut`; declare it `mut fn badCatchMut(...):`" BadPureCompFnCatchMut :
  state num : Nat = 0 ||
  fn badCatchMut(s: String) -> Nat:
    let n = Str.parseNat?(s) catch _:
      num += 1
      0
    return n
  || view: <span>{num}</span>

-- 6. Pure `fn` `catch` (`Option`, `Except`, `case none:`, loops, lazy `?`, bare expr `catch`)
fn pureCatchOptFallback(s: String) -> Nat:
  example parsed: pureCatchOptFallback("12") == 12
  example fallback: pureCatchOptFallback("nope") == 42
  let n = Str.parseNat?(s) catch _: 42
  return n

fn pureCatchOptCaseNone(s: String) -> Nat:
  example someCase: pureCatchOptCaseNone("9") == 9
  example noneCase: pureCatchOptCaseNone("bad") == 7
  let n = Str.parseNat?(s) catch:
    case none: 7
  return n

fn pureCatchExceptSingle(r: Except String Nat, o: Nat?) -> Nat:
  ensures if let .ok(v) = r: result == v + 1 else: (if let some(k) = o: result == k else: result == 0)
  let v = r catch _:
    let k = o catch _: return 0
    return k
  return v + 1

fn pureCatchMultiArms(s: String) -> Nat:
  example okCase: pureCatchMultiArms("10") == 11
  example emptyCase: pureCatchMultiArms("") == 1
  example bigCase: pureCatchMultiArms("80") == 50
  let _ = parseCodeNum(s) catch _: ()
  let n = parseCodeNum(s) catch:
    case .empty: 0
    case .tooBig(lim): return lim
  return n + 1

fn pureCatchInLoop(xs: String[]) -> Nat:
  example loopWorks: pureCatchInLoop(["3", "bad", "4", "", "10"]) == 220
  let mut total = 0
  for s in xs:
    let n = Str.parseNat?(s) catch _:
      if s.isEmpty: break
      continue
    let m = parseCodeNum(s) catch:
      case .empty: break
      case .tooBig(lim): lim
    total += n + m
  let mut sum2 = 0
  for s in xs:
    let k = parseCodeNum(s) catch:
      case .empty: break
      case .tooBig(lim):
        sum2 += 100
        lim
    sum2 += k
  return total + sum2

fn pureCatchLazyUnwrap(a: String, b: String) -> Nat?:
  example firstWins: pureCatchLazyUnwrap("5", "bad") == some(6)
  example secondUsed: pureCatchLazyUnwrap("bad", "8") == some(9)
  example bothFail: pureCatchLazyUnwrap("bad", "bad") == none
  let n = Str.parseNat?(a) catch _: Str.parseNat?(b)?
  return some(n + 1)

bad_fn "the `catch` block must either `return` on all paths or end with a fallback value expression" BadPureCatchNoRet(s : String) -> Nat :
  let n = Str.parseNat?(s) catch _:
    let _ = 1
  || return n

bad_fn "the `catch` block must either `return` on all paths or end with a fallback value expression" BadPureCatchMutTail(s : String) -> Nat :
  let mut xs : Nat[] = [] ||
  let n = Str.parseNat?(s) catch _:
    xs.push(1)
  || return n + xs.size

bad_fn "`predict`, `onConfirm`, and `rollback` clauses are not supported in pure `fn BadPurePredict`" BadPurePredict(s : String) -> Nat :
  let n = Str.parseNat?(s) predict 1 catch _: 0 || return n

bad_fn "duplicate `catch` clause" BadPureDupCatch(s : String) -> Nat :
  let n = Str.parseNat?(s) catch _: 0 catch _: 1 || return n

bad_fn "redundant `catch` arm: `Option` has only one failure case (`none`)" BadPureOptDupArm(s : String) -> Nat :
  let n = Str.parseNat?(s) catch:
    case none: 0
    case _: 1
  || return n

-- 7. Statement `for` pattern parity (single-constructor and nested patterns in `fn`, `component`, `server`)
fn sumKvEntries(entries: KvEntry[]) -> Nat:
  ensures result >= 0
  example works: sumKvEntries([.kv("a", 3), .kv("b", 7)]) == 10
  let mut total = 0
  for .kv(_, v) in entries:
    invariant (total + 1) > 0, total >= 0
    total += v
  return total

fn sumIndexedKv(entries: (Nat, KvEntry)[]) -> Nat:
  example works: sumIndexedKv([(1, .kv("a", 10)), (2, .kv("b", 20))]) == 33
  let mut total = 0
  for (i, .kv(_, v)) in entries:
    total += i + v
  return total

schema VecFieldSchema:
  emb    : Vector(3)
  optEmb : Vector(3)?
  embs   : Vector(3)[]

expect_err "<qed>:3:2:" in "fn f(x: Nat) -> Nat:\n  requires x >\n  return x"
expect_err "<qed>:4:19:" in "fn f(xs: Nat[]) -> Nat:\n  let mut s = 0\n  for x in xs:\n    invariant s >= * 2\n    s += x\n  return s"
expect_err "`else` after refutable pattern in `let`" in "fn f(o: Nat?) -> Nat:\n  let none = o\n  return 0"
expect_err "<qed>:3:25:" in "component C:\n  state x : Nat = 0\n  view: <span title={1 + * 2}>{x}</span>"
expect_err "<qed>:3:37:" in "component C:\n  state x : Nat = 0\n  view: <button onClick={x += 1; x = }>+</button>"

expect_err "Missing cases:" in
fn badRefutableForPat(xs: Nat?[]) -> Nat:
  let mut total = 0
  for some(v) in xs:
    total += v
  return total

invariant strDotMethodsOk1:
  "  hi \t\n".trim() == "hi",
  "  hi  ".trimLeft() == "hi  ",
  "  hi  ".trimRight() == "  hi",
  "AbC".toLower() == "abc",
  "AbC".toUpper() == "ABC"

invariant strDotMethodsOk2:
  'A'.toLower() == 'a',
  'a'.toUpper() == 'A',
  "Hello World".startsWith("He"),
  "Hello World".endsWith("ld"),
  "Hello World".contains("llo"),
  "Hello World".containsCI("world")

-- Verify Char containment disambiguation (`String.contains`) elaborates cleanly
fn strContainsCharCheck(s: String, c: Char) -> Bool:
  return s.contains(c)

invariant strDotMethodsOk3:
  "a,b,c".split(",") == ["a", "b", "c"],
  "foo bar foo".replace("foo", "baz") == "baz bar baz",
  "abcdef".truncate(4) == "a...",
  "abcdef".truncate(5, "!") == "abcd!",
  "ab".truncate(5) == "ab",
  [1, 2, 3].contains(2),
  ({"k": 1} : {String: Nat}).contains("k"),
  Json.arr([Json.str("x")]).contains(Json.arr([Json.str("x")]))

example :
  Html.render (ergOptAttrsView false none none none "") = "<a class=\"" ++ ergBase.className ++ "\" href=\"/x\">Link</a>" ∧
  Html.render (ergOptAttrsView true (some "Tip") (some "link-1") (some ergBase) "opacity: 1") =
    "<a class=\"" ++ ergBase.className ++ " " ++ ergActive.className ++ " " ++ ergBase.className ++
      "\" href=\"/x\" target=\"_blank\" rel=\"noopener\" title=\"Tip\" id=\"link-1\" style=\"opacity: 1\">Link</a>" ∧
  Html.render ergStaticUrlsView =
    "<div><a href=\"/docs\">Docs</a><a href=\"#top\">Top</a><a href=\"https://example.com\">Ext</a><img src=\"/logo.png\" alt=\"Logo\"><form action=\"/submit\"><button type=\"submit\">Go</button></form></div>" := by cbv

-- Verify automatic component `style=` forwarding on pure, hoisted stateful, Schema.Form, and explicit `prop style` bypass
example : (match StyleForwardShowcase.view StyleForwardShowcase.init with
  | .element "main" [.attr "style" "margin: 0"] [
      .element "button" [.attr "type" "button", .cls c1] [.text "One"],
      .element "button" [.attr "type" "button", .cls c2a, .cls c2b] [.text "Two"],
      .element "div" [.cls "hoisted", .cls c3] _,
      .element "div" [.attr "data-custom-style" "passed-as-prop"] [.text "ok"],
      .element "form" formAttrs _,
      .element "div" [] []] =>
      c1 == ergBase.className && c2a == ergBase.className && c2b == ergActive.className &&
      c3 == ergBase.className && formAttrs.any (fun | .cls c => c == ergBase.className | _ => false)
  | _ => false) = true := by cbv

-- Verify fine-grained lifting preserves signals when using component-level `let`
example : (match ErgDerivedComp.app.template with
  | .element "section" _ [.element "span" _ [.dyn _], .ifElse _ _ _, .keyedList "ul" _ _ _ _ _ _ (some _)] => true
  | _ => false) = true := by cbv

-- Verify inline JSX lambda handlers in ErgLambdaComp update state and emit events properly
example : (
  let u := ErgLambdaComp.update
  let s0 := ErgLambdaComp.init
  match ErgLambdaComp.view s0 with
  | .element "div" _ [
      .element "button" [_, .on "click" mInc] _,
      .element "button" [_, .on "click" mRst] _,
      .element "button" [_, .on "click" mEm] _,
      .element "input" [_, .onValue "input" fIn1] _,
      .element "input" [_, .onValue "input" fIn2] _,
      .element "input" [_, .onValue "input" fIn3] _,
      .element "span" [.on "pointerover" mOver, .on "pointerleave" mLeave] _] =>
      let (s1, o1) := u s0 mInc
      let (s2, o2) := u s1 mEm
      let (s3, _) := u s2 (fIn1 "  trim me  ")
      let (s4, _) := u s3 (fIn2 "abc")
      let (s5, o5) := u s4 (fIn3 "hello")
      let (s6, _) := u s5 mOver
      let (s7, _) := u s6 mLeave
      let (s8, _) := u s7 mRst
      s1.count == 1 && s1.note == "inc" && o1.isNone &&
      o2 == some (.changed 1) &&
      s3.note == "trim me" &&
      s4.count == 3 && s4.note == "ABC" &&
      s5.note == "hello" && o5 == some (.changed 5) &&
      s6.note == "hover" && s7.note == "" &&
      s8.count == 0 && s8.note == ""
  | _ => false) = true := by cbv

check_decls [PureUnitFnComp.view, LoopAndCatchComp.app_view_eq, CachePolicySchema.shortCache, DurationColDb.timers.t1, durationArithmeticOk,
  namedCalcCaller_ensures, InferredRouteComp.app_view_eq, NamedInferredRouteComp.app_view_eq, roughEdgesOk,
  WideCheckRouter.round_trip, wideDraftDecEqCheck, wideDraftLawfulBeqCheck,
  ErgPureControls.view, ErgLambdaComp.view, ErgDerivedComp.app_view_eq, ErgDerivedComp.nonNegItems, ErgDerivedComp.sumPresent,
  ErgDerivedStyled.app_view_eq, ErgDerivedStyled.sumStyled, StyleForwardShowcase.app_view_eq, UnifiedCatchComp.app_view_eq,
  pureCatchOptFallback, pureCatchOptCaseNone, pureCatchExceptSingle_ensures, pureCatchMultiArms, pureCatchInLoop, pureCatchLazyUnwrap,
  sumKvEntries_ensures, sumIndexedKv, VecFieldSchema,
  strDotMethodsOk1, strDotMethodsOk2, strDotMethodsOk3, strContainsCharCheck]
end SyntaxChecks

end
