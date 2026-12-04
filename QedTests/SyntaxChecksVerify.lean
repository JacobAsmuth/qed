module
prelude
public import Qed
import QedTests.CheckHelper

@[expose] public section
open Qed

namespace SyntaxChecks

/-! ## Grammar Upgrades (`private`/`const`, `for`/`mut`/`range`/`break`/`continue`, `??`, enum examples) -/
private schema PrivateToken:
  label : String where 1 <= label.length <= 16
  score : Nat    where score <= 100
  example okTok: label = "alpha", score = 42
  rejects badTok: label = "", score = 5
private enum PrivateStage:
  queued
  running = "in-progress"
  done
private enum PrivateMsg:
  ping
  note(text: String)
const DEFAULT_STEP : Nat = 3
private const SECRET_CAP = 100
const ALLOWED_REGIONS : String[] = ["us", "eu"]
enum OrderRole:
  viewer
  editor
  admin
fn OrderRole.rank(self: OrderRole) -> Nat:
  match self:
    case .viewer: return 0
    case .editor: return 1
    case .admin: return 2
fn OrderRole.atLeast(self: OrderRole, other: OrderRole) -> Bool:
  example refl(r: OrderRole): r.atLeast(r) == true
  example trans(a: OrderRole, b: OrderRole, c: OrderRole) where a.atLeast(b) == true, b.atLeast(c) == true: a.atLeast(c) == true
  example rankMonotone(r: OrderRole, bonus: Nat): r.rank() + bonus >= r.rank()
  return self.rank() >= other.rank()
private fn OrderRole.isPrivileged(self: OrderRole) -> Bool: return self.atLeast(.editor)
fn sumRange1(n: Nat) -> Nat:
  let mut acc = 0
  for i in range(n): acc += i
  return acc
fn sumRange2(lo: Nat, hi: Nat) -> Nat:
  let mut acc = 0
  for i in range(lo, hi): acc += i
  return acc
fn sumRange3(lo: Nat, hi: Nat, step: Nat) -> Nat:
  let mut acc = 0
  for i in range(lo, hi, step): acc += i
  return acc
fn findFirstOver(xs: Nat[], limit: Nat) -> Nat?:
  for x in xs:
    if x <= limit: continue
    if x > 100: break
    return some(x)
  return none
fn collectEvens(n: Nat) -> Nat[]:
  let mut out : Nat[] = []
  for i in range(0, n, 2): out.push(i)
  return out
fn nestedBreak(rows: Nat, cols: Nat) -> Nat:
  let mut total = 0
  for r in range(rows):
    for c in range(cols):
      if c == 2: break
      total += r * 10 + c
  return total
fn mutArith(n: Nat) -> Nat:
  let mut x = n
  x -= 2
  x = x + 1
  return x
fn coalesceOpt(a: Nat?, b: Nat?, fallback: Nat) -> Nat: return a ?? b ?? fallback
fn coalesceRes(r: Resource Nat, fallback: Nat) -> Nat: return r ?? fallback
fn coalesceCached(c: Cached Nat, fallback: Nat) -> Nat: return c ?? fallback
example : (let tok := PrivateToken.okTok
  tok.label.val == "alpha" && tok.score.val == 42 && LawfulKey.toKey PrivateStage.running == "in-progress" &&
  (match PrivateMsg.note "ok" with | .note s => s == "ok" | .ping => false) &&
  DEFAULT_STEP == 3 && SECRET_CAP == 100 && ALLOWED_REGIONS == #["us", "eu"] &&
  OrderRole.admin.isPrivileged && !OrderRole.viewer.isPrivileged) = true := by cbv
bad_fn "`break` can only be used inside a `for` loop" badBreakOutsideFor(n: Nat) -> Nat : break || return n
bad_fn "`continue` can only be used inside a `for` loop" badContinueOutsideFor(n: Nat) -> Nat : continue || return n
bad_fn "cannot assign to `x` in pure" badAssignImmutable(n: Nat) -> Nat : let x = n || x = 5 || return x
bad_fn "mutable variable `acc` is already declared in this scope" badDupLetMut(n: Nat) -> Nat : let mut acc = 0 || let mut acc = n || return acc
bad_fn "shadows mutable variable `acc`" badForShadowMut(n: Nat) -> Nat : let mut acc = 0 || for acc in range(n): acc += 1 || return acc
bad_fn "`range(...)` expects 1, 2, or 3 arguments" badRangeZero() -> Nat : let mut s = 0 || for i in range(): s += i || return s
bad_fn "`range(...)` expects 1, 2, or 3 arguments" badRangeFour() -> Nat : let mut s = 0 || for i in range(0, 10, 2, 1): s += i || return s

/-! ## Ground Kernel `example`, Cons Patterns, Tuple `let`, Multiline Signatures & Type Inference -/
fn parseBigJsonAndEncode(raw: String) -> Except String String:
  example largeJsonGround:
    parseBigJsonAndEncode("{\"service\":\"qed-cloud-api\",\"region\":\"us-east1\",\"replicas\":3,\"env\":\"production\",\"tags\":[\"verified\",\"kernel\",\"kernel-checked\",\"fast-decide\"],\"description\":\"ground example over 150 characters touching Json.parse, String.toUTF8, and Base64\"}") == .ok("cWVkLWNsb3VkLWFwaQ==")
  match Qed.Json.parse(raw):
    case .error(e): return .error(e)
    case .ok(j):
      let name = j.strAtD("service", "")
      return .ok(Qed.Base64.encode(name.toUTF8))
fn multilineAndErgo(
  xs: List Nat,
  pair: (Nat, String),
  arr: String[]
) -> Except String Json:
  example ergoPureWorks:
    multilineAndErgo([10, 20], (3, "ok"), ["first"]) == .ok(Json.object([("sum", Qed.toJson(33)), ("first", .str("first")), ("items", Json.array([.str("ok")]))]))
  let (n, label) = pair
  let mut items : List Json = []
  items = .str(label) :: items
  let mut total = n
  match xs:
    case []: total += 0
    case a :: b :: _: total += a + b
    case a :: _: total += a
  let first = arr[0]? ?? "none"
  return .ok(Json.object([("sum", Qed.toJson(total)), ("first", .str(first)), ("items", Json.array(items.toArray))]))
component ErgoComp:
  state items : List Nat = [1, 2, 3]
  state out   : Nat = 0
  action step(p: (Nat, Nat)):
    let (a, b) = p
    match items:
      case []: out = a + b
      case h :: rest: items = rest; out = h + a + b
  view: <div>{match items: case []: <span>"empty"</span> case h :: _: <span>{h}</span>}</div>

/-! ## Relational `ensures` (`all`, self-calls, one-armed `if`/`if let`, O(k + S) string injectivity) -/
fn isValidGcpSecretId(s: String) -> Bool:
  return s.length > 0 and s.length <= 255 and s.all(c => ('a' <= c and c <= 'z') or ('A' <= c and c <= 'Z') or ('0' <= c and c <= '9') or c == '-' or c == '_')
fn mkGcpSecretId?(tenantId: Nat, appId: Nat, env: String, name: String) -> String?:
  ensures if let some(id) = result: isValidGcpSecretId(id)
  ensures all t2: Nat, a2: Nat, e2: String, n2: String:
    if result.isSome and result == mkGcpSecretId?(t2, a2, e2, n2):
      tenantId == t2 and appId == a2 and env == e2 and name == n2
  if env not in ["dev", "staging", "prod"]: return none
  if name.length == 0 or name.length > 64: return none
  if not name.all(c => ('a' <= c and c <= 'z') or ('0' <= c and c <= '9') or c == '_'): return none
  if toString(tenantId).length > 20 or toString(appId).length > 20: return none
  return some(f"qed-t{tenantId}-a{appId}-{env}-{name}")
fn mkBucketKey?(tenantId: Nat, env: String, name: String) -> String?:
  ensures all t2, e2, n2: result.isSome and result == mkBucketKey?(t2, e2, n2) -> tenantId == t2 and env == e2 and name == n2
  if env.length == 0 or not env.all(c => ('a' <= c and c <= 'z') or ('0' <= c and c <= '9')): return none
  if name.length == 0: return none
  return some(f"bkt/{tenantId}/{env}/{name}")
fn mkIntKey?(x: Int, y: Int, tag: String) -> String?:
  ensures all x2, y2, t2: if result.isSome and result == mkIntKey?(x2, y2, t2): x == x2 and y == y2 and tag == t2
  if tag.length == 0 or tag.contains('/'): return none
  return some(f"k/{x}/{y}/{tag}")
fn isCleanSlug(s: String) -> Bool:
  return s.length > 0 and s.all(c => ('a' <= c and c <= 'z') or ('0' <= c and c <= '9'))
fn mkHelperKey?(org: String, repo: String) -> String?:
  ensures all o2, r2: if result.isSome and result == mkHelperKey?(o2, r2): org == o2 and repo == r2
  if not isCleanSlug(org) or not isCleanSlug(repo): return none
  return some(f"gh:{org}/{repo}")
fn clamp0_100(x: Int) -> Int:
  ensures all x2: Int: x <= x2 -> result <= clamp0_100(x2)
  if x < 0: return 0
  if x > 100: return 100
  return x
fn normalizePort(p: Nat) -> Nat:
  ensures normalizePort(result) == result
  if p == 0: return 80
  if p > 65535: return 65535
  return p
fn mkScopedKey(isAdmin: Bool, tenantId: Nat) -> String:
  ensures all b2: Bool, t2: Nat: result == mkScopedKey(b2, t2) -> isAdmin == b2 and tenantId == t2
  if isAdmin: return f"adm-{tenantId}"
  return f"usr-{tenantId}"
fn mkDeepKey10?(a: Nat, b: Nat, c: Nat, g: Nat, d: String, e: String, f: String) -> String?:
  ensures all a2, b2, c2, g2, d2, e2, f2:
    if result.isSome and result == mkDeepKey10?(a2, b2, c2, g2, d2, e2, f2):
      a == a2 and b == b2 and c == c2 and g == g2 and d == d2 and e == e2 and f == f2
  if a == 0: return none
  if b == 0: return none
  if c == 0: return none
  if g == 0: return none
  if a > 1000000: return none
  if b > 1000000: return none
  if d not in ["us", "eu", "ap"]: return none
  if e.length == 0 or not e.all(ch => ('a' <= ch and ch <= 'z') or ('0' <= ch and ch <= '9')): return none
  if f.length == 0 or f.length > 64: return none
  if toString(c).length > 10 or toString(g).length > 10: return none
  return some(f"pfx-{a}-{b}-{c}-{g}-{d}-{e}-{f}")
check_decls [mkGcpSecretId?_ensures_1, mkGcpSecretId?_ensures_2, mkBucketKey?_ensures, mkIntKey?_ensures,
  mkHelperKey?_ensures, clamp0_100_ensures, normalizePort_ensures, mkScopedKey_ensures, mkDeepKey10?_ensures]
bad_fn "`ensures` contract failed for `mkBadSecretId?`:\n  • action `right` must satisfy:  env = e2\n  • action `right` must satisfy:  name = n2" mkBadSecretId?(tenantId: Nat, env: String, name: String) -> String? ||
  ensures all t2: Nat, e2: String, n2: String: if result.isSome and result == mkBadSecretId?(t2, e2, n2): tenantId == t2 and env == e2 and name == n2 :
  if env not in ["dev", "dev-eu", "prod"]: return none || if name.length == 0: return none || return some(f"qed-t{tenantId}-{env}-{name}")
bad_fn "`ensures` contract failed for `mkBadConcat`:\n  • action `left` must satisfy:  a = a2\n  • action `right` must satisfy:  b = b2" mkBadConcat(a: Nat, b: Nat) -> String || ensures all a2: Nat, b2: Nat: result == mkBadConcat(a2, b2) -> a == a2 and b == b2 : return f"k-{a}{b}"
bad_fn "`ensures` contract failed for `mkBadValidity?`" mkBadValidity?(tenantId: Nat, name: String) -> String? || ensures if let some(id) = result: isValidGcpSecretId(id) : if name.length == 0: return none || return some(f"k-{tenantId}-{name}")

/-! ## Issue #22 Section 2: Ground `String.all`, Helper `Char -> Bool`, `List.mem_cons`, `::`, `qedSeqLit%`, `Repr Json` -/
fn isGcpSecretCharHelper(c: Char) -> Bool:
  if c == '-' or c == '_': return true
  return c.isLower or c.isUpper or c.isDigit
fn isValidGcpSecretIdHelper(s: String) -> Bool:
  example ok: isValidGcpSecretIdHelper("qed-t1-a2-prod-api_key") == true
  example bad: isValidGcpSecretIdHelper("bad/key") == false
  return s.length > 0 and s.length <= 255 and s.all(isGcpSecretCharHelper)
fn mkSecretWithHelper?(tenantId: Nat, name: String) -> String?:
  ensures if let some(id) = result: isValidGcpSecretIdHelper(id) and id.toList.all(isGcpSecretCharHelper)
  if name.length == 0 or name.length > 64: return none
  if not name.all(c => c.isLower or c.isDigit or c == '_'): return none
  if toString(tenantId).length > 20: return none
  return some(f"t-{tenantId}-{name}")
schema Sec2AlertEv:
  kind: String
  msg: String
schema Sec2Snap:
  requests: Nat
  errors: Nat
  latencyMs: Nat
fn evaluateSec2Alerts(snap: Sec2Snap) -> Sec2AlertEv[]:
  ensures snap.requests == 0 -> (all ev in result: ev.kind != "high_error_rate")
  if snap.requests > 0 and snap.errors * 100 >= snap.requests * 5:
    return [{ kind = "high_error_rate", msg = f"errors={snap.errors}" }]
  if snap.latencyMs > 1000:
    return [{ kind = "high_latency", msg = f"latency={snap.latencyMs}ms" }]
  return []
fn evaluateSec2AlertsMut(snap: Sec2Snap) -> Sec2AlertEv[]:
  ensures snap.requests == 0 -> (all ev in result: ev.kind != "high_error_rate")
  let mut out : Sec2AlertEv[] = []
  if snap.requests > 0 and snap.errors * 100 >= snap.requests * 5:
    out.push({ kind = "high_error_rate", msg = f"errors={snap.errors}" })
  if snap.latencyMs > 1000:
    out.push({ kind = "high_latency", msg = f"latency={snap.latencyMs}ms" })
  if snap.latencyMs > 5000:
    out.push({ kind = "critical_latency", msg = f"crit={snap.latencyMs}ms" })
  return out
fn consAndJsonExample(n: Nat, xs: List Nat) -> List Nat:
  example consOk: consAndJsonExample(2, [10]) == 3 :: 4 :: [10]
  example jsonPolOk:
    let pol = Json.object([("k", .str("v")), ("bindings", Json.array([Json.object([("role", .str("r")), ("members", Json.array([.str("m")]))])]))]);
    pol.strAtD("k") == "v"
  return n + 1 :: n + 2 :: xs
schema JsonPayloadRec:
  label: String
  body: Json
example : Repr JsonPayloadRec := inferInstance
check_decls [isValidGcpSecretIdHelper_example_ok, isValidGcpSecretIdHelper_example_bad, mkSecretWithHelper?_ensures,
  evaluateSec2Alerts_ensures, evaluateSec2AlertsMut_ensures, consAndJsonExample_example_consOk, consAndJsonExample_example_jsonPolOk]
bad_fn "`example` failed for `badGroundStrAll`" badGroundStrAll(s: String) -> Bool || example wrong: badGroundStrAll("abc") == false : return s.all(c => c >= 'a' and c <= 'z')
bad_fn "`example` failed for `badGroundBigBase64`" badGroundBigBase64(s: String) -> String ||
  example wrong: badGroundBigBase64("abcdefghijklmnopqrstuvwxyz0123456789abcdefghijklmnopqrstuvwxyz0123456789abcdefghijklmnopqrstuvwxyz0123456789abcdefghijklmnopqrstuvwxyz0123456789abcdefghijklmnopqrstuvwxyz") == "wrong" :
  return Qed.Base64.encode(s.toUTF8)

/-! ## Issue #22 Section 1.3: Pure `fn` `for`-Loop Invariants (Phase A + Phase B + Diagnostics) -/
schema LoopShard:
  id     : String
  active : Bool
  used   : Nat
  cap    : Nat
fn selectAvailableShard(shards: LoopShard[]) -> LoopShard?:
  ensures if let some(b) = result: b in shards
  ensures if let some(b) = result: b.active and b.used < b.cap
  ensures if let some(b) = result: all s in shards: (s.active and s.used < s.cap) -> b.used <= s.used
  ensures (any s in shards: s.active and s.used < s.cap) -> result.isSome
  let mut best : LoopShard? = none
  for shard in shards:
    if shard.active and shard.used < shard.cap:
      match best:
        case none: best = some(shard)
        case some(cur):
          if shard.used < cur.used: best = some(shard)
  return best
fn findActiveShard(shards: LoopShard[]) -> LoopShard?:
  ensures if let some(b) = result: b in shards and b.active
  ensures (any s in shards: s.active) -> result.isSome
  for shard in shards:
    if shard.active: return some(shard)
  return none
fn filterActiveShards(shards: LoopShard[]) -> LoopShard[]:
  ensures all e in result: e in shards and e.active
  ensures result.size <= shards.size
  let mut out : LoopShard[] = []
  for shard in shards:
    if shard.active: out.push(shard)
  return out
fn sumPositiveLoop(xs: Nat[]) -> Nat:
  ensures result >= xs.size
  let mut acc : Nat = 0
  for x in xs:
    acc = acc + x + 1
  return acc
fn countToLoop(n: Nat) -> Nat:
  ensures result == n
  let mut acc : Nat = 0
  for _i in range(n):
    acc = acc + 1
  return acc
fn guardedLoopSum(xs: Nat[]) -> Nat:
  ensures result >= xs.size
  if xs.size == 0: return 0
  let mut acc : Nat = 0
  for x in xs:
    acc = acc + x + 1
  return acc
fn findFirstGtLoop(xs: Nat[], threshold: Nat) -> Nat?:
  ensures if let some(v) = result: v in xs and v > threshold
  let mut found : Nat? = none
  for x in xs:
    if x <= threshold: continue
    found = some(x)
    break
  return found
schema LoopCand:
  id       : String
  active   : Bool
  weight   : Nat
  priority : Nat
fn loopCandScore(x: LoopCand) -> Nat:
  return x.weight * 2 + x.priority
fn pickBestCand(items: LoopCand[]) -> LoopCand?:
  ensures if let some(b) = result: b in items and b.active
  ensures if let some(b) = result: all x in items: x.active -> loopCandScore(b) >= loopCandScore(x)
  ensures (any x in items: x.active) -> result.isSome
  let mut best : LoopCand? = none
  let mut bestScore : Nat = 0
  for item in items:
    invariant if let some(b) = best: bestScore == loopCandScore(b)
    if item.active:
      let sc = loopCandScore(item)
      if best.isNone or sc > bestScore:
        best = some(item)
        bestScore = sc
  return best
fn pickBestActiveCand(items: LoopCand[]) -> LoopCand?:
  ensures if let some(b) = result: b in items and b.active
  ensures if let some(b) = result: all x in items: x.active -> b.weight <= x.weight
  let mut active : LoopCand[] = []
  for item in items:
    invariant all a in active: a in items and a.active
    invariant all x in seen: x.active -> x in active
    if item.active: active.push(item)
  let mut best : LoopCand? = none
  for item in active:
    match best:
      case none: best = some(item)
      case some(cur):
        if item.weight < cur.weight: best = some(item)
  return best
fn triangularLoop(n: Nat) -> Nat:
  ensures 2 * result == n * (n + 1)
  let mut acc : Nat = 0
  for i in range(n):
    invariant 2 * acc == seen.length * (seen.length + 1) prove:
      subst ‹i = seen.length›
      have h : (seen.length + 1) * (seen.length + 1 + 1) = seen.length * (seen.length + 1) + 2 * (seen.length + 1) := by
        simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    acc = acc + (i + 1)
  return acc
fn standaloneLoopInv(xs: Nat[]) -> Nat:
  let mut total : Nat = 0
  for x in xs:
    invariant total >= seen.length
    total = total + x + 1
  return total
fn multiClauseLoopInv(xs: Nat[]) -> Nat:
  ensures result >= xs.size
  let mut a : Nat = 0
  let mut b : Nat = 0
  for x in xs:
    invariant a >= seen.length, b >= a
    a = a + 1
    b = b + x + 1
  return b
fn nestedLoopSum(grid: Nat[][]) -> Nat:
  ensures result >= grid.size
  let mut total : Nat = 0
  for row in grid:
    invariant total >= seen.length
    let mut rowSum : Nat = 1
    for cell in row:
      invariant rowSum >= 1
      rowSum = rowSum + cell
    total = total + rowSum
  return total
fn sumWithInvGround(xs: Nat[]) -> Nat:
  example groundOk: sumWithInvGround([1, 2, 3]) == 9
  ensures result >= xs.size
  let mut acc : Nat = 0
  for x in xs:
    invariant acc >= seen.length
    acc = acc + x + 1
  return acc
check_decls [selectAvailableShard_ensures_1, selectAvailableShard_ensures_2, selectAvailableShard_ensures_3, selectAvailableShard_ensures_4,
  findActiveShard_ensures_1, findActiveShard_ensures_2, filterActiveShards_ensures_1, filterActiveShards_ensures_2,
  sumPositiveLoop_ensures, countToLoop_ensures, guardedLoopSum_ensures, findFirstGtLoop_ensures,
  pickBestCand_ensures_1, pickBestCand_ensures_2, pickBestCand_ensures_3,
  pickBestActiveCand_ensures_1, pickBestActiveCand_ensures_2,
  triangularLoop_ensures, standaloneLoopInv_loop_invariants, multiClauseLoopInv_ensures, nestedLoopSum_ensures,
  sumWithInvGround_ensures, sumWithInvGround_example_groundOk]
expect_err "loop invariant failed before the first iteration (`seen = []`):\n      must satisfy:  0 >= 1" in
  fn badLoopInit(xs: Nat[]) -> Nat:
    let mut acc : Nat = 0
    for x in xs:
      invariant acc >= 1
      acc = acc + x + 1
    return acc
expect_err "quantifies over the full collection without referencing `seen`" in
  fn badLoopFullColl(shards: LoopShard[]) -> LoopShard?:
    ensures if let some(b) = result: all s in shards: s.active -> b.used <= s.used
    let mut best : LoopShard? = none
    for shard in shards:
      invariant if let some(b) = best: all s in shards: s.active -> b.used <= s.used
      if shard.active:
        match best:
          case none: best = some(shard)
          case some(cur):
            if shard.used < cur.used: best = some(shard)
    return best
expect_err "updates multiple `let mut` variables; add an `invariant <expr>` inside the `for` loop" in
  fn badLoopMultiMut(items: LoopCand[]) -> LoopCand?:
    ensures if let some(b) = result: all x in items: x.active -> loopCandScore(b) >= loopCandScore(x)
    let mut best : LoopCand? = none
    let mut bestScore : Nat = 0
    for item in items:
      if item.active:
        let sc = loopCandScore(item)
        if best.isNone or sc > bestScore:
          best = some(item)
          bestScore = sc
    return best
expect_err "inner `for` loop; add an `invariant <expr>` inside the inner `for` loop too" in
  fn badLoopNested(grid: Nat[][]) -> Nat:
    ensures result >= grid.size
    let mut total : Nat = 0
    for row in grid:
      invariant total >= seen.length
      let mut a : Nat = 1
      let mut b : Nat = 0
      for cell in row:
        b = a
        a = a + cell
      total = total + b
    return total
expect_err "this function has multiple `for` loops; add an `invariant <expr>` inside the first `for` loop" in
  fn badLoopSeq(shards: LoopShard[]) -> LoopShard?:
    ensures if let some(b) = result: b in shards and b.active
    let mut active : LoopShard[] = []
    for shard in shards:
      if shard.active: active.push(shard)
    let mut best : LoopShard? = none
    for shard in active:
      best = some(shard)
    return best
expect_err "loop invariant held, but was not strong enough to prove `ensures` after the loop:\n      must satisfy:  acc >= xs.size + 10" in
  fn badLoopWeakInv(xs: Nat[]) -> Nat:
    ensures result >= xs.size + 10
    let mut acc : Nat = 0
    for x in xs:
      invariant acc >= seen.length
      acc = acc + x + 1
    return acc
expect_err "loop invariant was not preserved on an iteration step (`seen` -> `seen ++ [_x]`):\n      must satisfy:  acc + 1 >= (seen.length + 1) * 2" in
  fn badLoopStandaloneStep(xs: Nat[]) -> Nat:
    let mut acc : Nat = 0
    for _x in xs:
      invariant acc >= seen.length * 2
      acc = acc + 1
    return acc
expect_err "loop `invariant` clauses are only supported in pure `fn` functions" in
  server BadSrvLoopInv:
    state n : Nat = 0
    rpc ping(xs: Nat[]) -> Nat:
      for x in xs:
        invariant n >= 0
        n += x
      return n

/-! ## Verified Collection `min`, `max`, `sort`, `sortDesc`, `isSorted`, `isMinOf`, `isMaxOf`, `filter`, `map` -/
fn selectShardOneLiner(shards: LoopShard[]) -> LoopShard?:
  ensures if let some(b) = result: b in shards and b.active and b.used < b.cap
  ensures if let some(b) = result: all s in shards: (s.active and s.used < s.cap) -> b.used <= s.used
  ensures (any s in shards: s.active and s.used < s.cap) -> result.isSome
  ensures result.isMinOf(shards.filter(s => s.active and s.used < s.cap), s => s.used)
  example picksLeast:
    selectShardOneLiner([
      { id = "a", active = false, used = 0, cap = 10 },
      { id = "b", active = true, used = 5, cap = 10 },
      { id = "c", active = true, used = 2, cap = 10 }
    ]) == some({ id = "c", active = true, used = 2, cap = 10 })
  example noneFull:
    selectShardOneLiner([{ id = "a", active = true, used = 10, cap = 10 }]) == none
  return shards.filter(s => s.active and s.used < s.cap).min(s => s.used)

fn pickBestCandOneLiner(items: LoopCand[]) -> LoopCand?:
  ensures if let some(b) = result: b in items and b.active
  ensures if let some(b) = result: all x in items: x.active -> loopCandScore(x) <= loopCandScore(b)
  ensures (any x in items: x.active) -> result.isSome
  ensures result.isMaxOf(filter(items, x => x.active), loopCandScore)
  example bestScore:
    pickBestCandOneLiner([
      { id = "a", active = true, weight = 3, priority = 1 },
      { id = "b", active = true, weight = 2, priority = 10 },
      { id = "c", active = false, weight = 99, priority = 99 }
    ]) == some({ id = "b", active = true, weight = 2, priority = 10 })
  return max(filter(items, x => x.active), loopCandScore)

fn rankShardsLex(shards: LoopShard[]) -> LoopShard[]:
  ensures result.size == shards.size
  ensures all s in result: s in shards
  ensures all s in shards: s in result
  ensures result.isSorted(s => (Desc(s.active), s.used, Desc(s.cap), s.id))
  example orderCheck:
    rankShardsLex([
      { id = "d", active = false, used = 0, cap = 10 },
      { id = "b", active = true, used = 5, cap = 10 },
      { id = "a", active = true, used = 5, cap = 20 },
      { id = "c", active = true, used = 1, cap = 5 }
    ]) == [
      { id = "c", active = true, used = 1, cap = 5 },
      { id = "a", active = true, used = 5, cap = 20 },
      { id = "b", active = true, used = 5, cap = 10 },
      { id = "d", active = false, used = 0, cap = 10 }
    ]
  return shards.sort(s => (Desc(s.active), s.used, Desc(s.cap), s.id))

fn pickShardTieBreak(shards: LoopShard[]) -> LoopShard?:
  ensures if let some(b) = result: b in shards
  ensures if let some(b) = result: all s in shards: b.used <= s.used and (b.used == s.used -> b.id <= s.id)
  return shards.min(s => (s.used, s.id))

fn firstSortedShard(shards: LoopShard[]) -> LoopShard?:
  ensures result.isMinOf(shards, s => s.used)
  return shards.sort(s => s.used)[0]?

fn sortedActiveShards(shards: LoopShard[]) -> LoopShard[]:
  ensures result.isSorted(s => s.used)
  ensures all s in result: s in shards and s.active
  ensures result.size <= shards.size
  return shards.sort(s => s.used).filter(s => s.active)

fn filterKeepsSorted(shards: LoopShard[]) -> LoopShard[]:
  requires shards.isSorted(s => s.used)
  ensures result.isSorted(s => s.used)
  return shards.filter(s => s.active)

fn freeFnCollPipeline(xs: Nat[]) -> Nat[]:
  ensures result.size <= xs.size
  ensures all y in result: y >= 1
  ensures isSorted(result)
  example pipelineOk: freeFnCollPipeline([3, 0, 2, 1]) == [2, 3, 4]
  return sort(map(filter(xs, x => x > 0), x => x + 1))

fn sortDescNats(xs: Nat[]) -> Nat[]:
  ensures result.size == xs.size
  ensures result.isSortedDesc()
  example descOk: sortDescNats([1, 4, 2, 3]) == [4, 3, 2, 1]
  return sortDesc(xs)

fn clampScalarMinMax(x: Nat, lo: Nat, hi: Nat) -> Nat:
  requires lo <= hi
  ensures result >= lo and result <= hi
  ensures result == min(max(x, lo), hi)
  if x < lo: return lo
  if x > hi: return hi
  return x

fn minListNats(xs: List Nat) -> Nat?:
  ensures result.isMinOf(xs)
  ensures if let some(m) = result: m in xs and (all x in xs: m <= x)
  return min(xs)

fn sortListCands(items: List LoopCand) -> List LoopCand:
  ensures result.length == items.length
  ensures isSorted(result, loopCandScore)
  return sort(items, loopCandScore)

fn checkSortedBool(xs: Nat[]) -> Bool:
  example yes: checkSortedBool([1, 2, 2, 5]) == true
  example no: checkSortedBool([1, 3, 2]) == false
  return xs.isSorted()

fn ensureSortedFlow(xs: Nat[]) -> Nat[]:
  ensures result.isSorted()
  ensures result.size == xs.size
  if xs.isSorted(): return xs
  return xs.sort()

fn shardCustomCmp(a: LoopShard, b: LoopShard) -> Bool:
  return a.used < b.used or (a.used == b.used and a.cap >= b.cap)

fn sortCustomLam(shards: LoopShard[]) -> LoopShard[]:
  ensures result.size == shards.size
  ensures result.isSorted((a, b) => a.used < b.used or (a.used == b.used and a.cap >= b.cap))
  return shards.sort((a, b) => a.used < b.used or (a.used == b.used and a.cap >= b.cap))

fn minCustomLam(shards: LoopShard[]) -> LoopShard?:
  ensures result.isMinOf(shards, (a, b) => a.used < b.used or (a.used == b.used and a.cap >= b.cap))
  return shards.min((a, b) => a.used < b.used or (a.used == b.used and a.cap >= b.cap))

fn sortCustomNamed(shards: LoopShard[]) -> LoopShard[]:
  ensures result.size == shards.size
  ensures result.isSorted(shardCustomCmp)
  return shards.sort(shardCustomCmp)

fn maxCustomNamed(shards: LoopShard[]) -> LoopShard?:
  ensures result.isMaxOf(shards, shardCustomCmp)
  return max(shards, shardCustomCmp)

fn manualLoopIsMinOf(shards: LoopShard[]) -> LoopShard?:
  ensures result.isMinOf(shards.filter(s => s.active and s.used < s.cap), s => s.used)
  let mut best : LoopShard? = none
  for s in shards:
    if s.active and s.used < s.cap:
      match best:
        case none: best = some(s)
        case some(cur):
          if s.used < cur.used: best = some(s)
  return best

fn manualLoopEqMin(shards: LoopShard[]) -> LoopShard?:
  ensures result == shards.min(s => s.used)
  let mut best : LoopShard? = none
  for s in shards:
    match best:
      case none: best = some(s)
      case some(cur):
        if s.used < cur.used: best = some(s)
  return best

fn manualLoopTieBreakStr(shards: LoopShard[]) -> LoopShard?:
  ensures if let some(b) = result: if let some(m) = shards.min(s => s.id): b.id == m.id
  let mut best : LoopShard? = none
  for s in shards:
    invariant if let some(b) = best: b in seen and (all x in seen: b.id <= x.id)
    invariant best.isNone -> seen.isEmpty
    match best:
      case none: best = some(s)
      case some(cur):
        if s.id <= cur.id: best = some(s)
  return best

fn sortStringsAndInts(xs: String[]) -> String[]:
  ensures result.isSorted()
  ensures result.size == xs.size
  example alpha: sortStringsAndInts(["pear", "apple", "banana"]) == ["apple", "banana", "pear"]
  example sortedProp: sortStringsAndInts(["c", "a", "b"]).isSorted()
  return sort(xs)

fn minIntVals(xs: Int[]) -> Int?:
  ensures result.isMinOf(xs)
  example negs: minIntVals([3, -5, 2, -1]) == some(-5)
  example minProp: minIntVals([3, -5, 2]).isMinOf([3, -5, 2])
  return min(xs)

fn sortPreservesSum(shards: LoopShard[]) -> LoopShard[]:
  ensures result.sumBy(s => s.used) == shards.sumBy(s => s.used)
  ensures result.isSorted(s => s.used)
  return shards.sort(s => s.used)

component SortedCollectionComp:
  state items : Nat[] = []
  action addPos(x: Nat):
    if x > 0:
      items = items.push(x).sort()
  action keepPos(xs: Nat[]):
    items = sort(map(filter(xs, x => x > 0), x => x + 1))
  invariant allPos: all x in items: x > 0
  invariant alwaysSorted: items.isSorted()
  view: <div>{items.size}</div>

check_decls [selectShardOneLiner_ensures_1, selectShardOneLiner_ensures_2, selectShardOneLiner_ensures_3, selectShardOneLiner_ensures_4,
  selectShardOneLiner_example_picksLeast, selectShardOneLiner_example_noneFull,
  pickBestCandOneLiner_ensures_1, pickBestCandOneLiner_ensures_2, pickBestCandOneLiner_ensures_3, pickBestCandOneLiner_ensures_4,
  rankShardsLex_ensures_1, rankShardsLex_ensures_2, rankShardsLex_ensures_3, rankShardsLex_ensures_4, rankShardsLex_example_orderCheck,
  pickShardTieBreak_ensures_1, pickShardTieBreak_ensures_2, firstSortedShard_ensures,
  sortedActiveShards_ensures_1, sortedActiveShards_ensures_2, sortedActiveShards_ensures_3, filterKeepsSorted_ensures,
  freeFnCollPipeline_ensures_1, freeFnCollPipeline_ensures_2, freeFnCollPipeline_ensures_3, freeFnCollPipeline_example_pipelineOk,
  sortDescNats_ensures_1, sortDescNats_ensures_2, sortDescNats_example_descOk,
  clampScalarMinMax_ensures_1, clampScalarMinMax_ensures_2,
  minListNats_ensures_1, minListNats_ensures_2, sortListCands_ensures_1, sortListCands_ensures_2,
  checkSortedBool_example_yes, checkSortedBool_example_no, ensureSortedFlow_ensures_1, ensureSortedFlow_ensures_2,
  sortCustomLam_ensures_1, sortCustomLam_ensures_2, minCustomLam_ensures,
  sortCustomNamed_ensures_1, sortCustomNamed_ensures_2, maxCustomNamed_ensures,
  manualLoopIsMinOf_ensures, manualLoopEqMin_ensures, manualLoopTieBreakStr_ensures,
  sortStringsAndInts_ensures_1, sortStringsAndInts_ensures_2, sortStringsAndInts_example_alpha, sortStringsAndInts_example_sortedProp,
  minIntVals_ensures, minIntVals_example_negs, minIntVals_example_minProp,
  sortPreservesSum_ensures_1, sortPreservesSum_ensures_2]

expect_err "custom comparator failed totality check" in
  fn badStrictCmp(shards: LoopShard[]) -> LoopShard[]:
    ensures result.isSorted((a, b) => a.used < b.used)
    return shards.sort((a, b) => a.used < b.used)
expect_err "custom comparator failed transitivity check" in
  fn badNonTransCmp(xs: Nat[]) -> Nat[]:
    ensures result.isSorted((a, b) => a <= b + 1)
    return xs.sort((a, b) => a <= b + 1)
expect_err "`ensures` contract failed for `badUnsortedFn`" in
  fn badUnsortedFn(xs: Nat[]) -> Nat[]:
    ensures result.isSorted()
    return xs

/-! ## Issue #22 Item 1: Bitwise (`&`, `|`, `^`, `<<`, `>>`, `~`), Exponentiation (`**`), & Constant-Time Equality -/

schema BitOpsOut:
  powVal  : Nat
  bandVal : Nat
  borVal  : Nat
  bxorVal : Nat
  shlVal  : Nat
  shrVal  : Nat
  negPow  : Int

fn bitOpsAndPowDemo(a: Nat, b: Nat) -> BitOpsOut:
  example powRightAssoc: (bitOpsAndPowDemo(2, 3)).powVal == 512
  example bitPrec:
    let r = bitOpsAndPowDemo(0xf0, 0x3c);
    r.bandVal == 0x30 and r.borVal == 0xfc and r.bxorVal == 0xcc and r.shlVal == 0x3c0 and r.shrVal == 0x3c and r.negPow == -4
  return {
    powVal = a ** 3 ** 2,
    bandVal = a & b,
    borVal = a | b,
    bxorVal = a ^ b,
    shlVal = a << 2,
    shrVal = a >> 2,
    negPow = -(2 : Int) ** 2
  }

fn bitPrecedenceChecks(x: Nat, opt: Nat?) -> (Bool, Nat, Nat):
  example tightCmp: (bitPrecedenceChecks(0x5a, none)).fst == true
  example tightCoal: (bitPrecedenceChecks(0, none)).snd.fst == 0x3
  example xorTighterThanOr: (bitPrecedenceChecks(0, some(5))).snd.snd == 1
  return (x & 0x0f == 0x0a, opt ?? 0x1 | 0x2, 1 | 2 ^ 3)

fn bitNotU8(x: UInt8) -> UInt8:
  example invLow: bitNotU8(0x0f) == 0xf0
  return ~x

fn fnv1a64(s: String) -> UInt64:
  example emptyVec: fnv1a64("") == 0xcbf29ce484222325
  example foobarVec: fnv1a64("foobar") == 0x85944171f73967e8
  let bytes = s.toUTF8
  let mut h : UInt64 = 0xcbf29ce484222325
  for i in range(bytes.size):
    let b = bytes.get!(i).toUInt64
    h = (h ^ b) * 0x100000001b3
  return h

fn u64ToHexLower(v: UInt64) -> String:
  example zeroHex: u64ToHexLower(0) == "0000000000000000"
  example deadbeefHex: u64ToHexLower(0x0123456789abcdef) == "0123456789abcdef"
  let digits = "0123456789abcdef".toUTF8
  let mut out = ByteArray.emptyWithCapacity(16)
  for i in range(16):
    let shift : UInt64 = ((15 - i) * 4).toUInt64
    let nib = ((v >> shift) & 0xf).toNat
    out = out.push(digits.get!(nib))
  return String.fromUTF8!(out)

fn verifyBytesCtEq(a: Bytes, b: Bytes) -> Bool:
  ensures result == (a == b)
  example eqSame: verifyBytesCtEq("secret".toUTF8, "secret".toUTF8) == true
  example neqDiff: verifyBytesCtEq("secret".toUTF8, "secrex".toUTF8) == false
  example neqLen: verifyBytesCtEq("abc".toUTF8, "abcd".toUTF8) == false
  return Bytes.ctEq(a, b)

fn verifyBytesDotCtEq(a: Bytes, b: Bytes) -> Bool:
  ensures result == (a == b)
  return a.ctEq(b)

fn verifyStrCtEq(a: String, b: String) -> Bool:
  ensures result == (a == b)
  example eqStr: verifyStrCtEq("tok_123", "tok_123") == true
  example neqStr: verifyStrCtEq("tok_123", "tok_124") == false
  return Str.ctEq(a, b)

fn verifyStrDotCtEq(a: String, b: String) -> Bool:
  ensures result == (a == b)
  return a.ctEq(b)

check_decls [bitOpsAndPowDemo_example_powRightAssoc, bitOpsAndPowDemo_example_bitPrec,
  bitPrecedenceChecks_example_tightCmp, bitPrecedenceChecks_example_tightCoal, bitPrecedenceChecks_example_xorTighterThanOr,
  bitNotU8_example_invLow, fnv1a64_example_emptyVec, fnv1a64_example_foobarVec,
  u64ToHexLower_example_zeroHex, u64ToHexLower_example_deadbeefHex,
  verifyBytesCtEq_ensures, verifyBytesCtEq_example_eqSame, verifyBytesCtEq_example_neqDiff, verifyBytesCtEq_example_neqLen,
  verifyBytesDotCtEq_ensures, verifyStrCtEq_ensures, verifyStrCtEq_example_eqStr, verifyStrCtEq_example_neqStr,
  verifyStrDotCtEq_ensures]

bad_fn "`ensures` contract failed for `badCtEqFlip`" badCtEqFlip(a: String, b: String) -> Bool ||
  ensures result == (a == b) : return not Str.ctEq(a, b)


end SyntaxChecks
