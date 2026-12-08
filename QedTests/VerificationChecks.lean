module
prelude
public import Qed
import QedTests.CheckHelper
import Init.Simproc
meta import Lean.Meta.Tactic.Simp.Simproc
import all Init.WF
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Termination
import all Init.Data.String.PosRaw
import all Init.Data.String.Modify
import all Init.Data.ByteArray.Basic
import all Init.Data.Char.Basic
import all Init.Data.Array.Basic
import all Init.Data.Array.Range

@[expose] public section
open Qed

namespace VerificationChecks
/-! ## 1A. Schema `example` & Vacuity Detection -/
schema OrderWithExample:
  name        : String where 1 <= name.length, name.length <= 40
  quantity    : Nat    where 1 <= quantity, quantity <= 10
  acceptTerms : Bool   where acceptTerms == true
  example validOrder: name = "Alice", quantity = 3, acceptTerms = true
  example maxOrder from validOrder: name = "Bob", quantity = 10
  example multilineOrder from validOrder:
    name = "Carol"
    quantity = 5
  rejects tooMany from validOrder: quantity = 99
  rejects badTerms from validOrder: acceptTerms = false
schema BoundedQty:
  quantity : Nat where 10 <= quantity, quantity <= 20
example : (∃ _x : OrderWithExample, True) ∧ (∃ _x : BoundedQty, True) ∧ Nonempty OrderWithExample ∧ Nonempty BoundedQty ∧
    OrderWithExample.validOrder.quantity.val = 3 ∧ OrderWithExample.maxOrder.quantity.val = 10 ∧
    OrderWithExample.multilineOrder.quantity.val = 5 ∧ OrderWithExample.multilineOrder.name.val = "Carol" :=
  ⟨OrderWithExample.satisfiable, BoundedQty.satisfiable, inferInstance, inferInstance, rfl, rfl, rfl, rfl⟩
bad_schema "Schema `UnsatRange` is unsatisfiable: field `quantity` has contradictory `where` constraints" UnsatRange : quantity : Nat where 10 <= quantity, quantity <= 5
bad_schema "Schema `UnsatBool` is unsatisfiable: field `flag` has contradictory `where` constraints" UnsatBool : flag : Bool where flag == true, flag == false
bad_schema "Schema `BadExampleVal` example `tooMany` failed `where` constraint on field `quantity`:\n  • value `99` does not satisfy `1 <= quantity, quantity <= 10`" BadExampleVal :
  name : String where 1 <= name.length || quantity : Nat where 1 <= quantity, quantity <= 10 || example tooMany: name = "Alice", quantity = 99
bad_schema "Schema `MissingExampleField` example `incomplete`: missing required field `quantity`" MissingExampleField :
  name : String where 1 <= name.length || quantity : Nat where 1 <= quantity || example incomplete: name = "Alice"
bad_schema "Schema `BadFromBase` rejects `bad`: unknown base example `nonexistent`" BadFromBase :
  name : String where 1 <= name.length || rejects bad from nonexistent: name = ""

/-! ## 1B. Unified Component `example` (Concrete & Parametric Proofs) -/
component ReachCounter:
  state count : Nat = 0
  action inc(n: Nat): if count + n <= 10: count += n
  action reset: count = 0
  invariant bounded: count <= 10
  example canAdd5:    .inc(5) -> count == 5
  example canReach8:  .inc(5), .inc(3) -> count == 8
  example staysCap:   .inc(5), .inc(9) -> count == 5
  example addAny(n: Nat) where n <= 10:             .inc(n) -> count == n
  example addTwo(a: Nat, b: Nat) where a + b <= 10: .inc(a), .inc(b) -> count == a + b
  example addThenReset(n: Nat):                     .inc(n), .reset -> count == 0
  example ignoreOverflow(n: Nat) where n > 10:      .inc(n) -> count == 0
  view: <div><button onClick={.inc(1)}>Add</button><span>{count}</span></div>
example : (∃ s : ReachCounter.State, s.count ≤ 10 ∧ s.count = 5) ∧ (∀ n ≤ 10, ∃ s : ReachCounter.State, s.count ≤ 10 ∧ s.count = n) :=
  ⟨Qed.inv_nonvacuous_of_reachable ReachCounter.canAdd5 ReachCounter.bounded.1 ReachCounter.bounded.2,
   fun n h => Qed.inv_nonvacuous_of_reachable (ReachCounter.addAny n h) ReachCounter.bounded.1 ReachCounter.bounded.2⟩
bad_comp "Example `BadReach.cantReach5` failed to prove `count == 5`:\n  • must satisfy:  False" BadReach : state count : Nat = 0 || action inc: count += 1 || example cantReach5: .inc, .inc -> count == 5 || view: <span>{count}</span>
bad_comp "Example `BadParamReach.addTooMuch` failed to prove `count == n`:\n  • must satisfy:  0 = n" BadParamReach : state count : Nat = 0 || action inc(n: Nat): if count + n <= 10: count += n || example addTooMuch(n: Nat): .inc(n) -> count == n || view: <span>{count}</span>

/-! ## 2. Compile-Time Accessibility (A11y) Proofs -/
style a11yPrimary:
  background: #1d4ed8
  color: #ffffff
component AccessibleCard:
  state openMenu : Bool = false
  action toggle: openMenu = not openMenu
  view: <main role="main" id="main-content"><h1>Dashboard</h1><nav role="navigation" id="primary-nav"><a href={url("/home")}><img src={url("/logo.png")} alt="Home"/></a><img src={url("/divider.png")} alt=""/></nav><section><h2>Controls</h2><button testId="primary" style={a11yPrimary} aria-label="Toggle menu" onClick={.toggle}>{"Close" if openMenu else "Open"}</button><label for="email-input">Email</label><input id="email-input" type="email"/><label><span>Notes</span><textarea id="notes-box"></textarea></label><h3>Details</h3></section><h2>Summary</h2></main>
  invariant accessible: a11yValid
  invariant granular: imgsHaveAlt, buttonsAccessible, validAriaRoles, labelsAssociated, noDuplicateIds, headingsOrdered
  invariant styledToo: testIdHas("primary", a11yPrimary)
component PhotoTile:
  state id : Nat
  state title : String
  key id
  view: <article><img src={url("/photo.jpg")} alt="Photo"/><button aria-label="Like">Like</button></article>
  invariant imgsOk: imgsHaveAlt
  invariant btnsOk: buttonsAccessible
component PhotoGallery:
  collection tiles : PhotoTile
  view: <section>{for tile in tiles: <PhotoTile state={tile}/>}</section>
  invariant allImgsOk: PhotoTile.imgsOk forEach tiles
  invariant allBtnsOk: PhotoTile.btnsOk forEach tiles
example : (∀ m, Qed.a11yValid (AccessibleCard.app.view m) = true) ∧ Qed.htmlHasLang (el "html" [attr "lang" "en"] [el "body" [] ["Hello"]] : Html Unit) = true ∧
    Qed.a11yValid ((el "div" [] [el "img" [alt "Ok"] []] : Html Nat).map (· + 1)) = true := ⟨AccessibleCard.accessible_app, rfl, (Html.a11yValid_map _ _).trans rfl⟩
bad_a11y imgsHaveAlt       : <div><img src={url("/banner.png")}/></div>
bad_a11y buttonsAccessible : <div><button></button></div>
bad_a11y validAriaRoles    : <div role="definitely-not-a-role">Hi</div>
bad_a11y labelsAssociated  : <div><label>Orphan label</label></div>
bad_a11y noDuplicateIds    : <div><span id="dup">A</span><span id="dup">B</span></div>
bad_a11y headingsOrdered   : <div><h1>Title</h1><h3>Skipped h2</h3></div>
bad_a11y htmlHasLang       : <html><body>Hello</body></html>

/-! ## 3. Binary File Uploads & Verified Base64 -/
example (bs : ByteArray) : Qed.Base64.decode (Qed.Base64.encode bs) = .ok bs ∧ (Qed.Base64.encode bs).length = Qed.Base64.encodedLength bs.size ∧
    (Qed.Base64.encodeUrl bs).length = Qed.Base64.encodedUrlLength bs.size := ⟨Qed.Base64.decode_encode bs, Qed.Base64.encode_length bs, Qed.Base64.encodeUrl_length bs⟩

/-! ## 4. Verified Scheduled / Background Server Jobs -/
external HealthPing:
  base "https://status.example.com"
  get "/ok" ping() -> String
server ScheduledWorker:
  state count : Nat = 0
  state total : Nat = 0
  invariant bounded: count <= 100
  invariant mono: total >= old(total)
  rpc status() -> Nat: return count
  every 500ms tick: if count < 100: count += 1; total += 1
  every 60s cleanup: atomic: count = 0
  every 5m syncRemote: let _ = await HealthPing.ping()?; total += 1
  every 1h hourlyNote: atomic: if count < 100: count += 1
server StatelessCron:
  rpc ping() -> String: return "pong"
  every 10s heartbeat: let _ = await HealthPing.ping()?; return
example : ScheduledWorker.jobs.size = 4 ∧ ScheduledWorker.verifiedJobs.size = 4 ∧ ScheduledWorker.jobNames = ["tick", "cleanup", "syncRemote", "hourlyNote"] ∧ StatelessCron.jobs.size = 1 := ⟨rfl, rfl, rfl, rfl⟩
example (s : ScheduledWorker.State) : Qed.Server.MultiCoreStep ScheduledWorker.StateInv ⟨s, []⟩
    ⟨s, [(ScheduledWorker.verifiedJobs[0]'(by decide)).runM (m := Qed.Server.ThreadProg ScheduledWorker.State)]⟩ :=
  Qed.Server.verifiedJob_spawn_step (ScheduledWorker.verifiedJobs[0]'(by decide)) s []
bad_srv "background job `badZero` interval must be positive (got `0s`)" BadZeroJob : state n : Nat = 0 || every 0s badZero: n += 1
bad_srv "unknown duration unit `w` in `2w`" BadUnitJob : state n : Nat = 0 || every 2w badUnit: n += 1
bad_srv "Server invariant `bounded` failed in `overflow`:\n  • must satisfy:  count + 1 <= 10" BadInvJob : state count : Nat = 0 || invariant bounded: count <= 10 || every 1s overflow: count += 1
bad_srv "Server invariant `mono` failed in `shrink`:\n  • must satisfy:  s.total - 1 >= s.total" BadMonoJob : state total : Nat = 5 || invariant mono: total >= old(total) || every 10s shrink: atomic: total -= 1
bad_srv "cannot implicitly access server state across `await HealthPing.ping(...)` in `racySync`:\n  • state `count` is accessed before `await HealthPing.ping(...)`\n  • state `count` is also accessed after it" BadRacyJob : state count : Nat = 0 || every 30s racySync: let c = count; let _ = await HealthPing.ping()?; count = c + 1
bad_srv "cannot use `await` inside an `atomic` block" BadAwaitInAtomicJob : state count : Nat = 0 || every 30s badLock: atomic: let _ = await HealthPing.ping()?; count += 1

/-! ## 5. Verified Typed Dictionaries (`{K: V}`) -/
example : Qed.LawfulJson (Qed.Dict String Nat) × Qed.LawfulJson (Qed.Dict Nat String) × Qed.LawfulProto (Qed.Dict String Nat) × Qed.LawfulProto (Qed.Dict Nat (Array String)) :=
  (inferInstance, inferInstance, inferInstance, inferInstance)
component Scoreboard:
  state scores : {String: Nat}
  state preset = {"alice": 10, "bob": 20}
  invariant capped: scores.size <= 100
  action record(name: String, pts: Nat): if scores.size < 100 or name in scores: scores[name] = pts
  action clear(name: String): scores.remove(name)
  action resetAll: scores = {}
  example recordConcrete: .record("alice", 42) -> scores["alice"] == some(42)
  example recordAndRead(name: String, pts: Nat): .record(name, pts) -> scores[name] == some(pts)
  example recordThenClear(name: String, pts: Nat): .record(name, pts), .clear(name) -> name not in scores
  view: <section><h2>Scores ({scores.size})</h2><ul>{for (name, pts) in scores.entries: <li key={name}>{name}: {pts}</li>}</ul></section>
server ScoreboardApi:
  state scores : {String: Nat}
  state nested : {String: Nat[]}
  invariant capped: scores.size <= 100
  rpc record(name: String, pts: Nat) -> {String: Nat}:
    if scores.size < 100 or name in scores: scores[name] = pts
    return scores
  rpc lookup(name: String) -> Nat?: return scores[name]
  rpc clear(name: String) -> Unit: scores.remove(name)
  get "/scores": return json(scores)
  get "/by-id": let byId : {Nat: String} = {1: "one", 2: "two"}; return json(byId)
bad_srv "Server invariant `capped` failed in `recordUnsafe`:\n  • must satisfy:  (if scores.contains name = true then scores.size else scores.size + 1) <= 100" BadDictCap : state scores : {String: Nat} || invariant capped: scores.size <= 100 || rpc recordUnsafe(name: String, pts: Nat) -> Unit: scores[name] = pts

/-! ## 6. Multi-Child Hoisted Component Verification & Flat Reconcile -/
component HoistedPane:
  port ping : String
  session user
  prop title : String = ""
  state ticks : Nat = 0
  event onPicked(label : String)
  start ping.send("boot")
  action tick: ticks += 1
  action pick: onPicked.emit(title)
  view: <div><span>{title}</span><button onClick={.tick}>{ticks}</button><button onClick={.pick}>Pick</button></div>
inductive DashTab where | t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8 | t9 deriving BEq, DecidableEq
component HoistedDashboard:
  port audit : String
  session user
  state tab : DashTab = .t0
  state modalOpen : Bool = false
  state upgradePrompt : String? = none
  state lastPick : String = ""
  state sortCol : String = ""
  state sortAsc : Bool = true
  state count : Nat = 0
  state k0 : String = "a"
  state k1 : String = "b"
  action toggleModal: modalOpen = not modalOpen
  action promptUpgrade(feat : String): upgradePrompt = some(feat)
  action dismissUpgrade: upgradePrompt = none
  action setTab(t : DashTab): tab = t
  action onPick(v : String): lastPick = v; audit.send(v)
  action bump: if count < 10: count += 1
  action sortBy(col : String):
    if sortCol == col: sortAsc = not sortAsc
    else:
      sortCol = col
      sortAsc = true
  invariant countBounded: count <= 10
  example toggleModalEx: .toggleModal -> modalOpen == true
  example toggleModalRfl: .toggleModal -> modalOpen == true prove: rfl
  example upgradeRoundtrip(feat : String): .promptUpgrade(feat), .dismissUpgrade -> upgradePrompt == none
  example upgradeRoundtripRfl(feat : String): .promptUpgrade(feat), .dismissUpgrade -> upgradePrompt == none prove: rfl
  example sortFlip(col : String) where col != "": .sortBy(col), .sortBy(col) -> sortAsc == false
  example sortTracksCol(col : String): .sortBy(col), .sortBy(col) -> sortCol == col
  view:
    <div>
      {match tab:
        case .t0: <HoistedPane key={k0} title={k0} onPicked={.onPick}/>
        case .t1: <HoistedPane key={k1} title={k1} onPicked={.onPick}/>
        case .t2: <HoistedPane key={k0} title={k0} onPicked={.onPick}/>
        case .t3: <HoistedPane key={k1} title={k1} onPicked={.onPick}/>
        case .t4: <HoistedPane key={k0} title={k0} onPicked={.onPick}/>
        case .t5: <HoistedPane key={k1} title={k1} onPicked={.onPick}/>
        case .t6: <HoistedPane key={k0} title={k0} onPicked={.onPick}/>
        case .t7: <HoistedPane key={k1} title={k1} onPicked={.onPick}/>
        case .t8: <HoistedPane key={sortCol} title={sortCol} onPicked={.onPick}/>
        case .t9: <HoistedPane key={lastPick} title={lastPick} onPicked={.onPick}/>}
    </div>
component HoistedEmitter:
  state showPane : Bool = true
  event done(ok : Bool)
  action finish: done.emit(true)
  action hide: showPane = false
  view: <div>{<HoistedPane key="p" title="P"/> if showPane else <span/>}</div>

/-! ## 7. Unified Component & Server `example` Blocks (`with props = ...`, `with state = ...`, `expect`, Async `on Server.rpc => ...`, Domain Error Tags) -/
component PropsAndEmitsCard:
  prop step : Nat = 1
  prop maxVal : Nat = 10
  event changed(next: Nat)
  state count : Nat = 0
  invariant bounded: count <= maxVal
  action inc: if count + step <= maxVal: count += step; changed.emit(count)
  action reset: count = 0; changed.emit(0)
  example defaultProps: .inc, .inc -> count == 2
  example customPropsAndEmits:
    with props = { step = 3, maxVal = 10 }
    with state = { count = 1 }
    .inc
    .inc
    expect count == 7
    expect emits .changed(7)
  example parametricProp(s: Nat, m: Nat):
    with props = { step = s, maxVal = m }
    .reset
    expect count == 0
    expect emits .changed(0)
  view: <button onClick={.inc}>{count}</button>
server stateless LaunchRpcSrv:
  rpc trigger(appId: String) -> String!:
    requires auth
    if appId == "full": return fail(.quota, "limit reached")
    if appId == "deny": return fail(.forbidden)
    return f"rel-{appId}"
  example unauthBlocked: call trigger("web") -> error(401)
  example triggerOk:
    with user = "alice"
    call trigger("web")
    expect ok("rel-web")
  example triggerQuotaTag:
    with user = "alice"
    call trigger("full")
    expect error(.quota)
    expect error(.quota, "limit reached")
    expect error("limit reached")
    expect error
  example triggerForbiddenTag:
    with user = "alice"
    call trigger("deny")
    expect error(.forbidden)
component AsyncLaunchPanel:
  prop appId : String
  session user
  event launched(relId: String)
  state busy : Bool = false
  state lastRel : String = ""
  state errMsg : String = ""
  action start:
    if user != none:
      busy = true
      errMsg = ""
      let rel = await LaunchRpcSrv.trigger(appId) catch:
        case .quota(msg): busy = false; errMsg = f"quota:{msg}"; return
        case .forbidden: busy = false; errMsg = "forbidden"; return
        case .failed(msg): busy = false; errMsg = msg; return
      busy = false
      lastRel = rel
      launched.emit(rel)
  action startGuarded:
    let some(_) = user else: return
    busy = true
    let rel = await LaunchRpcSrv.trigger(appId) catch:
      case .quota(msg): busy = false; errMsg = f"quota:{msg}"; return
      case .forbidden: busy = false; errMsg = "forbidden"; return
      case .failed(msg): busy = false; errMsg = msg; return
    busy = false
    lastRel = rel
    launched.emit(rel)
  example guardedUnauth:
    with props = { appId = "web" }
    .startGuarded
    expect not busy
    expect lastRel == ""
  example guardedHappy:
    with props = { appId = "web" }
    with state = { user = some("alice") }
    .startGuarded
    on LaunchRpcSrv.trigger => ok("rel-g")
    expect not busy
    expect lastRel == "rel-g"
    expect emits .launched("rel-g")
  example happyPath:
    with props = { appId = "web" }
    with state = { user = some("alice") }
    .start
    on LaunchRpcSrv.trigger => ok("rel-web")
    expect not busy
    expect lastRel == "rel-web"
    expect errMsg == ""
    expect emits .launched("rel-web")
  example quotaDomainError:
    with props = { appId = "full" }
    with state = { user = some("alice") }
    .start
    on LaunchRpcSrv.trigger => error(.quota, "limit reached")
    expect not busy
    expect errMsg == "quota:limit reached"
  example networkError:
    with props = { appId = "web" }
    with state = { user = some("alice") }
    .start
    on LaunchRpcSrv.trigger => error("timeout")
    expect not busy
    expect errMsg == "timeout"
  example unauthNoOp:
    with props = { appId = "web" }
    .start
    expect not busy and lastRel == ""
  view: <section><button onClick={.start}>Launch</button><span>{lastRel}</span><span>{errMsg}</span></section>
expect_err "Example `BadCompExEmits.badEmits` failed" in
component BadCompExEmits:
  prop step : Nat = 1
  event changed(next: Nat)
  state count : Nat = 0
  action inc: count += step; changed.emit(count)
  example badEmits:
    with props = { step = 2 }
    .inc
    expect count == 2
    expect emits .changed(99)
  view: <span>{count}</span>
expect_err "`on ... => ...` in `example danglingReply` requires component `BadCompExNoAsync` to have `await` / async effects" in
component BadCompExNoAsync:
  prop appId : String
  session user
  state busy : Bool = false
  action noop: pass
  example danglingReply:
    with props = { appId = "web" }
    .noop
    on LaunchRpcSrv.trigger => ok("rel-web")
    expect not busy
  view: <span>{appId}</span>
expect_err "Example `BadCompExUnmatchedRpc.danglingReply` failed" in
component BadCompExUnmatchedRpc:
  prop appId : String
  session user
  state busy : Bool = false
  action noop: pass
  action start:
    if user != none:
      let _ = await LaunchRpcSrv.trigger(appId) catch:
        case _: return
      busy = false
  example danglingReply:
    with props = { appId = "web" }
    .noop
    on LaunchRpcSrv.trigger => ok("rel-web")
    expect not busy
  view: <span>{appId}</span>
expect_err "`with props = ...` must appear before action steps" in
component BadCompExWithAfterStep:
  prop step : Nat = 1
  state count : Nat = 0
  action inc: count += step
  example badOrder:
    .inc
    with props = { step = 2 }
    expect count == 2
  view: <span>{count}</span>

/-! ## Kernel String Reduction Guardrails (`String.toList` / `String.length` / `Qed.Str.toChars`) -/

private def placeholderMaskLike (s : String) : Nat :=
  s.toList.foldl (fun acc c => if c == 'A' then acc + 1 else acc) 0

def longUtf8HalfA : String :=
  "éBCDEFGHIJ語LMNOPQRST🚀VWXYZABCDéFGHIJKLMN語PQRSTUVWX🚀ZABCDEFGHéJKLMNOPQR語TUVWXYZAB🚀DEFGHIJKLéNOPQRSTUV語XYZABCDEF🚀HIJKLMNOPéRSTUVWXYZ語BCDEFGHIJ🚀LMNOPQRSTéVWXYZABCD語FGHIJKLMN🚀PQRSTUVWXéZABCDEFGH語JKLMNOPQR"
def longUtf8HalfB : String :=
  "🚀TUVWXYZABéDEFGHIJKL語NOPQRSTUV🚀XYZABCDEFéHIJKLMNOP語RSTUVWXYZ🚀BCDEFGHIJéLMNOPQRST語VWXYZABCD🚀FGHIJKLMNéPQRSTUVWX語ZABCDEFGH🚀JKLMNOPQRéTUVWXYZAB語DEFGHIJKL🚀NOPQRSTUVéXYZABCDEF語HIJKLMNOP🚀RSTUVWXYZéBCDEFGHIJ"

private theorem strToChars_utf8_ok : Qed.Str.toChars "hé語🚀!" = ['h', 'é', '語', '🚀', '!'] := rfl
private theorem strCharLen_utf8_ok : Qed.Str.charLen "hé語🚀!" = 5 := rfl
private theorem placeholderMask_long_ground : placeholderMaskLike (longUtf8HalfA ++ longUtf8HalfB) = 12 := by qedCloseGroundKernel
private theorem placeholderMask_long_srv : placeholderMaskLike (longUtf8HalfA ++ longUtf8HalfB) = 12 := by qedCloseServerExample
private theorem longStr_simp_len : (longUtf8HalfA ++ longUtf8HalfB).length = 400 := by simp [longUtf8HalfA, longUtf8HalfB]
private theorem longStr_simp_beq : (longUtf8HalfA ++ longUtf8HalfB == longUtf8HalfA ++ longUtf8HalfB) = true := by simp [longUtf8HalfA, longUtf8HalfB]
private theorem longStr_simp_bne : (longUtf8HalfA ++ longUtf8HalfB != longUtf8HalfB ++ longUtf8HalfA) = true := by simp [longUtf8HalfA, longUtf8HalfB]

fn countStrCharsDemo(s: String) -> Nat:
  example longOk: countStrCharsDemo(longUtf8HalfA ++ longUtf8HalfB) == 12
  let mut n = 0
  for c in s:
    if c == 'A':
      n += 1
  return n

private theorem longStr_toLower_ground : (longUtf8HalfA ++ longUtf8HalfB).toLower.isEmpty = false := by qedCloseGroundKernel
private theorem longStr_fromUTF8_ground : (String.fromUTF8? (longUtf8HalfA ++ longUtf8HalfB).toUTF8).isSome = true := by qedCloseGroundKernel
private theorem longStr_rawExtract_ground : (String.Pos.Raw.extract (longUtf8HalfA ++ longUtf8HalfB) ⟨0⟩ ⟨20⟩).isEmpty = false := by qedCloseGroundKernel
-- 400-item `cbv` intercalate stress test (~28.5k Expr objs).
set_option linter.qedProofSize false in
private theorem longStr_intercalate_ground : (String.intercalate "," ((List.range 400).map toString)).utf8ByteSize = 1489 := by qedCloseGroundKernel
private theorem longArr_range_fold_ground : ((Array.range 400).foldl (· + ·) 0) = 79800 := by qedCloseGroundKernel
private theorem longArr_filter_map_ground : (((Array.range 400).filter (· % 2 == 0)).map (· + 1)).size = 200 := by qedCloseGroundKernel
private theorem longArr_sumBy_ground : (Array.mk (List.range 400)).sumBy id = 79800 := by qedCloseGroundKernel
private theorem longArr_countWhere_ground : (Array.mk (List.range 400)).countWhere (· % 2 == 0) = 200 := by qedCloseGroundKernel
private theorem longArr_isSortedBy_ground : (Array.mk (List.range 400)).isSortedBy id := by qedCloseGroundKernel
private theorem sanitizeHeader_long_dirty_ground :
    (Qed.Server.sanitizeHeader (longUtf8HalfA ++ "\r\n" ++ longUtf8HalfB)).utf8ByteSize = (longUtf8HalfA ++ longUtf8HalfB).utf8ByteSize := by qedCloseGroundKernel
-- 400-char UTF-8 `cbv` LIKE-escape stress test (~31.5k Expr objs).
set_option linter.qedProofSize false in
private theorem escapeLike_long_ground :
    (Qed.Server.Db.escapeLikePattern (longUtf8HalfA ++ "%" ++ longUtf8HalfB)).utf8ByteSize = (longUtf8HalfA ++ longUtf8HalfB).utf8ByteSize + 2 := by qedCloseGroundKernel
private theorem scanByteUntil_long_ground :
    Qed.scanByteUntil (longUtf8HalfA ++ longUtf8HalfB) (· == 0) 0 = (longUtf8HalfA ++ longUtf8HalfB).utf8ByteSize := by qedCloseGroundKernel
set_option linter.qedKernelStringToList false in
private theorem toChars_ofList_toList_decide :
    Qed.Str.parseInt? (String.ofList "999999999999".toList) = some 999999999999 ∧
    (match Qed.Json.parse (String.ofList "1.25e+06".toList) with | .ok (.num n) => some (n.mantissa, n.exponent) | _ => none) = some (125, 4) := by decide
set_option linter.qedKernelStringToList false in
private theorem parseStrAux_toList_decide :
    (match Qed.parseStrAux [] "123456789012\"".toList with | .ok (s, []) => s == "123456789012" | _ => false) = true := by decide
private theorem fromUtf8_long_ground :
    Qed.Str.fromUtf8? (longUtf8HalfA ++ longUtf8HalfB).toUTF8 = some (longUtf8HalfA ++ longUtf8HalfB) := by qedCloseGroundKernel

expect_err "Tactic `decide` proved that the proposition evaluated to `false`" in
example : placeholderMaskLike (longUtf8HalfA ++ longUtf8HalfB) = 9999 := by qedCloseServerExample

expect_err "uses an opaque Lean 4 primitive" in
example : "123".toNat? = some 123 := by qedCloseGround

expect_err "Use `Qed.Dict` instead" in
example : ((Std.HashMap.emptyWithCapacity : Std.HashMap String Nat).insert "a" 1)["a"]? = some 1 := by qedCloseGround

expect_warn "reaches `String.toList`" in
private theorem warnKernelToListThm : placeholderMaskLike "hi" = 0 := by decide

expect_warn "reaches `String.toList`" in
example : placeholderMaskLike "hi" = 0 := rfl

expect_warn "evaluates `String.toList` on a string literal" in
example : "a twenty character string".toList.length = 25 := rfl

expect_warn "evaluates `String.toLower` on a string literal" in
example : "A TWENTY CHARACTER STRING".toLower.isEmpty = false := by decide +kernel

expect_warn "evaluates `Array.range` on a large collection" in
example : (Array.range 40).size = 40 := by decide

expect_warn "Use `Qed.Str.ofListFast` or `Qed.Str.ofAsciiBytes`" in
private def warnSpecOfList (cs : List Char) : String := String.ofList cs

expect_warn "Use `Qed.bytesEqSpec`" in
private def warnSpecBytesEq (a b : ByteArray) : Bool := a == b

expect_warn "Use `Qed.arrayEqSpec`" in
private def warnSpecArrEq (a b : Array Nat) : Bool := a == b

expect_warn "Use `Qed.Str.natToString`" in
private def warnSpecNatRepr (n : Nat) : String := Nat.repr n

#guard_msgs (warning) in
set_option linter.qedKernelStringToList false in
private def okSuppressedSpec (n : Nat) (cs : List Char) : String := Nat.repr n ++ String.ofList cs

#guard_msgs (warning) in
private def okIoExemptSpec (n : Nat) (cs : List Char) : IO String := pure (Nat.repr n ++ String.ofList cs)

expect_warn "proof term 'VerificationChecks.warnBigUserThm' has" in
set_option linter.qedProofSize.threshold 50 in
private theorem warnBigUserThm : (List.range 20).length = 20 := by cbv

private def bigDiagSampleStr : String := "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
expect_warn "[cbv/simp, blowup=String.toLower (maxStr=36B via VerificationChecks.bigDiagSampleStr), moduleOpaque=String.startsWith]" in
set_option linter.qedProofSize.threshold 50 in
private theorem warnBigBlowupDiag : bigDiagSampleStr.toLower.startsWith "abc" = true := by cbv

expect_warn "proof term 'VerificationChecks.WarnProofSizeComp." in
set_option linter.qedProofSize.threshold 50 in
component WarnProofSizeComp:
  state x : Nat = 0
  action inc: x += 1
  invariant nonneg: x >= 0
  view: <span>{x}</span>

#guard_msgs (warning) in
set_option linter.qedProofSize false in
set_option linter.qedProofSize.threshold 10 in
private theorem okSuppressedProofSize : (List.range 20).length = 20 := by cbv

theorem cbv_encodeHex_computed_uint8 : (Qed.Proto.encodeHex (ByteArray.mk #[0xab])).toUpper = "AB" := by qedCloseGround
theorem cbv_b64_computed_uint8 : (Qed.Base64.encode "hi".toUTF8).toUpper = "AGK=" := by cbv
theorem cbv_b64url_computed_uint8 : (Qed.Base64.encodeUrl "hi".toUTF8).toUpper = "AGK" := by cbv
theorem cbv_fromUtf8_computed_uint8 : (Qed.Str.fromUtf8? ⟨#[UInt8.ofNat 97, UInt8.ofNat 98]⟩).map String.toUpper = some "AB" := by cbv

check_decls [strToChars_utf8_ok, strCharLen_utf8_ok, placeholderMask_long_ground, placeholderMask_long_srv,
  longStr_simp_len, longStr_simp_beq, longStr_simp_bne, countStrCharsDemo_example_longOk,
  longStr_toLower_ground, longStr_fromUTF8_ground, longStr_rawExtract_ground, longStr_intercalate_ground,
  longArr_range_fold_ground, longArr_filter_map_ground, longArr_sumBy_ground, longArr_countWhere_ground,
  longArr_isSortedBy_ground, sanitizeHeader_long_dirty_ground, escapeLike_long_ground, scanByteUntil_long_ground,
  toChars_ofList_toList_decide, parseStrAux_toList_decide, fromUtf8_long_ground,
  cbv_encodeHex_computed_uint8, cbv_b64_computed_uint8, cbv_b64url_computed_uint8, cbv_fromUtf8_computed_uint8]

end VerificationChecks

end

expect_warn "`dsimproc` relies on definitional kernel reduction" in
local dsimproc warnBadDsimproc (String.toList _) := fun _ => return .continue
