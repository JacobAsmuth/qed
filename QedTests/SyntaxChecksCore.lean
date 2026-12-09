module
prelude
public import Qed
import QedTests.CheckHelper

@[expose] public section
open Qed

namespace SyntaxChecks
component Counter:
  prop step : Nat = 1
  state count : Nat = 0
  state saved : Nat = 0
  event emitted(n: Nat)
  action advance(times: Nat): if times > 0: count = count + step * times; saved = count; emitted.emit(count)
  view: <button onClick={.advance(2)}>{count}</button>
def defaults : Html Unit := <Counter initial={{ count = 8 }}/>
namespace LocalNested
component Tag:
  prop label = "Pin"
  state on = false
  event onToggle(pinned: Bool)
  action toggle: on = not on; onToggle.emit(on)
  view: <button onClick={.toggle}>{"on" if on else label}</button>
component Widget:
  prop id : Nat
  prop label : String
  state note = ""
  state pinned = false
  event onReport(count: Int)
  view: <div><span>{note}</span><Tag key={f"t{id}"} label={label} onToggle={pinned = _}/></div>
structure Row where (id : Nat) (label : String)
inductive ParentMsg | reported (id : Nat) (count : Int)
end LocalNested
def importedHelper (r : LocalNested.Row) : Html LocalNested.ParentMsg :=
  <LocalNested.Widget key={r.id} id={r.id} label={r.label} initial={{ note = r.label }} onReport={LocalNested.ParentMsg.reported(r.id)}/>
component HelperApp:
  state draft : String = ""
  action localEvent(m: LocalNested.ParentMsg): pass
  view: importedHelper({ id = 8, label = draft }).map(.localEvent)
bad_comp "`label` is a read-only `prop` and cannot be assigned (`state` fields: `count`)" ReadOnly : prop label : String || state count : Nat = 0 || action change: label = "changed" || view: <span>{label}</span>
bad_comp "duplicate action name `save`" DuplicateAction : state count : Nat = 0 || action save: count = 1 || action save: count = 2 || view: <span>{count}</span>
component Owned:
  prop caption : String
  state id : Nat
  state count : Nat
  key id
  action increment: count = count + 1
  view: <button title={caption} onClick={.increment}>{count}</button>
enum Section:
  overview
  architecture = "arch"
  benchmarks   = "bench"
router DocRoute:
  home = ""
  sec(s: Section, page: Nat) = "docs"
style navOn:
  font-weight: 700
style navOff:
  font-weight: 400
def navView (s : Section) : Html Unit :=
  <nav><a testId="nav-overview" style={navOn if s == .overview else navOff}>{"Overview"}</a><a testId="nav-arch" style={navOn if s == .architecture else navOff}>{"Arch"}</a><a testId="nav-bench" style={navOn if s == .benchmarks else navOff}>{"Bench"}</a></nav>
invariant navExclusive : exactlyOneOf(["nav-overview", "nav-arch", "nav-bench"], navOn, navOff) holdsIn navView
component RoutedDehydrated:
  route r : DocRoute = .home
  view: <div>{Router.toURL(r)}</div>
expect_err "Styling invariant `badVacuousRole` failed in `navView`:\n  • `testIdHasOneOf(\"nonexistent\", [navOn, navOff])` does not hold in every state" in invariant badVacuousRole : testIdHasOneOf("nonexistent", [navOn, navOff]) holdsIn navView
def bothStylesView (b : Bool) : Html Unit := <button testId="btn" style={[navOn, navOff if b else navOff]}>{"x"}</button>
expect_err "Styling invariant `badDualStyle` failed in `bothStylesView`:\n  • `testIdHasOneOf(\"btn\", [navOn, navOff])` does not hold in every state" in invariant badDualStyle : testIdHasOneOf("btn", [navOn, navOff]) holdsIn bothStylesView
structure AppModel where route : DocRoute deriving DecidableEq
def activeSection : DocRoute → Section | .home => .overview | .sec s _ => s
def compositeNav (m : AppModel) : Html Unit := <div>{navView(activeSection(m.route))}</div>
invariant compositeNavExclusive : exactlyOneOf(["nav-overview", "nav-arch", "nav-bench"], navOn, navOff) holdsIn compositeNav
def validCountView (n : Nat) : Html Unit := <span testId="pos" style={navOn if n > 0 else navOff}>{toString(n)}</span>
invariant posStyledFromInv : testIdHas("pos", navOn) holdsIn validCountView assuming (n => n > 0)
component PositiveCard:
  state id    : Nat = 0
  state score : Nat = 1
  key id
  action bump: score += 1
  invariant positive: 1 <= score
  view: <span>{score}</span>
component TypedLink:
  prop target : DocRoute
  state cur : DocRoute = .home
  view: <a href={target} class={"active" if cur == target else ""}>{"Go"}</a>
component AutoStyled:
  state route : DocRoute = .home
  action noop: pass
  view: compositeNav({ route = route }).map(_ => .noop)
style ResetTheme:
  color borderSubtle = #ccc
  reset *, *::before:
    margin: 0px
style typedBorderStyle:
  border: 1px solid ResetTheme.borderSubtle
  border-bottom: 2px dashed #333
  border-top: none
component SubBanner:
  prop sec : Section
  view: <header><a href={DocRoute.sec(sec, 1)}>{Router.toURL(DocRoute.sec(sec, 1))}</a></header>
component ParentPage:
  state route : DocRoute = .home
  invariant parentPageHasHeader: hasTag("header")
  view: <div><SubBanner sec={activeSection(route)}/></div>
style chipStyle:
  padding-inline: 6px
  margin-top: 2px
component ModernCounter:
  state quantity = 1
  state draft    = ""
  state active   = true
  action increase: if quantity < 10: let step = 1; quantity += step
  action decrease: if 1 < quantity: quantity -= 1
  invariant inRange: 1 <= quantity <= 10
  invariant qtyStyled: testIdHasOneOf("qty", [chipStyle])
  view: <div><button onClick={.decrease}>−</button><span testId="qty" style={chipStyle}>{quantity}</span><button onClick={.increase}>+</button><button onClick={quantity = 5; draft = "five"}>Five</button><input bind={draft}/><input type="checkbox" bind={active}/></div>
router RepoRoute:
  index = "/"
  blob  = "/orgs/:org/repos/:repo"
  edit  = "/orgs/:org/repos/:repo/edit"
  issues(page: Nat) = "/orgs/:org/issues/:page"
schema Ticket:
  id       : hidden(String)
  title    : String where title.length >= 3
  priority : Nat    where 1 <= priority <= 5
  urgent   : Bool
  kind     : select([("bug", "Bug"), ("feat", "Feature")])
def jsxErgonomicsView (items : Array Nat) (note? : Option String) (highlight : Bool) : Html Unit :=
  <div style={chipStyle if highlight} data-tag={"hi" if highlight}><><span>Header</span>{<em>!</em> if highlight}{if let some(note) = note?: <p>{note}</p>}</><ul><li key="head">Top</li>{for n in items: <li key={n}>{n}</li>}{for n in ([3, 4] : List Nat): <li key={f"l{n}"}>{n}</li>}</ul></div>
def jsxElseBranchesView (note? : Option String) (highlight : Bool) (extra : List (Html Unit)) : Html Unit :=
  <div>{if highlight: <span>yes</span> else: <span>no</span>}{if let some(note) = note?: <p>{note}</p> else: <p>empty</p>}{if highlight: extra else: <><b>f1</b><b>f2</b></>}{if let some(_) = note?: extra else: <><i>m1</i><i>m2</i></>}</div>
inductive FilterTab | all | tagged (tag : String) deriving DecidableEq
structure PlainNote where (id : Nat) (text : String) deriving DecidableEq
component RichAuto:
  state tab   : FilterTab = .all
  state notes : PlainNote[]
  state pick  : PlainNote?
  state cache : Cached String = {}
  state child : Counter.State = { count = 0, saved = 0 }
  view: <div>{notes.size}{child.count}</div>
component PartialFn:
  state count : Nat = 1
  state fn    : Nat -> Nat = (x => x + 10)
  action bump(d: Nat): count = count + d
  view: <div>{count}</div>
example : Counter.update { step := 3 } { count := 4, saved := 0 } (.advance 2) = ({ count := 10, saved := 10 }, some (.emitted 10)) ∧
    Counter.update { step := 3 } { count := 4, saved := 0 } (.advance 0) = ({ count := 4, saved := 0 }, none) ∧
    (Owned.update { caption := "Live" } { id := 4, count := 2 } .increment).count = 3 ∧
    ModernCounter.init.quantity = 1 ∧ ModernCounter.init.draft = "" ∧ AutoStyled.app.styles.length = 2 := by
  simp [AutoStyled.app]; repeat first | constructor | rfl
example : (let ids := HelperApp.app.locals.map (·.id)
  ids.length == 3 && ["SyntaxChecks.HelperApp", "SyntaxChecks.LocalNested.Widget", "SyntaxChecks.LocalNested.Tag"].all ids.contains) = true := by cbv

-- Compile-time rejection checks
def okStaticSafeHref : Html Unit := <a href="/raw">ok</a>
expect_err "unsafe URL literal `\"javascript:alert(1)\"` in `href`" in def badRawJsHref : Html Unit := <a href="javascript:alert(1)">bad</a>
expect_err "unsafe URL literal `\"//evil.example/x\"` in `href`" in def badRawProtoRelHref : Html Unit := <a href="//evil.example/x">bad</a>
expect_err "URL attribute `href` requires a typed `Router` route or `Url`, got `String`" in def badDynRawHref (s : String) : Html Unit := <a href={s}>bad</a>
expect_err "unsafe URL literal `javascript:alert(1)`" in def badJsUrl : Url := url("javascript:alert(1)")
expect_err "unsafe URL literal `data:text/html,<script>alert(1)</script>`" in def badDataUrl : Url := url("data:text/html,<script>alert(1)</script>")
expect_err "unsafe URL literal `//evil.example/x`" in def badProtocolRelativeUrl : Url := url("//evil.example/x")
expect_err "<script> is forbidden in Qed views" in def badScriptTag : Html Unit := <script>{"alert(1)"}</script>
expect_err "inline event attribute `onclick` is forbidden" in def badInlineHandler : Html Unit := <div onclick="alert(1)"/>
expect_err "`srcdoc` is forbidden in Qed views" in def badSrcdoc : Html Unit := <iframe srcdoc="<script>alert(1)</script>"/>
expect_err "invalid HTML5 nesting: <div> is not allowed inside <p>" in def badNestedParagraph : Html Unit := <p><div>bad</div></p>
expect_err "invalid HTML5 nesting: <button> is not allowed inside <button>" in def badNestedInteractive : Html Unit := <button><button>bad</button></button>
expect_err "invalid HTML5 nesting: <span> is not allowed inside <ul>" in def badListChild : Html Unit := <ul><span>bad</span></ul>

def goodSafeUrl : Url := url("/docs/guide")
component GoodLazy:
  state m : Nat = 7
  view: <div><a href={goodSafeUrl}>Docs</a><a href={url("/about")}>About</a>{Qed.lazy((k: Nat) => <span>{k}</span>, m / 2)}</div>
def sneakyBlock {msg : Type} : Html msg := <div>bad</div>
bad_comp_view "Invalid HTML / XSS check failed for this view:\n  • `<div>` cannot be nested inside `<p>` or a heading (`<h1>-<h6>`)" BadOpaqueNesting u : Unit = () || <p>{sneakyBlock}</p>
bad_comp_view "Qed.lazy function must not capture state directly" BadLazyCapturesModel m : Nat = 1 || <div>{Qed.lazy((k: Nat) => <span>{k + m}</span>, m / 2)}</div>
bad_comp "SSR hydration mismatch: `ephemeral` field affects the rendered view:\n  • view mismatch after rehydration:  \"hi\" = b" BadEphemeralReadByView : state a : Nat = 1 || ephemeral b : String = "hi" || view: <div>{a}{b}</div>

-- Sub-components, `Field`, `<Await>`, & fractional CSS checks
style fracStyle:
  text-align: center
  padding: 0.35rem 0 0.5rem
  margin: 2rem auto
  gap: 4px 8px
  line-height: 1.5
  font-weight: 600
  opacity: 0.85
  z-index: -1
component Card:
  prop title : String
  prop badge : Html
  view: <div class="card"><header><h3>{title}</h3>{badge}</header><div class="card-body">{children}</div></div>
component SearchBar:
  bind query : String = ""
  event onClear
  event onSubmitQuery(q: String)
  view: <div class="search-bar"><input bind={query}/><button class="clear" onClick={onClear}>Clear</button><button class="go" onClick={onSubmitQuery(query)}>Go</button></div>
component ListChip:
  prop text : String
  view: <li class="chip">{text}</li>
expect_err "invalid HTML5 nesting: <Card> (root <div>) is not allowed inside <p>" in def badCardInParagraph : Html Unit := <p><Card title="Nope"><span>x</span></Card></p>
expect_err "invalid HTML5 nesting: <ListChip> (root <li>) is not allowed inside <div>" in def badChipInDiv : Html Unit := <div><ListChip text="Orphan"/></div>
component Accordion:
  prop heading : String
  prop extra   : Html
  state openPanel = false
  action toggle: openPanel = not openPanel
  view: <section class="accordion"><header><button class="toggle" onClick={.toggle}>{heading}</button>{extra}</header>{<div class="panel">{children}</div> if openPanel}</section>
component PickerBox:
  bind filter : String = ""
  state highlighted = 0
  event onPick(choice: String)
  action next: highlighted += 1
  view: <div class="picker"><input bind={filter}/><button onClick={onPick(filter)}>Pick</button></div>
component CompositeDemo:
  state query     = "init"
  state picked    = ""
  state clicks    = 1
  ephemeral scratch = 99
  collection rows : PositiveCard
  action bump: clicks += 1
  invariant clicksPos: 1 <= clicks
  view: <div class="demo"><SearchBar bind:query={query} onClear={query = ""} onSubmitQuery={picked = _}/><PickerBox bind:filter={query} onPick={picked = _}/><Accordion heading="Details" extra={<span>!</span>}><button class="inner" onClick={.bump}>{clicks}</button></Accordion><div>{for r in rows: <PositiveCard state={r}/>}</div></div>
def awaitSample (r : Resource Ticket) : Html Unit :=
  <Await of={r} as={t} err={e} loading={<p>Wait</p>} failed={<p class="err">{e}</p>}><article><h2>{t.title}</h2><span>{t.priority}</span></article></Await>
component EarlyReturnCheck:
  state x : Int = 0
  action step(n: Int):
    if n <= 0: return
    x += n
  view: <span>{x}</span>
  invariant xPos: 0 <= x prove: intro m msg h; cases msg <;> simp_all [update] <;> split <;> simp_all <;> omega
def lazyBadge {msg : Type} (k : Nat) : Html msg := <span>{k}</span>
component FineGrainedCheck:
  state count : Nat = 1
  state items : Nat[] = [1, 2]
  action bump: count += 1
  view: <div><span class="c">{count}</span>{<p>zero</p> if count == 0 else <p>nonzero</p>}{Qed.lazy(lazyBadge, count)}<ul>{for n in items: <li key={n}>{n}</li>}</ul></div>
example : ((EarlyReturnCheck.update { x := 5 } (.step 0)).x == 5 && (EarlyReturnCheck.update { x := 5 } (.step 3)).x == 8 &&
  (match FineGrainedCheck.app.template with | .element "div" _ [.element "span" _ [.dyn _], .ifElse _ _ _, .memo _, .keyedList "ul" _ _ _ _ _ _ (some _)] => true | _ => false)) = true := by cbv
bad_comp_inv "Invariant `BadUnguardedDecrease.inRange` failed in `BadUnguardedDecrease.update`:\n  • action `decrease` must satisfy:  1 <= quantity - 1 and quantity - 1 <= 10" BadUnguardedDecrease quantity : Nat = 1 || inRange : 1 <= quantity <= 10 || decrease : quantity -= 1
bad_comp_act "`qunatity` is not a `state` field of this component (did you mean `quantity`?) (`state` fields: `quantity`)" BadStateFieldTypo quantity : Nat = 1 || inc : qunatity += 1
style safeBtnStyle:
  background-color: #111
style dangerBtnStyle:
  background-color: #999
component StyleLacksGood:
  state ok : Bool = true
  view: <div><button testId="submit" style={safeBtnStyle}>OK</button><span>safe</span></div>
  invariant noDanger: testIdLacks("submit", dangerBtnStyle), tagLacks("span", dangerBtnStyle)
bad_comp "Styling invariant `BadRoleLacks.noDanger` failed in `BadRoleLacks.view`:\n  • `testIdLacks(\"submit\", dangerBtnStyle)` does not hold in every state" BadRoleLacks : state ok : Bool = true || view: <button testId="submit" style={dangerBtnStyle}>Bad</button> || invariant noDanger: testIdLacks("submit", dangerBtnStyle)
bad_comp "Invariant `BadPropInit.nonNeg` failed on initial state `BadPropInit.init`:\n  • initial state must satisfy:  0 <= -1" BadPropInit : prop offset : Int = 0 || state count : Int = -1 || action nop: pass || invariant nonNeg: 0 <= count || view: <span>{count}</span>
bad_comp "SSR rehydration can violate the component's state invariant:\n  • after rehydration must satisfy:  5 <= shown + 0" BadEphemeralInv : state shown : Int = 5 || ephemeral cache : Int = 0 || action shift: shown = 0; cache = 5 || invariant totalMin: 5 <= shown + cache || view: <span>{shown}</span>

-- Self-hosted `<Schema.Form>` & unified syntax checks
component SelfHostedFormKeep:
  state picked : Ticket?
  view: <Ticket.Form onSubmit={picked = some(_)}/>
component SelfHostedFormReset:
  state picked : Ticket?
  view: <Ticket.Form reset onSubmit={picked = some(_)}/>
component MultiParamAndAutoDefaults:
  state xs : Nat[]
  state x  : Nat?
  event emitted(a: Nat, b: String)
  action pushBoth(a: Nat, b: String): xs.push(a); x = some(a); emitted.emit(a, b)
  view: <button onClick={.pushBoth(4, "hi")}>{xs.size}</button>
example : MultiParamAndAutoDefaults.update MultiParamAndAutoDefaults.init (.pushBoth 4 "hi") = ({ xs := #[4], x := some 4 }, some (.emitted 4 "hi")) ∧
    MultiParamAndAutoDefaults.init.xs = #[] ∧ MultiParamAndAutoDefaults.init.x = none := ⟨rfl, rfl, rfl⟩
bad_comp_view "use `Nat[]` instead of `Array Nat`" BadArrayType xs : Array Nat = [] || <span>{xs.size}</span>
bad_schema "use `Nat?` instead of `Option Nat`" BadOptType : val : Option Nat
bad_schema "use `hidden(String)` with parentheses instead of `hidden String`" BadHiddenNoParen : id : hidden String

-- Python-esque ergonomics checks
component PythonicShowcase:
  state score : Nat = 5
  state tags  : String[] = ["lean"]
  state pick  : Nat? = some(2)
  state label : String = ""
  action classify(n: Nat):
    if 0 <= n <= 100:
      if n < 10: label = f"low:{n}"
      elif n < 50: label = f"mid:{n}"
      else: label = f"high:{n}"
  action addTag(t: String):
    if t in tags: return
    tags.push(t)
    label = f"tags:{tags.size}"
  action usePick: if let some(v) = pick: if v > 0: score = v * 2; label = f"score={score}"
  action describeTab(tab: FilterTab):
    match tab:
      case .all: label = "all"
      case .tagged(t): label = f"tag:{t}"
  action exprBranches(n: Nat, opt: Nat?):
    let a = if n > 0: "pos" else: "zero"
    let b = if let some(v) = opt: f":{v}" else: ":none"
    label = a ++ b
  invariant exprElseProp: (if score > 0: score else: 0) == score and (if let some(v) = pick: v else: 0) >= 0
  view: <div><span>{label}</span><span>{"has-lean" if "lean" in tags and pick is not none else "none"}</span></div>
bad_srv "`if cond: ...` expression requires `else:` here" BadExprIfNoElse : rpc go() -> Nat: return if true: 1
bad_srv "`if let pat = expr: ...` expression requires `else:` here" BadExprIfLetNoElse : rpc go(opt: Nat?) -> Nat: return if let some(v) = opt: v
expect_err "invalid HTML5 nesting: <div> is not allowed inside <p>" in def badElseBranchNesting : Html Unit := <p>{if true: <span>ok</span> else: <div>bad</div>}</p>

-- Automated Quantified, Collection-Query, Nonlinear & Extended `forEach` Invariants
schema LineItem:
  id    : Nat
  price : Nat
  done  : Bool
  ts    : Nat
component SmartLedger:
  state rows       : LineItem[] = []
  state nextId     : Nat = 0
  state lastTs     : Nat = 0
  state totalCents : Nat = 0
  state doneCount  : Nat = 0
  action addItem(price: Nat, done: Bool): let ts = lastTs + 1; rows.push(LineItem(id=nextId, price=price, done=done, ts=ts)); nextId += 1; lastTs = ts; totalCents += price; if done: doneCount += 1
  action reverseView: rows = rows.reverse
  action sortByPrice: rows = rows.sortBy((a, b) => a.price <= b.price)
  invariant idsAndUnique: (all r in rows: r.id < nextId) and rows.uniqueBy(r => r.id)
  invariant totalSynced:  rows.sumBy(r => r.price) == totalCents
  invariant doneSynced:   rows.countWhere(r => r.done) == doneCount and doneCount <= rows.size
  view: <div><span>{totalCents}</span><span>{doneCount}</span></div>
component SortedTimeline:
  state events : LineItem[] = []
  state lastTs : Nat = 0
  action append(price: Nat): let ts = lastTs + 1; events.push(LineItem(id=ts, price=price, done=false, ts=ts)); lastTs = ts
  action dropLast: events = events.pop
  action keepExpensive(minPrice: Nat): events = events.filter(e => e.price >= minPrice)
  action sortByTs: events = events.sortBy((a, b) => decide(a.ts <= b.ts))
  invariant ordered: (all e in events: e.ts <= lastTs) and events.isSortedBy(e => e.ts)
  view: <span>{events.size}</span>
component BudgetCalc:
  state price    : Nat = 10
  state qty      : Nat = 2
  state maxPrice : Nat = 100
  state maxQty   : Nat = 50
  state total    : Nat = 200
  action setPrice(p: Nat): if p <= maxPrice: price = p
  action setQty(q: Nat): if q <= maxQty: qty = q
  action addTotal(delta: Nat): if total + delta <= 1000: total += delta
  invariant bounds: price <= maxPrice and qty <= maxQty and total <= 1000 and price * qty <= maxPrice * maxQty and total / 10 <= 100 and (qty + 1) * price == qty * price + price
  view: <span>{price * qty}</span>
component ExtendedDeck:
  collection cards : PositiveCard
  action addCard(nid: Nat): cards.push(PositiveCard.State(id=nid, score=1))
  action popCard: cards = cards.pop
  action flipDeck: cards = cards.reverse
  action sliceTop: cards = cards.extract(0, 5)
  action dropAt(i: Nat): cards = cards.eraseIdxIfInBounds(i)
  action swapCards(i: Nat, j: Nat): cards = cards.swapIfInBounds(i, j)
  action replaceAt(i: Nat, nid: Nat): cards = cards.setIfInBounds(i, PositiveCard.State(id=nid, score=5))
  action boostAt(i: Nat): cards = cards.modify(i, c => PositiveCard.State(id=c.id, score=c.score + 1))
  invariant deckSafe: PositiveCard.positive forEach cards
  view: <div>{for c in cards: <PositiveCard state={c}/>}</div>

-- `enum`, `record`, `schema` Option/Bare-Type Lawfulness & Proto Mapping
enum GamePhase:
  lobby
  playing
enum RoleCard:
  none
  spy
  agent(role: String, note: String?)
enum TickEvent:
  empty
  tick(t: Nat, label: String)
schema RoomSnapshotRec:
  code       : String
  phase      : GamePhase = .lobby
  spyCount   : Nat       = 1 where 1 <= spyCount <= 4
  scores     : (String, Nat)[] = []
  role       : RoleCard? = none
  secretLoc  : String?   = none
  example sample: code = "ABCD", phase = .playing, spyCount = 2, scores = [("a", 1)], role = some(.agent("Pilot", some("hi"))), secretLoc = some("Airplane")
schema OptSchema:
  title : String
  note  : String?
  phase : GamePhase?
deriving instance Repr, DecidableEq for OptSchema
schema CustomInhabRec:
  count : Nat
instance : Inhabited CustomInhabRec := ⟨{ count := 42 }⟩
example (s : OptSchema) : String × Option String := (s.title, s.note)
example : (default : GamePhase) = .lobby ∧ (default : RoomSnapshotRec).phase = .lobby ∧ (default : RoomSnapshotRec).spyCount.val = 1 ∧ (default : CustomInhabRec).count = 42 := ⟨rfl, rfl, rfl, rfl⟩
example : LawfulJson GamePhase × LawfulProto GamePhase × LawfulJson (Option GamePhase) ×
    LawfulJson RoleCard × LawfulProto RoleCard × LawfulJson (Option RoleCard) ×
    LawfulJson TickEvent × LawfulProto TickEvent × LawfulJson RoomSnapshotRec × LawfulProto RoomSnapshotRec ×
    LawfulJson (Option RoomSnapshotRec) × LawfulJson OptSchema × LawfulProto OptSchema ×
    DecidableEq RoomSnapshotRec × Repr RoomSnapshotRec × DecidableEq RoleCard × Repr RoleCard :=
  (inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
   inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance)
fn encodeRoomFrame(v: RoomSnapshotRec) -> String:
  return Proto.encodeHex(Proto.encode(v))
fn decodeRoomFrame(frame: String) -> Except String RoomSnapshotRec:
  example roundtrip(v: RoomSnapshotRec): decodeRoomFrame(encodeRoomFrame(v)) == .ok(v)
  let bytes = Proto.decodeHex(frame)?
  return Proto.decode(bytes)
invariant roomFrameRoundtrip:
  all v : RoomSnapshotRec: decodeRoomFrame(encodeRoomFrame(v)) == .ok(v)
bad_enum "duplicate variant `a` in `enum DupEnum`" DupEnum : a || a
bad_enum "duplicate field `x` in variant `pair` of `enum DupEnumField`" DupEnumField : pair(x: Nat, x: String)
bad_schema "Schema `BadRecDefault` default for field `qty` failed `where` constraint" BadRecDefault : qty : Nat = 99 where 1 <= qty <= 4
bad_schema "Schema `UnsatRec` is unsatisfiable: field `qty` has contradictory `where` constraints" UnsatRec : qty : Nat where 10 <= qty, qty <= 2

-- Pure `fn` contracts (`requires`, `ensures`, `if`, `blindTo`)
schema SecretRoom:
  code           : String
  secretLocation : String
  secretPack     : String
  spyIds         : String[]
schema RedactedView:
  code           : String
  secretLocation : String?
  secretPack     : String?
  isSpy          : Bool
fn projectSecretRoom(room: SecretRoom, viewerId: String) -> RedactedView:
  requires room.code != ""
  if viewerId in room.spyIds:
    ensures result.secretLocation == none, result.secretPack == none, result.isSpy == true
    blindTo room.{secretLocation, secretPack}
  if viewerId not in room.spyIds:
    ensures result.secretLocation == some(room.secretLocation), result.isSpy == false
  let isSpy = viewerId in room.spyIds
  return { code = room.code, secretLocation = none if isSpy else some(room.secretLocation), secretPack = none if isSpy else some(room.secretPack), isSpy = isSpy }
fn clampRoundMins(n: Nat) -> Nat:
  ensures 3 <= result, result <= 15
  if n < 3: return 3
  if n > 15: return 15
  return n
fn hideWholeParam(pubTag: String, secret: String, masked: Bool) -> String:
  if masked:
    ensures result == pubTag
    blindTo secret
  if masked: return pubTag
  return secret
fn redactSingleField(room: SecretRoom, viewerId: String) -> String?:
  if viewerId in room.spyIds: blindTo room.secretLocation
  if viewerId in room.spyIds: return none
  return some(room.secretLocation)
check_decls [projectSecretRoom_ensures_1, projectSecretRoom_ensures_2, projectSecretRoom_blindTo,
  clampRoundMins_ensures, hideWholeParam_ensures, hideWholeParam_blindTo, redactSingleField_blindTo]
bad_fn "`blindTo room.secretLocation` failed in `leakyProjection`" leakyProjection(room: SecretRoom, viewerId: String) -> RedactedView ||
  if viewerId in room.spyIds:
    ensures result.secretLocation == none
    blindTo room.secretLocation
  : let isSpy = viewerId in room.spyIds || return { code = f"{room.code}:{room.secretLocation}", secretLocation = none if isSpy else some(room.secretLocation), secretPack = none, isSpy = isSpy }
bad_fn "`ensures` contract failed for `badClamp`" badClamp(n: Nat) -> Nat || ensures result <= 10 : return n

-- Component `fn` (pure + state-mutating), implication invariants, per-action `prove:`, and keyed hoisted sub-components
enum ViewTab:
  home
  room(code: String)
component PureFnBadge:
  prop name : String
  fn label(prefixStr: String) -> String: return f"{prefixStr}: {name}"
  view: <span>{label("Hi")}</span>
component CompFnAndProve:
  state tab : ViewTab = .home
  state title : String = ""
  state busy : Bool = false
  state counter : Nat = 0
  fn isHome() -> Bool:
    match tab:
      case .home: return true
      case .room(_): return false
  fn heading(pfx: String) -> String: return f"{pfx} {title} ({counter})"
  mut fn applyRoom(t: String, clearBusy: Bool):
    title = t
    if clearBusy: busy = false
  action openRoom(c: String, t: String): tab = .room(c); applyRoom(t, true)
  action goHome: tab = .home; title = ""; busy = false
  action rename(t: String):
    match tab:
      case .home: pass
      case .room(_): applyRoom(t, false)
  action inc: counter += 1
  invariant homeClean: isHome() -> title == ""
  invariant nonNeg: counter >= 0
    prove:
      case inc: omega
  view: <div><span>{heading("Room")}</span><PureFnBadge name={title}/></div>
check_decls [CompFnAndProve.homeClean, CompFnAndProve.nonNeg, CompFnAndProve.app_view_eq]
bad_comp "unknown action/message `noSuchAction` in `prove:` on invariant `BadProveCase.ok`" BadProveCase : state n : Nat = 0 || action inc: n += 1 ||
  invariant ok: n >= 0
    prove:
      case noSuchAction: omega
  || view: <span>{n}</span>
bad_comp "`mut fn reset` mutates component state, but `BadMutFnInPure` has no `state`/`event`/`bind`" BadMutFnInPure : prop x : Nat = 0 || mut fn reset(): pass || view: <span>{x}</span>

-- Keyed / conditional hoisted sub-components with lifecycle reset, `start`, and lifted `subscribe`
server SubHostSrv:
  channel feed(code: String) -> String:
    onJoin -> String: return code
component SubRoomChild:
  prop code : String
  state ticks : Nat = 0
  state latest : String = ""
  start Cmd.after(10ms, .tick)
  subscribe ws = SubHostSrv.feed(code):
    onMessage(msg): latest = msg
  action tick: ticks += 1
  view: <div><span>{code}</span><span>{ticks}</span><span>{latest}</span></div>
component SubHostShell:
  state tab : ViewTab = .home
  action openRoom(c: String): tab = .room(c)
  action leaveRoom: tab = .home
  view:
    <div>
      {match tab:
        case .home: <p>Home</p>
        case .room(code): <SubRoomChild key={code} code={code}/>}
    </div>
example :
  let (s1, _) := SubHostShell.update SubHostShell.init (.openRoom "AAA")
  let (s2, _) := SubHostShell.update s1 (._sub_0 .tick)
  let (s3, _) := SubHostShell.update s2 (.openRoom "BBB")
  let (s4, _) := SubHostShell.update s3 (._sub_0 .tick)
  let (s5, _) := SubHostShell.update s4 .leaveRoom
  s2._sub_0.ticks = 1 ∧ s3._sub_0.ticks = 0 ∧ s4._sub_0.ticks = 1 ∧ s5._sub_0.ticks = 0 ∧ SubHostShell.subscriptions.length = 1 := by decide

-- Pure component forwarding events to pure children, keyed local children, and `bind:` children
component PureLangSelect:
  prop lang : String
  event onSelect(code : String)
  event onReset
  view: <div class="lang-select"><button class="fr" onClick={onSelect("fr")}>{lang}</button><button class="rst" onClick={onReset}>Reset</button></div>
component KeyedTagPicker:
  state count : Nat = 0
  event onPick(tag : String)
  action pick: count += 1; onPick.emit("picked")
  view: <button class="tag-pick" onClick={.pick}>{count}</button>
component PureContentPage:
  prop lang : String
  bind query : String = ""
  event onLang(code : String)
  event onClear
  event onTag(tag : String)
  view:
    <section class="content-page">
      <PureLangSelect lang={lang} onSelect={onLang} onReset={onClear}/>
      <PureLangSelect lang={lang} onSelect={c => onLang(c)} onReset={onClear}/>
      <SearchBar bind:query={query} onClear={query = ""} onSubmitQuery={onTag}/>
      <KeyedTagPicker key="tp" onPick={onTag}/>
    </section>
component PureForwardHost:
  state lang : String = "en"
  state query : String = ""
  state tag : String = ""
  action setLang(c : String): lang = c
  view: <main><PureContentPage lang={lang} bind:query={query} onLang={.setLang} onClear={lang = "en"} onTag={tag = _}/></main>
check_decls [PureForwardHost.app_view_eq]
example : Type → Type := PureContentPage.Props

/-! ## Track 2, 4 & 5: Session propagation, query controls, async component `fn`, nested struct mutation, or-patterns, JSX `let`, CSS dup check, `Qed.Str`/`Qed.Time` -/
enum PolishTab:
  overview
  db         = "database"
  deployLogs = "deploy-logs"
enum PolishEvent:
  deployStarted(id: String) = "deploy-started"
  deployFailed(err: String) = "deploy-failed"
field ShortSlug : String where s => 1 <= s.length <= 32
field ServicePort : Nat where p => 1 <= p <= 65535
field BoundedStr(maxLen: Nat) : String where s => 1 <= s.length <= maxLen
schema ServiceFieldForm:
  slug : ShortSlug
  port : ServicePort
  tag  : BoundedStr 16
router PolishRoute:
  home                              = "/"
  account                           = "/account"
  tokens                            = "/tokens"
  item                              = "/items/:id"
  appTab(slug: ShortSlug, tab: PolishTab) = "/apps/:slug/:tab"
  report(day: Date)                 = "/reports/:day"
schema NestedFilter:
  page   : Nat      = 0
  search : String   = ""
  tags   : String[] = []
server PolishRpcSrv:
  rpc listItems(q: String) -> String[]!: return [q, "item-a"]
  rpc saveItem(name: String) -> String!:
    if name == "": return fail(.badInput, "empty")
    return f"saved:{name}"
component SessionChildPanel:
  session user
  prop tab : String = "main"
  state clicks : Nat = 0
  action inc: clicks += 1
  view: <div class="sess-child">{user.getD("anon")}:{tab}:{clicks}</div>
component SessionParentShell:
  route current : PolishRoute = .home:
    case .account | .tokens: visits += 1
    case _: pass
  state visits : Nat = 0
  state flt : NestedFilter = { page = 0, search = "", tags = ["a"] }
  state lastSaved : String = ""
  query items = PolishRpcSrv.listItems(flt.search)
  query homeItems = PolishRpcSrv.listItems(flt.search) if current == .home
  head:
    title "Polish App"
    canonical f"https://qed.cloud{current}"
    case .account | .tokens:
      title "Settings"
      redirect PolishRoute.home, status = 301
    case _:
      title "Home"
      canonical PolishRoute.home
  mut fn doSave(label: String):
    let res = await PolishRpcSrv.saveItem(label) catch:
      case .badInput(e) | .failed(e): lastSaved = f"err:{e}"; return
    lastSaved = f"{label}->{res}"
    items.refetch()
  action saveCurrent: doSave(flt.search)
  action bumpNested: flt.page += 1; flt.tags.push("b"); flt.tags[0] = "z"
  action refreshItems: items.invalidate()
  action invBoth: invalidate(items, homeItems)
  action searchAndRefetch(q: String): flt.search = q; items.refetch()
  action refetchThenSearch(q: String): items.refetch(); flt.search = q
  action goExternal: Cmd.openExternal(url("https://checkout.stripe.com/c/pay_1"))
  action optimisticAdd(x: String): items.update(xs => xs.push(x))
  action replaceItems(xs: String[]): items.set(xs)
  view:
    <main>
      <input bind={flt.search}/>
      <button onClick={flt.page = 0}>Reset Page</button>
      <button onClick={items.refetch()}>Refetch</button>
      <SessionChildPanel key={match current: case .account | .tokens: "settings" case _: "other"} tab={match current: case .account | .tokens: "settings" case _: "main"}/>
      {let trimmed = Qed.Str.trim(flt.search); let ts = Qed.Time.formatIsoUtc(0); <p class="let-view">{trimmed}|{ts}</p>}
      <ul>{let xs = flt.tags; for t in xs: <li>{t}</li>}</ul>
    </main>
style spliceBaseBtn:
  padding: 4px 8px
style spliceActiveBtn:
  background-color: #2563eb
component MultiStyleSpliceDemo:
  state active : Bool = false
  action toggle: active = not active
  view: <button style={[spliceBaseBtn, spliceActiveBtn if active]} onClick={.toggle}>Go</button>
bad_style "duplicate CSS property `padding` in the same style block" BadDupCssProp :
  padding: 4px
  padding: 8px
bad_comp "recursive `await` call cycle in component `mut fn ping`" BadAsyncCycleComp : state x : String = "" ||
  mut fn ping():
    let _r = await PolishRpcSrv.saveItem("a") catch:
      case _: return
    pong()
  || mut fn pong(): ping() || action go: ping() || view: <span>{x}</span>
bad_comp "cannot use `await` inside pure component `fn pureBad`; declare it `mut fn pureBad(...):` for an async mutating helper, or perform `await` in the calling `action`" BadPureAwaitComp : state x : String = "" || fn pureBad() -> String: let r = await PolishRpcSrv.saveItem("a"); return r || view: <span>{x}</span>
bad_enum "duplicate wire name `dup` in `enum BadDupWireEnum`" BadDupWireEnum : a = "dup" || b = "dup"
expect_err "Field `BadImpossibleField` is unsatisfiable" in field BadImpossibleField : Nat where n => n > 10, n < 5
check_decls [ShortSlug.satisfiable, ServicePort.satisfiable, SessionParentShell.app_view_eq, MultiStyleSpliceDemo.app_view_eq]

/-! ## Wide Schema Proof Synthesis (24 fields under default heartbeats) -/
schema Wide24Schema:
  f01 : String
  f02 : String
  f03 : String
  f04 : String
  f05 : String
  f06 : String
  f07 : String
  f08 : String
  f09 : String
  f10 : String
  f11 : String
  f12 : String
  f13 : String
  f14 : String
  f15 : String
  f16 : String
  f17 : Nat
  f18 : Nat
  f19 : Bool
  f20 : Bool
  f21 : String where 1 <= f21.length <= 64
  f22 : Nat where 1 <= f22 <= 100
  f23 : String
  f24 : String
example : Qed.LawfulJson Wide24Schema × Qed.LawfulProto Wide24Schema × Qed.LawfulJson Wide24Schema.Draft :=
  (inferInstance, inferInstance, inferInstance)
def wideDraftDecEqCheck (d : Wide24Schema.Draft) : Bool := if d = Wide24Schema.Draft.empty then true else false
theorem wideDraftLawfulBeqCheck (a b : Wide24Schema.Draft) (h : (a == b) = true) : a = b := eq_of_beq h
check_decls [wideDraftDecEqCheck, wideDraftLawfulBeqCheck, roomFrameRoundtrip, decodeRoomFrame_example_roundtrip]

/-! ## HTML5 Boolean `flagAttrs`, Unified `.length`, & Unified Inline JSX Statement Handlers -/

-- 1. HTML5 boolean flag attributes (bare, dynamic, camelCase normalization, static hidden="until-found")
def html5FlagsView (isOpen isHidden af ro mult : Bool) : Html Unit :=
  <div>
    <details open={isOpen}><summary>Toggle</summary></details>
    <details open><summary>Always</summary></details>
    <div hidden={isHidden}>Secret</div>
    <div hidden="until-found">Searchable</div>
    <input autoFocus={af} readonly={ro} multiple={mult} required/>
    <video controls muted loop autoPlay playsInline/>
    <form noValidate><button formNoValidate>Send</button></form>
  </div>

example :
  Html.render (html5FlagsView false false false false false) =
    "<div><details><summary>Toggle</summary></details><details open=\"open\"><summary>Always</summary></details><div>Secret</div><div hidden=\"until-found\">Searchable</div><input required=\"required\"><video controls=\"controls\" muted=\"muted\" loop=\"loop\" autoplay=\"autoplay\" playsinline=\"playsinline\"></video><form novalidate=\"novalidate\"><button formnovalidate=\"formnovalidate\">Send</button></form></div>" ∧
  Html.render (html5FlagsView true true true true true) =
    "<div><details open=\"open\"><summary>Toggle</summary></details><details open=\"open\"><summary>Always</summary></details><div hidden=\"hidden\">Secret</div><div hidden=\"until-found\">Searchable</div><input autofocus=\"autofocus\" readonly=\"readonly\" multiple=\"multiple\" required=\"required\"><video controls=\"controls\" muted=\"muted\" loop=\"loop\" autoplay=\"autoplay\" playsinline=\"playsinline\"></video><form novalidate=\"novalidate\"><button formnovalidate=\"formnovalidate\">Send</button></form></div>" := by cbv

component Html5FlagsValidComp:
  state expanded : Bool = false
  state locked : Bool = true
  view:
    <section>
      <details open={expanded}><summary>Info</summary><p>Body</p></details>
      <input autoFocus readonly={locked} disabled={locked}/>
      <button onClick={() => expanded = not expanded}>Toggle</button>
    </section>

expect_err "type mismatch" in def badFlagStr : Html Unit := <details open="yes"><summary>X</summary></details>

-- 2. Unified `.length` across Array, Bytes, Dict, List, String, Vector, Field, function values, & user structs
structure CustomLenBox where
  length : Nat

field NonEmptyArr : Nat[] where xs => xs.length > 0
field NonEmptyBytes : Bytes where bs => bs.length > 0

fn unifiedLengthCheck(arr : Nat[], bs : Bytes, d : {String: Nat}, ls : List Nat, s : String, v : Vector(3), box : CustomLenBox) -> Nat:
  let f1 = [1, 2, 3].length
  let f2 = arr.filter(x => x > 0).length
  let f3 = ["a", "bb"].map(String.length)
  let f4 = [[1], [2, 3]].map(Array.length)
  return arr.length + bs.length + d.length + ls.length + s.length + v.length + box.length + f1 + f2 + f3.length + f4.length

fn fieldLengthCheck(fa : NonEmptyArr, fb : NonEmptyBytes) -> Nat:
  return fa.length + fb.length

example : unifiedLengthCheck #[1, 0, 2] (ByteArray.mk #[1, 2]) (Dict.ofList [("k", 9)]) [10, 20] "abc" (Vector.zeros 3) ⟨7⟩ = 30 := by cbv

component LengthInvComp:
  state items : Nat[] = [1, 2]
  action pushBounded(x : Nat):
    if items.length < 5:
      items.push(x)
  action setAt(i : Nat, v : Nat):
    if i < items.length:
      items[i] = v
  invariant capped: items.length <= 5
  view:
    <div>
      <span>{items.length}</span>
      <button onClick={() =>
        if items.length < 5:
          items.push(9)
      }>Add</button>
    </div>

-- 3. Unified JSX inline statement handlers (control flow, loops, mut fn, captures, child events, await, pure)
enum InlineMode:
  idle
  edit(tag : String)

component InlineEventChild:
  event picked(a : Nat, b : String)
  view: <button onClick={picked.emit(42, "ok")}>Pick</button>

component InlinePureStmtComp:
  bind picked : Nat?
  event ping(n : Nat)
  view:
    <div>
      <button onClick={() =>
        let base = 5
        if picked.isNone:
          picked = some(base)
        else:
          picked = none
      }>Toggle</button>
      <button onClick={() =>
        match picked:
          case none: ping.emit(0)
          case some(n): ping.emit(n + 1)
      }>Ping</button>
    </div>

component UnifiedInlineComp:
  state count : Nat = 0
  state items : String[] = ["a", "b"]
  state scores : {String: Nat} = {}
  state selected : String? = none
  state mode : InlineMode = .idle
  state draft : String = ""
  state res : Resource String = .ok("loaded")
  event notif(msg : String)
  mut fn bumpBy(delta : Nat):
    count += delta
  invariant nonNeg: count >= 0
  view:
    <div>
      <button class="ifElse" onClick={if count > 0: count -= 1 else: count = 5}>DecOr5</button>
      <button class="multiline" onClick={() =>
        let mut acc = 0
        for i in range(3):
          acc += i
        if acc > 0:
          count += acc
        else:
          pass
      }>Multi</button>
      <button class="exprPush" onClick={() => items.push("z")}>Push</button>
      <button class="exprMutFn" onClick={() => bumpBy(2)}>Bump</button>
      <button class="exprIfEmit" onClick={() => if count > 0: notif.emit("pos")}>CondEmit</button>
      <button class="dictMut" onClick={() =>
        scores["k"] = count
        if count == 0:
          scores.remove("k")
      }>Dict</button>
      <button class="letElse" onClick={() =>
        let some(sel) = selected else: return
        draft = sel
      }>CopySel</button>
      <InlineEventChild picked={(a, b) =>
        if a > 0:
          count = a
          draft = b
      }/>
      <ul>
        {for (it, idx) in items.zipIdx:
          <li key={idx}>
            <button onClick={() =>
              selected = some(it)
              if idx < items.length:
                items[idx] = it ++ "!"
            }>{it}</button>
          </li>
        }
      </ul>
      <div>{items.map(it => <button key={it} onClick={() => draft = it}>{it}</button>)}</div>
      {if let some(cur) = selected:
        <button class="ifLetCap" onClick={() => draft = cur}>Use</button>
      }
      {match mode:
        case .idle: <span>idle</span>
        case .edit(tag): <button class="matchCap" onClick={() => draft = tag}>{tag}</button>
      }
      {let doubled = count * 2; <button class="letCap" onClick={() => count = doubled}>Double</button>}
      <Await of={res} as={loadedVal}>
        <button class="awaitCap" onClick={() => draft = loadedVal}>{loadedVal}</button>
      </Await>
    </div>

component InlineAwaitComp:
  state items : String[] = ["hello"]
  state status : String = ""
  view:
    <div>
      {for item in items:
        <button key={item} onClick={() =>
          let saved = await PolishRpcSrv.saveItem(item) catch:
            case _: return
          status = saved
        }>{item}</button>
      }
    </div>

-- Runtime verification of unified inline handlers
example : (
  let u := UnifiedInlineComp.update
  let s0 := UnifiedInlineComp.init
  match UnifiedInlineComp.view s0 with
  | .element "div" _ [
      .element "button" [_, .on "click" mIfElse] _,
      .element "button" [_, .on "click" mMulti] _,
      .element "button" [_, .on "click" mPush] _,
      .element "button" [_, .on "click" mBump] _,
      .element "button" [_, .on "click" mCondEmit0] _,
      .element "button" [_, .on "click" mDict] _,
      .element "button" [_, .on "click" mLetElse] _,
      _,
      .element "ul" _ [.element "li" _ [.element "button" [.on "click" mLoop0] _], _],
      _, _, _, _, _] =>
      let (s1, _) := u s0 mIfElse
      let (s2, _) := u s1 mMulti
      let (s3, _) := u s2 mPush
      let (s4, _) := u s3 mBump
      let (s5, o5) := u s4 mCondEmit0
      let (s6, _) := u s5 mDict
      let (s7, _) := u s6 mLoop0
      let (s8, _) := u s7 mLetElse
      s1.count == 5 && s2.count == 8 && s3.items.length == 3 && s4.count == 10 &&
      o5 == some (.notif "pos") && s6.scores["k"] == some 10 &&
      s7.selected == some "a" && s7.items[0]! == "a!" && s8.draft == "a"
  | _ => false) = true := by cbv

bad_comp "`onClick` provides no event arguments, but this handler declares 1" BadExtraClickArg :
  state n : Nat = 0 || view: <button onClick={x => n += 1}>{n}</button>
bad_comp "inline `if` handler in a pure component requires an `else:` branch" BadPureIfNoElse :
  bind v : Nat || view: <button onClick={() => if v > 0: v = 0}>{v}</button>
bad_comp "inline JSX handler" BadInlineInvFail :
  state n : Nat = 1 || invariant pos: n > 0 || view: <button onClick={() => if n > 0: n = 0}>{n}</button>

check_decls [Html5FlagsValidComp.app_view_eq, LengthInvComp.capped, LengthInvComp.app_view_eq,
  InlinePureStmtComp.view, UnifiedInlineComp.nonNeg, UnifiedInlineComp.view, InlineAwaitComp.app_view_eq]

-- Diagnostics: per-clause source spans on deferred server proofs and component clauses
external DiagPingExt:
  base "https://example.com"
  get "/ping" ping() -> String

/--
@ +6:4...23
error: Server postcondition `ensures result > 10` failed in `bad`:
-/
#guard_msgs (error, drop warning, positions := true, substring := true) in
rollback_env
server stateless DiagEnsSpanSrv:
  rpc ok() -> Nat:
    return 1
  rpc bad(n: Nat) -> Nat:
    ensures result > 10
    return n

/--
@ +6:4...10
error: Server invariant `noHttp` failed in `POST /b`:
  • must satisfy:  (Server.ServerEffect.httpCall req).isHttp = false

Hint: Remove or guard the forbidden effect in `POST /b`, or ensure every helper it calls satisfies `noHttp`.
-/
#guard_msgs (error, drop warning, positions := true, substring := true) in
rollback_env
server stateless DiagNoHttpSpanSrv:
  get "/a":
    return text("ok")
  post "/b":
    noHttp
    let _ = await DiagPingExt.ping()?
    return text("ok")

/--
@ +3:12...23
error: `external` service `DiagPingExt` does not need a `use` declaration; call `DiagPingExt.<endpoint>(...)` directly in `server DiagUseExtSrv`
-/
#guard_msgs (error, drop warning, positions := true, substring := true) in
rollback_env
server stateless DiagUseExtSrv:
  use api : DiagPingExt
  rpc hello() -> String:
    return "hi"

/--
@ +4:16...23
error: unknown column modifier `primary` on `metrics.id` (did you mean `primaryKey`?)
-/
#guard_msgs (error, drop warning, positions := true, substring := true) in
rollback_env
database DiagDbColTypo:
  table metrics:
    id : String primary

/--
@ +4:18...34
error: unhandled fallible `await` expression; append `?` to propagate errors or use `let x = await ... catch err:` to handle them inline
-/
#guard_msgs (error, drop warning, positions := true, substring := true) in
rollback_env
server stateless DiagAwaitSpanSrv:
  rpc leak() -> String!:
    let _ = await DiagPingExt.ping()
    return "ok"

/--
@ +8:10...15
error: Example `DiagExSpanComp.badEx` failed to prove `count == 99`:
-/
#guard_msgs (error, drop warning, positions := true, substring := true) in
rollback_env
component DiagExSpanComp:
  state count : Nat = 0
  action inc:
    count += 1
  view:
    <span>{count}</span>
  example badEx:
    .inc
    expect count == 99

/--
@ +7:12...23
error: Type mismatch
-/
#guard_msgs (error, drop warning, positions := true, substring := true) in
rollback_env
component DiagMutFnSpanComp:
  state count : Nat = 0
  action inc:
    count += 1
  mut fn badMut():
    count = "not a nat"
  view:
    <span>{count}</span>

-- Issue #32: polymorphic literals in state/ephemeral/let mut assignments inside nested `if` + `let`
component Issue32PolyLitComp:
  state text : String = ""
  state flag : Bool = false
  state count : Nat = 0
  state opt : Nat? = none
  ephemeral items : Nat[] = []

  action go:
    if flag: return
    let x = text
    if x.isEmpty: return
    let mut acc : Nat = 1
    if x == "reset":
      acc = 0
    count = 0
    opt = none
    items = []
    count += acc

  action setText(s: String):
    text = s
    count = 7
    opt = some(7)
    items = [1, 2]

  view:
    <div>{count}</div>

  invariant countBounded: count <= 7
  example goResetsFields:
    .setText("hello")
    .go
    expect count == 1 and opt == none and items == []

-- Issue #32: per-action helper isolation reports exact assignment spans independently with zero update/app cascades
/--
@ +8:12...18
error: Type mismatch
  "oops"
has type
  String
but is expected to have type
  Nat
---
@ +11:11...14
error: failed to synthesize instance of type class
  OfNat String 123
numerals are polymorphic in Lean, but the numeral `123` cannot be used in a context where the expected type is
  String
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (error, drop warning, positions := true) in
rollback_env
component DiagActionIsolComp:
  state count : Nat = 0
  state note : String = ""
  action ok1:
    count += 1
  action bad1:
    count = "oops"
    note = "after"
  action bad2:
    note = 123
  action ok2:
    count = 0
  view:
    <span>{count}</span>

-- Diagnostics: internal elaboration & prover errors report Qed construct, stage, and actionable hint
/--
@ +6:7...11
error: Internal elaboration error in `POST /b` in server `DiagLowHbSrv`:
-/
#guard_msgs (error, drop warning, positions := true, substring := true) in
set_option Elab.async false in
rollback_env set_option maxHeartbeats 120 in
server stateless DiagLowHbSrv:
  get "/a":
    return text("ok")
  post "/b":
    let x = 1 + 2 + 3 + 4 + 5
    return text(toString(x))

/--
@ +6:7...11
error: Internal elaboration error in `POST /b` in server `DiagAsyncLowHbSrv`:
  • underlying error: (deterministic) timeout at `whnf`, maximum number of heartbeats (120) has been reached

Hint: Automatic verification timed out (heartbeat budget exceeded). Try splitting complex logic into smaller helpers or adding an explicit `prove:` block.
-/
#guard_msgs (error, drop warning, positions := true) in
set_option Elab.async true in
rollback_env set_option maxHeartbeats 120 in
server stateless DiagAsyncLowHbSrv:
  get "/a":
    return text("ok")
  post "/b":
    let x = 1 + 2 + 3 + 4 + 5
    return text(toString(x))

section DiagProverWrap
def diagLoopFn (n : Nat) : Nat := n
private theorem diagLoop_cycle (n : Nat) : diagLoopFn n = diagLoopFn (n + 0) := by simp [diagLoopFn]
attribute [local simp] diagLoop_cycle

/--
@ +8:12...22
error: Internal prover error while verifying invariant `DiagLoopComp.keepTricky` in `DiagLoopComp.update` (stage: step:bump):
-/
#guard_msgs (error, drop warning, positions := true, substring := true) in
rollback_env set_option maxRecDepth 200 in
component DiagLoopComp:
  state n : Nat = 0
  action bump:
    n = diagLoopFn(n + 1)
  view:
    <span>{n}</span>
  invariant keepTricky: n == diagLoopFn(n + 1)

/--
@ +6:4...39
error: Internal prover error while verifying `ensures: result == diagLoopFn(n + 1)` in `loopRpc` (stage: step-discharge):
-/
#guard_msgs (error, drop warning, positions := true, substring := true) in
rollback_env set_option maxHeartbeats 15000 in
server stateless DiagLoopSrv:
  rpc ok() -> Nat:
    return 1
  rpc loopRpc(n: Nat) -> Nat:
    ensures result == diagLoopFn(n + 1)
    return diagLoopFn(n)
end DiagProverWrap

end SyntaxChecks
