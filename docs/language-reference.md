# Qed Language Reference

Complete grammar, type system, DSL constructs, verification rules, and standard library reference for Qed.

Qed embeds a Python-like, indentation-sensitive full-stack web language inside Lean 4. Types, pure functions, JSX components, scoped CSS, schemas, routing, databases, servers, authentication, and deployments are written in `.lean` modules. Lean's kernel proves behavioral invariants, HTML validity, CSS contrast, database policies, auth rules, and client/server contracts at compile time, erases all `Prop` proofs, and compiles to browser ES modules and a native server binary.

**Contents:** [0. Project Setup](#0-project-setup-entrypoints--verification-loop) · [1. Lexical & Layout](#1-lexical-whitespace--layout-rules) · [2. Core Grammar](#2-unified-core-grammar-qedlanglean) · [3. Data & Pure Functions](#3-data-modeling--pure-functions) · [4. Components & JSX](#4-frontend-components--jsx-component) · [5. Styling](#5-verified-styling-style) · [6. Invariants & Proofs](#6-invariants-view-predicates--proofs) · [7. Backend, DB & Deploy](#7-external-apis-auth-databases-servers-fullstack--deploy) · [8. Standard Library](#8-standard-library-quick-reference) · [9. Full-Stack Blueprint](#9-minimal-complete-full-stack-app-blueprint) · [10. Common Pitfalls](#10-common-pitfalls--compiler-error-cheat-sheet)

---

## 0. Project Setup, Entrypoints & Verification Loop

### File Header & Imports
Every Qed app module starts with:
```lean
import Qed
open Qed
```
- **Pure app isolation:** Never import `Qed.Dom`, `Qed.Driver`, `Qed.Server.Native`, `Qed.Deploy`, `Qed.Cloud.Compile`, `Qed.Cloud.Proofs`, or `Lean` in app modules. App modules must compile cleanly to both JS and native server targets.
- **Zero-trust / kernel gate:** Never use `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `partial`, or `while` (use `for ... in ...:` or structural recursion).
- **Lean escape hatch:** Any valid Lean `def`/`structure`/`theorem` can live alongside Qed blocks. Inside Qed expressions, `qedRaw%(leanTerm)` embeds a raw Lean term.

### Project Layout & Entrypoint Discovery
Standard project (`qed new myapp`):
- `lakefile.lean`: depends on `qed`, declares `lean_lib App`
- `App.lean` (or `Web.lean`): main Qed module

`qed dev` / `qed build` resolves the root module via `QED_JS_ROOT` -> `QED_WEB_ROOT` -> `Web.lean` -> `App.lean` -> `Examples/Counter.lean`. Inside that module, it detects app mode in priority order:
1. First `fullstack Name:` block (builds client JS + native server with RPC/WS/SSR)
2. `Qed.run AppExpr` (SSR standalone app)
3. Last top-level `component Name:` block (client JS + standalone SSR server)

### CLI Verification Loop
```bash
qed check            # Compile + verify all proofs, axioms, and client/server isolation
qed build            # Production client ES modules + native server -> dist/
qed dev              # Live-reload dev server (http://localhost:8000)
qed test             # Run test suites
qed manifest         # Emit dist/qed_deploy.json
```
Inside this repository itself, run `./scripts/qed check`, `lake env lean scripts/axioms.lean`, and `./scripts/qed test`.

---

## 1. Lexical, Whitespace & Layout Rules

The Qed parser enforces indentation and specific spacing rules around several operators and delimiters:

| Rule | Valid | Invalid |
|---|---|---|
| Spaces around `->` (signatures, implications) | `fn f(x: Nat) -> Nat:` | `fn f(x: Nat)->Nat:` |
| Spaces around `=>` (lambdas, `where`, stubs) | `x => x + 1`, `(a, b) => a + b` | `x=>x+1` |
| Spaces around `??` (in `env`/`secret` defaults) | `env("K") ?? "v"` | `env("K")??"v"` |
| NO space before `(` in calls & typed clauses | `f(x)`, `Vector(3)`, `on_send(x: T):`, `project(r: R):`, `header("H")`, `expect ok(v)` | `f (x)`, `Vector (3)` |
| NO space before `[`, `?`, `.` (postfix) | `xs[i]`, `xs[i]?`, `x?`, `a.b` | `xs [i]`, `x ?` |
| Multiline method chains | Indent `.method(...)` strictly past line start | Unindented `.method(...)` |
| Comments | `-- line`, `/- block -/`, `/-- doc comment -/` | `//`, `#` |
| Block indentation | Children strictly indented (`col > parent`); siblings at equal column (`col == first`) | Misaligned siblings |
| Inline suites | `if cond: x += 1; return x` (semicolon-separated on same line) | Mixing inline + indented |
| Visibility | `private` allowed before `const`, `field`, `enum`, `schema`, `mapping`, `router`, `fn`, top-level `invariant` | `private component` / `private server` |

---

## 2. Unified Core Grammar (`Qed/Lang.lean`)

Shared across `fn`, `component`, `server`, `service`, `database`, `external`, `schema`, `enum`, `field`, `const`, `mapping`, `router`, `auth`, `deploy`, `invariant`, and JSX `{...}`.

### 2.1 Types (`qedType`)
```ebnf
qedType := qedTypeAtom ("[]" | "?" | "!")* (" -> " qedType)?
```
- **Primitives:** `Nat`, `Int`, `Float`, `Bool`, `String`, `Char`, `Unit`, `UInt8`, `UInt32`, `UInt64`, `Int64`.
- **Built-in aliases:** `Bytes` (`ByteArray`), `Json`, `Secret`, `Timestamp`, `Uuid`, `WebhookUrl`, `ProcOutput`, `OutboundResp`, `SqlIdent`, `SqlVal`, `DbRow`, `PgHandle`, `PgTableInfo`, `PgColumnInfo`, `PgIndexInfo`, `PgConstraintInfo`, `PgTableStat`.
- **Type constructors:**
  - `T[]`: `Array T` (**never** write `Array T`, compiler rejects it)
  - `T?`: `Option T` (**never** write `Option T`, compiler rejects it)
  - `T!`: fallible `Except ApiError T` (ONLY on return types of `server`/`service` `rpc`, `fn`, `every`; `!` must be last: `Book[]!`, `Book?!`)
  - `{K: V}`: `Qed.Dict K V`
  - `(T1, T2, ...)`: right-nested `Prod` tuple
  - `Vector(N)`: `Qed.Vector N` (`N >= 1`, no space before `(`)
  - `Proto(T)` / `Form(T)`: wire format wrappers in `external` HTTP/WS signatures only
  - `T A` (same-line type application): `Resource Book[]`, `Cached Book`, `List Nat`, `Except String Nat`, `Html Msg`
  - `A -> B`: function type (disallowed in `server`/`external`/`database` wire types)
- **Auto-defaults** (when `= init` is omitted on `state`/`ephemeral` fields):
  `T[]` -> `#[]`, `T?` -> `none`, `{K: V}` -> `Dict.empty`, `Resource T` -> `.idle`, `Cached T` -> `{}`.

### 2.2 Expressions (`qedExpr`) by Precedence (High -> Low)

| Prec | Form | Meaning / Notes |
|---|---|---|
| Atom | `123`, `3.14`, `"str"`, `'a'`, `true`, `false`, `none`, `()` | Standard literals |
| Atom | `f"hello {name}, {n + 1}"` | String interpolation (`toString` on each `{expr}`; `{{`/`}}` for literal braces) |
| Atom | `sql!"table_name"` | Compile-time validated `SqlIdent` |
| Atom | `url("/path")` / `url("https://...")` | Compile-time validated `Url` |
| Atom | `env("KEY") [?? "default"]`, `secret("KEY") [?? "default"]` | Validated env/secret refs (in `database`, `auth`, `external`) |
| Atom | `[e1, e2]` | Polymorphic `Array` or `List` (defaults to `Array`) |
| Atom | `{k1: v1, k2: v2}` | `Dict.ofList [(k1, v1), ...]` |
| Atom | `{f1 = v1, f2 = v2}` | Record literal (requires known expected struct type) |
| Atom | `{base with f1 = v1, f2 += 1}` | Record update (compound ops `+=`, `-=`, etc. require `with`) |
| Atom | `(field = _)` | Component setter lambda (in JSX event handlers) |
| Atom | `(e : T)`, `(e)`, `(a, b, ...)`, `_`, `.ctor`, `ident`, `<jsx.../>` | Ascription, grouping, tuples, hole, dot-ctor, JSX |
| 90 | `f(a, b)`, `Struct(f = v, ...)`, `xs[i]`, `xs[i]?`, `x.f`, `x.1`, `x?` | Call (cannot mix positional & named args), checked index `xs[i]`, safe `xs[i]?` -> `Option`, projection, unwrap `?` |
| 85 | `a ** b` | Power (`^`) |
| 80 | `-x`, `~x` | Numeric negation, bitwise NOT (`~~~`) |
| 75 | `await expr` | Async call in `component` actions or `server`/`service` handlers |
| 70 | `*`, `/`, `%` | Multiplicative |
| 65 | `+`, `-`, `++` | Additive & concatenation (`++` on String/Array/List/Bytes) |
| 64 | `<<`, `>>` | Bit shifts |
| 63 | `x :: xs` | List cons (right-assoc) |
| 62 / 61 / 60 | `&` / `^` / `\|` | Bitwise AND / XOR / OR |
| 57 | `a ?? b` | Coalesce (right-assoc; works on `Option`, `Resource`, `Cached`; lazy RHS) |
| 50 | `==`, `!=`, `<=`, `>=`, `<`, `>`, `in`, `not in`, `is`, `is not` | **Chainable** (`1 <= x <= 10` -> `1 <= x and x <= 10`); `in` works on `Array`, `List`, `String` (`Char in String`), `Dict` |
| 40 | `not x` | Logical negation |
| 35 | `a and b` | Short-circuiting AND (right-assoc) |
| 30 | `a or b` | Short-circuiting OR (right-assoc) |
| 25 | `a -> b` | Implication (`Prop`: `a -> b`; `Bool`: `!a \|\| b`) |
| 20 | `a if cond else b` | Ternary (`else` optional in JSX attributes/children -> empty) |
| 18 | `x => body`, `(a, b: T) => body`, `((a, b)) => body` | Lambdas (spaces around `=>` required; supports tuple destructuring) |
| 15 | `all x in xs: p`, `any x in xs: p`, `all x[: T], y[: U]: p`, `any ...` | Quantifiers: bounded `in` works in both `Prop` and `Bool`; unbounded is `Prop`-only |
| 10 | `let p [: T] = v; body` | Local let expression |
| 10 | `if c: a [elif c2: b] [else: d]` | Conditional expression (`else` optional in JSX or `Prop` implication) |
| 10 | `if let pat = e: a [elif let ...] [else: b]` | Pattern conditional expression |
| 10 | `for pat in xs: body` | Maps over `Array`/`List`/`range(...)`; flattens fragments in JSX |
| 10 | `match e1, e2: case p1 \| p2: body` | Match expression |

**Built-in expression shortcuts lowered by `Qed/Lang.lean`:**
- `range(stop)`, `range(start, stop)`, `range(start, stop, step)` -> `List Nat`
- Verified ordering/extrema (works on `Array` and `List`, method or function style):
  - `xs.min()` / `xs.min(x => key)` / `xs.min((a, b) => le)` -> `Option α`
  - `xs.max(...)`, `xs.sort(...)`, `xs.sortDesc(...)`
  - `xs.isSorted(...)`, `xs.isSortedDesc(...)`, `x.isMinOf(xs, ...)`, `x.isMaxOf(xs, ...)`
  - Use `Desc(k)` inside tuple keys for mixed directions: `xs.sort(r => (Desc(r.score), r.name))`
- `filter(xs, x => pred)`, `map(xs, x => f(x))`
- `Bytes.ctEq(a, b)`, `Str.ctEq(a, b)` (constant-time equality)
- `Db.sqlIdent?(s)` / `SqlIdent.ofString?(s)` -> `SqlIdent?`

### 2.3 Patterns (`qedPat`)
- `_`, number/string/char literals, `(p1, p2)`, `[p1, p2]`, `h :: t`, `.ctor`, `.ctor(p1, p2)`, `Ctor(p1, p2)`, `var`.
- Multiple alternatives: `case .a | .b: ...`. Multiple scrutinees: `match x, y: case 0, _: ...`.

### 2.4 Statements (`qedStmt`) & Suites (`qedSuite`)
A suite is either `stmt1; stmt2` on the same line after `:` or an indented block of equal-column statements.
- `pass`, `break`, `continue` (`break`/`continue` only inside `for`)
- `return [expr]`
- `let pat [: T] = expr` (immutable; `pat` may be `x` or `(a, b)`)
- `let pat = expr else: suite` (or inline `let pat = expr else return ...`)
- `let mut x [: T] = expr` (mutable local; cannot be shadowed or re-declared in same scope)
- `lhs op= rhs` where `op=` is `=`, `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=` and `lhs` is `x`, `x.f`, `x.f.g`, `x[i]`, or `x[i].f`
- `if cond: suite [elif cond2: suite]* [else: suite]`
- `if let pat = expr: suite [elif let ...]* [else: suite]`
- `match e1, ...: case p1 | p2: suite ...`
- `for pat in iter: [invariant pred [prove: tactics]]* suite`
- Bare statement calls: `arr.push(x)`, `dict.remove(k)`, `ev.emit(...)`, `ch.send(...)`, `Cmd...`, `q.refetch()`, `q.invalidate()`, `q.update(f)`, `q.set(v)`, `invalidate(q1, q2)`, `setCookie(...)`, `clearCookie(...)`, `send(...)`, `await ...`.
- Server-only block statements: `atomic: suite`, `<db>.transaction [as tx]: suite`.
- Client-only `await` modifiers: `predict expr` / `predict: suite`, `on_confirm: suite`, `rollback[(actual)]: suite`, `catch: case ...:`.
- Server-only `await` modifier: `let x = await call(...) catch err: suite`.

---

## 3. Data Modeling & Pure Functions

### 3.1 `const`
```lean
const DEFAULT_LIMIT : Nat = 50
private const TAGS : String[] = ["a", "b"]
```
Type annotation is optional.

### 3.2 `field` (Refined Scalar Types)
```lean
field [private] Name[(ctx: T, ...)] : BaseType where v => pred1, pred2
  example okName: val
  rejects badName: val
```
Generates `Name.Valid`, `abbrev Name := Qed.Field Name.Valid`, `Name.make`, `Name.parse?`, `Name.parse`, `Name.satisfiable`, `Name.instNonempty`, plus `Name.<ex>` and `Name.rejects_<rej>`. Access raw value via `.val`; in Qed expressions, `Field` values auto-coerce/unwrap in many positions and construct via `Name.make(v)` or directly in `schema` constructors.

Example:
```lean
field Slug : String where s => 1 <= s.length <= 32, not s.contains(' ')
  example valid: "my-app"
  rejects empty: ""
field BoundedStr(maxLen: Nat) : String where s => 1 <= s.length <= maxLen
```

### 3.3 `enum`
```lean
enum [private] Name:
  VariantA [= "wire-a"]
  VariantB(field1: T1, field2: T2) [= "wire-b"]
```
- **Unit enums** (no payloads): generate `DecidableEq`, `BEq`, `LawfulBEq`, `Repr`, `Inhabited`, `ToString`, `StringEnum`, `RouteParam`, `LawfulKey`, `LawfulJson`, `LawfulProto`, and `ToSql`/`FromSql` (as `TEXT` with SQL `IN (...)` CHECK constraint in `database`).
- **Payload enums**: tagged-union JSON (field `"t"` or `"_qed_tag"`) and Protobuf (field 1 tag, fields 2+ payload).

### 3.4 `schema` (Validated Structs, Codecs & Forms)
```lean
schema [private] Name[(ctx: T, ...)]:
  fieldName : FieldSpec [= defaultExpr] [where pred1, pred2]
  invariant invName: pred1, pred2
  example exName: f1 = v1, f2 = v2
  rejects rejName: f1 = v1, f2 = v2
```
Where `FieldSpec` is a `qedType`, `jsonOnly(T)`, `json(T)`, or a form codec call:
- Auto-inferred form widgets by type: `String` -> `text`, `Nat` -> `nat`, `Int` -> `int`, `Bool` -> `checkbox`, `Date` -> `date`.
- Explicit widget codecs:
  - `textarea` (for `String`)
  - `select([("val", "Label"), ...])` (for `String` or unit `enum`)
  - `radios("groupName", [("val", "Label"), ...])`
  - `jsonOnly(T)` / `json(T)` (for non-form wire fields like arrays, structs, `Json`)
- **Generated API:**
  - `Name`: validated struct (fields with `where` store `Qed.Field`; cross-field `invariant`s store proof field `_inv`)
  - `Name(...)`: named-argument constructor that proves `where` / `invariant` rules at compile time
  - `Name.Draft`, `Name.Draft.empty`: editable UI form state
  - `Name.parse(draft)` -> `Name?` (re-checks every `where` and `invariant`)
  - `Name.canSubmit(draft)` -> `Bool`
  - `<Name.Form [bind={draftField}] [reset[=cond]] [ctxArg={...}] onSubmit={.submit}/>`
  - `BEq`, `LawfulBEq`, `DecidableEq`, `Repr`, `ToJson`/`FromJson`/`LawfulJson`, `ToProto`/`FromProto`/`LawfulProto`.
- Every `schema` is checked for satisfiability at compile time, and defaults must satisfy `where`.

### 3.5 `mapping` (Verified Bidirectional Codec)
```lean
mapping [private] Name[(ctx: T)]:
  from [x :] SrcType [where pred1, pred2]
  to [y :] DstType [where pred1, pred2]
  using [lemma1, lemma2]
  encode(x):
    return ...
  decode(y):
    let bytes = Proto.decodeHex(y)?
    if bad: return fail("invalid")
    return Proto.decode(bytes)?
  prove:
    case encode_ok: ...
    case roundtrip: ...
```
Proves `encode` produces valid `to` values and `decode (encode x) == .ok x`. Inside `decode`, `?` unwraps `Option`/`Except` and `fail("msg")` returns `.error "msg"`.

### 3.6 `router` (Verified Bijective URL Routing)
```lean
router [private] Name:
  * home = "/"
  post(id: Nat, slug: String) = "/posts/:id/:slug"
  settings = "/settings"
```
- Leading `*` marks the 0-arg fallback route (used as `Inhabited.default` and fallback on unknown paths).
- Path parameters `:param` match constructor parameters (must implement `RouteParam`: `String`, `Nat`, `Int`, `Bool`, unit `enum`).
- Rejects overlapping route shapes at compile time; proves `fromPath (toPath r) = some r`.
- Generates `Name.toPath`, `Name.toUrl`, `Name.fromPath`, `Name.round_trip`, JSON/Proto codecs, and `ToHref` so route values work directly in `<a href={Name.post(1, "hi")}>` and `Cmd.navigate(...)`.

### 3.7 `fn` (Verified Pure Functions & Methods)
```lean
fn [private] [Type.]name(p1: T1 [= def1], p2: T2) -> RetType:
  requires p1_guard, p2_guard
  ensures result >= 0 [prove: tactics]
  blindTo secretParam, obj.{field1, field2} [prove: tactics]
  if cond:
    ensures ...
    blindTo ...
  example exName[(x: T)] [where guard]: pred [prove: tactics]
  -- body statements (supports `let mut`, `for` + `invariant`, `break`, `continue`, `return`)
```
- **Method syntax:** `fn OrderRole.rank(self: OrderRole) -> Nat:` enables `role.rank()`.
- **Multiline signatures:** Parameters may span multiple lines.
- **Contracts:**
  - `requires`: generates proof obligations at call sites or hypotheses in `ensures`/`blindTo`.
  - `ensures`: binds `result`. Supports relational self-calls and injectivity proofs (`ensures all a2, b2: result == f(a2, b2) -> a == a2 and b == b2`) and one-armed `if` / `if let` (`ensures if let some(v) = result: ...`).
  - `blindTo target`: proves non-interference (changing `target` cannot change return value). Targets: `param`, `param.field`, `param.{f1, f2}`.
  - `example`: ground tests checked by kernel reduction, or universally quantified lemmas when parameterized.
- **Loop invariants:**
  ```lean
  for x in xs:
    invariant acc >= 0
      prove: omega
    acc += x
  ```

---

## 4. Frontend Components & JSX (`component`)

### 4.1 Clause Grammar & Ordering
All state/behavior/style/head clauses appear **before** `view:`. `invariant` and `example` clauses may appear before or after `view:`.
```lean
component Name:
  session user [: UserType]                     -- default type: String? (or Auth.User? via fullstack/session)
  state      x [: T] [= init]                   -- persistent/serialized state
  ephemeral  y [: T] [= init]                   -- reset on SSR rehydration, not serialized
  prop       p : T [= default]                  -- parent-supplied prop (`prop slot : Html` = named slot)
  bind       b : T                              -- two-way bound prop (`bind:b={parentField}`)
  collection rows : ChildComp                   -- array of child component models owned by parent
  key        idField                            -- key field for collection children (disallows `event`/`bind`)
  event      evName[(a: T, b: U)]               -- child-to-parent callback (`onEvName={...}` or `evName={...}`)
  start      CmdExpr                            -- initial Cmd run on mount
  route [field] : RouteType = init [:           -- URL-synced route field (default name: `route`)
    case .post(id): ...                         -- optional on-route-change action statements
  ]
  port outName : ArgType                        -- outbound JS port (`outName.send(val)` in actions)
  port inName(arg: ArgType): suite              -- inbound JS port handler
  query q [: T] = Srv.method(args...) [if cond | if let pat = e[, guards]]
  subscribe s = Srv.chan(args...) [if cond | if let pat = e[, guards]]:
    reconnect Reconnect.backoff(500, 30000, none)
    on_join[(snap)]: suite
    on_message(ev): suite
    on_status(st): suite
  style localStyle [extends Base1, Base2]:
    ...
  stylesheet "/custom.css"
  head:
    title "App"                                 -- or `case .home:` switching on `route`
    description "..."
    canonical url("https://...")
    status 200
    meta "og:title", "App"
    redirect MyRoute.home, status = 301
  fn pureHelper(x: T) -> R: suite               -- pure helper (auto-captures referenced state/props)
  fn mutHelper(x: T): suite                     -- mutating/async action helper (no `-> R`)
  action actName[(p: T, ...)]: suite
  invariant invName: pred1, pred2 [holds_in view [assuming p]] [using [l1]] [prove: ...]
  invariant rowInv: pred for_each rows [holds_in view] [using lem] [prove: ...]
  example exName[(p: T)] [with props {...}] [from {...}] [where ...]: step1, step2 -> goal [emits e] [prove: ...]
  view:
    <main>...</main>
```

### 4.2 JSX Rules & Compile-Time HTML5 Verification
- **Lowercase tags (`<div>`, `<button>`, etc.):** HTML5 elements verified against `Html.valid` at compile time:
  - **Forbidden tags:** `<script>`, `<base>`, `<object>`, `<embed>`, `<applet>`.
  - **Void tags must be self-closing (no children):** `area`, `br`, `col`, `hr`, `img`, `input`, `link`, `meta`, `source`, `track`, `wbr`.
  - **Strict nesting enforced:**
    - `<ul>`/`<ol>` allow only `<li>`
    - `<dl>` allows only `<dt>`/`<dd>`
    - `<table>` allows only `<caption>`/`<colgroup>`/`<thead>`/`<tbody>`/`<tfoot>` (not direct `<tr>`! Always wrap rows in `<tbody>`)
    - `<thead>`/`<tbody>`/`<tfoot>` allow only `<tr>`; `<tr>` allows only `<td>`/`<th>`
    - `<select>` allows only `<option>`/`<optgroup>`
    - `<p>` and `<h1>`..`<h6>` cannot contain block elements (`<div>`, `<p>`, `<ul>`, `<table>`, `<form>`, etc.)
    - Interactive tags (`<a>`, `<button>`, `<input>`, `<select>`, `<textarea>`, `<details>`, `<summary>`) cannot nest inside `<a>`/`<button>`/`<details>`/`<summary>`, nor `<form>` inside `<form>`
  - **Forbidden attributes:** No raw `on*` string attributes or `srcdoc`.
  - **Typed URLs:** `href`, `src`, `action`, `formaction`, `poster`, `cite`, `data` reject plain strings. Pass a `Router` value (`href={AppRoute.home}`), `url("/path")`, `url("https://...")`, `Url`, or `Auth.loginUrl(...)`.
- **Fragments:** `<>...</>` returns `List (Html Msg)` (multiple sibling nodes). Note: in `{if cond: a else: b}`, both branches must have the same type (either both single elements or both fragments `<>...</>`).
- **Children & interpolation:**
  - `{expr}` renders `String`, `Nat`, `Int`, `Float`, `Html`, `List (Html)`, `Array (Html)`, `Option (Html)`.
  - `{child if cond}` or `{a if cond else b}` for conditional rendering.
  - `{for item in items: <li key={item.id}>{item.name}</li>}` for lists (always put `key={...}` on dynamic list rows for keyed reconciliation).
  - `{children}` inside a component's `view:` implicitly enables passing JSX children `<Card><p>Hi</p></Card>`.
- **Attributes:**
  - Standard & helper attrs: `class`, `type`, `value`, `placeholder`, `name`, `href`, `src`, `action`, `alt`, `title`, `style`, `key`, `id`, `aria-label`, `data-*`, plus boolean flags `disabled`, `required`, `checked`, `readOnly` (bare `disabled` means `disabled={true}`).
  - **Roles:** `role="name"` sets `data-role="name"` for Qed view/style invariants (`roleHas`, `exactlyOne`, etc.). To set a WAI-ARIA `role="..."` attribute (verified by `validAriaRoles` / `a11yValid`), write `ariaRole="dialog"`.
  - Style splice: `{myStyle}` or `{activeStyle if active else idleStyle}` or `{btnBase} {btnActive if active}`.
  - Dynamic inline CSS: `{inlineStyle([width(px(w)), opacity(0.5)])}` or `{styleVars([AppTheme.primary.set(hex("#2563eb"))])}`.
- **Events & Two-Way Binding:**
  - Built-in event attrs: `onClick`, `onDoubleClick`, `onMouseDown`, `onMouseUp`, `onFocus`, `onBlur`, `onSubmit` (unit / action), `onInput`, `onChange`, `onKeydown`, `onKeyup` (receive `String`), `onCheck` (receives `Bool`). Note lowercase `d`/`u` in `onKeydown`/`onKeyup`.
  - Action dispatch: `onClick={.increment}`, `onClick={.delete(item.id)}`, `onInput={.setDraft}`, `onCheck={.setDone}`, `onKeydown={.handleKey}`, `onSubmit={.save}`.
  - Inline mutations (desugared into synthetic actions automatically):
    - `onClick={count += 1; draft = ""}`
    - `onInput={draft = _}` (or shorthand `bind={draft}` on `<input>`/`<textarea>`/`<select>`; `bind={flag}` on `<input type="checkbox"/>` uses `checked`/`onCheck`)
    - `onClick={q.refetch()}`, `onClick={invalidate(q1, q2)}`
    - `onClick={ev.emit(payload)}` (emits a component `event`)
  - Parent-to-child two-way bind: `<Child bind:value={parentField}/>`.
- **Built-in JSX Elements:**
  - `<SchemaName.Form [bind={draftField}] [reset[=cond]] [ctxProp={...}] onSubmit={.handleValid}/>`: auto-generated form with validation & disabled submit until `SchemaName.canSubmit` holds.
  - `<Await of={resOrQuery} as={v} [err={e}] [loading={...}] [failed={...}] [idle={...}]>{...}</Await>`: exhaustive rendering of `Resource α` or `Cached α` (queries).

### 4.3 Component Composition Modes
1. **Pure view component** (only `prop`, `fn`, `style`, `view`): renders inline with zero overhead.
2. **Stateless child with `event` / `bind`**: `<SearchBar bind:text={query} onClear={query = ""}/>`.
3. **Stateful child (`LocalDef`, isolated browser cell)**: any stateful component without `collection`; pass `key={k}` (and optional `initial={...}`) when mounted in a parent: `<Accordion key="faq-1" title="FAQ"/>`.
4. **Parent-owned `collection` (for proving cross-row invariants):**
   - Child declares `key id` (no `event` or `bind`).
   - Parent declares `collection items : ChildComp` and renders `<ChildComp state={row}/>` inside `for row in items:` (auto-wires `onMsg` and `key`).
   - Parent can prove `invariant allValid: childPred for_each items`.

### 4.4 Reactive `query`, `subscribe`, `await`, `catch:`, and Optimistic `predict`

#### Reactive `query`
```lean
query books = BooksApi.list(filter) if user.isSome
query details = BooksApi.get(id) if let some(id) = selectedId, user.isSome
```
- Target RPC **must** be read-only (no server state mutation, no DB write, no cookies, no `emit`).
- `q` has type `Cached T` (`q.state : Resource T`, `q.data : T?`, `q.isLoading`, `q.isRefreshing`, `q.error : String?`, `q.all(v => pred)`).
- Automatically tracks dependencies, cancels stale responses, and preloads during SSR.
- Actions & inline handlers can call: `q.refetch()`, `q.invalidate()`, `q.update(v => ...)`, `q.set(v)`, `invalidate(q1, q2)`.

#### WebSocket `subscribe`
```lean
subscribe room = ChatSrv.messages(roomId) if user.isSome:
  reconnect Reconnect.backoff(500, 30000, none)
  on_join(snapshot): msgs = snapshot
  on_message(ev): msgs.push(ev)
  on_status(st): connStatus = st
```
- Send to server channel from actions: `room.send(payload)` (must satisfy `on_send` `requires`).
- `st : SocketStatus` has constructors `.disconnected`, `.connecting`, `.connected`, `.reconnecting(attempt)`, `.failed(err)`.

#### Imperative `await` in Client `action` / `fn`
1. **Direct into `Resource` state field:**
   ```lean
   state profile : Resource Profile
   action load(id: Nat):
     profile = await Api.getProfile(id)
   ```
2. **Sequential `let` with exhaustive `catch:`:**
   ```lean
   action buy(qty: Nat):
     if not (user.isSome and 1 <= qty <= 10): return
     let remaining = await Store.placeOrder(qty) catch:
       case .outOfStock: status = "Sold out"           -- domain error tag from `fail(.outOfStock)`
       case .badQty(msg): status = msg                 -- optional payload message
       case .none: status = "Not found"                -- only when RPC returns `T?!`
       case .failed(err): status = err                 -- transport/5xx/untyped error
     stock = remaining
   ```
   - Client call sites **must prove** the server RPC's `requires` (including `user.isSome` when server requires `ctx.userId != none` or `auth`).
   - All `fail(.tag)` variants from the RPC must be handled (or covered by `case _:`).
   - Server `ensures` postconditions become known facts about `remaining` after `await`!

3. **Verified Optimistic UI (`predict` / `on_confirm:` / `rollback:`):**
   ```lean
   action buy(qty: Nat):
     if not (user.isSome and 1 <= qty <= 10 and qty <= remaining): return
     let rem = await Store.placeOrder(qty) predict remaining - qty
       on_confirm: confirmed += 1
       rollback(actual): status = f"Server returned {actual}"
       catch:
         case .outOfStock: status = "Out of stock"
         case .failed(err): status = err
     remaining = rem                                   -- runs speculatively AND on confirm
     status = f"Left: {rem}"
   ```
   - `predict expr` (or multi-line `predict:` block with conditional `return expr`; falling off without `return` skips speculation and waits normally).
   - **Compile-time proofs:** `predict` result must satisfy the server RPC's `ensures` postcondition; speculative continuation, `on_confirm:`, `rollback:`, and `catch:` branches must all preserve every component `invariant`.
   - **Restrictions:** `predict:` cannot mutate state or perform side effects. Speculative continuation after `let x = await ... predict ...` cannot perform side effects, emit events, or nest another `await` (put side effects in `on_confirm:`).

### 4.5 Client `Cmd`, `Resource`, `Cached` Quick Reference
- **`Cmd`:** `Cmd.none`, `Cmd.batch([...])`, `Cmd.navigate(target)` / `Cmd.pushUrl(target)`, `Cmd.replaceUrl(target)`, `Cmd.openExternal(url)`, `Cmd.back`, `Cmd.forward`, `Cmd.storageSet(k, v)`, `Cmd.storageRemove(k)`, `Cmd.storageClear`, `Cmd.storageGet(k, v => .got(v))`, `Cmd.copy(text)`, `Cmd.paste(t => .pasted(t))`, `Cmd.focus(id)`, `Cmd.blur(id)`, `Cmd.select(id)`, `Cmd.scrollIntoView(id)`, `Cmd.after(ms, .tick)`, `Cmd.afterKeyed(k, ms, .tick)`, `Cmd.cancel(k)`, `Cmd.setTitle(t)`, `Cmd.randomInt(lo, hi, n => .got(n))`, `Cmd.download(file, mime, content)`, `Cmd.pickFile(accept, r => .picked(r))`, `Cmd.pickFileBytes(accept, maxBytes, r => .picked(r))`.
- **`Resource α`:** `.idle`, `.loading`, `.ok(v)`, `.failed(err)`. Methods: `.isIdle`, `.isLoading`, `.isOk`, `.isFailed`, `.toOption`, `.error?`, `.map(f)`, `.all(p)`, `r ?? fallback`.
- **`Cached α`:** fields `state : Resource α`, `data : α?`, `refreshing : Bool`. Methods: `.isLoading`, `.isRefreshing`, `.error`, `.all(p)`, `c ?? fallback`.

---

## 5. Verified Styling (`style`)

All styling in Qed uses a single `style` construct. A `style` block can define any combination of typed design tokens, `dark:` overrides, `:where(...)` element resets, nested `@keyframes`, scoped CSS declarations/selectors, and compile-time `invariant` checks.

### 5.1 Tokens, Dark Mode, Resets, `@keyframes` & Root Styles
```lean
style AppTheme:
  color bg       = #ffffff
  color surface  = #f8fafc
  color text     = #0f172a
  color primary  = #2563eb
  len   radius   = 8px
  num   weight   = 600
  font  sans     = system-ui, sans-serif
  time  fast     = 150ms
  dark:
    color bg      = #0f172a
    color surface = #1e293b
    color text    = #f8fafc
  reset body:
    margin: 0
    font-family: AppTheme.sans
    background-color: bg
    color: text
  @keyframes fadeIn:
    from:
      opacity: 0
    to:
      opacity: 1
  -- Optional scoped rules let you apply `<main {AppTheme}>` directly:
  background-color: bg
  color: text
  padding: 24px
  invariant textReadable: contrast(text, bg) >= 4.5
  invariant contrast >= 4.5
```
- **Token kinds:** `color`, `len`, `num`, `font`, `time`. Each declares a typed CSS custom property `AppTheme.<tok> : TypedToken <Kind>` (also usable by bare name `<tok>` inside `AppTheme` itself).
- **Pure token style vs hybrid root style:** If a `style` has no scoped CSS declarations, it emits only global rules (`:root`, `@media (prefers-color-scheme: dark)` + `[data-theme="dark"]`, `:where(...)`, `@keyframes`). If it also has scoped declarations, it bakes a scoped class (`qed-AppTheme-<hash>`) and bundles its global rules ahead of scoped rules.
- **Auto-discovery:** Applying `{AppTheme}` to an element or referencing any `AppTheme.<tok>` automatically bundles `AppTheme` into `app.styles`.

### 5.2 Scoped Styles, `extends` & Style Invariants
```lean
style btnBase:
  invariant strict_tokens
  display: inline-flex
  align-items: center
  padding: AppTheme.radius
  border-radius: AppTheme.radius
  background-color: AppTheme.primary
  color: AppTheme.bg
  cursor: pointer
  animation: fadeIn 200ms ease-out
  &:hover:
    opacity: 0.9
  @media (max-width: 640px):
    width: 100%

style btnDanger extends btnBase:
  background-color: #dc2626
  color: #ffffff
  invariant contrast >= 4.5

style mutedLabel:
  color: AppTheme.text
  invariant readable: contrast >= 4.5 on AppTheme.bg
```
- **Validated at compile time:** unknown CSS properties (with did-you-mean suggestions), invalid enum values (`display`, `position`, `flex-direction`, `justify-content`, `align-items`, `cursor`, `overflow`, `text-align`, `white-space`, `object-fit`, `box-sizing`, `pointer-events`, `user-select`, `visibility`, `font-style`, `text-overflow`, `text-transform`, `word-break`, `border-style`), bad hex colors, bad units (valid length units: `px rem em % vh vw dvh svh lvh dvw svw lvw fr ch ex vmin vmax pt cm mm in cqw cqh cqi cqb`; valid time units: `ms s`), duplicate properties in the same block, and token-kind mismatches.
- **`extends b1, b2`:** deterministic property-level merge (later overrides earlier).
- **Uniform `invariant` clauses inside `style`:**
  - `invariant [name:] strict_tokens`: forbids raw color and non-zero length literals in favor of typed tokens.
  - `invariant [name:] contrast >= R [on #hex | Tok]`: proves WCAG 2.1 contrast across every `color` / `background-color` pair in the style (including `&:hover:`, `@media`, and light + dark modes).
  - `invariant [name:] contrast(fg, bg) >= R`: proves WCAG 2.1 contrast between any two color tokens or literals in both light and dark modes (e.g., `4.5` for AA normal text, `7.0` for AAA, `3.0` for large text/UI).
- **Auto-bundled `@keyframes`:** Referencing `fadeIn` (or `AppTheme.fadeIn`) in `animation:` / `animation-name:` automatically bundles its `@keyframes` rule into extracted CSS.
- **Stylesheet-level checks:** `AppTheme.coversAll(MyApp.app.styles)`, `AppTheme.missingTokens([...])`, `AppTheme.darkComplete`, `AppTheme.checkContrast(MyApp.app.styles)`.

---

## 6. Invariants, View Predicates & Proofs

### 6.1 Component & Top-Level Invariants
- **State invariant:** `invariant bounded: 0 <= count <= 100` (proved on `init` and across every `action`, `route`, `port`, `subscribe`, `query`, and dehydration/rehydration).
- **Collection lift:** `invariant allOk: itemValid for_each items [using lemma]` (lifts a child component invariant across a `collection`).
- **View / styling / a11y invariant:**
  ```lean
  invariant accessible: a11yValid holds_in view
  invariant modeExclusive: exactlyOne("edit", "save", onStyle, offStyle)
  invariant navTabs: exactlyOneOf(["t1", "t2", "t3"], tabOn, tabOff)
  ```
  Predicates referencing view helpers automatically bind to `view`; `holds_in view [assuming extraPred]` makes it explicit.
- **Top-level view invariant:**
  ```lean
  invariant navOk: exactlyOneOf(["a", "b"], navOn, navOff) holds_in navView [assuming (s => s.ready)]
  ```
- **Manual proof escape hatch (`prove:`):**
  ```lean
  invariant uniqueIds: all i, j: i < j < rows.size -> rows[i].id != rows[j].id
    using [myHelperLemma]
    prove:
      case init: simp [init]
      case add: ...
      case remove: ...
  ```
  Supports either a single tactic block or per-action `case act1, act2:` blocks (action names match `action` names plus `init`).

### 6.2 Built-In View, Styling & Accessibility Predicates
- **Role / Tag / Style predicates** (use `role="name"` on JSX elements, which sets `data-role="name"`):
  - `hasRole(r)`, `hasTag(tag)`
  - `roleHas(r, s)`, `roleHasOnly(r, chosen, excluded)`, `roleHasOneOf(r, [s1, s2])`, `roleHasAll(r, [s1, s2])`, `roleLacks(r, s)`
  - `tagHas(tag, s)`, `tagHasOneOf(tag, [s1, s2])`, `tagLacks(tag, s)`
  - `noConflictingStyles([s1, s2])`, `both(p, q)`, `either(p, q)`
  - `exactlyOne(roleA, roleB, on, off)`, `exactlyOneOf([r1, r2, ...], on, off)`, `allRolesOff([r1, r2], on, off)`
- **Accessibility predicates (`Qed/Html.lean`):**
  - `a11yValid` (conjunction of all 7 below)
  - `imgsHaveAlt`, `buttonsAccessible`, `validAriaRoles`, `labelsAssociated`, `noDuplicateIds`, `headingsOrdered`, `htmlHasLang`
  - Tip: Give `<button>`/`<a>` with dynamic text a non-blank `aria-label="..."` so `buttonsAccessible` proves automatically; for views wrapping `<Schema.Form>` or `<Await>`, place `a11yValid` on pure/leaf components or supply a `prove:` block.

### 6.3 Component `example` Reachability Traces
```lean
component Counter:
  state count = 0
  action inc: count += 1
  action reset: count = 0
  example canReachTwo: inc, inc -> count == 2
  example withAsync(q: Nat) from { count = 1 } where 1 <= q <= 5:
    buy(q), on Store.placeOrder => ok(9) -> count == 9
  view: <span>{count}</span>
```
Reply stubs for async steps: `on Srv.fn => ok(val)`, `on Srv.fn => error(.tag[, "msg"])`, `on Srv.fn => error("msg")`. Optional `with props { p = v }`, `from { f = v }`, `where cond`, `emits .ev(v)`.

---

## 7. External APIs, Auth, Databases, Servers, Fullstack & Deploy

### 7.1 `external` (Verified Outbound HTTP & WebSocket Clients)
```lean
external StripeApi:
  base "https://api.stripe.com"                         -- or "https://{region}.api.example.com" where region in ["us", "eu"] | where region : RegionEnum
  ssrf_guard true                                       -- default true; blocks private/loopback/metadata IPs
  auth bearer(secret("STRIPE_KEY"))                     -- or: header("X-Api-Key", secret("..."))
                                                        -- or: gcpServiceAccount(secret("SA_JSON")[, "scope"])
                                                        -- or: gcpMetadata[("audience")]
  get  "/v1/customers/:id" getCustomer(id: String) -> Customer
  post "/v1/charges"       charge(header("Idempotency-Key") key: String, query("expand") expand: String?, body: ChargeReq) -> ChargeResp ok [200, 201]
  put  "/v1/files/{path*}" upload(path: String, body: Bytes) -> Unit
  ws   "/v1/stream/:room"  live(room: String) -> StreamEv:
    requires room.length >= 1
    reconnect Reconnect.backoff(500, 30000, none)
    send(msg: OutMsg):
      requires msg.text.length >= 1
  invariant httpsOnly: all o in origins: o.startsWith("https://")
```
- **Path placeholders:** `:param` or `{param}` (single segment, URL-encoded & proven origin-preserving), `{rest*}` (multi-segment). Query params in path `"?k=:v"` or via `query[("wireKey")] p: T`.
- **Body codecs:** Default is JSON; wrap parameter or return type in `Proto(T)` (Protobuf), `Form(T)` (application/x-www-form-urlencoded, request body only), `String`, `Bytes`, or `Unit`.
- **WS channels on `external`:** Client-usable via `subscribe`, so an `external` with `ws` **cannot** attach server `auth` secrets.
- **Multi-origin `base`:** Up to 256 origins; HTTP only.

### 7.2 `auth` (Managed or OIDC Authentication)
```lean
-- Option A: Managed auth (auto dev IdP, preview IdP, prod managed OIDC)
auth AppAuth:
  managed [google, github, email]
  session ttl = 7200
  claims:
    email : String = ""
    role  : String = "member"
    orgId : String?
  invariant shortSession: session_ttl <= 86400
  invariant hasGoogle: "google" in providers

-- Option B: Explicit OIDC (cannot mix with `managed`)
auth CustomAuth:
  issuer       env("OIDC_ISSUER") ?? "http://127.0.0.1:8001"
  audience     env("OIDC_AUDIENCE") ?? "my-app"
  clientId     env("OIDC_CLIENT_ID") ?? "my-app"
  clientSecret secret("OIDC_CLIENT_SECRET")             -- optional for public PKCE clients
  providers    [google, github]
  session ttl  = 3600
  claims:
    email : String = ""
```
- `id : String` and `emailVerified : Bool` are automatically included on `AppAuth.User`.
- Allowed claim types: `String`, `Bool`, `Nat`, `Int`, `String?` (with optional defaults).
- **Generated API:** `AppAuth.User` (with `LawfulJson`/`LawfulProto`), `AppAuth.fromClaims`, `AppAuth.fromCtx(ctx) -> AppAuth.User?`, `AppAuth.loginUrl(returnTo)` (accepts `String` or `Router` route; rejects open redirects), `AppAuth.logoutUrl(returnTo)`, `AppAuth.config`, `AppAuth.secrets`.
- **Meta invariant fields:** `session_ttl`, `providers`, `is_managed`.

### 7.3 `database` (Verified PostgreSQL Schema, RLS Policies & Constraints)
```lean
database AppDb:
  -- Endpoint forms (pick one style):
  managed postgres                                      -- or `managed postgres:` with `preview ephemeral`, `dev local "name"`, `staging ...`
  -- OR: postgres secret("DATABASE_URL") / url secret("DATABASE_URL") / local ["name"]
  -- Optional per-env overrides: `dev local "app_dev"`, `preview postgres secret("PREVIEW_DB_URL")`, `staging ...`, `prod ...`

  fn isMember(orgId: Nat) -> Bool:
    return any m in memberships: m.orgId == orgId and some(m.userId) == ctx.userId

  backfill notes set { status = "draft" } where r => r.status == ""

  table memberships:
    orgId  : Nat    immutable
    userId : String immutable where 1 <= userId.length <= 64
    primary_key (orgId, userId)
    policy read requires some(row.userId) == ctx.userId   -- Layer-0 leaf table (no cross-table refs)

  table notes:
    id      : Nat    primary_key
    orgId   : Nat    immutable
    ownerId : String immutable where 1 <= ownerId.length <= 64
    title   : String           where 1 <= title.length <= 200
    body    : String           where 1 <= body.length <= 10000
    secret  : encrypted(String, key = secret("NOTES_KEY"), prevKeys = [secret("NOTES_KEY_OLD")])
    status  : String
    tags    : String[]
    emb     : Vector(1536)?
    version : Nat
    authorId : Nat?  references users(id) on_delete set_null

    unique (orgId, title) where status != "archived"
    index (orgId, version)
    index (tags) gin
    index (title) trgm
    index (title, body) search(english)
    index (emb) hnsw(cosine)                            -- or `ivfflat(l2)` / `hnsw(ip)`

    policy read requires isMember(row.orgId)
    policy read(id, title) by id requires ctx.isAuthenticated
    policy count requires ctx.isAuthenticated
    policy read_meta requires isMember(row.orgId)       -- non-encrypted projection `notes.Meta`
    policy insert, delete requires some(row.ownerId) == ctx.userId
    policy update requires some(old(row.ownerId)) == ctx.userId and row.ownerId == old(row.ownerId)

    invariant versionUp: row.version >= old(row.version)
    invariant statusFlow: transition row.status: "draft" -> "published" -> "archived"

    example draftNote: id = 1, orgId = 10, ownerId = "u1", title = "Hi", body = "Body", secret = "s", status = "draft", tags = [], version = 0
    rejects badTitle from draftNote: title = ""
    example transition publish: draftNote -> status = "published", version = 1
    rejects transition rewind: { draftNote with status = "archived" } -> status = "draft"
    example read memberCanRead: user = "u1", row = draftNote, snap memberships = [{ orgId = 10, userId = "u1" }]
    rejects read outsiderBlocked: user = "u2", row = draftNote, snap memberships = [{ orgId = 10, userId = "u1" }]

  invariant allTablesHaveRead: all t in tables: t.hasReadPolicy
```

**Critical `database` Semantics:**
- **Default-DENY policies:** Any omitted `policy` (`read`, `insert`, `update`, `delete`) compiles to `False` (and `USING (FALSE)` in Postgres RLS). For unrestricted tables, explicitly write `policy read, write requires true`. (`write` is shorthand for `insert, update, delete`.)
- **SQL type mapping:** `Nat`/`Int` -> `BIGINT` (`Nat` adds `>= 0` CHECK), `Bool` -> `BOOLEAN`, `Float` -> `DOUBLE PRECISION`, `Bytes` -> `BYTEA`, `Timestamp` -> `TIMESTAMPTZ`, `Uuid` -> `UUID`, `Json` -> `JSONB`, `Vector(N)` -> `VECTOR(N)` (auto-enables `vector` extension), `T[]` -> SQL array, `String`/`Date`/unit `enum` -> `TEXT` (enums add `IN (...)` CHECK).
- **Index methods:** `btree` (default), `gin`, `trgm` (enables `pg_trgm`, `String` col), `search[(lang)]` (`String` cols, default `english`), `hnsw[(cosine|l2|ip)]`, `ivfflat[(cosine|l2|ip)]` (single `Vector(N)` col). Cannot index encrypted columns.
- **Foreign keys:** `references tbl(col) [on_delete cascade | set_null | restrict]`.
- **Encrypted columns:** `encrypted(String | Bytes, key = secret("..."), prevKeys = [...])[?]`. Uses AES-256-GCM with random nonces, so encrypted columns cannot be used in `.where`, `.orderBy`, `.groupBy`, `.distinct`, indexes, or `+=`/`-=`/`*=`. Use `.selectMeta()`/`.findOneMeta()` (returns `Db.tbl.Meta` with only unencrypted columns) or `.columns(...)` to query without decrypting.
- **PostgreSQL RLS DAG check:** Cross-table `any a in tbl:` compiles to SQL `EXISTS` under `FORCE ROW LEVEL SECURITY`. Cycles in RLS read graphs and queries to tables lacking `policy read` are rejected at compile time. Keep membership/role tables as Layer-0 leaves.
- **Policy context helpers:** `ctx.userId`, `ctx.principal`, `ctx.claim("k")`, `ctx.hasClaim("k", "v")`, `ctx.isAuthenticated`, `ctx.isSession`, `ctx.emailVerified`.
- **DB-level meta invariants:** `secrets`, `tables` (each `TableMetaInfo` has `name`, `metaColNames`, `policies`, `hasReadPolicy`, `hasInsertPolicy`, `hasUpdatePolicy`, `hasDeletePolicy`, `hasWritePolicy`). Table-level meta invariants can inspect `metaColNames`, `policies`.
- **Generated items:** `Db.<table>` (row struct), `Db.<table>.Meta` (if mixed encrypted/plain), `Db.Tx` (typed transaction token for passing to helper `fn`), `Db.config`, `Db.ddl`, `Db.rlsDdl`, `Db.ensureSchema`, `Db.secrets`, `Db.tables`.

### 7.4 Database Query Builder DSL (Inside `server` / `service`)
Every database call in a `server`/`service` requires `await` and ends with `?` (or `catch err:`). Chain modifiers before a terminal op:

```lean
-- Select / findOne / projection / locking / vector & FTS scoring
let rows  = await db.notes.where(r => r.orgId == oid).orderBy(["-version", "id"]).limit(20).offset(0).select()?
let one   = await db.notes.where(r => r.id == nid and r.ownerId == uid).findOne()?
let meta  = await db.notes.where(r => r.orgId == oid).selectMeta()?         -- skips decryption (`no_decrypt` safe!)
let cols  = await db.notes.where(r => r.id == nid).columns(["id", "title"]).findOne()?  -- tuple `(Nat, String)?`
let locked = await db.notes.where(r => r.id == nid).forUpdate(skipLocked = true).findOne()?  -- tx-only; also `nowait = true`
let ranked = await db.notes
  .where(r => r.orgId == oid and r.search(["title", "body"], q))
  .withScore(r => r.searchRank(["title", "body"], q))
  .orderBy(r => -r.searchRank(["title", "body"], q))
  .limit(10).select()?                                                      -- returns `(Note, Float)[]`
let nearest = await db.notes
  .where(r => r.orgId == oid)
  .withScore(r => r.emb.cosineDistance(vec))
  .orderBy(r => r.emb.cosineDistance(vec))
  .limit(5).select()?

-- Aggregates & GROUP BY / HAVING
let n      = await db.notes.where(r => r.orgId == oid).count()?
let dCount = await db.notes.where(r => r.orgId == oid).columns("ownerId").distinct().count()?
let total  = await db.orders.where(r => r.orgId == oid).sum("cents")?       -- also `.min`, `.max`, `.avg`, `.arrayAgg`, `.stringAgg("col", ",")`
let byStatus = await db.notes
  .where(r => r.orgId == oid)
  .groupBy("status")
  .having(g => g.count() >= 2)
  .orderBy(g => -g.count())
  .aggregate(g => (g.count(), g.sum("version"), g.countWhere(r => r.version > 0), g.sumWhere("version", r => r.version > 0)))?

-- Window functions & QUALIFY
let topPerOrg = await db.notes
  .where(r => r.ownerId == uid)
  .window(w => (w.rowNumber(partitionBy = "orgId", orderBy = "-version"), w.lag("version", partitionBy = "orgId", orderBy = "id", offset = 1)))
  .qualify((r, rn, prev) => rn <= 3)
  .select()?                                                                -- window funcs: rowNumber, rank, denseRank, count, sum, avg, min, max, lag, lead

-- Joins & CTE subqueries (FK auto-detected; use `from`/`on`/`as` to disambiguate or custom-join)
let joined = await db.notes.as("n")
  .where(r => r.ownerId == uid)
  .leftJoin(authors, a => a.active == true, on = (n, a) => n.authorId == some(a.id))
  .orderBy("-authors.name nulls_last")
  .select()?                                                                -- returns `(Note, Author?)[]`; `.join` -> `(Note, Author)[]`, `.fullJoin` -> `(Note?, Author?)[]`
let withCte = await db.orgs.as("o")
  .where(o => o.ownerId == uid)
  .leftJoin(db.notes.where(n => n.ownerId == uid).groupBy("orgId").count(), as = "nc", on = (o, nc) => o.id == nc.orgId)
  .select()?

-- Recursive CTEs & Set operations
let tree = await db.nodes
  .where(r => r.id == rootId)
  .recurse(on = (cur, next) => next.parentId == some(cur.id), where = next => next.ownerId == uid, maxDepth = 32)
  .select()?
let combined = await db.notes.where(r => r.status == "draft").columns("id")
  .union(db.notes.where(r => r.status == "published").columns("id"))        -- also `.unionAll`, `.intersect`, `.except`
  .orderBy("id").select()?

-- Writes & Transactions
await db.notes.insert(id = 1, orgId = oid, ownerId = uid, title = t, body = b, secret = s, status = "draft", tags = [], version = 0)?
let inserted = await db.notes.where(r => any m in memberships: m.orgId == r.orgId and some(m.userId) == ctx.userId).insertOrIgnore(row, on = "id")?
let batch = await db.notes.insertMany(rows)?                                -- also `.insertManyOrIgnore(rows, on = "id")`
let upserted = await db.notes.where(r => r.ownerId == uid).upsert(row, on = "id")?
let updated = await db.notes
  .where(r => r.id == nid and r.ownerId == uid and r.version >= 1)
  .updateOne(r => { title = newTitle, version += 1 })?                      -- atomic `+=`, `-=` (proves Nat non-underflow!), `*=`; also `.update(...)` -> `Row[]`
let deletedCount = await db.notes.where(r => r.id == nid and r.ownerId == uid).delete()?

db.transaction as tx:                                                       -- `as tx` optional; pass `tx` to helper `fn foo(tx: db.Tx)`
  let n = await tx.notes.where(r => r.id == nid and r.ownerId == uid).forUpdate().findOne()?
  await tx.notes.where(r => r.id == nid and r.ownerId == uid).updateOne({ version += 1 })?
```
**Expressions supported inside SQL `.where` / `.orderBy` / `.having` / `.set` / `.withScore`:**
- Comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`), `== none` / `!= none` (`IS [NOT] NULL`), `some(x) == r.optCol`, `r.col in xs` / `not in`, `xs.contains(r.col)`, `r.optCol ?? fallback`, `and`/`or`/`not`, `+`/`-`/`*`, `-x`.
- Strings: `.length`, `.toLower()`, `.toUpper()`, `.startsWith(s)`, `.endsWith(s)`, `.contains(s)`, `.like(pat)`, `.ilike(pat)`, `.matches(rx)`, `.imatches(rx)`, `.similar(s)` (trigram), `r.col.search(q[, "english"])`, `r.search(["c1", "c2"], q[, lang])`, `.searchRank(...)`.
- JSONB: `.getText("k")`, `.hasKey("k")`, `.contains(jsonVal)`.
- Arrays: `.size`, `.contains(elem)` (or `elem in r.arr`), `.containsAll(arr)`, `.overlaps(arr)`.
- Vectors: `.cosineDistance(v)`, `.l2Distance(v)`, `.innerProduct(v)`.
- Bytes: `.size`.
- Cross-table: `any a in siblingTable: ...` (compiles to `EXISTS`).
- Conditionals: `if cond: a else: b`, `a if cond else b`, `if let some(v) = outerOpt: ... else: ...`.
- `orderBy` null ordering: `"-deletedAt nulls_last"`, `"rank nulls_first"`.

### 7.5 `server` & `service`
```lean
service BillingSvc:                                     -- reusable stateless backend module (no `state`, no `use auth`)
  use db : AppDb
  secret stripeKey = "STRIPE_KEY"
  read_only fn getBalance(orgId: Nat) -> Nat!:
    requires auth
    return await db.orgs.where(r => r.id == orgId).sum("cents")?
  invariant noSecretsLeaked: "STRIPE_KEY" in secrets
  example balanceCheck:
    with user "u1"
    with db db.orgs = [...]
    call getBalance(1)
    expect ok(0)

server [stateless] AppServer:                           -- `stateless` forbids in-memory `state` (enables multi-region deploy)
  use auth : AppAuth
  use db   : AppDb
  use bill : BillingSvc
  env    appUrl = "APP_URL" ?? "https://app.example.com"
  secret webhookSec = "WEBHOOK_SECRET"
  state  reqCount : Nat = 0

  invariant nonNeg: reqCount >= 0
  invariant mono:   reqCount >= old(reqCount)
  invariant authMut: mutating reqCount requires ctx.userId != none
  invariant allMutAuthed: all r in rpcs: r.isReadOnly or r.requiresAuth

  before:                                               -- runs before every RPC, WS, and HTTP route
    if ctx.header("x-blocked") == some("1"): return fail(403, "blocked")

  onCreateAccount(user):                                -- requires `use auth : ...`
    pass
  onSignIn(user):
    pass

  -- Private helper `fn` (may take `tx: db.Tx` to run inside caller's transaction)
  [read_only] fn findOwned(id: Nat, tx: db.Tx) -> AppDb.notes?!:
    requires auth
    return await tx.notes.where(r => r.id == id and r.ownerId == user.id).findOne()?

  -- Client-callable Protobuf RPC
  [read_only] rpc getNote(id: Nat) -> AppDb.notes?!:
    requires auth(u)                                    -- custom binder `u : AppAuth.User` (when `use auth` is set; else `u : String`)
    ensures if let some(n) = result: n.id == id
    no_db_write, no_http
    return await db.notes.where(r => r.id == id and r.ownerId == u.id).findOne()?

  rpc createNote(title: String, body: String) -> Nat!:
    requires auth, 1 <= title.length <= 200, 1 <= body.length <= 10000
    let id = Time.nowMs()                               -- fast local effect: NO `await`!
    await db.notes.insert(...) ?
    atomic: reqCount += 1                               -- required because handler has `await`
    return id

  -- Typed domain errors (`fail(.tag[, msg])`) in RPCs (cannot mix with untyped `fail(msg)`)
  rpc purchase(qty: Nat) -> Nat!:
    requires auth, 1 <= qty <= 10
    if qty > 5: return fail(.limitExceeded, "max 5")
    return qty

  -- Custom HTTP routes (`get`, `post`, `put`, `patch`, `delete`)
  post "/webhooks/stripe":
    requires system("stripe", stripe = webhookSec, header = "stripe-signature", tolerance = 300)
    -- Other `requires system(...)` authenticators:
    --   `hmac_sha256 = sec, header = "x-hub-signature-256", prefix = "sha256="`
    --   `secret = sec, header = "x-cron-key"`
    --   `bearer = sec`
    setCookie("sid", "val", maxAge = 3600, secure = true, httpOnly = true, sameSite = "Lax")
    clearCookie("old_sid")
    return json({ ok = true }, status = 200)            -- helpers: text(s[, st]), json(v[, st]), html(s[, st]), redirect(target[, st]), bytes(mime, bs[, st])

  -- Server-Sent Events route
  stream "/events":
    requires auth
    send("hello", event = "greeting", id = "1", retry = 3000)

  -- WebSocket channel
  channel room(code: String) -> PublicEv:
    requires auth, 1 <= code.length <= 32
    ensures event.code == code
    reconnect Reconnect.backoff(500, 30000, none)
    project(raw: RawEv):                                -- optional per-subscriber projection (runs per viewer!)
      if ctx.userId.getD("") in raw.hiddenFrom:
        ensures result.secret == none
        blindTo raw.secret
      return ...
    on_join -> PublicEv[]:                              -- optional snapshot return type -> delivered to `on_join(snap)` on client
      return []
    on_send(msg: String):
      requires 1 <= msg.length <= 500
      room.emit(code, ...)                              -- emits to channel; proves `ensures`
    on_leave:
      pass

  -- Background scheduled job (units: `ms`, `s`, `m`, `h`; runs as `.system "<Srv>.<job>"`)
  every 60 s cleanup -> Bool:                           -- returning `Bool`: `true` = immediately run next batch, `false` = sleep interval
    return false

  -- Kernel-verified server tests (`example`)
  example stripeWebhook:
    with now = 1700000000000
    with env "WEBHOOK_SECRET" = "whsec_test"
    with user "u1"                                      -- or `with user none`, `with role "admin"`, `with principal = .system "cron"`, `with session = true`
    with header "x-custom" = "1"
    with query = "a=1"
    with body = "{\"ok\":true}"
    with http POST "https://api.example.com/charge" => 200 "{\"id\":\"ch_1\"}"  -- or `with http_error ... => 500 "err"`
    with proc "git" => 0 "abc123"
    with file "/tmp/a.txt" = "hi"
    with db db.notes = [AppDb.notes.draftNote]
    call createNote("Hi", "Body")                       -- or `post "/webhooks/stripe"` / `get "/..."`
    expect ok                                           -- or `expect ok(val)`, `expect error`, `expect error(401)`, `expect status == 200`
    expect http_calls == 0 and db_queries >= 1 and db_count("notes") == 2 and state.reqCount == 1
```

**Critical `server` Rules:**
- **TOCTOU / `atomic:` rules:**
  - If a handler has ANY `await` (or `transaction`), ALL in-memory `state` reads and writes **must** be inside `atomic:` blocks, and `await` is **forbidden** inside `atomic:`.
  - If a handler has NO `await`, do **not** write `atomic:` (rejected as redundant; the whole handler runs atomically).
- **Transaction rules (`db.transaction [as tx]:`):**
  - No nested transactions, no `atomic:`, no outbound HTTP (`external`/`Webhook`/`Http`), no `Db.postgres`, no `ch.emit`, no `setCookie`/`clearCookie`/`send`, no `Time.sleep*`, no `Fs.*`, no `Proc.*`, and no queries on a different database inside a transaction.
- **Error propagation:** Every fallible `await` must either end with `?` (auto-propagating error), use `let x = await ... catch err: ...`, or be returned directly.
- **Contracts:** `requires`, `ensures`, `ensures_fails [code]`, effect bans (`no_http`, `no_decrypt`, `no_crypto`, `no_db_write`, `no_proc`, `no_fs`), `blindTo`, conditional `if cond: <contracts>`.
- **Auth shorthand:** `requires auth` checks `ctx.userId != none` and automatically proves `1 <= id.length <= 128`. It binds **`user : MyAuth.User`** when the server declares `use auth : MyAuth`, or **`uid : String`** when no `use auth` is declared (or inside `service`). Pass an explicit binder with `requires auth(customName)`.
- **Server `example` trace bindings:** `result`, `status`, `body` (after HTTP route), `state`, `http_calls`, `http`, `decrypt_calls`, `encrypt_calls`, `db_queries`, `cookies`, `slept_ms`, `proc_calls`, `db_count("tbl")`.

### 7.6 `fullstack`
```lean
fullstack MyApp:
  server AppServer
  client AppShell
  title  "My Qed App"
```
Proves at compile time that every RPC and WS channel referenced by `client` (and its transitive child components) exists on `server`, generates SSR/RPC closure theorems, and keeps server secrets unreachable from client JS.

### 7.7 `deploy` (Verified Cloud Run Deployment Spec)
```lean
deploy ProdDeploy:
  app     MyApp                                         -- `fullstack`, `server`, or `component`
  regions [us_central1, europe_west1]
  domain  "app.example.com"                             -- RFC 1123 hostname (no scheme/path/.localhost)
  compute performance                                   -- standard (2GB/1vCPU) | performance (4GB/2vCPU) | large (8GB/4vCPU) | xlarge (16GB/8vCPU)
  timeout 5m                                            -- 1s..3600s; units: s, m, h, d
  preview:
    on_pr      true
    subdomain  "preview"                                -- or `domain "*.preview.example.com"` (must not overlap prod domain)
    protection team_only                                -- `team_only` | `public` (managed auth forbids `public`)
    ttl        7d
  invariant euOnly: all r in regions: r.inEu
  invariant safePreview: preview.protection == team_only and preview.ttl_sec <= 7 * 86400
```
- **Valid `regions`:** `us_central1`, `us_east1`, `us_east4`, `us_west1`, `europe_west1`, `europe_west4`, `asia_east1`, `asia_northeast1` (`r.inEu` true for `europe_west1`/`europe_west4`).
- **Compile-time safety gates:** Stateful servers (`state` without `stateless`) restricted to 1 region; WS channels require `timeout >= 60s`; loopback defaults in `env` rejected; ephemeral `local` Postgres rejected in `prod`/`staging`; `managed` auth forbids `preview.protection == public`.
- **Invariant scope:** `regions`, `domain`, `compute`, `preview.protection`, `preview.subdomain`, `preview.host`, `preview.ttl_sec`, plus region/tier/protection enum names.

---

## 8. Standard Library Quick Reference

### Pure Modules (Client & Server)
- **`Str` / `String`:** `.length`, `.isEmpty`, `Str.trim`, `Str.trimLeft`, `Str.trimRight`, `Str.toLower`, `Str.toUpper`, `Str.startsWith(s, p)`, `Str.endsWith(s, p)`, `Str.contains(s, sub)`, `Str.containsCI`, `Str.like`, `Str.ilike`, `Str.take`, `Str.drop`, `Str.truncate`, `Str.split(s, sep)`, `Str.splitChar(s, c)`, `Str.replace`, `Str.parseNat?`, `Str.parseInt?`, `Str.parseFloat?`, `Str.similar`, `Str.ftsMatch`, `Str.ftsRank`, `Str.ctEq`.
- **`Array` / `List`:** `.size` (Array), `.length` (List), `.isEmpty`, `.push(x)`, `.pop`, `.set(i, v)` / `.set!(i, v)`, `.map(f)`, `.filter(f)`, `.filterMap(f)`, `.find?(p)`, `.any(p)`, `.all(p)`, `.contains(x)`, `.containsAll(sub)`, `.overlaps(ys)`, `.dedupBy(k)`, `.sortBy(le)`, `.reverse`, `.toList` / `.toArray`, plus verified `min`/`max`/`sort`/`sortDesc`/`isSorted`/`isSortedDesc`/`isMinOf`/`isMaxOf`.
- **`Dict` (`{K: V}`):** `Dict.empty`, `Dict.ofList`, `.get?(k)`, `.getD(k, d)`, `.insert(k, v)`, `.remove(k)` (or statement `d.remove(k)`), `.contains(k)`, `.keys`, `.values`, `.entries`, `.size`, `.isEmpty`, `.mapValues(f)`, `.filter(p)`.
- **`Date` & UTC:** `Date.mk?(y, m, d)`, `Date.parse?("YYYY-MM-DD")`, `Date.before(a, b)`, `Date.fromUnixSec(sec)` (`UtcParts`), `Date.formatDateUtc`, `Date.formatIsoUtc`, `Date.formatUtc`, `Date.formatDuration`, `Date.formatRelative(nowSec, thenSec)`.
- **`Timestamp`:** `Timestamp.fromEpochSeconds`, `Timestamp.fromEpochMillis`, `Timestamp.fromEpochMicros`, `.toEpochSeconds`, `.toEpochMillis`, `.addSeconds`, `.addMillis`, `.diffSeconds`, `.toIsoString`, `Timestamp.parse?`.
- **`Uuid`:** `Uuid.nil`, `Uuid.parse?`, `.raw`.
- **`Vector(N)`:** `Vector.zeros(n)`, `Vector.ofArray?`, `Vector.ofList?`, `Vector.parse?`, `.dot`, `.norm`, `.l2Distance`, `.cosineDistance`, `.innerProduct`.
- **`Json`:** `Json.parse(s)`, `Json.render(j)`, `Json.object([...])`, `Json.array([...])`, `toJson(v)`, `fromJson(j)`, `.field(k)`, `.get?(k)`, `.str?`, `.bool?`, `.num?`, `.arr?`, `.obj?`, `.strAt?(k)`, `.strAtD(k, d)`, `.boolAt?(k)`, `.natAt?(k)`, `.arrAt(k)`, `.atPath("a.0.b")`, `.pathStr?`, `.pathStr`, `.getText(k)`, `.hasKey(k)`, `.contains(sub)`.
- **`Base64`:** `Base64.encode`, `Base64.decode`, `Base64.decode?`, `Base64.encodeUrl`, `Base64.decodeUrl`, `Base64.decodeUrl?`, `Base64.encodeString`, `Base64.decodeString`, `Base64.decodeString?`.
- **`Proto`:** `Proto.encode`, `Proto.decode`, `Proto.encodeHex`, `Proto.decodeHex`.

### Server-Only Builtins (DO NOT `await` fast local/pure builtins!)

| Category | Must use `await`? | Functions |
|---|---|---|
| **Pure crypto** | **NO** (compile error if awaited) | `Crypto.sha256`, `Crypto.sha256Hex`, `Crypto.hmacSha256`, `Crypto.hmacSha256Hex`, `Crypto.constEq`, `hashBearerToken` (accept `String`, `Bytes`, or `Secret`) |
| **Fast local effects** | **NO** (auto-hoisted; compile error if awaited) | `Time.nowMs()`, `Time.nowSec()`, `Timestamp.now()`, `Random.hex(n)`, `Random.bytes(n)`, `Random.uuid()`, `Uuid.v4()`, `Uuid.v7()`, `newId([pfx, bytes])?`, `mintBearerToken(uid[, ttlSec, secEnv])?` |
| **Sleep** | **YES (`await`)** | `Time.sleepMs(ms)`, `Time.sleepSec(sec)` |
| **Filesystem (`Fs`)** | **YES (`await`)** | `Fs.readBytes(p)?`, `Fs.readText(p)?`, `Fs.writeBytes(p, bs)?`, `Fs.writeText(p, s)?`, `Fs.mkdirAll(p)?`, `Fs.removeAll(p)?`, `Fs.pathExists(p)`, `Fs.mktempDir([pfx])?` |
| **Subprocess (`Proc`)** | **YES (`await`)** | `Proc.exec(cmd, args[, cwd?, env])?` -> `ProcOutput`, `Proc.execOk(cmd, args[, cwd?, env])?` -> `String` (no shell interpolation) |
| **Webhooks (`Webhook`)** | **YES (`await`)** | `Webhook.postJson(url, payload)?`, `Webhook.postBytes(url, mime, bs)?`, `Webhook.postRaw(url, hdrs, bs)?` (`url : WebhookUrl` via `WebhookUrl.parse?`, SSRF-guarded) |
| **GCP OIDC HTTP (`Http`)** | **YES (`await`)** | `Http.getOidc(url[, hdrs, aud?])?`, `Http.getOidcString(...)`, `Http.getOidcJson(...)`, `Http.postOidcJson(url, body[, aud?])?` |
| **Dynamic Postgres (`Db.postgres`)** | **YES (`await` on methods)** | `let pg = Db.postgres(url[, ssrf_guard = true][, name = "dynamic_pg"])`; read-only methods: `pg.listSchemas()`, `pg.listTables(schema)`, `pg.listColumns(sql!"t")`, `pg.listIndexes(...)`, `pg.listKeyColumns(...)`, `pg.listTableStats(...)`, `pg.countRows(sql!"t")`, `pg.selectRows(sql!"t", limit, offset)`, `pg.selectCols(...)` |
| **`RequestCtx` (`ctx`)** | Pure (no `await`) | `ctx.userId`, `ctx.principal`, `ctx.claims`, `ctx.claim(k)`, `ctx.hasClaim(k, v)`, `ctx.isAuthenticated`, `ctx.isSession`, `ctx.emailVerified`, `ctx.header(k)`, `ctx.cookie(k)`, `ctx.query`, `ctx.queryParam(k)`, `ctx.body`, `ctx.parseJson(T)` |
| **`Secret`** | Pure (no `await`) | `s.expose()`, `s.toUTF8`, `s.isEmpty` (`ToString`/`Repr` always `"<redacted>"`; no JSON/Proto/SQL instances) |

---

## 9. Minimal Complete Full-Stack App Blueprint

```lean
import Qed
open Qed

auth AppAuth:
  managed [google, github]
  session ttl = 7200
  claims:
    email : String = ""

database TasksDb:
  managed postgres
  table tasks:
    id      : Nat    primary_key
    ownerId : String immutable where 1 <= ownerId.length <= 128
    title   : String           where 1 <= title.length <= 120
    done    : Bool
    policy read, write requires some(row.ownerId) == ctx.userId

schema NewTask:
  title : String where 1 <= title.length <= 120

server stateless TasksApi:
  use auth : AppAuth
  use db   : TasksDb

  read_only rpc list() -> TasksDb.tasks[]!:
    requires auth
    ensures all t in result: 1 <= t.title.length <= 120
    return await db.tasks.where(r => r.ownerId == user.id).orderBy("-id").select()?

  rpc create(input: NewTask) -> Nat!:
    requires auth
    let id = Time.nowMs()
    await db.tasks.insert(id = id, ownerId = user.id, title = input.title.val, done = false)?
    return id

  rpc toggle(id: Nat) -> TasksDb.tasks?!:
    requires auth
    return await db.tasks.where(r => r.id == id and r.ownerId == user.id).updateOne(r => { done = not r.done })?

style page:
  color bg   = #ffffff
  color text = #0f172a
  dark:
    color bg   = #0f172a
    color text = #f8fafc
  background-color: bg
  color: text
  padding: 24px
  invariant contrast >= 4.5

component PageHeader:
  prop heading : String
  invariant accessible: a11yValid
  view:
    <header ariaRole="banner"><h1>{heading}</h1></header>

component TasksApp:
  session user
  state draft  : NewTask.Draft = NewTask.Draft.empty
  state status : String = ""
  query tasks = TasksApi.list() if user.isSome

  invariant validTitles: tasks.all(rows => all t in rows: 1 <= t.title.length <= 120)

  action add(input: NewTask):
    if not user.isSome: return
    let _ = await TasksApi.create(input) catch:
      case .failed(err): status = err
    draft = NewTask.Draft.empty
    tasks.refetch()

  action toggle(id: Nat):
    if not user.isSome: return
    let _ = await TasksApi.toggle(id) catch:
      case .none: status = "Not found"
      case .failed(err): status = err
    tasks.refetch()

  view:
    <main {page}>
      <PageHeader heading="Tasks"/>
      {if user.isNone:
        <a href={AppAuth.loginUrl("/")}>Sign in</a>
      else:
        <section>
          <NewTask.Form bind={draft} onSubmit={.add}/>
          <Await of={tasks} as={rows} loading={<p>Loading...</p>}>
            <ul>
              {for t in rows:
                <li key={t.id}>
                  <button aria-label="Toggle task" onClick={.toggle(t.id)}>{f"[{'x' if t.done else ' '}] {t.title}"}</button>
                </li>}
            </ul>
          </Await>
          <p>{status}</p>
        </section>}
    </main>

fullstack App:
  server TasksApi
  client TasksApp
  title  "Verified Tasks"

deploy Prod:
  app     App
  regions [us_central1, europe_west1]
  domain  "tasks.example.com"
  compute standard
```

---

## 10. Common Pitfalls & Compiler Error Cheat Sheet

1. **Writing `Array T` or `Option T`:** Always write `T[]` and `T?`.
2. **Missing spaces around `->` or `=>`:** Write `x => x + 1` and `fn f(x: Nat) -> Nat:`.
3. **Writing `await` on fast local or pure builtins:** Never write `await Time.nowMs()`, `await Random.uuid()`, `await newId()`, or `await Crypto.sha256(...)`. Call them directly without `await` (append `?` only for `newId()?` and `mintBearerToken(...)?`).
4. **Reading/mutating server `state` outside `atomic:` in an async handler:** Wrap state accesses in `atomic:` whenever the handler contains `await`; omit `atomic:` when the handler has no `await`.
5. **Forgetting `policy` on a `database` `table`:** Omitted policies default to DENY (`False`), causing every query to fail its policy proof. Always declare `policy read ...` and `policy write ...` (or individual `insert`/`update`/`delete`).
6. **Putting `<tr>` directly inside `<table>`:** HTML5 validator requires `<tbody>` (or `<thead>`/`<tfoot>`) around `<tr>`.
7. **Passing plain strings to `href`/`src`/`action`:** Use `url("/path")`, `url("https://...")`, a `Router` value, or `Auth.loginUrl(...)`.
8. **Client `catch:` vs server `catch err:`:** In `component`, write `let x = await Srv.f() catch:` with indented `case .tag:` / `case .failed(e):` arms. In `server`, write `let x = await ... catch err:` with a single variable and block.
9. **Forgetting `if user.isSome:` before calling auth-protected RPCs/queries/subscriptions:** The client must prove the server's `requires` (e.g., `user.isSome` and parameter bounds) at the call site.
10. **Mutating a `let` variable:** Use `let mut x = ...` for mutable locals; `let x = ...` is immutable.
11. **Mixing typed and untyped `fail` in an RPC:** Use `fail(.tag[, msg])` everywhere in a given `rpc`, or `fail(code, msg)`/`fail(msg)` everywhere. Typed `fail(.tag)` is only for `rpc`, not helper `fn` or `service` `fn`.
12. **Placing clauses after `view:`:** Only `invariant` and `example` may follow `view:` in a `component`.
13. **Putting `requires`/`ensures` after statements:** All contracts (`requires`, `ensures`, `blindTo`, `no_*`, `if:` contract blocks) must come at the top of the body before the first executable statement.
14. **Calling `query` on a mutating RPC:** `query` only accepts read-only RPCs; mark read-only DB RPCs with `read_only rpc` when needed.
15. **Multi-region `deploy` on a stateful server:** Remove in-memory `state` (or mark `server stateless` and move state to `database`) before listing multiple `regions`.
16. **Confusing `requires auth` binder (`user` vs `uid`):** With `use auth : MyAuth` on a server, `requires auth` binds `user : MyAuth.User` (use `user.id`). Without `use auth`, it binds `uid : String`.
17. **Mixing a single element and a `<>...</>` fragment in `if`/`else` JSX:** Both branches of `{if c: a else: b}` must have the same type (both `Html` elements or both `<>...</>` fragments).
18. **Using `onKeyDown`/`role` incorrectly in JSX:** Keyboard handlers are `onKeydown`/`onKeyup` (lowercase `d`/`u`). `role="x"` sets `data-role="x"` for Qed style/view invariants; use `ariaRole="dialog"` for WAI-ARIA `role`.
