# Qed Language Reference

Complete grammar, type system, DSL constructs, verification rules, and standard library reference for Qed.

Qed embeds a Python-like, indentation-sensitive full-stack web language inside Lean 4. You write types, pure functions, JSX components, scoped CSS, schemas, routing, databases, servers, authentication, and deployments in `.lean` modules. Lean's kernel proves behavioral invariants, HTML validity, CSS contrast, database policies, auth rules, and client-server contracts at compile time. All `Prop` proofs are erased before compilation emits browser ES modules and a native server binary.

## Contents

- [0. Project Setup and CLI](#0-project-setup-and-cli)
- [1. Lexical and Layout Rules](#1-lexical-and-layout-rules)
- [2. Core Grammar](#2-core-grammar)
- [3. Data Modeling and Pure Functions](#3-data-modeling-and-pure-functions)
- [4. Components and JSX](#4-components-and-jsx)
- [5. Verified Styling](#5-verified-styling)
- [6. Invariants, View Predicates, and Proofs](#6-invariants-view-predicates-and-proofs)
- [7. Backend, Databases, and Deployment](#7-backend-databases-and-deployment)
- [8. Standard Library](#8-standard-library)
- [9. Complete Full-Stack Blueprint](#9-complete-full-stack-blueprint)
- [10. Common Pitfalls](#10-common-pitfalls)

---

## 0. Project Setup and CLI

### File Header and Imports

Every Qed app module starts with:

```lean
import Qed
open Qed
```

- **Pure app isolation:** Never import `Qed.Dom`, `Qed.Driver`, `Qed.Server.Native`, `Qed.Deploy`, `Qed.Cloud.Compile`, `Qed.Cloud.Proofs`, or `Lean` in app modules. App modules must compile cleanly to both JavaScript and native server targets.
- **Kernel gate:** Never use `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `partial`, or `while`. Write loops with `for ... in ...:` or structural recursion instead.
- **Lean escape hatch:** Any valid Lean `def`, `structure`, or `theorem` can live alongside Qed blocks. Inside Qed expressions, `qedRaw%(leanTerm)` embeds a raw Lean term.

### Project Layout and Entrypoint Discovery

A standard project created with `qed new myapp` contains two files:

- `lakefile.lean`: depends on `qed` and declares `lean_lib App`.
- `App.lean` or `Web.lean`: main Qed module.

`qed dev` and `qed build` locate the root module by checking `--mod <Module>` (on `qed build`), then `QED_WEB_ROOT`, then `Web.lean`, then `App.lean`, and finally `Examples/Counter.lean`. Inside that module, Qed detects the app mode in priority order:

1. The first `fullstack Name:` block, which builds client JavaScript and a native server with RPC, WebSockets, and SSR.
2. A `Qed.run AppExpr` declaration for a standalone SSR app.
3. The last top-level `component Name:` block, which builds client JavaScript and a standalone SSR server.

### CLI Commands

```bash
qed check            # Compile and verify all proofs, axioms, and client/server isolation
qed build            # Build production client ES modules and native server into dist/
qed dev              # Start the live-reload dev server on http://localhost:8000
qed test             # Run test suites
qed manifest         # Emit dist/qed_deploy.json
```

Inside this repository itself, run `./scripts/qed check`, `lake env lean scripts/axioms.lean`, and `./scripts/qed test`.

---

## 1. Lexical and Layout Rules

The Qed parser enforces indentation and specific spacing rules around several operators and delimiters:

| Rule | Valid | Invalid |
|---|---|---|
| No space before `(` in calls and typed clauses | `f(x)`, `Vector(3)`, `on_send(x: T):`, `project(r: R):`, `header("H")`, `expect ok(v)` | `f (x)`, `Vector (3)` |
| No space before postfix `[`, `?`, or `.` | `xs[i]`, `xs[i]?`, `x?`, `a.b` | `xs [i]`, `x ?` |
| Multiline method chains | Indent `.method(...)` strictly past the line start | Unindented `.method(...)` |
| Comments | `-- line`, `/- block -/`, `/-- doc comment -/` | `//`, `#` |
| Block indentation | Indent children past their parent and align siblings at the same column | Misaligned siblings |
| Inline suites | `if cond: x += 1; return x` | Mixing inline and indented statements |
| Visibility | `private` before `const`, `field`, `enum`, `schema`, `router`, `fn`, or top-level `invariant` | `private component` or `private server` |

---

## 2. Core Grammar

The unified core grammar in `Qed/Lang.lean` is shared across `fn`, `component`, `server`, `service`, `database`, `external`, `schema`, `enum`, `field`, `const`, `router`, `auth`, `deploy`, `invariant`, and JSX `{...}` expressions.

### 2.1 Types

```ebnf
qedType := qedTypeAtom ("[]" | "?" | "!")* (" -> " qedType)?
```

- **Primitives:** `Nat`, `Int`, `Float`, `Bool`, `String`, `Char`, `Unit`, `UInt8`, `UInt32`, `UInt64`, `Int64`.
- **Built-in aliases:** `Bytes` for `ByteArray`, `Json`, `Secret`, `Timestamp`, `Duration`, `Uuid`, `WebhookUrl`, `ProcOutput`, `ProcHandle`, `ProcRunResult`, `OutboundResp`, `SqlIdent`, `SqlVal`, `DbRow`, `PgHandle`, `PgTableInfo`, `PgColumnInfo`, `PgIndexInfo`, `PgConstraintInfo`, `PgTableStat`.
- **Type constructors:**
  - `T[]`: `Array T`. Always write `T[]`; the compiler rejects `Array T`.
  - `T?`: `Option T`. Always write `T?`; the compiler rejects `Option T`.
  - `T!`: fallible `Except ApiError T`. Allowed only on return types of `server` or `service` `rpc`, `fn`, and `every` blocks, and `!` must appear last, as in `Book[]!` or `Book?!`.
  - `{K: V}`: `Qed.Dict K V`.
  - `(T1, T2, ...)`: right-nested `Prod` tuple.
  - `Vector(N)`: `Qed.Vector N`, where `N >= 1`, written with no space before `(`.
  - `Proto(T)` and `Form(T)`: wire format wrappers allowed in `external` HTTP and WebSocket signatures only.
  - `T A`: same-line type application, such as `Resource Book[]`, `Cached Book`, `List Nat`, `Except String Nat`, or `Html Msg`.
  - `A -> B`: function type. Disallowed in `server`, `external`, and `database` wire types.
- **Auto-defaults:** When `= init` is omitted on a `state` or `ephemeral` field, Qed defaults `T[]` to `#[]`, `T?` to `none`, `{K: V}` to `Dict.empty`, `Resource T` to `.idle`, and `Cached T` to `{}`.

### 2.2 Expressions by Precedence

Listed from highest precedence to lowest:

| Precedence | Form | Meaning and Notes |
|---|---|---|
| Atom | `123`, `3.14`, `"str"`, `'a'`, `true`, `false`, `none`, `()` | Standard literals |
| Atom | `500ms`, `30s`, `5m`, `2h`, `7d` | First-class `Duration` literals (`ms`, `s`/`sec`, `m`/`min`, `h`/`hr`, `d`/`day`) supporting `+`, `-`, `*`/`/` with `Nat`, `<`/`<=`/`==`, `.ms`, `.sec`, `.min`, `.hr`, `.day`, `Timestamp.add`/`sub`, JSON/Proto codecs, and PostgreSQL `BIGINT` storage |
| Atom | `f"hello {name}, {n + 1}"` | String interpolation calling `toString` on each `{expr}`. Use `{{` and `}}` for literal braces. |
| Atom | `sql!"table_name"` | Compile-time validated `SqlIdent` |
| Atom | `url("/path")`, `url("https://...")` | Compile-time validated `Url` |
| Atom | `env("KEY", "default")`, `secret("KEY")` | Validated config (`env`, strictly 2 args with default, never added to `secrets`) and required secrets (`secret`, strictly 1 arg, redacted, added to `secrets`) in `server`, `service`, `database`, `auth`, and `external` |
| Atom | `[e1, e2]` | Polymorphic `Array` or `List`, defaulting to `Array` |
| Atom | `{k1: v1, k2: v2}` | Dictionary literal lowered to `Dict.ofList [(k1, v1), ...]` |
| Atom | `{f1 = v1, f2 = v2}` | Record literal when the expected struct type is known |
| Atom | `{base with f1 = v1, f2 += 1}` | Record update. Compound operators like `+=` and `-=` require `with`. |
| Atom | `(field = _)` | Component setter lambda for JSX event handlers |
| Atom | `(e : T)`, `(e)`, `(a, b, ...)`, `_`, `.ctor`, `ident`, `<jsx.../>` | Type ascription, grouping, tuples, hole, dot-constructor, identifier, and JSX |
| 90 | `f(a, b)`, `Struct(f = v, ...)`, `xs[i]`, `xs[i]?`, `x.f`, `x.1`, `x?` | Function or named-argument calls without mixing positional and named arguments, checked indexing `xs[i]`, safe indexing `xs[i]?` returning `Option`, field projection, and `?` unwrap |
| 85 | `a ** b` | Exponentiation lowered to `^` |
| 80 | `-x`, `~x` | Numeric negation and bitwise NOT lowered to `~~~` |
| 75 | `await expr` | Async call inside `component` actions or `server` and `service` handlers |
| 70 | `*`, `/`, `%` | Multiplication, division, and modulo |
| 65 | `+`, `-`, `++` | Addition, subtraction, and concatenation on `String`, `Array`, `List`, or `Bytes` |
| 64 | `<<`, `>>` | Bit shifts |
| 63 | `x :: xs` | Right-associative list cons |
| 62, 61, 60 | `&`, `^`, `\|` | Bitwise AND, XOR, and OR |
| 57 | `a ?? b` | Right-associative coalesce on `Option`, `Resource`, or `Cached` with lazy right-hand side |
| 50 | `==`, `!=`, `<=`, `>=`, `<`, `>`, `in`, `not in`, `is`, `is not` | Chainable comparisons such as `1 <= x <= 10`. `in` works on `Array`, `List`, `String` for `Char`, and `Dict`. |
| 40 | `not x` | Logical negation |
| 35 | `a and b` | Right-associative short-circuiting logical AND |
| 30 | `a or b` | Right-associative short-circuiting logical OR |
| 25 | `a -> b` | Logical implication in `Prop`, or `!a \|\| b` in `Bool` |
| 20 | `a if cond else b` | Conditional expression. `else` is optional in JSX attributes and children and defaults to empty. |
| 18 | `x => body`, `(a, b: T) => body`, `((a, b)) => body` | Lambdas. Supports tuple destructuring. |
| 15 | `all x in xs: p`, `any x in xs: p`, `all x[: T], y[: U]: p`, `any ...` | Quantifiers. Bounded `in` works in both `Prop` and `Bool`; unbounded quantifiers are `Prop`-only. |
| 10 | `let p [: T] = v; body` | Local `let` expression |
| 10 | `if c: a [elif c2: b] [else: d]` | Block conditional expression. `else` is optional in JSX or `Prop` implications. |
| 10 | `if let pat = e: a [elif let ...] [else: b]` | Pattern conditional expression |
| 10 | `for pat in xs: body` | Maps over `Array`, `List`, or `range(...)`. Flattens fragments in JSX. |
| 10 | `match e1, e2: case p1 \| p2: body` | Pattern match expression |

**Built-in expression helpers lowered by `Qed/Lang.lean`:**

- `range(stop)`, `range(start, stop)`, and `range(start, stop, step)` return `List Nat`.
- Verified ordering and extrema helpers work on both `Array` and `List` in method or function style:
  - `xs.min()`, `xs.min(x => key)`, and `xs.min((a, b) => le)` return `Option α`.
  - `xs.max(...)`, `xs.sort(...)`, and `xs.sortDesc(...)`.
  - `xs.isSorted(...)`, `xs.isSortedDesc(...)`, `x.isMinOf(xs, ...)`, and `x.isMaxOf(xs, ...)`.
  - Wrap descending tuple keys in `Desc(k)` for mixed sort orders: `xs.sort(r => (Desc(r.score), r.name))`.
- `filter(xs, x => pred)` and `map(xs, x => f(x))`.
- `Bytes.ctEq(a, b)` and `Str.ctEq(a, b)` perform constant-time equality checks.
- `Db.sqlIdent?(s)` and `SqlIdent.ofString?(s)` return `SqlIdent?`.

### 2.3 Patterns

Patterns support `_`, numeric, string, and character literals, tuples `(p1, p2)`, lists `[p1, p2]` and `h :: t`, dot-constructors `.ctor` and `.ctor(p1, p2)`, named constructors `Ctor(p1, p2)`, and variable bindings.

Use `|` for multiple alternatives, as in `case .a | .b: ...`, and commas for multiple scrutinees, as in `match x, y: case 0, _: ...`.

### 2.4 Statements and Suites

A suite is either semicolon-separated statements on the same line after `:` or an indented block of equal-column statements.

- `pass`, `break`, and `continue`. `break` and `continue` are valid only inside `for` loops.
- `return [expr]`.
- `let pat [: T] = expr` binds an immutable local variable or tuple pattern `(a, b)`.
- `let pat = expr else: suite` and inline `let pat = expr else return ...` provide early exits on refutable patterns.
- `let mut x [: T] = expr` declares a mutable local variable in `fn`, `server`/`service`, and `component` `action`/`mut fn`. Mutable locals cannot be shadowed or re-declared in the same scope.
- `lhs op= rhs` supports `=`, `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, and `>>=`, where `lhs` is any nested field/index path (`x`, `x.f`, `x.f.g`, `x[i]`, `x[i].f`, `x[i][j]`) rooted at a `let mut` local or `state` field.
- `if cond: suite`, optional `elif cond2: suite` branches, and optional `else: suite`.
- `if let pat = expr: suite`, optional `elif let ...` branches, and optional `else: suite`.
- `match e1, ...: case p1 | p2: suite ...`.
- `for pat in iter:` with optional `invariant pred [prove: tactics]` lines (in pure `fn`) followed by a suite. Supported in `fn`, `server`/`service`, and `component` `action`/`mut fn`.
- Bare statement calls: `arr.push(x)` (including nested `box.xs.push(x)`), `dict.remove(k)` (including nested `box.d.remove(k)`), `ev.emit(...)`, `ch.send(...)`, `Cmd` calls, `q.refetch()`, `q.invalidate()`, `q.update(f)`, `q.set(v)`, `invalidate(q1, q2)`, `setCookie(...)`, `clearCookie(...)`, `send(...)`, and `await ...`.
- Server-only block statements: `atomic: suite` and `<db>.transaction [as tx]: suite`.
- `await` / fallible `let` clauses: `catch err: suite` and `catch: case ...:` work in both `component` and `server`/`service`. Client-only optimistic clauses: `predict expr`, `predict: suite`, `on_confirm: suite`, `rollback[(actual)]: suite`.

---

## 3. Data Modeling and Pure Functions

### 3.1 Constants with `const`

```lean
const DEFAULT_LIMIT : Nat = 50
private const TAGS : String[] = ["a", "b"]
```

The type annotation is optional.

### 3.2 Refined Scalar Types with `field`

```lean
field [private] Name[(ctx: T, ...)] : BaseType where v => pred1, pred2
  example okName: val
  rejects badName: val
```

`field` generates `Name.Valid`, `abbrev Name := Qed.Field Name.Valid`, `Name.make`, `Name.parse?`, `Name.parse`, `Name.satisfiable`, `Name.instNonempty`, plus `Name.<ex>` and `Name.rejects_<rej>`. Read the underlying value via `.val`. Inside Qed expressions, `Field` values unwrap automatically in many positions and construct via `Name.make(v)` or inside `schema` constructors.

```lean
field Slug : String where s => 1 <= s.length <= 32, not s.contains(' ')
  example valid: "my-app"
  rejects empty: ""
field BoundedStr(maxLen: Nat) : String where s => 1 <= s.length <= maxLen
```

### 3.3 Enumerations with `enum`

```lean
enum [private] Name:
  VariantA [= "wire-a"]
  VariantB(field1: T1, field2: T2) [= "wire-b"]
```

- **Unit enums:** Enums without payloads generate `DecidableEq`, `BEq`, `LawfulBEq`, `Repr`, `Inhabited`, `ToString`, `StringEnum`, `RouteParam`, `LawfulKey`, `LawfulJson`, `LawfulProto`, and `ToSql`/`FromSql` mapped to `TEXT` with a SQL `IN (...)` check constraint in `database`.
- **Payload enums:** Enums with fields generate tagged-union JSON using tag field `"t"` or `"_qed_tag"`, and Protobuf codecs with field 1 as the tag and fields 2+ as payload fields.

### 3.4 Validated Structs and Forms with `schema`

```lean
schema [private] Name[(ctx: T, ...)]:
  fieldName : FieldSpec [= defaultExpr] [where pred1, pred2]
  invariant invName: pred1, pred2
  example exName [from base]: f1 = v1, f2 = v2
  rejects rejName [from base]: f1 = v1, f2 = v2
```

`FieldSpec` can be any `qedType`, `hidden(T)`, or a form widget codec:

- **Auto-inferred form widgets:** `String` maps to `text`, `Nat` to `nat`, `Int` to `int`, `Bool` to `checkbox`, and `Date` to `date`.
- **Non-form wire types:** Arrays (`Book[]`), nested structs, `Option`, `Dict`, `Duration`, `Bytes`, and `Json` work directly as plain types without any wrapper (serialized in JSON and Protobuf, omitted from `<Name.Form>`).
- **Explicit widget codecs:**
  - `textarea` for `String`.
  - `select([("val", "Label"), ...])` for `String` or a unit `enum`.
  - `radios("groupName", [("val", "Label"), ...])`.
  - `hidden(T)` to omit a form-eligible primitive (such as a server-assigned `id : hidden(String)`) from `<Name.Form>` while keeping the form submittable.

**Generated API:**

- `Name`: validated struct. Fields with `where` store `Qed.Field`, and cross-field `invariant` rules store a proof field `_inv`.
- `Name(...)`: named-argument constructor that proves every `where` and `invariant` rule at compile time.
- `Name.Draft` and `Name.Draft.empty`: editable UI form state.
- `Name.parse(draft)`: returns `Name?` after re-checking every `where` and `invariant`.
- `Name.canSubmit(draft)`: returns `Bool`.
- `<Name.Form [bind={draftField}] [reset[=cond]] [ctxArg={...}] onSubmit={.submit}/>`: auto-generated validated form component.
- Typeclass instances: `BEq`, `LawfulBEq`, `DecidableEq`, `Repr`, `ToJson`, `FromJson`, `LawfulJson`, `ToProto`, `FromProto`, and `LawfulProto`.

Every `schema` is checked for satisfiability at compile time, and all default values must satisfy their `where` predicates.

### 3.5 Bijective URL Routing with `router`

```lean
router [private] Name:
  * home = "/"
  post(id: Nat, slug: String) = "/posts/:id/:slug"
  settings = "/settings"
```

- A leading `*` marks the zero-argument fallback route used as `Inhabited.default` and for unrecognized paths.
- Path parameters like `:param` bind constructor parameters whose types implement `RouteParam`: `String`, `Nat`, `Int`, `Bool`, or a unit `enum`.
- Overlapping route shapes fail at compile time, and Qed proves `fromPath (toPath r) = some r`.
- `router` generates `Name.toPath`, `Name.toUrl`, `Name.fromPath`, `Name.round_trip`, JSON and Protobuf codecs, and `ToHref` so route values work directly in `<a href={Name.post(1, "hi")}>` and `Cmd.navigate(...)`.

### 3.6 Verified Pure Functions with `fn`

```lean
fn [private] [Type.]name(p1: T1 [= def1], p2: T2) -> RetType:
  requires p1_guard, p2_guard
  ensures result >= 0 [prove: tactics]
  blindTo secretParam, obj.{field1, field2} [prove: tactics]
  if cond:
    ensures ...
    blindTo ...
  example exName[(x: T)] [where guard]: pred [prove: tactics]
  -- body statements: supports let mut, for with invariant, break, continue, return, and `?`
```

- **Method syntax:** Declaring `fn OrderRole.rank(self: OrderRole) -> Nat:` enables dot calls such as `role.rank()`.
- **Multiline signatures:** Parameter lists may span multiple lines.
- **Fallible `?` unwrap:** Inside a `fn` returning `T?` (`Option T`) or `Except E T`, postfix `?` short-circuits on `none` or `.error` (including unwrapping `Option` inside `Except String`, or `Except` inside `Option`, and inside `for` loops).
- **Refined `field` returns:** When `RetType` is a `field` type, `return expr` automatically checks and wraps the refinement proof against local guards and `Field.ok` hypotheses (or you can pass an explicit proof via `MyField.make(val, by ...)`).
- **Contracts:**
  - `requires` supplies precondition hypotheses inside `ensures` and `blindTo`.
  - `ensures` binds `result`. It supports relational self-calls and injectivity proofs such as `ensures all a2, b2: result == f(a2, b2) -> a == a2 and b == b2`, as well as one-armed `if` and `if let` forms like `ensures if let some(v) = result: ...`.
  - `blindTo target` proves non-interference, guaranteeing that changing `target` cannot change the return value. Targets may be `param`, `param.field`, or `param.{f1, f2}`.
  - `example` checks ground tests via kernel reduction, or proves universally quantified lemmas (such as codec round-trips) when parameterized.
- **Bidirectional codecs with `field`, `fn`, and `invariant`:** Combine `field` types with pure `encode`/`decode` functions and a parameterized `example` or top-level `invariant`:
  ```lean
  field SealedBytes : Bytes  where bs => 29 <= bs.size <= 228
  field Ciphertext  : String where s  => 40 <= s.length <= 304

  fn encodeB64(bs: SealedBytes) -> Ciphertext:
    return Qed.Base64.encode(bs)

  fn decodeB64(s: String) -> Except String SealedBytes:
    return SealedBytes.parse(Qed.Base64.decode(s)?)

  invariant b64Roundtrip:
    all bs : SealedBytes: decodeB64(encodeB64(bs)) == .ok(bs)
  ```
- **Loop invariants:**
  ```lean
  for x in xs:
    invariant acc >= 0
      prove: omega
    acc += x
  ```

---

## 4. Components and JSX

### 4.1 Component Clauses and Ordering

All state, behavior, style, and head clauses appear before `view:`. Only `invariant` and `example` clauses may appear after `view:`.

```lean
component Name:
  session user [: UserType]                     -- default type: String?, or Auth.User? with fullstack auth
  state      x [: T] [= init]                   -- persistent, serialized state
  ephemeral  y [: T] [= init]                   -- reset on SSR rehydration, excluded from serialization
  prop       p : T [= default]                  -- parent-supplied prop; prop slot : Html defines a named slot
  bind       b : T                              -- two-way bound prop via bind:b={parentField}
  collection rows : ChildComp                   -- array of child component models owned by the parent
  key        idField                            -- key field for collection children; disallows event and bind
  event      evName[(a: T, b: U)]               -- child-to-parent callback via evName={...}
  start      CmdExpr                            -- initial Cmd run on mount
  route [field] [: RouteType] = init [:         -- URL-synced route field; defaults to name route; infers RouteType from init
    case .post(id): ...                         -- optional on-route-change action statements
  ]
  port outName : ArgType                        -- outbound JS port invoked via outName.send(val)
  port inName(arg: ArgType): suite              -- inbound JS port handler
  query q [: T] = Srv.method(args...) [if cond | if let pat = e[, guards]]
  subscribe s = Srv.chan(args...) [if cond | if let pat = e[, guards]]:
    reconnect backoff(500ms, 30s, none)
    on_join[(snap)]: suite
    on_message(ev): suite
    on_status(st): suite
  style localStyle [extends Base1, Base2]:
    ...
  stylesheet "/custom.css"
  head:
    title "App"                                 -- or case .home: switching on route
    description "..."
    canonical url("https://...")
    status 200
    meta "og:title", "App"
    redirect MyRoute.home, status = 301
  fn pureHelper(x: T) [-> R]: suite             -- pure helper (omitting -> R means -> Unit); auto-captures state and props
  mut fn mutHelper(x: T): suite                 -- explicit mutating or async state helper (cannot declare -> R)
  action actName[(p: T, ...)]: suite
  invariant invName: pred1, pred2 [holds_in view [assuming p]] [using [l1]] [prove: ...]
  invariant rowInv: pred for_each rows [holds_in view] [using lem] [prove: ...]
  example exName[(p: T)] [where ...]: step1, step2 -> goal [emits e] [prove: ...]
  example exName[(p: T)] [where ...]:                   -- or indented Arrange / Act / Assert block:
    with props = { ... }                                -- optional prop overrides
    with state = { ... }                                -- optional initial state overrides
    .step1                                              -- action step or `on Srv.fn => ok(v) | error(...)`
    expect goal                                         -- state assertion or `expect emits .ev(v)`
  view:
    <main>...</main>
```

### 4.2 JSX Rules and Compile-Time HTML5 Verification

Lowercase tags such as `<div>` and `<button>` are verified against `Html.valid` at compile time:

- **Forbidden tags:** `<script>`, `<base>`, `<object>`, `<embed>`, and `<applet>`.
- **Self-closing void tags:** `area`, `br`, `col`, `hr`, `img`, `input`, `link`, `meta`, `source`, `track`, and `wbr` cannot have children.
- **HTML5 nesting rules:**
  - `<ul>` and `<ol>` allow only `<li>`.
  - `<dl>` allows only `<dt>` and `<dd>`.
  - `<table>` allows only `<caption>`, `<colgroup>`, `<thead>`, `<tbody>`, and `<tfoot>`. Never place `<tr>` directly inside `<table>`; wrap rows in `<tbody>`.
  - `<thead>`, `<tbody>`, and `<tfoot>` allow only `<tr>`; `<tr>` allows only `<td>` and `<th>`.
  - `<select>` allows only `<option>` and `<optgroup>`.
  - `<p>` and `<h1>` through `<h6>` cannot contain block elements such as `<div>`, `<p>`, `<ul>`, `<table>`, or `<form>`.
  - Interactive tags `<a>`, `<button>`, `<input>`, `<select>`, `<textarea>`, `<details>`, and `<summary>` cannot nest inside `<a>`, `<button>`, `<details>`, or `<summary>`. `<form>` cannot nest inside `<form>`.
- **Forbidden attributes:** Raw `on*` string attributes and `srcdoc` are rejected.
- **Typed URLs:** `href`, `src`, `action`, `formaction`, `poster`, `cite`, and `data` reject plain strings. Pass a `Router` value such as `href={AppRoute.home}`, `url("/path")`, `url("https://...")`, a `Url`, or `Auth.loginUrl(...)`.

**Fragments, children, and attributes:**

- **Fragments:** `<>...</>` returns `List (Html Msg)` for multiple sibling nodes. In `{if cond: a else: b}`, both branches must share the same type: either both single elements or both `<>...</>` fragments.
- **Children and interpolation:**
  - `{expr}` renders `String`, `Nat`, `Int`, `Float`, `Html`, `List (Html)`, `Array (Html)`, or `Option (Html)`.
  - `{child if cond}` and `{a if cond else b}` render conditionally.
  - `{for item in items: <li key={item.id}>{item.name}</li>}` renders lists. Always attach `key={...}` to dynamic list rows for keyed reconciliation.
  - Referencing `{children}` inside a component's `view:` automatically enables passing JSX children like `<Card><p>Hi</p></Card>`.
- **Attributes:**
  - Standard attributes include `class`, `type`, `value`, `placeholder`, `name`, `href`, `src`, `action`, `alt`, `title`, `style`, `key`, `id`, `aria-label`, `data-*`, plus boolean flags `disabled`, `required`, `checked`, and `readOnly`. A bare flag like `disabled` means `disabled={true}`.
  - `role="name"` sets `data-role="name"` for Qed view and style invariants such as `roleHas` and `exactlyOne`. To emit a WAI-ARIA `role="..."` attribute checked by `validAriaRoles` and `a11yValid`, write `ariaRole="dialog"`.
  - Style splices: `{myStyle}`, `{activeStyle if active else idleStyle}`, or `{btnBase} {btnActive if active}`.
  - Dynamic inline CSS: `{inlineStyle([width(px(w)), opacity(0.5)])}` or `{styleVars([AppTheme.primary.set(hex("#2563eb"))])}`.
- **Events and two-way binding:**
  - Event attributes: `onClick`, `onDoubleClick`, `onMouseDown`, `onMouseUp`, `onFocus`, `onBlur`, and `onSubmit` dispatch actions with no payload; `onInput`, `onChange`, `onKeyDown`, and `onKeyUp` pass a `String`; `onCheck` passes a `Bool`.
  - Action dispatch: `onClick={.increment}`, `onClick={.delete(item.id)}`, `onInput={.setDraft}`, `onCheck={.setDone}`, `onKeyDown={.handleKey}`, `onSubmit={.save}`.
  - Inline mutations desugar automatically into synthetic actions:
    - `onClick={count += 1; draft = ""}`
    - `onInput={draft = _}`, or shorthand `bind={draft}` on `<input>`, `<textarea>`, and `<select>`. On `<input type="checkbox"/>`, `bind={flag}` binds `checked` and `onCheck`.
    - `onClick={q.refetch()}` and `onClick={invalidate(q1, q2)}`
    - `onClick={ev.emit(payload)}` to emit a component `event`
  - Parent-to-child two-way bind: `<Child bind:value={parentField}/>`.
- **Built-in JSX elements:**
  - `<SchemaName.Form [bind={draftField}] [reset[=cond]] [ctxProp={...}] onSubmit={.handleValid}/>` renders a validated form whose submit button stays disabled until `SchemaName.canSubmit` holds.
  - `<Await of={resOrQuery} as={v} [err={e}] [loading={...}] [failed={...}] [idle={...}]>{...}</Await>` renders `Resource α` or `Cached α` exhaustively. Accepts a single child element, multiple sibling children (with `as={v}`), `{for ...}` loops, or a `{v => ...}` lambda.

### 4.3 Component Composition Modes

1. **Pure view component:** Uses only `prop`, `fn`, `style`, and `view`, and renders inline with zero runtime overhead.
2. **Stateless child with `event` or `bind`:** Composes via callbacks and two-way bindings, such as `<SearchBar bind:text={query} onClear={query = ""}/>`.
3. **Stateful child cell:** Any stateful component mounted with `key={k}` and optional `initial={...}` runs as an isolated `LocalDef` browser cell whose state survives parent re-renders, such as `<Accordion key="faq-1" title="FAQ"/>`. Mounting a stateful child without `key=` or `initial=` statically hoists its state into the parent with zero JSON overhead.
4. **Parent-owned `collection`:** Used when the parent needs to read child state or prove cross-row invariants. The child declares `key id` without `event` or `bind`. The parent declares `collection items : ChildComp`, renders `<ChildComp state={row}/>` inside `for row in items:` with automatic `onMsg` and `key` wiring, and can prove `invariant allValid: childPred for_each items`.

### 4.4 Reactive Queries, WebSockets, `await`, and Optimistic UI

#### Reactive `query`

```lean
query books = BooksApi.list(filter) if user.isSome
query details = BooksApi.get(id) if let some(id) = selectedId, user.isSome
```

- The target RPC must be read-only: no server state mutation, no database writes, no cookies, and no `emit`.
- `q` has type `Cached T`, exposing `q.state : Resource T`, `q.data : T?`, `q.isLoading`, `q.isRefreshing`, `q.error : String?`, and `q.all(v => pred)`.
- Qed tracks query dependencies automatically, discards stale responses, and preloads queries during SSR.
- Actions and inline handlers can call `q.refetch()`, `q.invalidate()`, `q.update(v => ...)`, `q.set(v)`, and `invalidate(q1, q2)`.

#### WebSocket `subscribe`

```lean
subscribe room = ChatSrv.messages(roomId) if user.isSome:
  reconnect backoff(500ms, 30s, none)
  on_join(snapshot): msgs = snapshot
  on_message(ev): msgs.push(ev)
  on_status(st): connStatus = st
```

- Actions send messages via `room.send(payload)` and must satisfy the server channel's `on_send` `requires` clauses.
- `st : SocketStatus` has constructors `.disconnected`, `.connecting`, `.connected`, `.reconnecting(attempt)`, and `.failed(err)`.

#### Imperative `await` in Client Actions

There are three ways to call an RPC from a client `action` or `fn`:

1. **Direct into a `Resource` state field:**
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
       case .outOfStock: status = "Sold out"           -- domain error tag from fail(.outOfStock)
       case .badQty(msg): status = msg                 -- optional payload message
       case .none: status = "Not found"                -- present only when RPC returns T?!
       case .failed(err): status = err                 -- transport, 5xx, or untyped error
     stock = remaining
   ```
   - Call sites must prove every server `requires` precondition, including `user.isSome` when the server requires `auth` or `ctx.userId != none`.
   - Every `fail(.tag)` variant declared by the RPC must be handled or covered by `case _:`. When an RPC declares no `fail(.tag)` variants and does not return `T?`, you can use the shorthand `catch err: suite` (equivalent to `catch: case .failed(err): suite`).
   - Server `ensures` postconditions become known facts about `remaining` after `await`.
3. **Verified optimistic UI with `predict`, `on_confirm:`, and `rollback:`:**
   ```lean
   action buy(qty: Nat):
     if not (user.isSome and 1 <= qty <= 10 and qty <= remaining): return
     let rem = await Store.placeOrder(qty) predict remaining - qty
       on_confirm: confirmed += 1
       rollback(actual): status = f"Server returned {actual}"
       catch:
         case .outOfStock: status = "Out of stock"
         case .failed(err): status = err
     remaining = rem                                   -- runs speculatively and on confirm
     status = f"Left: {rem}"
   ```
   - Use `predict expr` for an always-on prediction, or a multiline `predict:` block with conditional `return expr`. Falling off a `predict:` block without returning skips speculation and waits normally.
   - **Compile-time proofs:** The predicted value must satisfy the server RPC's `ensures` postcondition. The speculative continuation, `on_confirm:`, `rollback:`, and `catch:` branches must all preserve every component `invariant`.
   - **Restrictions:** `predict:` cannot mutate state or run side effects. The speculative continuation after `let x = await ... predict ...` must be pure state updates with no side effects, event emissions, or nested `await`. Place side effects in `on_confirm:`.

### 4.5 Client `Cmd`, `Resource`, and `Cached` APIs

- **`Cmd`:** `Cmd.none`, `Cmd.batch([...])`, `Cmd.navigate(target)`, `Cmd.pushUrl(target)`, `Cmd.replaceUrl(target)`, `Cmd.openExternal(url)`, `Cmd.back`, `Cmd.forward`, `Cmd.storageSet(k, v)`, `Cmd.storageRemove(k)`, `Cmd.storageClear`, `Cmd.storageGet(k, v => .got(v))`, `Cmd.copy(text)`, `Cmd.paste(t => .pasted(t))`, `Cmd.focus(id)`, `Cmd.blur(id)`, `Cmd.select(id)`, `Cmd.scrollIntoView(id)`, `Cmd.after(d, .tick)`, `Cmd.afterKeyed(k, d, .tick)`, `Cmd.cancel(k)`, `Cmd.setTitle(t)`, `Cmd.randomInt(lo, hi, n => .got(n))`, `Cmd.download(file, mime, content)`, `Cmd.pickFile(accept, r => .picked(r))`, `Cmd.pickFileBytes(accept, maxBytes, r => .picked(r))`.
- **`Resource α`:** Constructors `.idle`, `.loading`, `.ok(v)`, and `.failed(err)`. Methods: `.isIdle`, `.isLoading`, `.isOk`, `.isFailed`, `.toOption`, `.error?`, `.map(f)`, `.all(p)`, and `r ?? fallback`.
- **`Cached α`:** Fields `state : Resource α`, `data : α?`, and `refreshing : Bool`. Methods: `.isLoading`, `.isRefreshing`, `.error`, `.all(p)`, and `c ?? fallback`.

---

## 5. Verified Styling

All styling in Qed uses a single `style` construct. A `style` block can define any combination of typed design tokens, `dark:` overrides, `:where(...)` element resets, nested `@keyframes`, scoped CSS declarations and selectors, and compile-time `invariant` checks.

### 5.1 Tokens, Dark Mode, Resets, `@keyframes`, and Root Styles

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
  -- Optional scoped rules let you apply <main {AppTheme}> directly:
  background-color: bg
  color: text
  padding: 24px
  invariant textReadable: contrast(text, bg) >= 4.5
  invariant contrast >= 4.5
```

- **Token kinds:** `color`, `len`, `num`, `font`, and `time`. Each declares a typed CSS custom property `AppTheme.<tok> : TypedToken <Kind>`. Inside `AppTheme` itself, tokens can be referenced by their bare name `<tok>` as well as `AppTheme.<tok>`.
- **Pure token styles vs. hybrid root styles:** A `style` without scoped CSS declarations emits only global rules: `:root`, `@media (prefers-color-scheme: dark)` plus `[data-theme="dark"]`, `:where(...)` resets, and `@keyframes`. Adding scoped CSS declarations also bakes a scoped class `qed-AppTheme-<hash>` and emits the global rules ahead of scoped rules.
- **Automatic discovery:** Applying `{AppTheme}` to an element or referencing any `AppTheme.<tok>` automatically bundles `AppTheme` into `app.styles`.

### 5.2 Scoped Styles, `extends`, and Style Invariants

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

- **Compile-time validation:** Qed checks CSS property names with did-you-mean suggestions, enum values for `display`, `position`, `flex-direction`, `justify-content`, `align-items`, `cursor`, `overflow`, `text-align`, `white-space`, `object-fit`, `box-sizing`, `pointer-events`, `user-select`, `visibility`, `font-style`, `text-overflow`, `text-transform`, `word-break`, `border-style`, `color-scheme`, and `font-variant-numeric`, hex and RGB colors, length units `px rem em % vh vw dvh svh lvh dvw svw lvw fr ch ex vmin vmax pt cm mm in cqw cqh cqi cqb`, time units `ms` and `s`, duplicate properties in the same block, and token-kind mismatches.
- **`extends b1, b2`:** Performs a deterministic property-level merge where later declarations override earlier ones.
- **Uniform `invariant` clauses inside `style`:**
  - `invariant [name:] strict_tokens`: forbids raw color and non-zero length literals in favor of typed tokens.
  - `invariant [name:] contrast >= R [on #hex | Tok]`: proves WCAG 2.1 contrast across every `color` and `background-color` pair in the style, including `&:hover:`, `@media`, and both light and dark modes.
  - `invariant [name:] contrast(fg, bg) >= R`: proves WCAG 2.1 contrast between any two color tokens or literals in both light and dark modes. Standard thresholds are `4.5` for AA normal text, `7.0` for AAA, and `3.0` for large text or UI components.
- **Auto-bundled `@keyframes`:** Referencing `fadeIn` or `AppTheme.fadeIn` in `animation:` or `animation-name:` automatically bundles its `@keyframes` rule into extracted CSS.
- **Stylesheet-level checks:** `AppTheme.coversAll(MyApp.app.styles)`, `AppTheme.missingTokens([...])`, `AppTheme.darkComplete`, and `AppTheme.checkContrast(MyApp.app.styles)`.

### 5.3 Built-in Theme & Pure UI Primitives (`Qed.Ui`)

Import the opt-in `Qed.Ui` module to use `Ui.Theme` (a neutral light/dark token palette with kernel-proved WCAG 2.2 AA/AAA contrast, zero-specificity `:where(...)` base resets, and default styling for `<Schema.Form>`) along with pure, contrast- and accessibility-verified UI primitives:

- **Shared enums & data types:** `Ui.ButtonVariant` (`.primary`, `.secondary`, `.ghost`, `.danger`), `Ui.Size` (`.sm`, `.md`, `.lg`), `Ui.Tone` (`.neutral`, `.info`, `.success`, `.warning`, `.danger`), `Ui.TabItem`, `Ui.PageItem`, `Ui.ToastItem`, `Ui.CalendarMonth`, `Ui.TzOption` (`Ui.commonTimezones`).
- **Actions & navigation:** `<Ui.Button variant size disabled loading ariaLabel title onClick>`, `<Ui.LinkButton href variant size external ariaLabel title>` (`href` accepts any typed `Router` route or `Url`).
- **Inputs & toggles:** `<Ui.Input label ariaLabel inputType placeholder id name autocomplete size inline error hint disabled required value onInput>` (also accepts `bind:value={field}`; renders a bare `<input>` with no wrapper `<div>` when `label`, `error`, and `hint` are omitted, and `inline` + `size={.sm}` for compact auto-width toolbar inputs), `<Ui.Textarea label ariaLabel placeholder id name autocomplete error hint rows disabled required value onInput>` (or `bind:value`), `<Ui.Checkbox label hint id name title disabled checked onChange>` (or `bind:checked`), `<Ui.Switch label hint title disabled checked onChange>` (`role="switch"` with synced `aria-checked`; accepts either `checked` + `onChange` for immediate RPC toggles or `bind:checked` for local state).
- **Surfaces & feedback:** `<Ui.Card title subtitle padded headerAction footer>`, `<Ui.Badge tone title>`, `<Ui.Alert tone title>`, `<Ui.Spinner size label>`, `<Ui.EmptyState title description action>`.
- **Overlays, navigation & disclosure:**
  - `<Ui.Dialog isOpen title subtitle size alert closeOnBackdrop footer onClose>` (`role="dialog"` / `"alertdialog"`, `aria-modal="true"`, sibling scrim, `onEscape` close).
  - `<Ui.Tabs tabs active ariaLabel onSelect>` (`role="tablist"` / `"tab"` / `"tabpanel"`, roving `tabindex`, `ArrowLeft`/`ArrowRight`/`Home`/`End` skipping disabled tabs).
  - `<Ui.Accordion>` + `<Ui.AccordionItem title badge isOpen onToggle>` (controlled `aria-expanded` trigger + `role="region"` panel, supports nested interactive controls).
  - `<Ui.Pagination page totalPages siblingCount showSummary onPage>` (`aria-current="page"`, proven bounds and strictly increasing page windowing).
  - `<Ui.ToastHost toasts onDismiss>` + `Ui.Toast.scheduleDismiss(id, onDismiss, ms)` (`aria-live="polite"` stack, `role="alert"`/`"status"`, manual dismiss).
- **Date, time & timezone (composable pickers):**
  - `<Ui.Calendar selected today minDate maxDate embedded bind:month onSelect>` (standalone calendar grid on `Qed.Date` with proven 7-column alignment).
  - `<Ui.DatePicker label placeholder error hint today minDate maxDate bind:isOpen bind:month bind:value>` (pure `Date?`).
  - `<Ui.DateTimePicker label placeholder error hint today minDate maxDate minuteStep tzOffsetMin tzLabel tzSlot bind:isOpen bind:month bind:value>` (pure `Timestamp?`; pass `tzSlot={<Ui.TimezoneSelect bind:offsetMin={tz}/>}` for interactive timezone selection, or `Cmd.localTzOffset` on init to detect the browser's offset without SSR mismatch).
  - `Timestamp` fields in `<Schema.Form>` automatically render via `Codec.timestamp` (`<input type="datetime-local">`).

```lean
import Qed
import Qed.Ui
open Qed

component Page:
  state query    : String = ""
  state strictOn : Bool   = true
  view:
    <main {Ui.Theme}>
      <Ui.Card title="Catalog" headerAction={<Ui.Badge tone={.success}>Verified</Ui.Badge>}>
        <Ui.Input label="Search" placeholder="Filter..." bind:value={query}/>
        <Ui.Switch label="Strict tokens" bind:checked={strictOn}/>
      </Ui.Card>
    </main>
```

Styles for `Ui.Theme` and each `Ui.*` primitive are auto-discovered and tree-shaken per app; unused primitives emit zero CSS. Override light/dark mode explicitly with `data-theme="dark"` or `data-theme="light"`, or customize individual tokens via `{styleVars([Ui.Theme.primary.set(hex("#0f766e"))])}`.

---

## 6. Invariants, View Predicates, and Proofs

### 6.1 Component and Top-Level Invariants

- **State invariant:** `invariant bounded: 0 <= count <= 100` is proved on `init` and across every `action`, `route`, `port`, `subscribe`, `query`, and SSR dehydration or rehydration step.
- **Collection lift:** `invariant allOk: itemValid for_each items [using lemma]` lifts a child component invariant across every row in a `collection`.
- **View, styling, and accessibility invariants:**
  ```lean
  invariant accessible: a11yValid holds_in view
  invariant modeExclusive: exactlyOne("edit", "save", onStyle, offStyle)
  invariant navTabs: exactlyOneOf(["t1", "t2", "t3"], tabOn, tabOff)
  ```
  Predicates referencing view helpers automatically bind to `view`. Write `holds_in view [assuming extraPred]` to make the binding or precondition explicit.
- **Top-level view and pure invariants:**
  ```lean
  invariant navOk: exactlyOneOf(["a", "b"], navOn, navOff) holds_in navView [assuming (s => s.ready)]
  invariant b64Roundtrip: all bs : SealedBytes: decodeB64(encodeB64(bs)) == .ok(bs)
  ```
  Top-level invariants without `holds_in` verify ground static metadata assertions as well as universally quantified properties over pure `fn` and `field` definitions, with an optional `prove:` block.
- **Manual proof escape hatch with `prove:`:**
  ```lean
  invariant uniqueIds: all i, j: i < j < rows.size -> rows[i].id != rows[j].id
    using [myHelperLemma]
    prove:
      case init: simp [init]
      case add: ...
      case remove: ...
  ```
  `prove:` accepts either a single tactic block or per-action `case act1, act2:` branches matching component `action` names plus `init`.

### 6.2 Built-In View, Styling, and Accessibility Predicates

Role, tag, and style predicates inspect `role="name"` on JSX elements, which compiles to `data-role="name"`:

- `hasRole(r)`, `hasTag(tag)`
- `roleHas(r, s)`, `roleHasOnly(r, chosen, excluded)`, `roleHasOneOf(r, [s1, s2])`, `roleHasAll(r, [s1, s2])`, `roleLacks(r, s)`
- `tagHas(tag, s)`, `tagHasOneOf(tag, [s1, s2])`, `tagLacks(tag, s)`
- `noConflictingStyles([s1, s2])`, `both(p, q)`, `either(p, q)`
- `exactlyOne(roleA, roleB, on, off)`, `exactlyOneOf([r1, r2, ...], on, off)`, `allRolesOff([r1, r2], on, off)`

Accessibility predicates defined in `Qed/Html.lean`:

- `a11yValid` checks the conjunction of all seven rules below.
- `imgsHaveAlt`, `buttonsAccessible`, `validAriaRoles`, `labelsAssociated`, `noDuplicateIds`, `headingsOrdered`, `htmlHasLang`.
- Give `<button>` and `<a>` elements with dynamic text a non-blank `aria-label="..."` so `buttonsAccessible` proves automatically. For views wrapping `<Schema.Form>` or `<Await>`, attach `a11yValid` to pure leaf components or supply a `prove:` block.

### 6.3 Component `example` Reachability Traces

```lean
component Counter:
  state count = 0
  action inc: count += 1
  action reset: count = 0
  example canReachTwo: .inc, .inc -> count == 2
  example withAsync(q: Nat) where 1 <= q <= 5:
    with state = { count = 1 }
    .buy(q)
    on Store.placeOrder => ok(9)
    expect count == 9
  view: <span>{count}</span>
```

Short examples can use the one-line form `step1, step2 -> goal [emits .ev(v)] [prove: ...]`. Multi-step or setup-bearing examples use an indented block with `with props = { p = v }`, `with state = { f = v }`, action steps, async reply stubs (`on Srv.fn => ok(val)`, `on Srv.fn => error(.tag[, "msg"])`, or `on Srv.fn => error("msg")`), `expect <pred>`, and `expect emits .ev(v)`.

### 6.4 Collection Lifts, Failed Proofs, and When to Skip Invariants

- **Automatic `for_each` lifts:** Keyed child updates, `filter`, `sortBy` via verified `mergeSort`, `pop`, `reverse`, `extract`, `eraseIdx`/`eraseIdxIfInBounds`, and `swap`/`swapIfInBounds` lift automatically. `push`, `set`, `append`/`++`, `map`, and `modify` check the new or transformed element automatically. When a custom branch needs manual help, write `forEachLift update Child.inv Child.inv_pred`, or `forEachStyleLift` for view lifts, inside `prove:` to close standard branches and prove only the remaining case.
- **Reading a failed proof:** When an invariant fails, Lean reports the offending action case and the remaining goal. Check whether the handler is missing an `if` guard or state reset, the invariant is stronger than intended, or automation needs a `using [lemma]` hint or `prove:` block.
- **When to skip an invariant:** Avoid duplicating guarantees that already live in schema-validated `Field` types such as `submitted : Account?`, in framework DOM driver proofs covered in [rendering.md](rendering.md), or on unconstrained external inputs before narrowing them.

---

## 7. Backend, Databases, and Deployment

### 7.1 External HTTP and WebSocket Clients with `external`

```lean
external StripeApi:
  base "https://api.stripe.com"                         -- or "https://{region}.api.example.com" where region in ["us", "eu"] | where region : RegionEnum
  ssrf_guard true                                       -- default true; blocks private, loopback, and metadata IPs
  auth bearer(secret("STRIPE_KEY"))                     -- or header("X-Api-Key", secret("...")), gcpServiceAccount(secret("SA_JSON")[, "scope"]), or gcpMetadata[("audience")]
  get  "/v1/customers/:id" getCustomer(id: String) -> Customer
  post "/v1/charges"       charge(header("Idempotency-Key") key: String, query("expand") expand: String?, body: ChargeReq) -> ChargeResp ok [200, 201]
  put  "/v1/files/{path*}" upload(path: String, body: Bytes) -> Unit
  ws   "/v1/stream/:room"  live(room: String) -> StreamEv:
    requires room.length >= 1
    reconnect backoff(500ms, 30s, none)
    send(msg: OutMsg):
      requires msg.text.length >= 1
  invariant httpsOnly: all o in origins: o.startsWith("https://")
```

- **Path placeholders:** `:param` and `{param}` encode a single path segment and are proved origin-preserving. `{rest*}` spans multiple segments. Query parameters can appear inline as `"?k=:v"` or via `query[("wireKey")] p: T`.
- **Body codecs:** JSON is the default. Wrap parameter or return types in `Proto(T)` for Protobuf, `Form(T)` for URL-encoded request bodies, `String`, `Bytes`, or `Unit`.
- **WebSocket channels on `external`:** Because client components can `subscribe` to external WebSocket channels, an `external` block with `ws` endpoints cannot attach server `auth` secrets.
- **Multi-origin `base`:** Supports up to 256 origins for HTTP endpoints only.

### 7.2 Authentication with `auth`

```lean
-- Option A: Managed auth with automatic dev IdP, preview IdP, and prod managed OIDC
auth AppAuth:
  managed [google, github, email]
  session ttl 2h
  claims:
    email : String = ""
    role  : String = "member"
    orgId : String?
  invariant shortSession: session_ttl <= 24h
  invariant hasGoogle: "google" in providers

-- Option B: Explicit OIDC; cannot mix with managed
auth CustomAuth:
  issuer       env("OIDC_ISSUER", "http://127.0.0.1:8001")
  audience     env("OIDC_AUDIENCE", "my-app")
  clientId     env("OIDC_CLIENT_ID", "my-app")
  clientSecret secret("OIDC_CLIENT_SECRET")             -- optional for public PKCE clients
  providers    [google, github]
  session ttl  1h
  claims:
    email : String = ""
```

- `id : String` and `emailVerified : Bool` are automatically added to `AppAuth.User`.
- Allowed claim types are `String`, `Bool`, `Nat`, `Int`, and `String?`, each with an optional default.
- **Generated API:** `AppAuth.User` with `LawfulJson` and `LawfulProto`, `AppAuth.fromClaims`, `AppAuth.fromCtx(ctx) -> AppAuth.User?`, `AppAuth.loginUrl(returnTo)` accepting a `String` or `Router` route while rejecting open redirects, `AppAuth.logoutUrl(returnTo)`, `AppAuth.config`, and `AppAuth.secrets`.
- **Meta-invariant fields:** `session_ttl`, `providers`, and `is_managed`.

### 7.3 Verified PostgreSQL Schemas and RLS Policies with `database`

```lean
database AppDb:
  -- Pick one endpoint style:
  managed postgres                                      -- or managed postgres: with preview ephemeral, dev local "name", staging ...
  -- Alternatives: postgres secret("DATABASE_URL"), url secret("DATABASE_URL"), or local ["name"]
  -- Optional per-env overrides: dev local "app_dev", preview postgres secret("PREVIEW_DB_URL"), staging ..., prod ...

  fn isMember(orgId: Nat) -> Bool:
    return any m in memberships: m.orgId == orgId and some(m.userId) == ctx.userId

  backfill notes set { status = "draft" } where r => r.status == ""

  table memberships:
    orgId  : Nat    immutable
    userId : String immutable where 1 <= userId.length <= 64
    primary_key (orgId, userId)
    policy read requires some(row.userId) == ctx.userId   -- Layer-0 leaf table with no cross-table refs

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
    index (emb) hnsw(cosine)                            -- or ivfflat(l2), hnsw(ip)

    policy read requires isMember(row.orgId)
    policy read(id, title) by id requires ctx.isAuthenticated
    policy count requires ctx.isAuthenticated
    policy read_meta requires isMember(row.orgId)       -- non-encrypted projection notes.Meta
    policy insert, delete requires some(row.ownerId) == ctx.userId
    policy update requires some(old(row.ownerId)) == ctx.userId and row.ownerId == old(row.ownerId)

    invariant versionUp: row.version >= old(row.version)
    invariant statusFlow: transition row.status: "draft" -> "published" -> "archived"

    example draftNote: id = 1, orgId = 10, ownerId = "u1", title = "Hi", body = "Body", secret = "s", status = "draft", tags = [], version = 0
    rejects badTitle from draftNote: title = ""
    example transition publish: draftNote -> status = "published", version = 1
    rejects transition rewind: { draftNote with status = "archived" } -> status = "draft"
    example read memberCanRead: user = "u1", row = draftNote, db memberships = [{ orgId = 10, userId = "u1" }]
    rejects read outsiderBlocked: user = "u2", row = draftNote, db memberships = [{ orgId = 10, userId = "u1" }]

  invariant allTablesHaveRead: all t in tables: t.hasReadPolicy
```

**Core `database` rules:**

- **Default-DENY policies:** Any omitted `policy` for `read`, `insert`, `update`, or `delete` compiles to `False` and `USING (FALSE)` in Postgres RLS. For unrestricted tables, explicitly write `policy read, write requires true`, where `write` expands to `insert, update, delete`.
- **SQL type mapping:**
  - `Nat` and `Int` map to `BIGINT`, and `Nat` adds a `>= 0` check constraint.
  - `Bool` maps to `BOOLEAN`, `Float` to `DOUBLE PRECISION`, `Bytes` to `BYTEA`, `Timestamp` to `TIMESTAMPTZ`, `Uuid` to `UUID`, and `Json` to `JSONB`.
  - `Vector(N)` maps to `VECTOR(N)` and enables the `vector` extension automatically.
  - `T[]` maps to a PostgreSQL array.
  - `String`, `Date`, and unit `enum` map to `TEXT`, with unit enums adding an `IN (...)` check constraint.
- **Index methods:** `btree` is the default. Other methods are `gin`, `trgm` enabling `pg_trgm` on `String` columns, `search[(lang)]` on `String` columns defaulting to `english`, and `hnsw[(cosine|l2|ip)]` or `ivfflat[(cosine|l2|ip)]` on a single `Vector(N)` column. Encrypted columns cannot be indexed.
- **Foreign keys:** `references tbl(col) [on_delete cascade | set_null | restrict]`.
- **Encrypted columns:** `encrypted(String | Bytes, key = secret("..."), prevKeys = [...])[?]` uses AES-256-GCM with random nonces. Encrypted columns cannot be used in `.where`, `.orderBy`, `.groupBy`, `.distinct`, indexes, or compound updates like `+=`, `-=`, or `*=`. Use `.selectMeta()` or `.findOneMeta()` to return `Db.tbl.Meta` with only unencrypted columns, or use `.columns(...)` to avoid decryption.
- **PostgreSQL RLS DAG check:** Cross-table `any a in tbl:` compiles to SQL `EXISTS` under `FORCE ROW LEVEL SECURITY`. Cycles in RLS read graphs and references to tables without `policy read` fail at compile time. Keep membership and role tables as Layer-0 leaves, or opt into two-role `migration_url`.
- **Opt-in two-role `migration_url` (`SECURITY DEFINER`):** Add `migration_url secret("MIGRATION_DATABASE_URL")` (or `migration_url local`) to a `database` block to separate the table-owner migration role from the `NOBYPASSRLS` runtime role. Cross-table `database` `fn` helpers compile to locked-down `SECURITY DEFINER` SQL functions (`SET search_path = pg_catalog, public`, `REVOKE ALL ... FROM PUBLIC`), allowing self-referencing RLS and `Snap`-accurate reads of default-deny tables while `qed migrate` and startup checks fail closed if the runtime role owns tables or has `BYPASSRLS`.
- **Policy context helpers:** `ctx.userId`, `ctx.principal`, `ctx.claim("k")`, `ctx.hasClaim("k", "v")`, `ctx.isAuthenticated`, `ctx.isSession`, and `ctx.emailVerified`.
- **Database meta-invariants:** `secrets` and `tables`. Each `TableMetaInfo` exposes `name`, `metaColNames`, `policies`, `hasReadPolicy`, `hasInsertPolicy`, `hasUpdatePolicy`, `hasDeletePolicy`, and `hasWritePolicy`. Table-level meta-invariants can inspect `metaColNames` and `policies`.
- **Generated items:** `Db.<table>` row structs, `Db.<table>.Meta` for tables mixing encrypted and plain columns, `Db.Tx` typed transaction tokens for helper functions, `Db.config`, `Db.ddl`, `Db.rlsDdl`, `Db.ensureSchema`, `Db.secrets`, and `Db.tables`.

### 7.4 Database Query Builder

Every database call inside a `server` or `service` requires `await` and ends with `?` or `catch err:`. Chain modifiers before a terminal operation:

```lean
-- Select, findOne, projection, locking, and vector or FTS scoring
let rows  = await db.notes.where(r => r.orgId == oid).orderBy(["-version", "id"]).limit(20).offset(0).select()?
let one   = await db.notes.where(r => r.id == nid and r.ownerId == uid).findOne()?
let meta  = await db.notes.where(r => r.orgId == oid).selectMeta()?         -- skips decryption; no_decrypt safe
let cols  = await db.notes.where(r => r.id == nid).columns(["id", "title"]).findOne()?  -- returns (Nat, String)?
let locked = await db.notes.where(r => r.id == nid).forUpdate(skipLocked = true).findOne()?  -- tx-only; also nowait = true
let ranked = await db.notes
  .where(r => r.orgId == oid and r.search(["title", "body"], q))
  .withScore(r => r.searchRank(["title", "body"], q))
  .orderBy(r => -r.searchRank(["title", "body"], q))
  .limit(10).select()?                                                      -- returns (Note, Float)[]
let nearest = await db.notes
  .where(r => r.orgId == oid)
  .withScore(r => r.emb.cosineDistance(vec))
  .orderBy(r => r.emb.cosineDistance(vec))
  .limit(5).select()?

-- Aggregates and GROUP BY / HAVING
let n      = await db.notes.where(r => r.orgId == oid).count()?
let dCount = await db.notes.where(r => r.orgId == oid).columns("ownerId").distinct().count()?
let total  = await db.orders.where(r => r.orgId == oid).sum("cents")?       -- also .min, .max, .avg, .arrayAgg, .stringAgg("col", ",")
let byStatus = await db.notes
  .where(r => r.orgId == oid)
  .groupBy("status")
  .having(g => g.count() >= 2)
  .orderBy(g => -g.count())
  .aggregate(g => (g.count(), g.sum("version"), g.countWhere(r => r.version > 0), g.sumWhere("version", r => r.version > 0)))?

-- Window functions and QUALIFY
let topPerOrg = await db.notes
  .where(r => r.ownerId == uid)
  .window(w => (w.rowNumber(partitionBy = "orgId", orderBy = "-version"), w.lag("version", partitionBy = "orgId", orderBy = "id", offset = 1)))
  .qualify((r, rn, prev) => rn <= 3)
  .select()?                                                                -- rowNumber, rank, denseRank, count, sum, avg, min, max, lag, lead

-- Joins and CTE subqueries; foreign keys auto-detect, or use from/on/as for custom joins
let joined = await db.notes.as("n")
  .where(r => r.ownerId == uid)
  .leftJoin(authors, a => a.active == true, on = (n, a) => n.authorId == some(a.id))
  .orderBy("-authors.name nulls_last")
  .select()?                                                                -- leftJoin -> (Note, Author?)[], join -> (Note, Author)[], fullJoin -> (Note?, Author?)[]
let withCte = await db.orgs.as("o")
  .where(o => o.ownerId == uid)
  .leftJoin(db.notes.where(n => n.ownerId == uid).groupBy("orgId").count(), as = "nc", on = (o, nc) => o.id == nc.orgId)
  .select()?

-- Recursive CTEs and set operations
let tree = await db.nodes
  .where(r => r.id == rootId)
  .recurse(on = (cur, next) => next.parentId == some(cur.id), where = next => next.ownerId == uid, maxDepth = 32)
  .select()?
let combined = await db.notes.where(r => r.status == "draft").columns("id")
  .union(db.notes.where(r => r.status == "published").columns("id"))        -- also .unionAll, .intersect, .except
  .orderBy("id").select()?

-- Writes and transactions
await db.notes.insert(id = 1, orgId = oid, ownerId = uid, title = t, body = b, secret = s, status = "draft", tags = [], version = 0)?
let inserted = await db.notes.where(r => any m in memberships: m.orgId == r.orgId and some(m.userId) == ctx.userId).insertOrIgnore(row, on = "id")?
let batch = await db.notes.insertMany(rows)?                                -- also .insertManyOrIgnore(rows, on = "id")
let upserted = await db.notes.where(r => r.ownerId == uid).upsert(row, on = "id")?
let updated = await db.notes
  .where(r => r.id == nid and r.ownerId == uid and r.version >= 1)
  .updateOne(r => { title = newTitle, version += 1 })?                      -- atomic +=, -= proving Nat non-underflow, *=; also .update(...) -> Row[]
let deletedCount = await db.notes.where(r => r.id == nid and r.ownerId == uid).delete()?

db.transaction as tx:                                                       -- as tx optional; pass tx to helper fn foo(tx: db.Tx)
  let n = await tx.notes.where(r => r.id == nid and r.ownerId == uid).forUpdate().findOne()?
  await tx.notes.where(r => r.id == nid and r.ownerId == uid).updateOne({ version += 1 })?
```

**Expressions supported inside SQL `.where`, `.orderBy`, `.having`, `.set`, and `.withScore`:**

- Comparisons `==`, `!=`, `<`, `<=`, `>`, `>=`, null checks `== none` and `!= none`, `some(x) == r.optCol`, membership `r.col in xs`, `not in`, `xs.contains(r.col)`, coalesce `r.optCol ?? fallback`, booleans `and`, `or`, `not`, and arithmetic `+`, `-`, `*`, `-x`.
- Strings: `.length`, `.toLower()`, `.toUpper()`, `.startsWith(s)`, `.endsWith(s)`, `.contains(s)`, `.like(pat)`, `.ilike(pat)`, `.matches(rx)`, `.imatches(rx)`, trigram `.similar(s)`, `r.col.search(q[, "english"])`, `r.search(["c1", "c2"], q[, lang])`, and `.searchRank(...)`.
- JSONB: `.getText("k")`, `.hasKey("k")`, and `.contains(jsonVal)`.
- Arrays: `.size`, `.contains(elem)` or `elem in r.arr`, `.containsAll(arr)`, and `.overlaps(arr)`.
- Vectors: `.cosineDistance(v)`, `.l2Distance(v)`, and `.innerProduct(v)`.
- Bytes: `.size`.
- Cross-table predicates: `any a in siblingTable: ...`, lowered to SQL `EXISTS`.
- Conditionals: `if cond: a else: b`, `a if cond else b`, and `if let some(v) = outerOpt: ... else: ...`.
- Null ordering in `orderBy`: `"-deletedAt nulls_last"` and `"rank nulls_first"`.

### 7.5 Servers and Reusable Services

```lean
service BillingSvc:                                     -- reusable stateless backend module; no state or use auth
  use db : AppDb
  let stripeKey = secret("STRIPE_KEY")
  read_only fn getBalance(orgId: Nat) -> Nat!:
    requires auth
    return await db.orgs.where(r => r.id == orgId).sum("cents")?
  invariant noSecretsLeaked: "STRIPE_KEY" in secrets
  example balanceCheck:
    with user = "u1"
    with db db.orgs = [...]
    call getBalance(1)
    expect ok(0)

server [stateless] AppServer:                           -- stateless forbids in-memory state and enables multi-region deploy
  use auth : AppAuth
  use db   : AppDb
  use bill : BillingSvc
  let appUrl = env("APP_URL", "https://app.example.com") -- infallible String; never added to secrets
  let webhookSec = secret("WEBHOOK_SECRET")              -- redacted Secret; required at runtime and added to secrets
  state reqCount [: Nat] = 0                             -- type annotation is optional when inferred from initializer

  invariant nonNeg: reqCount >= 0
  invariant mono:   reqCount >= old(reqCount)
  invariant authMut: mutating reqCount requires ctx.userId != none
  invariant allMutAuthed: all r in rpcs: r.isReadOnly or r.requiresAuth

  before:                                               -- runs before every RPC, WebSocket, and HTTP route
    if ctx.header("x-blocked") == some("1"): return fail(403, "blocked")

  onCreateAccount(user):                                -- requires use auth
    pass
  onSignIn(user):
    pass

  -- Private helper fn; may take tx: db.Tx to run inside caller's transaction
  [read_only] fn findOwned(id: Nat, tx: db.Tx) -> AppDb.notes?!:
    requires auth(user)
    return await tx.notes.where(r => r.id == id and r.ownerId == user.id).findOne()?

  -- Client-callable Protobuf RPC
  [read_only] rpc getNote(id: Nat) -> AppDb.notes?!:
    requires auth(u)                                    -- explicit binder u : AppAuth.User when use auth is set, else u : String
    ensures if let some(n) = result: n.id == id
    no_db_write, no_http
    return await db.notes.where(r => r.id == id and r.ownerId == u.id).findOne()?

  rpc createNote(title: String, body: String) -> Nat!:
    requires auth, 1 <= title.length <= 200, 1 <= body.length <= 10000
    let id = Time.nowMs()                               -- fast local effect; do not await
    await db.notes.insert(...) ?
    reqCount += 1                                       -- single post-await region: automatically atomic
    return id

  -- Typed domain errors in RPCs; cannot mix with untyped fail(msg)
  rpc purchase(qty: Nat) -> Nat!:
    requires auth, 1 <= qty <= 10
    if qty > 5: return fail(.limitExceeded, "max 5")
    return qty

  -- Custom HTTP routes: get, post, put, patch, delete
  post "/webhooks/stripe":
    requires system("stripe", stripe = webhookSec, header = "stripe-signature", tolerance = 5m)
    -- Other system authenticators:
    --   hmac_sha256 = sec, header = "x-hub-signature-256", prefix = "sha256="
    --   secret = sec, header = "x-cron-key"
    --   bearer = sec
    setCookie("sid", "val", maxAge = 1h, secure = true, httpOnly = true, sameSite = "Lax")
    clearCookie("old_sid")
    return json({ ok = true }, status = 200)            -- helpers: text, json, html, redirect, bytes

  -- Server-Sent Events route
  stream "/events":
    requires auth
    send("hello", event = "greeting", id = "1", retry = 3s)

  -- WebSocket channel
  channel room(code: String) -> PublicEv:
    requires auth, 1 <= code.length <= 32
    ensures event.code == code
    reconnect backoff(500ms, 30s, none)
    project(raw: RawEv):                                -- optional per-subscriber projection running per viewer
      if ctx.userId.getD("") in raw.hiddenFrom:
        ensures result.secret == none
        blindTo raw.secret
      return ...
    on_join -> PublicEv[]:                              -- optional snapshot delivered to on_join(snap) on client
      return []
    on_send(msg: String):
      requires 1 <= msg.length <= 500
      room.emit(code, ...)                              -- emits to channel and proves ensures
    on_leave:
      pass

  -- Background scheduled job with units ms, s, m, h; runs as .system "<Srv>.<job>"
  every 60 s cleanup -> Bool:                           -- returning true runs next batch immediately; false sleeps
    return false

  -- Kernel-verified server tests (one-liner or indented Arrange / Act / Assert block)
  example healthOk: get "/health" -> status == 200
  example stripeWebhook:
    with now = 1700000000000
    with env "WEBHOOK_SECRET" = "whsec_test"
    with user = "u1"                                    -- also: with user = none, with role = "admin", with principal = .system "cron", with session = true
    with header "x-custom" = "1"
    with query = "a=1"
    with body = "{\"ok\":true}"
    with http POST "https://api.example.com/charge" => 200 "{\"id\":\"ch_1\"}"  -- or => error(500, "err")
    with proc "git" => 0 "abc123"
    with file "/tmp/a.txt" = "hi"
    with db db.notes = [AppDb.notes.draftNote]
    call createNote("Hi", "Body")                       -- or post "/webhooks/stripe" / get "/..."
    expect ok                                           -- or expect ok(val), expect error, expect error(401), expect error(.tag[, "msg"]), expect error("msg"), expect status == 200
    expect http_calls == 0 and db_queries >= 1 and db_count("notes") == 2 and state.reqCount == 1
```

**Core `server` rules:**

- **Concurrency and `atomic:`:**
  - When all in-memory `state` accesses in a handler lie in a single unambiguous effect-free section (including synchronous handlers, handlers with local effects before/after state, read-only snapshots before `await`, or a single state region after `await`), Qed executes that section atomically without requiring `atomic:`.
  - Explicit `atomic:` blocks are required when state is accessed on both sides of an `await` or server effect (preventing silent TOCTOU races), mutated before a fallible `await` or inside `db.transaction:` (making non-rollback commits explicit), accessed inside an `await`-containing `for` loop, or mixed with `await` across a state-guarded branch. `await` and server effects are always forbidden inside `atomic:`.
  - If a handler has no `await` or server effects, omit `atomic:`. The compiler rejects redundant `atomic:` blocks in synchronous RPCs because the entire handler already executes atomically.
- **Transaction restrictions:** Inside `db.transaction [as tx]:`, Qed forbids nested transactions, outbound HTTP via `external`, `Webhook`, or `Http`, `Db.postgres`, `ch.emit`, `setCookie`, `clearCookie`, `send`, `Time.sleep*`, `Fs.*`, `Proc.*`, and queries on a different database. Bare in-memory `state` mutations are also rejected inside `db.transaction:` because in-memory state does not roll back when SQL rolls back (move the update after the transaction, or wrap it in an explicit `atomic:` block if immediate commit is intentional).
- **Error propagation:** Every fallible `await` must either end with `?` to propagate errors automatically, bind via `let x = await ... catch err: ...` or `let x = await ... catch: case ...:` (matching `ApiError` or custom `Except E A` error constructors), or be returned directly.
- **Contracts:** Handlers support `requires`, `ensures`, `ensures_fails [code]`, effect bans `no_http`, `no_decrypt`, `no_crypto`, `no_db_write`, `no_proc`, and `no_fs`, `blindTo`, and conditional `if cond: <contracts>` blocks.
- **Auth guard & explicit binding:** Bare `requires auth` enforces `ctx.userId != none` (and proves `1 <= id.length <= 128`) without silently binding any variable in scope. Write `requires auth(name)` to explicitly bind `name : MyAuth.User` when the server declares `use auth : MyAuth`, or `name : String` when no `use auth` is declared or inside a `service`.
- **Server `example` bindings:** Assertions can inspect `result`, `status`, `body` after HTTP routes, `state`, `http_calls`, `http`, `decrypt_calls`, `encrypt_calls`, `db_queries`, `cookies`, `slept_ms`, `proc_calls`, and `db_count("tbl")`.

### 7.6 Pairing Client and Server with `fullstack`

```lean
fullstack MyApp:
  server AppServer
  client AppShell
  title  "My Qed App"
```

`fullstack` proves at compile time that every RPC and WebSocket channel referenced by `client` and its transitive child components exists on `server`. It also generates SSR and RPC closure theorems and verifies that server secrets remain unreachable from client JavaScript.

### 7.7 Verified Cloud Run Deployment with `deploy`

```lean
deploy ProdDeploy:
  app     MyApp                                         -- fullstack, server, or component
  regions [us_central1, europe_west1]
  domain  "app.example.com"                             -- RFC 1123 hostname without scheme, path, or .localhost
  compute performance                                   -- standard, performance, large, or xlarge
  timeout 5m                                            -- 1s to 3600s; units: s, m, h, d
  preview:
    on_pr      true
    subdomain  "preview"                                -- or domain "*.preview.example.com", disjoint from prod domain
    protection team_only                                -- team_only or public; managed auth forbids public
    ttl        7d
  invariant euOnly: all r in regions: r.inEu
  invariant safePreview: preview.protection == team_only and preview.ttl <= 7d
```

- **Valid `regions`:** `us_central1`, `us_east1`, `us_east4`, `us_west1`, `europe_west1`, `europe_west4`, `asia_east1`, and `asia_northeast1`. `r.inEu` is true for `europe_west1` and `europe_west4`.
- **Compute tiers:** `standard` gives 2 GB and 1 vCPU, `performance` gives 4 GB and 2 vCPU, `large` gives 8 GB and 4 vCPU, and `xlarge` gives 16 GB and 8 vCPU.
- **Compile-time safety gates:** Stateful servers without `stateless` are restricted to one region. WebSocket channels require `timeout >= 60s`. Loopback defaults in `env` are rejected. Ephemeral `local` Postgres is rejected in `prod` and `staging`. Managed auth forbids `preview` `protection public` (checked in invariants as `preview.protection == .pub`).
- **Invariant scope:** `regions`, `domain`, `compute`, `timeout`, `preview.protection`, `preview.subdomain`, `preview.host`, `preview.ttl`, plus region, tier, and `team_only` (or `.pub`).

---

## 8. Standard Library

### Pure Modules for Client and Server

- **`Str` and `String`:** `.length`, `.isEmpty`, `Str.trim`, `Str.trimLeft`, `Str.trimRight`, `Str.toLower`, `Str.toUpper`, `Str.startsWith(s, p)`, `Str.endsWith(s, p)`, `Str.contains(s, sub)`, `Str.containsCI`, `Str.like`, `Str.ilike`, `Str.take`, `Str.drop`, `Str.truncate`, `Str.split(s, sep)`, `Str.splitChar(s, c)`, `Str.replace`, `Str.parseNat?`, `Str.parseInt?`, `Str.parseFloat?`, `Str.similar`, `Str.ftsMatch`, `Str.ftsRank`, and `Str.ctEq`.
- **`Array` and `List`:** `.size` on `Array`, `.length` on `List`, `.isEmpty`, `.push(x)`, `.pop`, `.set(i, v)`, `.set!(i, v)`, `.map(f)`, `.filter(f)`, `.filterMap(f)`, `.find?(p)`, `.any(p)`, `.all(p)`, `.contains(x)`, `.containsAll(sub)`, `.overlaps(ys)`, `.dedupBy(k)`, `.sortBy(le)`, `.reverse`, `.toList`, `.toArray`, plus verified `min`, `max`, `sort`, `sortDesc`, `isSorted`, `isSortedDesc`, `isMinOf`, and `isMaxOf`.
- **`Dict` `{K: V}`:** `Dict.empty`, `Dict.ofList`, `.get?(k)`, `.getD(k, d)`, `.insert(k, v)`, `.remove(k)` as an expression or statement, `.contains(k)`, `.keys`, `.values`, `.entries`, `.size`, `.isEmpty`, `.mapValues(f)`, and `.filter(p)`.
- **`Date` and UTC:** `Date.mk?(y, m, d)`, `Date.parse?("YYYY-MM-DD")`, `Date.before(a, b)`, `Date.fromUnixSec(sec)` returning `UtcParts`, `Date.formatDateUtc`, `Date.formatIsoUtc`, `Date.formatUtc`, `Date.formatDuration`, and `Date.formatRelative(nowSec, thenSec)`.
- **`Timestamp`:** `Timestamp.fromEpochSeconds`, `Timestamp.fromEpochMillis`, `Timestamp.fromEpochMicros`, `.toEpochSeconds`, `.toEpochMillis`, `.addSeconds`, `.addMillis`, `.diffSeconds`, `.toIsoString`, and `Timestamp.parse?`.
- **`Uuid`:** `Uuid.nil`, `Uuid.parse?`, and `.raw`.
- **`Vector(N)`:** `Vector.zeros(n)`, `Vector.ofArray?`, `Vector.ofList?`, `Vector.parse?`, `.dot`, `.norm`, `.l2Distance`, `.cosineDistance`, and `.innerProduct`.
- **`Json`:** `Json.parse(s)`, `Json.render(j)`, `Json.object([...])`, `Json.array([...])`, `toJson(v)`, `fromJson(j)`, `.field(k)`, `.get?(k)`, `.str?`, `.bool?`, `.num?`, `.arr?`, `.obj?`, `.strAt?(k)`, `.strAtD(k, d)`, `.boolAt?(k)`, `.natAt?(k)`, `.arrAt(k)`, `.atPath("a.0.b")`, `.pathStr?`, `.pathStr`, `.getText(k)`, `.hasKey(k)`, and `.contains(sub)`.
- **`Base64`:** `Base64.encode`, `Base64.decode`, `Base64.decode?`, `Base64.encodeUrl`, `Base64.decodeUrl`, `Base64.decodeUrl?`, `Base64.encodeString`, `Base64.decodeString`, and `Base64.decodeString?`.
- **`Proto`:** `Proto.encode`, `Proto.decode`, `Proto.encodeHex`, and `Proto.decodeHex`.

### Server-Only Builtins

Never write `await` on pure crypto or fast local builtins; awaiting them is a compile error.

| Category | Use `await`? | Functions |
|---|---|---|
| **Pure crypto** | No, compile error if awaited | `Crypto.sha256`, `Crypto.sha256Hex`, `Crypto.hmacSha256`, `Crypto.hmacSha256Hex`, `Crypto.constEq`, `hashBearerToken`. Accepts `String`, `Bytes`, or `Secret`. |
| **Fast local effects** | No, auto-hoisted; compile error if awaited | `Time.nowMs()`, `Time.nowSec()`, `Timestamp.now()`, `Random.hex(n)`, `Random.bytes(n)`, `Random.uuid()`, `Uuid.v4()`, `Uuid.v7()`, `newId([pfx, bytes])?`, `mintBearerToken(uid[, ttlSec, secEnv])?` |
| **Sleep** | Yes | `Time.sleep(d)` (takes a `Duration`, e.g. `Time.sleep(250ms)`, `Time.sleep(2s)`) |
| **Filesystem `Fs`** | Yes | `Fs.readBytes(p)?`, `Fs.readText(p)?`, `Fs.writeBytes(p, bs)?`, `Fs.writeText(p, s)?`, `Fs.mkdirAll(p)?`, `Fs.removeAll(p)?`, `Fs.pathExists(p)`, `Fs.mktempDir([pfx])?` |
| **Subprocess `Proc`** | Yes | `Proc.exec(cmd, args[, cwd?, env])? -> ProcOutput`, `Proc.execOk(...) -> String`, `Proc.spawn(...) -> ProcHandle`, `Proc.wait(h[, timeout])? -> ProcOutput?`, `Proc.kill(h)? -> ProcOutput`, and `Proc.execWithHeartbeat(...) -> ProcRunResult` without shell interpolation |
| **Webhooks `Webhook`** | Yes | `Webhook.postJson(url, payload)?`, `Webhook.postBytes(url, mime, bs)?`, `Webhook.postRaw(url, hdrs, bs)?`. Takes an SSRF-guarded `WebhookUrl` from `WebhookUrl.parse?`. |
| **GCP OIDC HTTP `Http`** | Yes | `Http.getOidc(url[, hdrs, aud?])?`, `Http.getOidcString(...)`, `Http.getOidcJson(...)`, `Http.postOidcJson(url, body[, aud?])?` |
| **Dynamic Postgres `Db.postgres`** | Yes, on query methods | `let pg = Db.postgres(url[, ssrf_guard = true][, name = "dynamic_pg"])`. Read-only methods: `pg.listSchemas()`, `pg.listTables(schema)`, `pg.listColumns(sql!"t")`, `pg.listIndexes(...)`, `pg.listKeyColumns(...)`, `pg.listTableStats(...)`, `pg.countRows(sql!"t")`, `pg.selectRows(sql!"t", limit, offset)`, `pg.selectCols(...)`. |
| **`RequestCtx` `ctx`** | No, pure | `ctx.userId`, `ctx.principal`, `ctx.claims`, `ctx.claim(k)`, `ctx.hasClaim(k, v)`, `ctx.isAuthenticated`, `ctx.isSession`, `ctx.emailVerified`, `ctx.header(k)`, `ctx.cookie(k)`, `ctx.query`, `ctx.queryParam(k)`, `ctx.body`, `ctx.parseJson(T)` |
| **`Secret`** | No, pure | `s.expose()`, `s.toUTF8`, `s.isEmpty`. `ToString` and `Repr` always emit `"<redacted>"`, and `Secret` has no JSON, Protobuf, or SQL instances. |

---

## 9. Complete Full-Stack Blueprint

```lean
import Qed
open Qed

auth AppAuth:
  managed [google, github]
  session ttl 2h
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
    requires auth(user)
    ensures all t in result: 1 <= t.title.length <= 120
    return await db.tasks.where(r => r.ownerId == user.id).orderBy("-id").select()?

  rpc create(input: NewTask) -> Nat!:
    requires auth(user)
    let id = Time.nowMs()
    await db.tasks.insert(id = id, ownerId = user.id, title = input.title.val, done = false)?
    return id

  rpc toggle(id: Nat) -> TasksDb.tasks?!:
    requires auth(user)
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
    let _ = await TasksApi.create(input) catch err:
      status = err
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

## 10. Common Pitfalls

1. **Writing `Array T` or `Option T`:** Always write `T[]` and `T?`.
2. **Omitting `mut` on mutating component helpers:** Inside a `component`, plain `fn name(...):` is always pure (defaulting to `-> Unit` when `-> R` is omitted). Declare state-mutating or `await`-using helpers with `mut fn name(...):`.
3. **Awaiting fast local or pure builtins:** Never write `await Time.nowMs()`, `await Random.uuid()`, `await newId()`, or `await Crypto.sha256(...)`. Call them directly without `await`, and append `?` only for `newId()?` and `mintBearerToken(...)?`.
4. **Accessing server `state` across `await` or mutating it before `await` without `atomic:`:** Single unambiguous state sections (e.g., all state updates after `await` or a read-only snapshot before `await`) are inferred automatically. Wrap each critical section in `atomic:` when state is accessed on both sides of `await`, mutated before a fallible `await` or inside `db.transaction:`, or accessed inside an `await` loop; omit `atomic:` in purely synchronous RPCs.
5. **Forgetting `policy` on a `database` `table`:** Omitted policies default to DENY via `False`, causing every query to fail its policy proof. Always declare `policy read` and `policy write`, or individual `insert`, `update`, and `delete` policies.
6. **Putting `<tr>` directly inside `<table>`:** HTML5 validation requires `<tbody>`, `<thead>`, or `<tfoot>` around `<tr>`.
7. **Passing plain strings to `href`, `src`, or `action`:** Use `url("/path")`, `url("https://...")`, a `Router` value, or `Auth.loginUrl(...)`.
8. **Using `catch err:` on a component RPC with typed errors or `Option`:** Both `component` and `server` support `catch err:` and `catch: case ...:`, but in `component`, `catch err:` is allowed only when the RPC has no `fail(.tag)` variants and does not return `T?`. Otherwise use `catch:` with explicit `case .tag:` / `case .none:` / `case .failed(e):` arms.
9. **Forgetting `if user.isSome:` before auth-protected calls:** The client must prove every server `requires` precondition, including `user.isSome` and parameter bounds, at the call site.
10. **Mutating a `let` variable:** Use `let mut x = ...` for mutable locals. `let x = ...` is immutable.
11. **Mixing typed and untyped `fail` in one RPC:** Use `fail(.tag[, msg])` everywhere in a given `rpc`, or `fail(code, msg)` and `fail(msg)` everywhere. Typed `fail(.tag)` is valid only in `rpc`, not helper `fn` or `service` `fn`.
12. **Placing non-proof clauses after `view:`:** Only `invariant` and `example` may follow `view:` in a `component`.
13. **Putting `requires` or `ensures` after statements:** All contracts, including `requires`, `ensures`, `blindTo`, `no_*`, and `if:` contract blocks, must come at the top of the body before the first executable statement.
14. **Calling `query` on a mutating RPC:** `query` accepts only read-only RPCs. Mark read-only database RPCs with `read_only rpc` when needed.
15. **Multi-region `deploy` on a stateful server:** Remove in-memory `state` or mark `server stateless` and move state into `database` before listing multiple `regions`.
16. **Expecting bare `requires auth` to bind `user` or `uid`:** Bare `requires auth` only enforces authentication (`ctx.userId != none`) without injecting a variable. Write `requires auth(user)` (or `requires auth(uid)`) when you want the authenticated user/id bound in scope.
17. **Passing a fallback to `secret(...)` or omitting the default on `env(...)`:** `secret("KEY")` takes strictly one argument (no hardcoded defaults); `env("KEY", "default")` takes strictly two arguments and is always an infallible `String`.
18. **Mixing a single element and a `<>...</>` fragment in `if`/`else` JSX:** Both branches of `{if c: a else: b}` must have the same type, either both single `Html` elements or both `<>...</>` fragments.
19. **Confusing `role` and `ariaRole` in JSX:** `role="x"` sets `data-role="x"` for Qed view invariants; use `ariaRole="dialog"` for WAI-ARIA `role`.
