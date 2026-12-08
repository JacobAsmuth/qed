# Qed

**A full-stack web framework where the compiler proves your app's behavior, not just its types.**

Qed embeds a Python-esque web language covering JSX components, scoped CSS, schemas, routing, and an optional native server inside [Lean 4](https://lean-lang.org). You write behavioral invariants alongside your components, forms, styles, and server handlers, and Lean's kernel checks that they hold across all state transitions and inputs at compile time.

- **JavaScript in the browser:** Proofs live in Lean's `Prop` universe and are erased at compile time, emitting standard ES modules.
- **Opt-in proofs, ASCII syntax:** Arithmetic, boolean, `Option`, and view invariants are proved automatically; drop into Lean tactics with `prove:` when you want custom domain proofs.
- **Verified builds:** `qed check` checks the compiled environment against Lean's standard axioms and rejects `sorry`, `admit`, `native_decide`, and `unsafe` code.

[See it in action](#see-it-in-action) · [How it works](#how-it-works) · [Get started](#get-started) · [Examples](Examples/README.md)

---

## See it in action

### 1. State rules that can't be bypassed

Here is a quantity picker (`App.qed`) whose `inRange` invariant keeps `quantity` between `1` and `10`:

```qed
component Quantity:
  state quantity = 1
  action increase:
    if quantity < 10: quantity += 1
  action decrease:
    if quantity > 1: quantity -= 1
  invariant inRange: 1 <= quantity <= 10
  view:
    <div>
      <button onClick={.decrease}>-</button>
      <span>{quantity}</span>
      <button onClick={.increase}>+</button>
    </div>
```

If you forget the `if quantity > 1:` guard in `decrease`, or add a new action later that can underflow `quantity`, compilation fails and points to the exact branch:

```text
Invariant `Quantity.inRange` failed in `Quantity.update`:
  • action `decrease` must satisfy:  1 <= quantity - 1 and quantity - 1 <= 10

Hint: Guard the failing branch with `if ...:`, fix the update, or weaken the invariant.
```

Qed checks that `inRange` holds on the initial state, across every action, and across SSR dehydration and rehydration. For properties like ID uniqueness across arrays, you can lift child invariants with `forEach` or supply a short Lean proof with `prove:`. See [Invariants and proofs](docs/language-reference.md#6-invariants-view-predicates-and-proofs) in the language reference.

---

### 2. Server auth, race-free `await`, and client-server contracts

With `server` and `fullstack`, the same compile-time guarantees extend across backend state, external HTTP calls, and binary Protobuf RPCs, using the same Python-esque syntax on both client and server:

```qed
external PaymentApi:
  base "https://payments.example.com"
  post "/charge" charge(amount: Nat) -> Bool

server Store:
  state stock       : Nat = 10
  state totalOrders : Nat = 0

  invariant maxStock: stock <= 10000
  invariant ordersMonotonic: totalOrders >= old(totalOrders)
  invariant authStock: mutating stock requires ctx.userId != none

  rpc placeOrder(qty: Nat) -> Nat!:
    requires ctx.userId != none
    requires 1 <= qty <= 10
    ensures result <= 10000
    await PaymentApi.charge(qty)?
    if stock < qty: return fail(.outOfStock)
    stock -= qty
    totalOrders += 1
    return stock
```

```qed
component Checkout:
  session user
  state lastRemaining : Nat = 0
  state status        = ""
  invariant validRemaining: lastRemaining <= 10000

  action buy(qty: Nat):
    if user.isSome and 1 <= qty <= 10:
      let rem = await Store.placeOrder(qty) catch:
        case .outOfStock: status = "Out of stock"; return
        case .failed(err): status = err; return
      lastRemaining = rem
      status = f"Left: {rem}"
```

- **Auth & monotonic state:** `mutating stock requires ctx.userId != none` rejects any endpoint that could modify `stock` without an authenticated user; `old(totalOrders)` proves `totalOrders` can never decrease.
- **No TOCTOU races across `await`:** Qed automatically executes unambiguous single-region state accesses atomically (never holding locks across `await`), and rejects handlers that access state across `await` or mutate state before a fallible `await` unless each critical section is explicitly marked with `atomic:`.
- **End-to-end `requires` & `ensures`:** Calling `Store.placeOrder(qty)` proves session auth and parameter preconditions at the client call site. Server `ensures` postconditions are re-checked on incoming wire bytes and feed directly into client component invariants.
- **Typed errors, optimistic UI & reactive queries:** `fail(.tag)` enforces exhaustive `await ... catch:` handling; `await ... predict` gives verified optimistic updates with automatic rollback on failure; `query` declarations enforce read-only endpoints with SSR preloading and stale-response rejection; `fullstack` proves every client RPC targets a mounted server method while keeping server secrets out of client JS.

See [CloudBooks](Examples/CloudBooks.qed) for a complete full-stack app, and [LiveRoom](Examples/LiveRoom.qed) for multiplexed & third-party WebSockets.

---

### 3. Verified databases and row-level policies

A `database` block declares your connection, tables, column constraints, row-level access policies, and state transitions in one place:

```qed
database NotesDb:
  url secret("DATABASE_URL")
  dev local

  table notes:
    id      : Nat    primaryKey
    ownerId : String immutable where 1 <= ownerId.length <= 64
    body    : String           where 1 <= body.length <= 2000
    version : Nat
    status  : String

    policy read, write requires some(row.ownerId) == ctx.userId
    invariant versionUp:  row.version >= old(row.version)
    invariant statusFlow: transition row.status: "draft" -> "published" -> "archived"
```

```qed
server NotesApi:
  use db : NotesDb

  rpc getNote(noteId: Nat) -> NotesDb.notes?!:
    requires auth(uid)
    return await db.notes.where(r => r.id == noteId and r.ownerId == uid).findOne()?

  rpc publishNote(noteId: Nat) -> NotesDb.notes?!:
    requires auth(uid)
    return await db.notes
      .where(r => r.id == noteId and r.ownerId == uid and r.status == "draft")
      .updateOne(r => { status = "published", version = r.version + 1 })?
```

If an endpoint reads, updates, or deletes a row without proving the table's `policy`, such as forgetting `r.ownerId == uid` in `getNote`, compilation fails:

```text
Database read policy `NotesDb.notes.read` failed in `getNote → NotesDb.notes.findOne`:
  • must prove: some ownerId = ctx.userId

Hint: Ensure `.where(r => ...)` (together with `requires` / `if` guards) implies `some(row.ownerId) == ctx.userId`.
```

- **Row-level policies:** `policy read` / `write` / `insert` / `update` / `delete` are checked on every query against `ctx` and `row`.
- **Column & transition checks:** Column `where` rules, `immutable` fields, `old(...)` invariants, and `transition` rules are proved on every `insert` and `update`, and `where` constraints connect through `requires` back to client RPC callers.
- **Parameterized queries:** Query values are always sent as bound parameters, never interpolated into SQL strings.
- **PostgreSQL-native:** Production runs on PostgreSQL over Qed's verified v3 wire protocol with automatic migrations and `FORCE ROW LEVEL SECURITY`. Local development and tests using `dev local` or `local` auto-manage an isolated local PostgreSQL 19 server with identical RLS enforcement.

See [DbChecks](QedTests/DbChecks.lean) for positive and negative compile-time examples.

---

### 4. One schema for forms, validation, and wire codecs

```qed
schema Order:
  name        : String where name.length >= 1
  quantity    : Nat    where 1 <= quantity <= 10
  acceptTerms : Bool   where acceptTerms
```

From this single `schema`, Qed generates:

- `Order.Draft` for editable, possibly incomplete UI input.
- `<Order.Form onSubmit={.submit}/>`, whose submit button stays disabled until the draft satisfies every `where` rule and passes the validated `Order` directly to `onSubmit`.
- `Order.parse`, returning `Order?` where every field carries a compile-time proof of its constraints.
- Matching JSON and binary Protobuf codecs that enforce the exact same rules on the wire.

See [Signup](Examples/Signup.qed) and [Bookshelf](Examples/Bookshelf.qed) for complete schema-backed forms. Schemas also accept context parameters like `schema Appt(today: Date):` for rules checked against live state.

---

### 5. Valid HTML, scoped CSS, and styling invariants

Every `component` verifies its JSX view at compile time, rejecting invalid HTML5 tag nesting, unsafe tags, inline `on*` handlers, and untyped URLs.

Scoped `style` blocks validate CSS properties and values at compile time, support typed design tokens with light and dark WCAG contrast proofs, and let view invariants enforce styling rules across every UI state:

```qed
style enabledStyle:
  background-color: #2563eb
  color: #ffffff
  cursor: pointer

style disabledStyle:
  background-color: #e5e7eb
  color: #6b7280
  cursor: not-allowed

component ModeButtons:
  state editing = false
  invariant modeExclusive: exactlyOne("edit", "save", enabledStyle, disabledStyle)
  view:
    <div>
      <button testId="edit" disabled={editing} onClick={() => editing = true}
        style={disabledStyle if editing else enabledStyle}>Edit</button>
      <button testId="save" disabled={not editing} onClick={() => editing = false}
        style={enabledStyle if editing else disabledStyle}>Save</button>
    </div>
```

Each `style` compiles to a scoped, build-time-extracted class. The `exactlyOne` invariant proves that in every reachable state, one button carries `enabledStyle` and the other carries `disabledStyle`; styling both identically or leaving one unstyled fails the build. See [Verified styling](docs/language-reference.md#5-verified-styling) in the language reference.

---

## How it works

`qed build` writes build outputs to `dist/`:

- **Frontend:** JavaScript ES modules and extracted CSS. Proofs are erased at compile time so no Lean ships to the browser.
- **Native server:** A compiled `server` binary serving static assets, in-memory SSR, RPCs, WebSockets, and PostgreSQL databases.

See [How Qed works](docs/architecture.md) and [Rendering & DOM proofs](docs/rendering.md) for the compilation pipeline and proof architecture.

---

## Get started

**Install via npm** (macOS `arm64`/`x64` and Linux `x64`/`arm64`; requires Node.js 18+ and `curl`, no Rust toolchain required):

```bash
npm install -g @qed-lang/cli
qed new myapp
cd myapp
qed dev
```

Or scaffold a project directly with `npm create qed myapp`. On first run (or via `qed setup`), `qed` installs `elan` if missing and downloads the SHA-256-verified prebuilt Qed SDK into `~/.qed/`.

Open **http://localhost:8000** to see the `Quantity` app running with live reload. If an invariant fails during `qed dev`, the rebuild stops with the exact proof goal while the dev server keeps serving the last working build.

### Build from source

To install from `main` instead of prebuilt release artifacts (requires Bash, Git, and `curl`; installs `elan` and `rustup`/`cargo` if missing):

```bash
curl -sSfL https://raw.githubusercontent.com/JacobAsmuth/qed/main/install.sh | bash
export PATH="$HOME/.elan/bin:$HOME/.qed/bin:$PATH"
```

### Editor support

Qed includes a built-in Language Server (`qed lsp`) providing live proof diagnostics, Qed-formatted hover types, proof-goal inspection for `prove:` blocks, go-to-definition, completions, quick fixes, formatting (`qed fmt`), and document symbols for `.qed` files, plus a VS Code extension in [editors/vscode](editors/vscode) with a standalone TextMate grammar ([qed.tmLanguage.json](editors/vscode/syntaxes/qed.tmLanguage.json)) and snippets. See [Editor setup](docs/editors.md) for VS Code, Neovim, Zed, Helix, and Emacs configuration.

### CLI commands

```bash
qed setup      # download and cache elan + the prebuilt Qed SDK
qed lsp        # start the Qed Language Server (stdio JSON-RPC)
qed fmt        # format .qed files (supports --check and --stdin)
qed check      # verify all proofs, axioms, and client-isolation checks
qed build      # production client bundle and native server → dist/
qed start      # serve the production build (default: dist/)
qed test       # verify proofs/examples or run native test suites
qed doctor     # inspect local dependencies
qed clean      # remove build outputs
```

Run `qed <command> --help` for per-command flags (for example `qed dev --port 3000 --dev-ext Stripe=http://127.0.0.1:4010`).

---

## Learn more

- **[Language reference](docs/language-reference.md):** Complete grammar, types, `schema`, `router`, `component` & JSX, unified `style` blocks, invariants & `example` traces, `external`, `auth`, `database`, `server`, `fullstack`, `deploy`, and stdlib.
- **[Editor setup](docs/editors.md):** VS Code extension, Proof Goals panel, formatting, and Neovim / Zed / Helix / Emacs LSP configuration.
- **[Example tour](Examples/README.md):** Seven progressive examples: [Counter](Examples/Counter.qed), [Todo](Examples/Todo.qed), [Signup](Examples/Signup.qed), [Chat](Examples/Chat.qed), [Bookshelf](Examples/Bookshelf.qed), [CloudBooks](Examples/CloudBooks.qed), and [LiveRoom](Examples/LiveRoom.qed).
- **[How Qed works](docs/architecture.md):** Compilation pipeline, trusted computing base, verification gates, and source map.
- **[Rendering & DOM proofs](docs/rendering.md):** Direct signal updates, keyed reconciliation, and verified memoization.

Standalone `.qed` files require no Lean boilerplate (`qed new` scaffolds `App.qed` directly). Because Qed compiles through Lean 4, you can still drop into `prove:` tactic blocks or `.lean` modules whenever you want custom data structures or domain lemmas. JavaScript interop uses [typed ports](docs/language-reference.md#4-components-and-jsx).

Questions and issues: [GitHub issues](https://github.com/JacobAsmuth/qed/issues).

## License

MIT. See [LICENSE](LICENSE).
