# How Qed Works

Qed is a full-stack web language embedded in [Lean 4](https://lean-lang.org). Instead of bolting static checks onto template strings or maintaining a separate specification language, Qed provides Lean 4 elaborators for `schema`, `router`, `style`, `component`, `external`, `auth`, `database`, `server`, `fullstack`, `deploy`, and JSX. Each block lowers UI views, client state machines, wire protocols, database schemas, and backend handlers into ordinary Lean 4 definitions and proof obligations.

Lean's typechecker and kernel verify your invariants on the exact functions that compile to browser JavaScript and native server machine code. All proofs live in Lean's `Prop` universe and are erased before any executable code is emitted.

## Language Building Blocks

A Qed program is built from declarative blocks that share types and proofs end to end:

| Construct | What you write | What Qed generates and proves |
|---|---|---|
| `schema` | Fields with `where` refinement predicates and cross-field invariants | Editable `Draft`, proof-carrying `Field` records, `<Schema.Form>` with self-hosted draft and validated `onSubmit`, `canSubmit_iff`, plus `LawfulJson` and `LawfulProto` codecs. |
| `router` | Named routes and URL patterns | Inductive route type, `Router` instance, proven `round_trip`, and `isSafeUrl` guarantees for links and navigation. |
| `style` | Scoped CSS blocks, typed design tokens, dark mode, resets, and `@keyframes` | Compile-time-baked scoped CSS classes, WCAG contrast proofs, and `Style.coversAll` completeness invariants, collected into `styles.css` or `<style id="qed-styles">` and queryable by view invariants. |
| `component` | `session`, data and `Html` `prop`s, `bind`, `state`, `ephemeral`, `collection`, `route`, `start`, `port`, `query`, `subscribe`, `action`, `await`/`catch`, `invariant`, and JSX `view` with `{children}` | Typed `Msg`, `init`, `update`, fine-grained `View` template, `App`, SSR `session` hydration, client RPC `requires` proofs, exhaustive domain `catch`, `Html.valid` proof, `Dehydrate` SSR codec, and state and styling invariant proofs. |
| `external` | Base URL, auth schemes, and typed HTTP or WebSocket endpoints | Typed client functions with origin pinning, CRLF-sanitized headers, JSON, Protobuf, and Bytes codecs, and SSRF-guarded `Webhook` calls. |
| `database` | Endpoint config, `table` columns with `where` and `immutable`, row-level `policy` rules, and `old` and `transition` invariants | Typed row structs with JSON and Protobuf codecs, parameterized `SqlQuery` compiler proved injection-free, DDL and Postgres RLS generation, and zero-trust query verification. |
| `server` | `env`, `use db`, `state`, `invariant` rules, and `rpc` or HTTP handlers with `requires`, `ensures`, `atomic`, `fail`, and `await` | Transactional `MonadServer` and `MonadAtomic` handlers, inferred domain error enums, `ProgEnsures` postconditions, Protobuf RPC dispatchers, and proofs of state preservation, auth checks, and linearizability. |
| `fullstack` | A `server` paired with a `client` component or `App` | Typed client-to-server binary Protobuf RPCs under `/_qed/rpc/...`, `rpc_endpoints_valid` and `ssr_rpc_closure_complete` closure theorems, client-leak isolation, and a unified native server and client build. |

For complete surface syntax covering components, styling, invariants, databases, servers, and deployment, see the [Language Reference](language-reference.md).

## Two Execution Targets from One Source

Qed compiles client and backend code through separate pipelines while enforcing `verifyNoServerLeakInClient`. This check forbids server secrets, database configs, state boxes, and handlers from entering client JavaScript.

```text
Lean app: schemas, routers, components, and optional external/database/server/fullstack blocks
   |
   +--> Client bundle: qedjs lowers Lean.IR -> typed JS AST
   |       +--> app.mjs + runtime/qed_rt.mjs, qed_dom.mjs, qed_host.mjs
   |
   +--> Native server binary: Lean C backend + rust/qed_server
           * Static assets + /_qed/health
           * In-memory SSR via App.ssrRenderNativeBytes
           * /_qed/rpc/<Server>/<fn> binary Protobuf RPCs
           * /_qed/ws/<Server> multiplexed RFC 6455 WebSockets
           * PostgreSQL v3 wire protocol with SCRAM-SHA-256 auth and managed local Postgres 17
```

### Browser Rendering and DOM Updates

JSX expressions compile to typed `Html` values and are lifted into `View` templates by [`Qed/View.lean`](../Qed/View.lean). When state changes, the browser driver updates tracked text, attribute, `value`, and `checked` bindings directly through signals. When structural branches or lists change, it falls back to keyed or positional DOM diffing.

See [Rendering Proofs](rendering.md) for how signal templates, `V.memo`, and W3C `insertBefore` reconciliation are proved equivalent to fresh `Html.render`.

### Native Server and In-Memory SSR

For both standalone `component` apps and `fullstack` apps, `qed build` compiles the client to `app.mjs` and links the server through Lean's C backend with the Rust I/O and TLS shim in [`rust/qed_server/`](../rust/qed_server) to produce `dist/server`.

Protocol and policy logic executes in total, verified Lean under `Qed/Server/`:

- HTTP/1.1 parsing and formatting
- Static path traversal and MIME policy
- CSRF and CSWSH origin checks
- SSRF IP CIDR blocking
- RFC 6455 WebSocket framing
- PostgreSQL v3 wire protocol
- GCP RS256 OAuth2 signing and JWT verification

Worker threads run an `SO_REUSEPORT` with `epoll` or `kqueue` socket loop, share state through an `RwLock` `StateBox`, call `external` APIs over an outbound keep-alive `rustls` pool, serve binary Protobuf RPCs and multiplexed WebSockets, and run SSR directly in memory via `App.ssrRenderNativeBytes`. For raw static directories without a `component`, `qed start` runs the same native HTTP/1.1 server directly from the CLI.

Every `component` app synthesizes a verified `Dehydrate` codec automatically so the browser restores server-rendered state without re-fetching startup data. Mark client-only fields with `ephemeral` to exclude them from serialization.

## What Is Proved vs. Trusted

### Checked by Lean's Kernel

- **Component state and rehydration:** Component invariants prove preservation across `init` including mountable components with `prop`s, across every action and `forEach` child collection, and across SSR `Dehydrate` slices via `dehydrate_inv`. At runtime, `App.guardRehydrate` rejects untrusted client payloads that violate the invariant.
- **Server state, contracts, and concurrency:** Server invariants and handler contracts prove initial validity, single-step preservation, two-state `old` monotonicity rules, `mutating ... requires ...` authorization policies, read-only non-mutation, `ensures` postconditions via `ProgEnsures`, and multi-core linearizability via transactional `atomic` blocks with rollback on error.
- **Database and client-server contracts:** Database queries prove parameterized SQL-injection non-interference, row-level `policy` rules, `immutable` columns, and column or transition invariants. Client RPC calls prove server `requires` preconditions and SSR-hydrated `session` auth at every call site, enforce exhaustive `catch` handling of `fail` domain errors, and carry zero-trust re-verified `Ensured` postconditions back into client invariants.
- **Views, HTML5 validity, and XSS closure:** Every `component` proves `Html.valid` automatically. This rejects invalid HTML5 nesting such as `<div>` inside `<p>` or nested `<button>` elements, children inside void elements, forbidden tags like `<script>`, `<base>`, `<object>`, `<embed>`, and `<applet>`, inline `on*` or `srcdoc` attributes, raw markup breakout sequences, and untyped URLs on `href`, `src`, and `action`. Stylesheets prove kernel-reducible `cssHash` scoping and strip `/*` comments along with `<` and `</style` breakout sequences.
- **Isomorphic SSR, DOM driver, and memoization:** Every `Dehydrate` codec proves `round_trip` and `dehydrate_view`, and every component emits `<Comp>.app_view_eq` alongside `canonical_congr_pred` to transport view predicates onto `App.view`. Under [`Qed/Proofs/`](../Qed/Proofs), `DomArena.lean`, `KeyedReconcile.lean`, `ViewPatch.lean`, and `Hydration.lean` prove against a pure `SpecDom` arena model that mounting, patching, `V.forEach` reconciliation, handler retention, text-run hydration, `LawfulKey`-indexed `V.memo` skipping, and SSR rehydration all match `Html.render`.
- **Schemas, routes, and wire codecs:** `schema` proves submit eligibility matches schema validity via `canSubmit_iff`. `router` proves `Router.round_trip` and `isSafeUrl_toURL`. `LawfulJson` and `LawfulProto` prove JSON and Protobuf round-trips, framing non-smuggling, bounded-depth parsing, binary RPC transparency, and full-stack SSR and RPC equivalence.
- **Total execution and JS lowering:** [`Js/Proofs.lean`](../Js/Proofs.lean) proves semantics preservation for constructor layouts, curried closures, non-recursive join-point blocks, tail-call loops and trampolines, `$.memo` thunks, and copy-on-write arrays with `refMark` snapshots.

Always check that an invariant states what you mean. Proving `0 <= quantity` prevents underflow, not ordering more stock than exists. Proving a route valid checks URL well-formedness, not that a resource exists on disk or in a database.

### Trusted Computing Base

Qed trusts the following external components:

- Lean 4's kernel, macro and elaboration hygiene, compiler IR generator, and C backend.
- Pretty-printing the typed JS AST to `.mjs` text in [`Js/Backend.lean`](../Js/Backend.lean).
- The hand-written JS runtime in [`runtime/`](../runtime) and the native Rust I/O and crypto shim in [`rust/qed_server/`](../rust/qed_server) and [`Qed/Server/Prim.lean`](../Qed/Server/Prim.lean).
- Browser DOM and Web APIs, `rustls` and `ring`, PostgreSQL, and the OS kernel.

Because real browsers, network I/O, and OS allocation sit outside pure Lean models, Qed pairs compile-time proofs with native end-to-end integration test suites.

## Verification Gates, Builds, and Tests

Every JS build runs `verifyReachable` and `verifyNoServerLeakInClient` inside [`Js/Backend.lean`](../Js/Backend.lean). Running `qed check` or a production `qed build` executes all five verification gates in [`Cli/Verify.lean`](../Cli/Verify.lean):

1. **Forbidden tactics scan:** Rejects `sorry`, `admit`, and `native_decide` across Lean sources.
2. **Axiom manifest:** Runs `#print axioms` in [`scripts/axioms.lean`](../scripts/axioms.lean) on core framework, JS-lowering, Protobuf, SSR, server, and database theorems.
3. **Kernel environment gate:** `qedjs --verify-env` inspects the transitive closure of compiled declarations in [`Js/VerifyEnv.lean`](../Js/VerifyEnv.lean). It permits only `propext`, `Classical.choice`, and `Quot.sound`, while rejecting custom axioms, `partial`, `unsafe`, `while` or `Lean.Loop.forIn` loops, user `@[implemented_by]`, and unverified `opaque` or `@[extern]` declarations outside `Qed.Dom` and `Qed.Server.Prim`.
4. **Effect coverage:** Verifies every `Cmd` effect emitted in `Qed/` has a handler in [`runtime/qed_host.mjs`](../runtime/qed_host.mjs).
5. **Extern coverage:** `qedjs --check-externs` verifies every reachable `@[extern]` symbol has a matching export in [`runtime/qed_rt.mjs`](../runtime/qed_rt.mjs).

### Development and Production Builds

- `qed dev` watches `.lean` and runtime files, rebuilds into `.qed/dev/`, restarts the native server when present, and reloads the browser on success.
- `qed build` emits content-hashed immutable client assets `app.<hash>.mjs`, `qed_host.<hash>.mjs`, `styles.<hash>.css`, and `qed_manifest.json` alongside `dist/server`.
- `qed start` serves the production build in `dist/` (or a specified static directory).

### Native Test Suites

`qed test` builds and runs the native Lean test runner in [`QedTests/Runner.lean`](../QedTests/Runner.lean) with zero Node.js or Python dependencies:

- [`QedTests/Native/CliScaffold.lean`](../QedTests/Native/CliScaffold.lean): `qed new`, production builds with content-hashed assets, native SSR and static server traversal guards, and kernel and extern verification gates.
- [`QedTests/Native/FullstackRpc.lean`](../QedTests/Native/FullstackRpc.lean): Native Rust and Lean server RFC 9112 framing, concurrent handler pool, auth, expiring tokens and rotation, RS256 OAuth2, TLS and HTTP external calls, SSR, and binary Protobuf RPCs under `/_qed/rpc/...`.
- [`QedTests/Native/Database.lean`](../QedTests/Native/Database.lean): End-to-end PostgreSQL 17 integration tests running compiled server binaries and direct DB suites with SCRAM-SHA-256 auth, restart durability, `FORCE ROW LEVEL SECURITY` isolation, migrations, encrypted columns, and client leak checks.
- [`QedTests/Native/WebSocket.lean`](../QedTests/Native/WebSocket.lean): RFC 6455 multiplexed server channels, CSWSH origin enforcement, cross-worker broadcasts, and transactional `emit` rollback.
- Pipeline benchmarks live in [`Bench/`](../Bench) via `lake exe bench`.

## Source Map

| Path | Purpose |
|---|---|
| [`Qed.lean`](../Qed.lean) | Public framework umbrella. Omits browser-only `Qed.Dom` and `Qed.Driver` and C-linked `Qed.Server.Native` so user modules target both JS and native servers. |
| [`Qed/Html.lean`](../Qed/Html.lean) · [`Qed/Jsx.lean`](../Qed/Jsx.lean) · [`Qed/Notation.lean`](../Qed/Notation.lean) | Typed `Html`, `Attr`, and `Url` virtual DOM, static `Html.valid` HTML5 and XSS rules, JSX syntax, and attribute and event helpers. |
| [`Qed/Style/`](../Qed/Style) | Unified `style` DSL covering scoped CSS, typed design tokens, dark mode, resets, and `@keyframes`, plus WCAG contrast proofs and stylesheet rendering. |
| [`Qed/View.lean`](../Qed/View.lean) · [`Qed/Render.lean`](../Qed/Render.lean) · [`Qed/Diff.lean`](../Qed/Diff.lean) | Fine-grained `View` templates, template lifting, tail-recursive `@[csimp]` HTML rendering, and keyed and positional diffing via `diff_apply`. |
| [`Qed/Dom.lean`](../Qed/Dom.lean) · [`Qed/Driver.lean`](../Qed/Driver.lean) · [`Qed/Proofs/`](../Qed/Proofs) | Total `MonadDom` interface, imperative browser driver in `Qed/Driver/`, and `SpecDom` refinement proofs covering `DomArena`, `ViewPatch`, `KeyedReconcile`, and `Hydration`. |
| [`Qed/Runtime.lean`](../Qed/Runtime.lean) · [`Qed/Resource.lean`](../Qed/Resource.lean) · [`Qed/Ssr.lean`](../Qed/Ssr.lean) | `App`, `Cmd` effects, `LocalDef` cells in `Qed/Runtime/`, `Resource`, `Cached`, `<Await>`, `Dehydrate` codecs, breakout-safe document serialization, and JS and native in-memory SSR. |
| [`Qed/Json.lean`](../Qed/Json.lean) · [`Qed/Proto/`](../Qed/Proto) | Total JSON and binary Protocol Buffers parsers and encoders under `Qed/Json/` and `Qed/Proto/` with `LawfulJson` and `LawfulProto` proofs. |
| [`Qed/Date.lean`](../Qed/Date.lean) · [`Qed/Router.lean`](../Qed/Router.lean) · [`Qed/Schema.lean`](../Qed/Schema.lean) | Date utilities, `router` macro with `Router.round_trip`, and `schema` macro under `Qed/Schema/` generating `Field`, `Draft`, `formView`, `canSubmit_iff`, and JSON and Protobuf codecs. |
| [`Qed/Component.lean`](../Qed/Component.lean) · [`Qed/Invariant/`](../Qed/Invariant) | `component` macro under `Qed/Component/`, plus automated state, `forEach`, and view and styling invariant provers under `Qed/Invariant/`. |
| [`Qed/Server/`](../Qed/Server) · [`Qed/Server/Db/`](../Qed/Server/Db) · [`rust/qed_server/`](../rust/qed_server) | `external`, `database`, `server`, and `fullstack` DSLs, invariant provers, HTTP/1.1, WebSocket, and PostgreSQL v3 stack in `Qed/Server/`, and the Rust `epoll`/`kqueue`, `rustls`, and `openat2` shim. |
| [`Js/Backend.lean`](../Js/Backend.lean) · [`Js/VerifyEnv.lean`](../Js/VerifyEnv.lean) · [`Js/Proofs.lean`](../Js/Proofs.lean) · [`Js/Main.lean`](../Js/Main.lean) | Total Lean IR to typed JS AST compiler, `qedjs` CLI, kernel and client-leak gates, and lowering soundness proofs. |
| [`Cli.lean`](../Cli.lean) | `qed` CLI under `Cli/`: `new`, `dev`, `build`, `start`, `check`, `test`, `migrate`, `clean`, Cloud commands, `lsp`, `setup`, and `doctor`. |
| [`runtime/`](../runtime) | Browser runtime ES modules: `qed_rt.mjs`, `qed_dom.mjs`, and `qed_host.mjs`. |
| [`Examples/`](../Examples) · [`QedTests/`](../QedTests) · [`scripts/axioms.lean`](../scripts/axioms.lean) | Guided example apps, compile-time checks, native Lean integration test suites, and the `#print axioms` manifest. |
