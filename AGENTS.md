# Qed Engineering & Anti-Bloat Rules

## 1. Anti-Bloat Development Process (Required on Every Feature)

### Before Writing Code: Search-First Reuse Check
- Before adding any local helper, parser, codec, validator, HTTP/JSON/SQL utility, or test harness helper, search the relevant core modules and sibling files to see what already exists.
- If a helper is missing from the lowest shared layer but needed across 2+ modules, lift a clean general primitive there rather than defining private copies in each caller.
- **Rule of Two**: When adding a second similar flow, protocol, proof, or check, parameterize or table-drive the first instead of copying and mutating it.
- **Avoid sprawl**: Do not create a new `.lean` file or single-use wrapper struct unless module boundaries (such as pure `Qed/` vs `QedElab/` separation, or keeping files under `./scripts/qed check` line-count ceilings) require it. Every extra declaration costs `~61 KB` in Lean's memory floor, and every extra `Lean.*`-importing module adds clean-build overhead.
- **Avoid new environment variables**: Do not introduce a new environment variable unless strictly required by an external runtime, deployment platform, or secret-injection contract. Prefer CLI flags, typed configuration or code arguments, or reusing and consolidating existing environment variables.
- **Tests**: Reuse shared test macros and harness utilities; prefer table-driven test arrays/loops over copy-pasted test blocks or giant `&&` chains, without weakening coverage or assertions.

### Before Finishing Any Non-Trivial Feature: Self-Compaction Pass
Once tests pass and before replying to the user, run a dedicated self-review on your `git diff` (use the `self-compact` skill for multi-file or >100-LOC changes):
1. **Deduplicate**: Collapse repeated branches, retry/polling loops, serialization plumbing, or proof cases into shared helpers or data tables.
2. **Prune dead code**: Remove any zero-caller helpers, dead `private def`s, lemmas, struct fields, imports, or superseded paths introduced or orphaned by your edits.
3. **Verify zero regressions**: Confirm correctness, axioms, runtime perf, peak memory, `.olean` sizes, and build times all stay green after compacting.

## 2. Lean 4.36, Rust & JS Performance / Build-Memory Guardrails
- **Lean 4.36 `module` & `prelude` architecture**:
  - Every `.lean` file uses `module`; pure `Qed/` modules (outside `Proofs`), `Examples/`, `Cli/`, and `QedTests/` use `module; prelude` with curated imports.
  - Never use umbrella `import Lean` anywhere (use targeted `Lean.*` submodules); never import `Std.Data.HashSet` / `Std.Data.HashMap` without `.Basic` (keep `.Lemmas` private); keep `import Lean*` out of `Qed/`, `Examples/`, and `Cli/` (DSL elaboration is isolated behind `QedElab.lean`'s private `meta import QedElab.Impl`).
  - Keep umbrella `Init.Grind`, `Init.Sym`, `Init.Data.BitVec`, `Init.Control.Lawful`, and omitted `*.Proofs` out of `Qed/Prelude.lean`, `Qed/Client.lean`, and `Qed.lean` (keep `Qed/Client.lean` free of server/cloud/auth/proof modules and heavy `Init.Grind.{Norm,Order,Ring}` solvers; use `Qed.Client` for client-only apps).
- **DSL elaborator & `QedElab` plugin hygiene**:
  - `QedElab` builds with `precompileModules = true`; register DSL parsers, elaborators, tactics, and simprocs via `builtin_*` / `addBuiltin*` inside `QedElab/` (keep pure syntax declarations in `Qed/Syntax.lean`).
  - Wrap generated command batches with `elabQedPublicCmds`, wrap synthetic sub-elaborations with `Elab.withEnableInfoTree false` (preserving user-syntax hover), and call `Meta.resetCache` between independent proofs.
  - Mark polymorphic `{M}` and quotation-heavy elaborator helpers `@[noinline, nospecialize]` or `@[noinline]` to prevent LCNF specialization blowups.
- **Kernel-fast specs & proof-size discipline**:
  - Prefer `Qed.Str.{toChars,charLen,ofListFast,ofAsciiBytes,natToString,intercalate,sliceBytes,fromUtf8?}`, `Qed.bytesEqSpec`/`Qed.arrayEqSpec`, fused `Nat` bitwise specs (as in `Qed/Server/Core.lean`), `Qed.qedSortKey`, `Qed.Dict`, and structural `List` specs with `@[csimp]` fast paths; prove ground goals via `by cbv`, `by simp`, or `by qedCloseGround`.
  - Avoid `String.toList`, `String.ofList`, `String.length`, `String.toLower`/`toUpper`, `String.Pos.Raw.extract`, `String.fromUTF8?`, `String.intercalate`, `ByteArray.beq`, `Array.beq`, `Nat.repr` (non-exposed under `module`), byte-indexed `termination_by` loops in pure codecs, `Array.foldl`/`map`/`filter`/`range`, and opaque stdlib helpers (`String.contains`, `String.splitOn`, `String.replace`, `String.trimAscii`, `String.toNat?`, `List.mergeSort`, `Std.HashMap`) in `@[expose]` pure specs that may reduce in the kernel; never write a `dsimproc` over them.
  - Avoid multi-step `List` pattern matching (`b0 :: b1 :: rest`) in pure decoders reduced by `by decide` (use a single-step state machine) and avoid `@[reducible, simp]` on large match defs (emit explicit constructor `@[simp]` lemmas instead).
  - Never trade build time or memory for LOC via heavy `simp [*]`, slow `grind`, or giant `decide`; prefer bundled context structs, `section`/`variable` binders, small structural lemmas, targeted `simp only`, or direct term proofs. Keep all proof DAGs under `linter.qedProofSize` and clean of `linter.qedKernelStringToList` warnings.
- **No eager monadic lifts**: Never write `cond && (← act)`, `cond || (← act)`, or `.getD (← act)` in `do` blocks. Lean 4 lifts `(← act)` eagerly before evaluating `&&`/`||`/`getD`. Always short-circuit with nested `if`, `match`, or lazy short-circuit helpers.
- **Hot loops (RC=1 & kernel gate)**:
  - Never pass closure callbacks that capture a `HashSet`/accumulator inside hot loops (breaks RC=1 in-place updates). Use a closure-free mode `inductive` instead.
  - Avoid `while` loops with many `let mut` variables on hot paths (allocates right-nested `Prod` spines per iteration) or in `qedjs --verify-env`-checked modules (emits `Lean.Loop.forIn` symbols that can fail the kernel gate via closed-term CSE). Use tail-recursive fuel/index helpers instead.
- **`qedjs` & toolchain**:
  - Keep `Js/Main.lean`'s selective `.olean` loader and `initJsRuntimeMods` lean (avoid pulling full toolchain or `QedElab` private `.olean`s into `qedjs`).
  - Keep declarative `lakefile.toml` with Rust library builds via `Cli.Common.ensureRustServerLib` and `scripts/qed`, and preserve `MIMALLOC_PURGE_DELAY=0` / `MIMALLOC_ARENA_EAGER_COMMIT=0` defaults (`scripts/qed` and `Cli.Common.withMimallocDefaults`).
- **Pure module boundaries & JS runtime V8 ICs**: Respect build-graph, import-cone, artifact-size, file-size, and dead-`private def` gates enforced by `./scripts/qed check` (keep `@[export]` and `@[extern]`/`opaque` declarations in their designated runtime/FFI modules). Keep JS runtime BigInt and Number arithmetic helpers monomorphic (never mix BigInt and Number in the same hot arithmetic function) and preserve exported runtime contracts.
- **Browser support policy**: Target Baseline Widely Available features without external JS polyfills; adopt Baseline Newly Available and Limited Availability capabilities (`popover`, `light-dark()`, `::details-content`, `require-trusted-types-for`, `<dialog closedby>`, CSS Anchor Positioning, `<input type="checkbox" switch>`, `Temporal`, `interpolate-size`) with lightweight (`<= 20` LOC) feature-detected fallbacks or `@supports` progressive enhancement.

## 3. Repository Hygiene & Verification Gates
- **No em/en dashes**: Never use U+2014 or U+2013 in repository files; use colons, commas, or periods.
- **Do not weaken gates**: Keep benchmarks, memory/artifact/file-size ratchets, `linter.qedProofSize` / `linter.qedKernelStringToList`, `scripts/axioms.lean` (zero `sorry`, zero unexpected axioms), and all test assertions intact.
- **Verification commands**: Run `./scripts/qed check`, `python3 scripts/check_mem.py` (fast MaxRSS canary), `lake env lean --root=. scripts/axioms.lean`, `cargo test --manifest-path rust/qed_server/Cargo.toml`, and `./scripts/qed test` after substantive changes.

## 4. Language & Syntax Design
Keep Qed's surface language simple, flexible, and readable whenever adding or modifying grammar, parsers, or DSL clauses:
- **Avoid new keywords**: Exhaust existing Qed keywords and constructs before minting a new one. Reuse the same keyword in a new block/context (for example `fn` inside `database` instead of `policy_fn`) when the concept is the same.
- **Keep keywords consistent across contexts**: Before designing any new clause, inspect existing parsers (`Qed/Syntax.lean`, `QedElab/Lang.lean`, `QedElab/Schema.lean`, `QedElab/Component/Syntax.lean`, `QedElab/Server/Syntax.lean`, `QedElab/Server/Db/Elab.lean`) so shared concepts (`fn`, `example`, `rejects`, `invariant`, `requires`, `with`, etc.) follow a uniform shape everywhere.
- **Avoid keyword chains at all costs**: Never stack multi-word keyword prefixes (like `example policy read ...`) just to simplify parsing or disambiguation. Use flat, concise syntax (like `example read ...:`) and let the parser handle disambiguation cleanly.
- **Prefer simple, composable primitives**: Favor orthogonal, readable forms over special-case grammar. If a syntax feels noisy or redundant when read aloud, simplify it and align with the user before implementing.
