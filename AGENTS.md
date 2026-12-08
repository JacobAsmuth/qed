# Qed Engineering Rules

## 1. Development Process
- **Search-first reuse**: Before adding a helper, codec, parser, validator, or test utility, search existing core modules and sibling files. Lift shared helpers to the lowest common layer when needed in 2+ places.
- **Rule of Two**: Parameterize or table-drive a second similar flow, check, or proof instead of copying and mutating the first.
- **Avoid sprawl**: Don't add new `.lean` files or single-use wrapper structs unless module boundaries require it (every extra declaration adds `~61 KB` to Lean's memory floor). Avoid new environment variables unless required by an external runtime or secret contract; prefer CLI flags or typed config.
- **Tests**: Reuse shared test macros and table-driven arrays/loops without weakening coverage or assertions.
- **Self-compaction**: After tests pass on non-trivial changes (multi-file or >100 LOC), review `git diff` (using the `self-compact` skill) to deduplicate, prune dead code/imports, and re-verify all checks.

## 2. Lean 4.36, Rust & JS Guardrails
- **Module & import boundaries**: Every `.lean` file uses `module` (with `prelude` in pure modules, examples, CLI, and tests). Never use umbrella `import Lean`, `Std.Data.Hash{Set,Map}` without `.Basic`, or `Lean.*` imports outside `QedElab/`. Keep `Qed.Client` free of server, cloud, auth, proof, and heavy solver imports.
- **Elaborator hygiene (`QedElab/`)**: Register DSL parsers, elaborators, tactics, and simprocs via `builtin_*` / `addBuiltin*`. Wrap synthetic sub-elaborations in `Elab.withEnableInfoTree false`, call `Meta.resetCache` between independent proofs, and mark polymorphic or quotation-heavy helpers `@[noinline]` / `@[noinline, nospecialize]`.
- **Kernel-fast specs & proofs**: In `@[expose]` pure specs that may reduce in the kernel, prefer `Qed.Str` and structural `List` specs with `@[csimp]` fast paths over opaque or non-exposed stdlib helpers (`String.toList`, `String.length`, `Nat.repr`, `Array.foldl`, `Std.HashMap`, etc.). Avoid heavy `simp [*]`, slow `grind`, large `decide`, multi-step `List` decoders, and `@[reducible, simp]` on large matches.
- **No eager monadic lifts**: Never write `cond && (← act)`, `cond || (← act)`, or `.getD (← act)` in `do` blocks (Lean lifts `(← act)` eagerly). Short-circuit explicitly with `if` or `match`.
- **Hot loops & JS runtime**: Avoid closures capturing accumulators in hot loops (breaks RC=1), prefer tail-recursive helpers over multi-`let mut` `while` loops on hot paths or kernel-gated modules, and keep JS `BigInt` and `Number` arithmetic monomorphic.
- **Browser support**: Target Baseline Widely Available web APIs without external JS polyfills; progressively enhance newer APIs with lightweight (`<= 20` LOC) feature-detected or `@supports` fallbacks.

## 3. Language & Syntax Design
- **Reuse existing keywords**: Exhaust existing Qed keywords before adding new ones, and keep shared concepts (`fn`, `example`, `rejects`, `invariant`, `requires`, `with`, etc.) consistent with existing parsers in `QedElab/`.
- **No keyword chains**: Never stack multi-word keyword prefixes to simplify parsing; keep syntax flat and concise.
- **Prefer composable primitives**: Favor orthogonal, readable forms over special-case grammar, and align with the user if a syntax feels noisy.

## 4. Hygiene, Verification & Feedback
- **No em/en dashes**: Never use U+2014 or U+2013 in repository files; use colons, commas, or periods.
- **Do not weaken gates**: Keep benchmarks, memory/artifact ratchets, custom proof/kernel linters, zero-`sorry` / zero-unexpected-axiom checks, and all test assertions intact.
- **Verify substantive changes**: Run `./scripts/qed check`, `python3 scripts/check_mem.py`, `lake env lean --root=. scripts/axioms.lean`, `cargo test --manifest-path rust/qed_server/Cargo.toml`, and `./scripts/qed test`.
- **Report papercuts & framework friction**: After finishing any change, briefly note any confusing or misleading error messages, surprising behaviors, build/test snags, or missing primitives you hit during implementation, with concrete suggestions for what would have made the task easier or faster.
