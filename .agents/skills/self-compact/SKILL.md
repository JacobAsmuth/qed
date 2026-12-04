---
name: self-compact
description: >-
  Run a post-feature self-reflection, deduplication, dead-code pruning, and
  performance/build-time hygiene pass before finalizing non-trivial changes.
  Activate after tests pass on any feature adding >100 LOC, touching multiple
  files, or when the user asks to review, simplify, or trim code.
---

# Post-Feature Self-Compaction Review

Switch hats from "make the feature work" to "make the diff as small, unified,
and fast as possible without losing coverage or readability."

## Step 1: Snapshot Your Diff
1. Run `git diff --stat` and list any new untracked files.
2. Note current line counts, `.olean` sizes (`.lake/build/lib/lean/`), and
   current `./scripts/qed check` timing for every touched/added module.

## Step 2: Cross-File Reuse & Duplication Audit
Read your entire diff critically and answer:
1. **Did I reinvent an existing primitive?** For every new helper, parser,
   validator, codec, HTTP/JSON/SQL wrapper, or test utility in your diff,
   search (`rg`) the owning subsystem's core module and shared test harness
   for equivalent functionality. Reuse existing primitives, or lift a clean
   shared helper when 2+ modules need it.
2. **Did I copy-paste a pattern twice (Rule of Two)?** Look for parallel
   pipelines, duplicated retry/polling/HTTP/JSON/SQL loops, mirrored proof
   branches, or repeated test fixtures. Parameterize or table-drive them.
3. **Did I add an unnecessary file or single-use wrapper?** Merge thin new
   files into an existing module unless pure-vs-meta import boundaries or
   file-size ceilings require separation. Inline or delete single-use wrapper
   structs and 1-line delegators.

## Step 3: Dead Code & Boilerplate Pruning
1. Check every new or modified private helper, lemma, struct field, and import
   for actual callers (`rg` across the repo). Delete anything with 0 callers,
   especially dead `private def`s (single-occurrence `private def`s in `Qed/`,
   `QedElab/`, `Js/`, `Cli/` are flagged by `./scripts/qed check`).
2. Check whether any old helper, field, or code path became orphaned by your
   change and remove it.
3. Audit file-size and declaration-count growth: Lean pays a `~61 KB/decl`
   memory floor and `./scripts/qed check` enforces file-size ceilings. Prune
   redundant helper defs and unnecessary generated DSL declarations.
4. In Lean proofs and elaborators: factor repeated context arguments into
   `section`/`variable` or a small context `structure`, replace repetitive
   mechanical declarations with a compact pure-`Init` macro, and replace
   copy-pasted test blocks with table-driven loops or shared test macros.
5. Do NOT obfuscate or drop test assertions, edge cases, or error diagnostics.

## Step 4: Static Pitfall & Performance Audit
Run quick scans across your modified files:
1. **Eager monadic lifts in Lean** (must be 0 unintended hits):
   ```bash
   rg -n '(&&|\|\||\.getD)\s*\(?\s*←' <modified .lean files>
   ```
2. **Build-memory, linter & hot-path traps**:
   - Confirm 0 `linter.qedProofSize` and 0 `linter.qedKernelStringToList`
     warnings across all touched modules (including synthetic DSL proofs).
   - Check `.olean` size deltas (`.lake/build/lib/lean/`) and declaration count
     growth on every modified module; investigate any sharp `.olean` jump.
   - Verify `module`/`prelude` headers, zero umbrella `import Lean` or
     `Std.Data.Hash{Set,Map}` without `.Basic`, and `QedElab/` hygiene
     (`builtin_*`/`addBuiltin*`, `elabQedPublicCmds`,
     `Elab.withEnableInfoTree false`, `Meta.resetCache`).
   - Check new Lean loops for closure callbacks over `HashSet`/accumulators
     (replace with closure-free enum dispatch) or multi-`let mut` `while` loops
     (replace with tail-recursive fuel/index loops).
   - Check new quotation-heavy or polymorphic `{M}` elaborators with
     `lake env lean -Dtrace.profiler=true <file>` if compilation feels slow;
     add `@[noinline, nospecialize]` where LCNF specialization dominates.
   - Confirm no heavy `simp [*]`, slow `grind`, `@[reducible, simp]` on large
     match defs, or large `decide` slowed down elaboration.
3. **Repo hygiene**:
   - Verify 0 `sorry`/`admit`/`native_decide`/`sorryAx` in modified `.lean`
     files.
   - Verify 0 em/en dashes (`rg -nP '[\x{2014}\x{2013}]' <modified files>`).
   - In `QedTests/`, ensure string literals passed to the forbidden-token
     scanner contain `\n` so single-line custom-token scanning does not index
     them.

## Step 5: Non-Regression Verification Gate
Re-run the relevant checks and compare against Step 1 (including `.olean`
size deltas and MaxRSS):
- `lake build` (0 errors, 0 warnings)
- `./scripts/qed check`
- `python3 scripts/check_mem.py` (fast MaxRSS canary)
- `lake env lean --root=. scripts/axioms.lean`
- `cargo test --manifest-path rust/qed_server/Cargo.toml` (if Rust touched)
- `./scripts/qed test` (for runtime/server/CLI/cloud changes)

Never keep a LOC reduction that regresses runtime performance, peak memory,
build time, test coverage, or axiom cleanliness.
