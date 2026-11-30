# Upgrading the Lean Toolchain

Qed pins a single Lean version in `lean-toolchain`. Emitted `.mjs` bundles are plain JavaScript with zero Lean runtime dependencies, so deployed apps are unaffected by toolchain upgrades. Only the build-time compiler modules `Js/Backend.lean` and `Js/VerifyEnv.lean` read internal `Lean.IR` and `Lean.Environment` APIs that can change across Lean releases.

Upgrading Lean follows a bounded, fail-loud checklist: at nearly every step, the compiler or verification gate pinpoints what changed. Work on a branch and walk through the six steps below, illustrated with examples from the `v4.15` to `v4.30` upgrade.

## 1. Update `lean-toolchain`

```bash
echo "leanprover/lean4:vX.Y.0" > lean-toolchain
elan toolchain install leanprover/lean4:vX.Y.0
```

Qed has no external Lake package dependencies and keeps `lake-manifest.json` empty, so no third-party libraries need to be co-upgraded.

## 2. Build the Framework

Run `lake build Qed` to surface `Init` and `Std` renames, deprecations, and tactic changes across `Qed/`. Compiler errors and deprecation warnings usually suggest the replacement directly.

Examples from `v4.15` to `v4.30`:

- **Renames:** `String.mk` became `String.ofList`, `String.data` became `String.toList`, and `Array.mkArray` became `Array.replicate`.
- **`String` representation:** `String` switched to a UTF-8 `ByteArray` representation, so anonymous constructors `⟨chars⟩ : String` resolve to `String.ofByteArray`. Use `String.ofList` and `String.toList_ofList` in proofs instead.
- **Implicit arguments:** Standard library lemmas such as `List.not_mem_nil` and `List.mem_cons_self` made previously explicit arguments implicit.
- **Tactic strictness:** `simp` stopped splitting `if` expressions automatically, requiring an explicit `split`, and the `unusedSimpArgs` linter began flagging redundant entries in `simp only [...]`.

## 3. Build the JS Compiler

Run `lake build qedjs` to surface internal changes in `Lean.IR` and `Lean.Environment` across [`Js/Backend.lean`](../Js/Backend.lean), [`Js/VerifyEnv.lean`](../Js/VerifyEnv.lean), and [`Js/Main.lean`](../Js/Main.lean). Because IR lowering matches exhaustively over `FnBody`, `Expr`, and `Arg`, added or removed constructors fail immediately at compile time.

Examples from `v4.15` to `v4.30`:

- `Lean.IR.Arg.irrelevant` became `Arg.erased`, and `Lean.IR.IRType.isIrrelevant` became `isErased`.
- `Lean.IR.FnBody.mdata` was removed; delete the obsolete match arm.
- `List.enum` became `List.zipIdx`, with tuple order flipped from `(i, a)` to `(a, i)`.
- `Lean.Import` gained fields `importAll`, `isExported`, and `isMeta`; construct it with `{ module := ... }` so new fields pick up defaults.

## 4. Verify the Runtime `IO` Convention

This step is semantic rather than a compile-time error, so check it deliberately. Inspect the lowered IR of a small `IO` function to confirm how the new Lean release represents `BaseIO` and `IO` return values:

- Check whether `BaseIO` primitives such as `ST.Prim.Ref.get`, `mkRef`, `set`, `take`, and `getStdout` return their value directly or wrapped in a constructor.
- Check whether `EST.Out.ok` and `EST.Out.error` carry one field for the value or error alone, or two fields including a world token.

In `v4.30`, Lean erased the `RealWorld` token. That made `EST.Out.ok` and `.error` single-field constructors and caused `BaseIO` externs to return raw values directly rather than `mkOk(value, world)`. If `runtime/qed_rt.mjs` disagrees with this convention, pure builds and pure tests still pass while the live browser driver misreads `IO` results on boot.

## 5. Implement Any New Stdlib Externs

When Lean's standard library introduces or renames `@[extern]` functions used by reachable code, `qed check` reports their exact names via `qedjs --check-externs`:

```bash
./scripts/qed check
```

Add missing primitives to the stdlib externs section of [`runtime/qed_rt.mjs`](../runtime/qed_rt.mjs). Most changes are straightforward renames such as `Array_replicate` or byte and string helpers such as `ByteArray_get`. Check parameter arity carefully: externs with a typeclass constraint like `Array.get!Internal` with `[Inhabited α]` receive that instance as a runtime parameter unless Lean erased it.

## 6. Run the Full Verification Suite

```bash
./scripts/qed check   # Lean proofs, VerifyEnv gate, extern coverage, and axiom manifest
./scripts/qed test    # Native test suites: CLI scaffold, fullstack RPC, databases, WebSockets
```

Once both commands pass cleanly, the toolchain upgrade is complete.
