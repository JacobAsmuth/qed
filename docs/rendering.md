# Rendering Proofs

Qed views pair a pure specification with an imperative browser driver. Rendering a `View` at state `s` produces an `Html` value, while the browser driver updates live DOM nodes in place. Lean refinement proofs connect the two over a pure W3C DOM arena model.

## Pure Specifications

At the pure `Html` and `View` layer, Qed proves two foundational properties:

- **Exact tree diffing:** `diff_apply` in `Qed/Diff.lean` proves that diffing an old `Html` tree against a new one and applying the resulting patch produces the exact new `Html` tree.
- **Unified conditionals:** `showIf` lowers to `ifElse` with an empty text branch so rendering, patching, and hydration share a single code path. Hidden branches reserve their signal indices to keep sibling bindings aligned, and `patchViewM` skips unchanged hidden branches in place.

## Imperative Driver Refinement

The modules under [`Qed/Proofs/`](../Qed/Proofs) lift these pure specifications to the imperative `MonadDom` driver in `Qed/Driver/`:

- `DomArena.lean`: Defines the pure W3C DOM arena `SpecDom` and the unified `CleanDomSubtree` and `VStateValid` invariants.
- `KeyedReconcile.lean`: Proves positional and keyed child reconciliation, including `applyToDomM`, `patchHtmlSubtreeM`, and W3C `insertBefore` moves.
- `ViewPatch.lean`: Proves full incremental view patching via `patchViewM`, `V.forEach` template row and signal alignment, runtime handlers, local cells, FIFO queues, and `V.memo` skipping.
- `Hydration.lean`: Proves initial mounting via `buildDomM` and `buildViewM`, HTML5 text-run hydration via `hydrateDomM` and `hydrateViewM`, and end-to-end SSR rehydration followed by client patching.

Together, these proofs show that mounting, hydrating, and patching in the browser driver always produce the exact DOM tree specified by `Html.render`. Component elaboration also emits `<Comp>.app_view_eq` via verified template lifting in `Qed/View.lean` and transports view invariants onto `App.view` through `canonical_congr_pred`.

## Tail-Recursive Compilation with `@[csimp]`

To keep proofs simple without risking stack overflows at runtime, Qed writes clear structural recursion for verification and swaps in accumulator implementations during compilation via proven `@[csimp]` equivalence theorems:

- **HTML string serialization:** `Qed/Render.lean` collects sibling fragments into an array and joins them once. This keeps wide sibling lists off the JavaScript call stack while preserving handler registration order. Deeply nested markup still recurses by tree depth.
- **Pure child patching:** `Qed/Diff.lean` converts the old child list to an array once and steps through siblings with a tail-recursive accumulator proved equivalent by `applyChildrenTR_toList`.

## Browser Reconciliation Guarantees

Updating live browser DOM state requires guarantees beyond pure HTML serialization:

- **Keyed siblings:** Virtual-DOM diffing indexes keyed children in a single pass via `validatedKeyIndex`. If keys are missing or duplicated in plain `Html` lists, Qed falls back to positional patching so no DOM node is reused twice.
- **Duplicate keys in `V.forEach`:** Fine-grained template lists pass keys through `disambiguateKeys` during mount, update, and hydration. `forEach_disambiguated_keys_nodup` proves the output collision-free, so duplicate user keys never crash the driver or collide on signal names.
- **Signals vs. structural rows:** Template list rows whose dynamic parts are pure text or value signals update in place without regenerating HTML. Rows containing conditionals, helper views, nested lists, or dynamic event closures fall back to keyed diffing, since identical HTML strings do not imply identical closures or props.
- **Single-pass list alignment:** When a `V.forEach` list reorders or adds items, Qed aligns old DOM nodes, copy-on-write array `refMark` snapshots, and signals in one pass. Fresh row HTML renders lazily only for newly inserted keys.
- **Local components:** Updating a parent refreshes a local component's live `prop` values and event callbacks without resetting persisted local state. `initial` is read only on first mount.
- **Attribute, event, and property cleanup:** Full attribute reconciliation removes stale attributes, updates and retains `clicks` and `inputs` event handlers via `ElemStateEquiv.dispatchInput`, and resets removed controlled `value` and `checked` DOM properties.
- **Verified subtree memoization:** Memoized subtrees using `Qed.lazy` or `V.memo` require a `LawfulKey` argument whose serialization is provably injective: `toKey a = toKey b -> a = b`. When keys match, skipping the subtree is guaranteed exact by `patchViewM_memo_hit`.

## End-to-End Verification

Kernel proofs verify the Lean driver against `SpecDom`, while `qed check` verifies that every reachable `@[extern]` symbol in the browser driver has a matching export in `runtime/qed_rt.mjs` and every `Cmd` effect has a handler in `runtime/qed_host.mjs`.

Run the full native integration test suite covering SSR, RPCs, databases, and WebSockets with:

```bash
./scripts/qed test
```
