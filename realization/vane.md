# Can a withdrawn capability reappear?

[Lean definitions and proofs](../Proof/Vane.lean) · [Proof workflow](../rules/workflow/proofs.md)

A writer has stopped issuing one generation of a capability. The current holder acknowledges withdrawal. An older snapshot still on a pipe can reach a new holder. Whether it too requires action depends on where the next configuration can expose it.

## Operational model

Use locations X precise enough to distinguish live holders, archives, queue entries and generation-specific gateways. A snapshot S is a set of possible copies of **one** capability. An action a supplies a relation Rₐ on X. A concrete step may keep any subset of the relational image. Fan-out and loss are allowed. Retention requires a self-edge or an explicit move. Neither an out-of-model channel nor creation from nothing is admitted after freeze.

A test (w,D) gives a finite word of changes and the sites at which exposure after that word would break the contract. The family T of allowed tests may be infinite. Include the empty word for current exposure and every relevant prefix for intermediate exposure. Each test can have a different sink. A newly offered route beyond T needs a new check.

For one test compute its possible sources backwards.

```text
pull([], D)     = D
pull(a :: w, D) = { i | ∃ j, Rₐ(i,j) ∧ j ∈ pull(w,D) }
B(T)            = ⋃ { pull(w,D) | (w,D) ∈ T }
```

The maximal forward execution is legal and bounds every lossy execution. By transposition, possible exposure after w is exactly intersection of S with its backwards set. If a system correlates choices or requires loss, the bound can become conservative. Necessity uses realizability of the full image.

| Result | Meaning |
|---|---|
| `exactRun`, `bounds`, `transpose`, `exactRisk` | Both directions of possible exposure, including a witnessing run |
| `release`, `least` | Neutralizing K at the frozen cut suffices exactly when S ∩ B(T) ⊆ K. Every omitted required copy has a test that exposes it. |
| `compose`, `link` | Route composition reverses pull order. Independent readers' tests combine by union under the same movement relation. |
| `derivative`, `advance` | Distinguishability of maximal successors and safety of any actual subset pass to the residual tests after a change. |
| `maximal` | For a fixed sink, testing each successive maximal image admits exactly the words safe at every prefix. |

The least set is measured in individually neutralizable initial locations. One receive gate can neutralize several roots. Minimum packet count or minimum price for shared gates would require a separate optimization. Acknowledgments denote actual irreversible suppression of the relevant delivery path for this generation. Completion of a write alone cannot establish that fact.

## What must a replacement remember?

For each source i record the tests that can see it. A snapshot's set of positive answers is the union of those signatures. Two snapshots are equivalent exactly when they answer every test alike. The scalar answer “can release now” generally loses the identity of the distinguishing continuation.

`faithful` proves that *every* equivalent pair must be identical iff each i has a test seeing i alone. If there is no such test, compare the full snapshot with the snapshot missing just i. This converse quantifies over every subset. A smaller invariant domain might already exclude one of the two witnesses.

## Compilation

With n locations, a Boolean adjacency matrix per action and a finite list of tests, `Word.back` and `Word.compile` compute B at compile time. `Word.masks` identifies its exact bit denotation. At runtime the required neutralizations are `snapshot & B`. When release requires an acknowledgment word, compare `required & acknowledgments` with `required`. [The theorem](../Proof/Vane.lean) named `Word.residual` covers arbitrary widths, including zero.

`Word.fusion` counts binary word operations computing the required set. Folding k per-test intersections with OR from zero spends 2k. The specialized target spends zero for the empty list and one intersection otherwise, the same as direct use of a precomputed immediate mask. Receipt comparison adds an intersection and an equality test in both implementations. No optimality over all circuits, mask materialization cost, machine instruction timing or I/O cost is inferred.

Run `lake build Proof.Audit` with the pinned Lean toolchain. The proof depends only on this standalone library.
