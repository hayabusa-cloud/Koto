# Which words must a reader inspect?

[Realization laws](INDEX.md) · [Standalone audit](../examples/keel-check.lean) · [Scheduling a result](helm.md)

Consider arbitrary paths of n+1 independent checkpoints s₀,…,sₙ over one finite alphabet X with at least two values. Reader i holds sᵢ₋₁ and sᵢ, where subtraction stops at zero. A writer k in 1,…,n has only that same pair at k. It posts one symbol fₖ(sₖ₋₁,sₖ) in its own slot. No earlier publications, clocks or hidden state are inputs to this function. A reader sees a completed, frozen installation.

## Local observations

| Term | Interpretation |
|---|---|
| `done a` | Return a and an empty trace |
| `load j r` | Read slot j, continue as r applied to its contents, prepend j to the trace |
| `ask q` | Return sₙ and the contributions selected by q(sₙ) |
| `join g h` | Select any contribution selected by either goal |

The first two terms form the target decision trees in [KeelTrace](../examples/KeelTrace.lean). Readers terminate, can branch and can repeat loads. The last two describe source observations. An answer outside its selected domain is unobservable. A contribution is s₀ at 0 and dₖ(sₖ₋₁,sₖ) elsewhere. Each difference determines either endpoint given the other. [KeelRead](../examples/KeelRead.lean) takes operations witnessing both inverses.

The installable unit is a family of continuations. Its members can be small. For example, asking separately for the total and one contribution at each position suffices to distinguish any two paths. The installation must support the whole family before the choice of continuation.

## Which installations work?

[KeelCode.classify](../examples/KeelCode.lean) proves that the private pair and all words determine every checkpoint at every reader exactly when each interior fₖ is a Latin square and fₙ is bijective in its second argument for each fixed first argument. This includes nonlinear encoders. To prove forward injectivity, work from the end. If two new checkpoints collide for the same predecessor, reproduce each later word by surjectivity and contradict recovery at 0. The reverse induction reproduces earlier words and uses the intact pair at k+1. The latter observer exists only at an interior edge.

[KeelAdvice.version](../examples/KeelAdvice.lean) derives this recovery condition from the availability of a separating family. Allow arbitrary versions of the writers and permutations of the occupied addresses. Give every reader a public label depending on the version alone. There exists a family of legal adaptive readers for all versions exactly when

1. each version permits recovery, and
2. versions with equal labels agree on the owner of each address and the entire function at each writer.

To see why, hold s₀ fixed. Every physical image occurs in each valid installation by forward surjectivity. Equal labels would allow the same image in both versions. Replay at 0 forces the recovered paths to agree. Hence the physical words agree on every path. The greatest coordinate that can affect a word identifies its writer, after which all input pairs identify its function. `capacity` bounds any list of pairwise different installations by the number of available labels. The converse uses a full scan and classical choice of a compatible path. This existence proof has no efficiency claim. Labels can be known from previous observations. A change forced by shared history does not require a fresh packet.

For a positive cyclic bank, `KeelAdvice.rotation` specializes the equivalence to arbitrary earlier histories. A public label works exactly when equal labels imply equal shifts modulo n. Writer 1 occupies the slot at the residue, so distinct residues must be distinguished. Conversely the residue determines all owners. If every residue is possible, n distinct label values suffice and are necessary. This is layout information only. Other observations may require more of the preceding state.

## Compile one continuation

Write g = q(sₙ). Emit the final slot first unless i = n. Then load the remaining selected slots in increasing order. The exact set contains k precisely when

    1 ≤ k ≤ n, k ≠ i, and
    k = n or g(k) or (k < i and g(0)) or (i < k and g(n)).

Post differences at interior slots and the total at n. Compute the reader's own contribution from its private pair. To recover the first contribution retreat from the left held checkpoint. To recover the last advance from the right held checkpoint to n−1 and use the total. An interior request elsewhere is a direct lookup. The compiler reads each needed slot once. `shared` proves that combining requests takes the union of their required slots, including a shared read of the total.

[KeelCut.force](../examples/KeelCut.lean) changes the path on one side of k, keeping the reader's pair and every other publication fixed. The selected answer must change. If the total changes there is already a disagreement. Otherwise both executions ask for exactly the same positions. Replay of a trace omitting k is impossible. `KeelTrace.lower` proves inclusion on **each input** against any legal adaptive implementation on any recoverable board. `optimal` turns inclusion into a length bound by absence of duplicates. Repeated probes are charged.

## Changes and cost

[KeelSwitch.normal](../examples/KeelSwitch.lean) characterizes when the minimum sets determine the answers in every context for n ≥ 3. Each symbol must locally determine its canonical word. `mixed` and `runMixed` allow a known choice of decoder at each cell and preserve the entire result and trace. This also explains why a useful local conversion and silent replacement have different requirements.

[KeelStore.execute](../examples/KeelStore.lean) implements the direct representation with modular differences at arbitrary word width and cyclic placement. Writers run in any complete order without repetition over any old image. There are n writes and exactly the specified successful loads. The lower bound needs positive width. These prices exclude arithmetic, metadata acquisition, waiting, retries, storage and machine costs. Extra symbols, constrained paths, nonseparating observations, simultaneous reads and overwrites, or state carried privately across installations change the information available to the reader.
