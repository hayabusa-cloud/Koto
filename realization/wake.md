# Deciding a reply from incomplete reports

[Realization](INDEX.md) · [Compiler and proofs](../Proof/Wake.lean) · [Host lifetime](../Proof/Lifetime.lean)

A question has a set W of possible local states, an answer function and a predicate saying when a report is compatible with a state. A receiver starts with a complete finite list of possibilities. The actual state stays private. All reports concern the same immutable occurrence.

## Observation

After a list of reports, retain the possibilities satisfying every report. A reply is defined precisely when that set is nonempty and its answers agree. Empty sets remain silent. Thus the receiver can publish at the first sufficient prefix. All further authentic reports preserve that answer. Silence, delay and the order of independent inputs supply no evidence.

Two prefixes are equivalent when every future report list permits exactly the same replies. If each state can be isolated by some list of reports, `Source.minimal` characterizes this equivalence by equality of the remaining masks. For necessity, append the isolating reports of a state in the difference. One receiver can answer while the other has no surviving state. This argument uses continuations that can make a prefix inconsistent. Restricting the observation to jointly authentic continuations may collapse further distinctions. The theorem characterizes which residuals can be identified. It does not assign a minimum bit length to their representation.

## Compilation

Give each entry one bit. Precompute the mask of states accepting each report and the mask of states producing each answer. Each row stores an answer and its answer mask.

1. Initialize the state to the mask of all entries.
2. On report r, intersect it with the mask for r.
3. To inspect a nonzero state, select its highest set bit and fetch the corresponding row. Return that row's answer if its class contains the whole state.

`Source.bits`, `width`, `feed`, `resume`, `combine` and `exact` establish the representation, continuation from a prior batch, combination by intersection and the exact reply criterion. They allow duplicate rows and reports. A cached mask belongs to its particular row numbering and report interpretation. When grants change, first establish that the evidence used to form the mask remains authorized or recompute from permitted reports.

## Exact target operations

`emit` produces one instruction per report followed by inspection. `execute` interprets these instructions. The independent specification `direct` concatenates the required primitive operations on the input and the branch chosen by the final mask. `lowering` and `segment` prove equality of the final mask, the observable reply and the entire operation list for arbitrary earlier and current batches.

| Batch of m reports | Primitive operations |
|---|---|
| Per report | One lookup and one intersection |
| Empty result mask | One zero test |
| Nonempty result mask | Zero test, highest bit, row fetch, containment |
| Total | 2m + 1 or 2m + 4 |

This is zero additional operations relative to a direct implementation using those same tables. It assumes addressed mask lookup, an indexed row fetch and primitive word operations. The proof uses natural numbers for bit vectors. A single-word realization requires the entry count to fit. Table construction, dictionary implementation, code and trace representation, instruction scheduling, memory hierarchy, transport and resource admission lie outside that count.

`safe_segment` combines the receiver theorem with preservation along a legal host lifetime run. Retiring a resource loaned to a live operation requires the operation's terminal completion in the run. Inspection does not release a loan. The host run is an independent premise. No theorem identifies machine instruction counts or proves an operating system binding from this semantics.

## Check

From the project root, run `lake build Proof.Audit`. All definitions and proof dependencies of the receiver live in this project. To check the exported roots with Lake's additional kernels, run

```sh
lake env leanexport Proof.Wake -- Nat.mod_add_div \
  Koto.Wake.member Koto.Wake.Source.bits Koto.Wake.Source.exists_slot \
  Koto.Wake.Source.viable Koto.Wake.Source.width Koto.Wake.Source.feed \
  Koto.Wake.Source.resume Koto.Wake.Source.coverage Koto.Wake.Source.exact \
  Koto.Wake.Source.probe Koto.Wake.Source.minimal Koto.Wake.Source.combine \
  Koto.Wake.lowering Koto.Wake.segment Koto.Wake.safe_segment > /tmp/koto-wake.export
lake check --from-export /tmp/koto-wake.export --paranoid
```
