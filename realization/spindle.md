# Information flow through overwrites

[Correspondence](../correspondence.md) · [Lean source](../Proof/Spindle.lean) · [Standalone validation](../validation.md)

A script describes opportunities to communicate. Each move names a destination and the old words it may read. A slot can stand for a local register or for a packet that the sender has already captured. Inputs refer to values before the move, even when an input is the destination. Replacing the destination forgets everything outside those inputs. Other slots keep their values.

For example, the following script moves a snapshot while admitting new information at the receiver.

```text
packet ← old
old    ← ∅
new    ← new, sensor
new    ← new, packet
```

At the end, `new` depends on the initial `old`, `new` and `sensor`. The old packet slot and the clear play no part in the value of this observation. Observing retirement as well would change the question.

## Exact dependence

Start with the requested final slots W. Fold the script backwards. At an update of d from I, leave W unchanged if d is absent. Otherwise replace it by (W ∖ {d}) ∪ I. The implementation uses lists. Theorems about membership ignore multiplicity.

* `invisible` applies to every payload type and every sequence of local deterministic updates. If two input worlds agree on the resulting set `need`, they agree on every requested final value. A move may use an arbitrary function of its named inputs. It has no other state channel.
* `local_run` realizes this interface by taking the bitwise union of inputs. By `transport`, a bit reaches a requested slot exactly when some needed input already had it. The empty input list writes zero.
* `essential` varies one initial slot while holding all others fixed. The union machine separates such a pair exactly for the needed slots. A client that restricts possible worlds may prove a smaller dependence set.
* `sliced` removes dead writes and preserves every requested word. Its two initial banks may differ outside the dependency set. Preserve effectful actions separately if the environment can observe them.

A failed send can be modeled by omitting the delivery. Reuse of a packet slot after failure requires a clear or an overwrite when later actions could still read it. Replaying a move that re-reads a changed source need not reproduce a previously captured packet.

## Direct compilation

The comparison is with a direct indexed word machine using one temporary word. The table gives the length of a straight-line block for each live move.

| Inputs for d | Operations | Count |
|---|---|---|
| Empty | Clear d | 1 |
| One | Assign to d | 1 |
| d followed by one source | Merge into d | 1 |
| Other lists of length m ≥ 2 | Load first, add each remaining word by OR, store d | m + 1 |

The last case delays the store until all reads finish. This matters when d occurs later in the input list. `one` proves the block in front of arbitrary code. `compiled` proves execution and equality of instruction counts for any script and any initial temporary. `direct` composes slicing, execution and exact bit dependence.

The abstraction adds zero instructions to this specified lowering. The result prices the chosen blocks. It makes no minimality claim across instruction sets. Words are Lean naturals. Fitting the bit layout to hardware, storage life, addressing, I/O and the cost of preparing or decoding words remain client obligations.
