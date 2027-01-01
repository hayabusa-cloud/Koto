# Running independent endpoints

A command may involve several endpoints. Expand it into a list of pairs of endpoint names and [execution events](../Proof/Execution.lean). The name determines one control state, loan environment and lifetime ledger. An endpoint can occur repeatedly. Its projection keeps every event addressed to it in order.

[Weave](../Proof/Weave.lean) defines `issue` on the expanded operations. It reads one named slot, attempts the existing partial transition and updates that slot. A failed operation rejects the batch. The semantics returns a successor only on success. Publishing that result atomically, staging effects that cannot be rolled back, and separating the physical resources behind different ledgers are host obligations.

## Guarantees

| Question | Theorem in `Koto.Weave` |
| --- | --- |
| Does the sparse run reach the proposed state? | `exact_run` requires precisely one successful local run per projection and fixes the visit log to the names in the operations. |
| Can an operation be silently dropped on failure? | `reject` characterizes failure by the existence of a rejected local projection. |
| Which reorderings are safe? | `reorder` gives equality of the optional final states whenever all projected event words agree. The global visit order may change. |
| Can instruction storage move? | `arrays` gives equivalence with local [segmented executions](splice.md), allowing independent replacements, waits and host observations. |
| What about ownership? | `safety` lifts the checked local result type, state well-formedness, lifetime safety and ownership to each endpoint starting with an empty ledger. |

The reference cost is the direct list of addressed operations. A successful sparse run visits exactly those slots. On each segmented machine the instruction reads equal the number of poll observations, including retries. A host event has no instruction read. The proof permits arbitrary endpoint types with decidable equality. The state function models addressable slots. Its functional update has no proved constant-time implementation here.

These results concern finite executions. They do not derive disjointness from host handles, establish fairness or count scheduling, copying, dispatch, physical publication or replacement costs. This model is checked by `lake build Proof.Audit`. It adds no compiler syntax or dependency on an application.
