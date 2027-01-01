# When can an endpoint proceed?

A spectator can reconstruct the match from either scout's report. A steward needs a specific scout's signature. The linked receiver can proceed with that signature alone. Reducing each participant's demand to its mandatory reports before linking gives a wrong answer for the spectator in isolation. With no reports available, the spectator would proceed.

## Exact packet requirements

A packet is a subset of the authorized reports. A demand is a predicate on packets. Assume that adding a truthful report preserves acceptance. This applies to availability of evidence. The score computed from that evidence may decrease.

The [packet model](../Proof/Repair.lean) gives three tests.

1. Remove each report in turn from the full offer. A failed removal identifies a mandatory report. There is a least sufficient packet precisely when the mandatory reports together suffice (`principal_iff`). A demand that refuses every packet fails the test.
2. Requiring both readers takes the union of their mandatory reports. Either reader takes the intersection. Keep the acceptance predicates for linking. Switching from one reader to two can turn alternatives into a single requirement (`alternatives`).
3. A monotone translation of offers admits a least input for **every** required set of outputs exactly when it preserves arbitrary intersections, including the empty intersection (`transport_iff`). Quantifying over all restricted supplies distinguishes any two different increasing predicates (`contextual`).

These results allow infinite alphabets and infinite offers. Existence of a least packet says nothing about which site is cheapest or which permissions are available.

## Compiled readiness

A [guard](../Proof/RepairCode.lean) is a pure test, a conjunction or a disjunction. The left operand runs first and determines whether to inspect the right. The compiler wires absolute success and failure addresses into each row. Address 0 refuses and address 1 proceeds. Every other address selects a probe and two successors. A single program counter suffices. The input and probe meanings stay fixed for one evaluation.

`wired` permits arbitrary surrounding code. `compiled` compares the output and the ordered word of probe identities and branch outcomes with direct short-circuit evaluation. Below the length of that word the interpreter exhausts its budget. At or above it the traces agree exactly. The generated bank contains one row per test occurrence. With a nonempty finite basis of sufficient bundles, `basis` turns this into a decision procedure. The caller proves every listed bundle sufficient, every acceptable offer contains one and each probe implements containment. The empty bundle can express unconditional success.

The cost model charges one indexed row, one probe and one conditional successor selection per visited test. Trace lists, list indexing in the model and interpreter fuel serve the proof. The result concerns these abstract operations. It excludes native instruction costs and data layout. This is a standalone lowering lemma. The surface compiler has no new syntax for these guards. A successful guard does not acknowledge a message, consume a session continuation or release a pending I/O buffer. Those operations still require the [owner's evidence](lifetime.md).

Run `lake build Proof.Audit` with the pinned toolchain to check the model and the transitive axioms.
