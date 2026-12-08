# Lean Proof Validation

The Kripke interpretation of implication checks each lower index.
Ahmed's function relation tests a function body after the application
step. Koto tests the whole application at each remaining index and
persistent extension. Its runner separately accounts for each visible
step. [Dreyer, Ahmed and Birkedal, figure 4](https://people.mpi-sws.org/~dreyer/papers/lslr/lmcs.pdf) · [Ahmed, figure 3](https://people.mpi-sws.org/~dreyer/ats/papers/ahmed06.pdf) · [Koto consumer test](../examples/indices.lean)

Ahmed's value relation relates equal Boolean literals at every index.
Koto's conditional can expose its choice through the tag of a sum.
In the finite endpoint model a typed role can also expose that choice
in its first outgoing message. [Step-Indexed Syntactic Logical Relations, §2.2](https://people.mpi-sws.org/~dreyer/ats/papers/ahmed06.pdf) · [Endpoint observation](../examples/environment.lean)

For the step-indexed adequacy argument, Dreyer, Ahmed and Birkedal choose
an index large enough for the terminating execution in theorem 4.22.
Koto's full-calculus obligation likewise quantifies over all supported
initial worlds. Its separately checked finite endpoint bound counts
successful polls. [Logical Step-Indexed Logical Relations](https://people.mpi-sws.org/~dreyer/papers/lslr/lmcs.pdf) · [Koto adequacy](../metatheory/logical-relations.md#ix1--proof-method-step-indexed-kripke-logical-relation)

[Lean's proof-validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
distinguishes validity of a proof from the intended meaning of its statement.
The kernel and transitive axiom audit check the proof. To interpret its
statement, compare the definitions and assumptions with the specification.
[Specification correspondence](../correspondence.md)

The [Lake reference](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
documents builds and isolated proof checking. Koto pins Lean 4.35.0 and uses
its bundled libraries. The audit uses that version's `Lean.collectAxioms`,
declaration-kind inspection, and defining-module metadata. Online documentation
is supporting provenance; the pinned source and installed command help determine
the accepted tool behavior.

Route: proof evidence in `Φ` for the specified `Γ`/`Θ`/`Σ`/`Obs` fragment.
Tool availability or a successful proof of a different statement supplies no
implementation, timing, or cost theorem.
