# Using Koto

Begin with the systems contract and required guarantee. Choose a fragment that
can express them, state its assumptions, and identify the correspondence to
the intended execution. A missing fragment is an explicit extension obligation.

Use three connected questions from the [architecture](architecture.md):

1. What behavior and residual obligations does the component promise?
2. Which implementation and host can realize that contract, with what evidence?
3. If execution changes while running, how are its outstanding obligations preserved?

The [realization interface](realization/contract.md) defines these design
obligations and separates them from the current compiler's coverage.

For executable finite programs, start with the [compiler guide](compiler.md)
and [runnable Go example](examples/compiler/README.md). The procedure below
also applies to the broader calculus and contracts outside that compiler fragment.

## Identify the Model

| Subject | Koto representation |
|---------|---------------------|
| Values and computations | `τ` and `Eff[τ]`, `Cont[R,τ]`, or `Expr[τ]` |
| Protocol | Local session `S` and global choreography `G` where applicable |
| Operations | Effect row `Δ` and declared constraints `K` |
| Ownership | Linear authority `Θ` |
| Context | Modal/coeffect requirements and observations `χ` |
| Realization | Runner evidence `Μ` |
| Progress | Temporal and liveness obligations `Φ` |
| Results | `Obs[P,E] = P × Ctrl[E]` |
| Policy | Explicit endpoint-control policy `Π` |

Use the [notation ledger](notation.md) for each symbol's sort and expansion. An omitted plane must be unchanged, a declared unit, or explicitly supplied by the enclosing statement.

## Derive and Check

1. State the term, type, effects, ownership flow, session transformer, and required property.
2. Derive the judgment using the [typing rules](typing.md) and the relevant [specification companions](INDEX.md#specification).
3. Reduce under the declared premises; preserve the distinction between `ok`, `wouldBlock`, `errMore`, and `fail(e)`.
4. Map the model to the chosen target using an explicit correspondence witness.
5. Check the claim at its stated scope. Distinguish a specification, a checked model, a runtime test, and a proved implementation refinement.

The [workflow catalog](skills/INDEX.md) provides focused procedures for design, review, debugging, and verification. The [runtime roles](rules/runtime/packages.md) describe target instances; they do not add dependencies to the specification.

## Mechanization

Start with the [checked sequencing example](examples/checked-sequence.md), then read the [fragment correspondence](correspondence.md) and [Lean proof requirements](rules/workflow/proofs.md). The checker also accepts [finite received-value branching](realization/branching.md), with its own proof and realization boundary. The broader theorem sheets remain obligations unless supported by a matching named artifact.

## Documentation

Keep Koto's definitions, reusable examples, rationale, and proof correspondence in this repository. Models and implementation evidence for another product belong with that product. Explain public contracts directly and document only the assumptions required to use or validate them.
