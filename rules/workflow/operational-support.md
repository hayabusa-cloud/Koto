# Koto Operational Support

Use this guide when applying a result from another formal system, documenting
how a target implements a Koto operation, or reviewing that implementation.
Koto's own specification defines its terms and rules.

## Foundation Routing

For each imported result, cite the source, state its assumptions and law,
and identify the part of the kernel it describes. The mapping must be
nonempty and use only existing planes. Justify how it preserves the
separation of effects, ownership, context and runner memory, the independence
of policy from sessions and fairness, and the distinctions among `ok`,
`errMore` and `wouldBlock`. Make any coercion, transfer of ownership,
scheduling decision, use of runner memory or terminality assumption explicit.

Routing table:

| Source family | Route |
|---------------|-------|
| monads, Lawvere theories, algebraic effects, handlers | `Δ + Γ + Φ` operation, handler-law, and adequacy evidence |
| CBPV, effect/coeffect systems, modal effects, rows, capabilities | `Γ + Δ + χ + Φ` polarity, demand, modality, and elaboration evidence |
| linear types, affine handlers, runners, comodels | `Θ + Δ + Μ + Φ` authority, continuation-use, and realization evidence |
| sessions, choreographies, communicating systems | `Σ + Θ + Φ + Obs` projection, duality, fidelity, and protocol-observation evidence |
| guarded recursion, Kripke worlds, logical relations | `χ + Φ` world, later, relation, and adequacy evidence |
| automata, traces, monitors, model checking, games | `Obs + Φ + χ` observation, acceptance, counterexample, and bound evidence |
| verified compilers, generated code, staging, layout witnesses | `Γ + Μ + Φ + Obs` correspondence and target-realization evidence |
| security labels, governance, capabilities, release policy | `Δ + Θ + χ + Φ + Π + Obs` explicit authority and policy evidence |

An external source supplies evidence for the claim made under its stated
assumptions. Adding a new plane, control constructor or implicit mechanism
requires a conservative extension under the [kernel admission test](../../kernel.md#3--admission-test).

## Artifact Language

Write explanations, scope and instructions in ordinary English. Use
mathematical notation for syntax, judgments, rules, equations and proof
obligations whose exact form matters. For example, `sessCap(k) = id_Σ` states
exactly what a stopping continuation must preserve. A sentence suffices to
say where the rule is defined or how to check it. Preserve its assumptions,
authority and evidence when editing either form.

## Lift Lifecycle

A lift describes how a target program corresponds to Koto. Store it with the
target and link it from the target's index when there is one. For work on
Koto itself, edit the relevant specification or guide directly.

Record the judgment, its endpoint observations, and the code, documentation,
tests or artifacts they describe. State the applicable soundness, scoped
completeness, composition, duality, correspondence, Kripke and verification
obligations, including any public guarantees and unresolved assumptions.
Mark genuinely absent components explicitly, for example `Σ = none`,
`Μ = none` or `Φ = none`. A change to target semantics must follow the
updated model. [Lift format](lift-format.md)

## Review-Lift Correspondence

For a semantic finding, identify the relevant judgment and the target
behavior that supports or violates it. Correct the model first, then check
the changed implementation against it. Keep reusable findings with the
model they describe. A wording correction can be checked directly against
the existing specification.
