# Koto — Systems Contracts and Realizations

Koto expresses systems behavior and the obligations of realizing it. Its calculus supplies typed terms, effects, ownership, sessions, operational semantics, and laws for composition and execution.

Koto sits above the `urex` asynchronous I/O runtime and targets Go by default. [Systems architecture](architecture.md)

The organizing interfaces are [contracts, realizations and live transitions](realization/contract.md).
They connect the calculus to host resources, conditional time and direct
execution cost. Their general preservation obligations remain research targets;
the checked fragments below provide concrete starting points.

## Kernel

```text
J_K = Γ | Θ ⊢ e @ r : T | Δ ▷ Θ' ; χ ; Σ ; Μ ; Φ ; Π

Obs[P,E] = P × Ctrl[E]
Ctrl[E] = {ok, wouldBlock, errMore} ∪ {fail(e) | e ∈ E}
```

The [kernel](kernel.md) defines the judgment; the [notation ledger](notation.md) defines each symbol. Compact `Σ` denotes the checked session transformer `Σ₀⇒Σ₁`, or an identity transformer where the surrounding rule permits it.

| Plane | Meaning |
|-------|---------|
| `Γ` | Unrestricted value assumptions |
| `Δ` | Visible operations and handler coverage |
| `Θ` | Linear owned authority |
| `χ` | Ambient requirements and observations |
| `Σ` | Role-local session frontier |
| `Μ` | Runner realization evidence |
| `Φ` | Temporal and proof obligations |
| `Obs` | Payload and endpoint control |
| `Π` | Explicit control policy |

These planes remain distinct. A translation between them requires a named rule and its premises.

## Scope

The calculus combines typed values, computation polarity, algebraic operations and handlers, linear resources, role-local sessions, and explicit nonblocking outcomes. Target mappings must preserve the declared source contracts.

The [property sheet](metatheory/properties.md) states soundness, scoped completeness, conservativity, consistency, and correspondence obligations. Completeness is limited to the declared finite fragment; a written theorem is not a checked proof.

## Proofs and Realizations

The [compiler](compiler.md) checks finite sequencing and
[received-value branching](realization/branching.md). Both fragments have
composition, resource framing, execution correspondence and conditional polling
proofs. `koto compile` emits Go that calls a concrete host directly. `koto target`
compiles the checked endpoint for a host-driven event loop in any of the five
target formats. Each command produces a Lean certificate for the program.
[Endpoint targets](realization/endpoint-ir.md#project-to-a-host-driven-target)

[Checked specialization](realization/specialization.md) resolves named local
values and Boolean decisions into a finite tree, checks every source arm, and
preserves exact returned values. The branching model conservatively embeds
sequencing, preserving admission, composition, polling depth and coupled
execution. Parsing, encoding and Go/host execution retain explicit
correspondence premises.

The [coupled execution model](realization/execution.md) connects source actions
to request lifetimes. `koto trace` checks a reported execution prefix and its
exact residual obligations with Lean; a source return may leave requests live.
The [proof requirements](rules/workflow/proofs.md) define toolchain pinning and
acceptance. These results cover the named fragments; runtime mappings require
their own correctness and performance evidence.

Use the [repository index](INDEX.md) to navigate the specification and [Using Koto](intake.md) to apply it.
