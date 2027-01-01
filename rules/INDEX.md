# Koto Rules

The [kernel](../kernel.md) and its ordered companions define the calculus. These rules explain how to model a program, map it to a host and check the resulting claims. See the [repository index](../INDEX.md) for the specification.

For an endpoint change, start with the [reasoning workflow](workflow/reasoning.md). For a new host, identify the [runtime operations](runtime/packages.md) and their [target representations](target/mapping.md). Define each rule once, state its assumptions and link to it from supporting guidance.

| File | Scope |
|------|-------|
| [Reasoning](workflow/reasoning.md) | Activation, required artifacts, and closure |
| [Two-world reasoning](workflow/two-world.md) | Cont/Expr discipline and canonical design/review workflows |
| [Operational support](workflow/operational-support.md) | Foundation routing, artifact language, and lift lifecycle |
| [Lift format](workflow/lift-format.md) | Target-owned models and correspondence |
| [Proof acceptance](workflow/proofs.md) | Self-contained Lean project and audit requirements |
| [Runtime roles](runtime/packages.md) | Declared target package roles |
| [Modeling vocabulary](modeling/vocabulary.md) | Symbols, modeling order, and common pitfalls |
| [Guardedness](modeling/guardedness.md) | Recursive session well-formedness |
| [Multiple targets](target/multi-target.md) | Shared model and target-specific obligations |
| [Target mapping](target/mapping.md) | Go, C#, C++, TypeScript, and WASM correspondence |
| [Target parity](target/parity.md) | Wire-format and codec invariants |
