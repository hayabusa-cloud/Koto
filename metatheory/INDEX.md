# Koto Metatheory

The [kernel](../kernel.md) states the contract. These companions spell out its properties and proof obligations. To find out which claims have been checked, use the [correspondence guide](../correspondence.md), then follow the [proof module index](../rules/workflow/proofs.md#project-layout) to the Lean declarations. The [acceptance criteria](../rules/workflow/proofs.md#acceptance) explain how to validate them.

| File | Scope |
|------|-------|
| [Formal properties](properties.md) | Preservation, progress, scoped completeness, composition, and impossibility |
| [Deterministic and distributed realization](realization.md) | Local observations, state budgets and the cost of exact request identity |
| [Logical relations](logical-relations.md) | Identities, step-indexed Kripke relations, CIU, soundness, and adequacy |
| [Sessions and outcomes](sessions-outcomes.md) | Duality, projection, endpoint control, and policy-indexed I/O |
| [Guardrails](guardrails.md) | Scope, assumptions, and imported-theory boundaries |
| [Shallow handlers](shallow-handlers.md) | Suspension elimination and middleware correspondence |
