# Koto Authority

Koto defines its own specification, terminology, and proof acceptance requirements. They are self-contained in this repository and do not depend on another project's rules.

## Specification Precedence

| Rank | Surface | Role |
|------|---------|------|
| 1 | [Kernel](kernel.md) and its ordered specification companions, including [notation](notation.md) and [properties](metatheory/properties.md) | Core calculus, mathematical notation, and theorem statements |
| 2 | [Reasoning](rules/workflow/reasoning.md), [operational support](rules/workflow/operational-support.md), [two-world reasoning](rules/workflow/two-world.md), [runtime roles](rules/runtime/packages.md), and [Using Koto](intake.md) | Application and correspondence requirements |
| 3 | [Rules](rules/INDEX.md) and [workflows](skills/INDEX.md) | Modeling and target constraints; reusable procedures |
| 4 | [Examples](examples/INDEX.md), [notes](notes/INDEX.md), and [references](refs/INDEX.md) | Demonstrations, rationale, and provenance |

The [contributor guide](AGENTS.md) governs repository editing. It does not replace the formal specification.

## Evidence

External sources support documented claims; they do not override local definitions. Record required provenance in `refs/` and state the corresponding local assumptions and scope.

Lean proofs supply evidence for named specification claims under the [proof policy](rules/workflow/proofs.md). Their sources, configuration, correspondence, and audit belong to this project. A successful proof of a fragment does not establish the entire calculus or a target implementation.

## Distribution

A standalone distribution must include every document and proof input needed to interpret and validate its claims. Validate the actual distribution before asserting completeness; files available only in a working tree are not part of a published snapshot.
