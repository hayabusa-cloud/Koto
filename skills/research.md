# Skill: Koto Research

## Trigger

research, web research, academic papers, literature review, frontier theory, related work, source verification

## Result

State the result that the source actually supports, its assumptions and its limits. Identify where it applies in the existing kernel before using it in a Koto argument.

## Workflow

1. Read [authority](../authority.md), the relevant [kernel](../kernel.md) clauses, [properties](../metatheory/properties.md), [guardrails](../metatheory/guardrails.md), and existing references.
2. State the question and identify its subject, such as a theorem, platform contract, target mapping or verification result. Name the kernel components it could affect and the admission question it raises.
3. Choose a primary paper for a theorem, an official specification for a platform contract, or source artifacts for an implementation claim. Record the title, author or owner, venue or origin, version or date, and source link. Check that it supports the claim at the stated scope.
4. State the Koto claim, its assumptions, its limits, and the nonempty set of existing planes to which it applies. Show how it preserves their distinctions. Account explicitly for coercion, ownership, scheduling, runner memory and terminality.

5. Apply the [admission test](../kernel.md#3--admission-test). Keep uncertain, unsupported, or inadmissible claims unresolved; do not promote them into the calculus.
6. Save required verified provenance in `refs/`, brief durable rationale in `notes/`, and established definitions in their canonical specification. Update affected indexes and check links and claim scope.

## Constraints

- Verify source identity, version, claim support, assumptions, and fragment.
- Preserve the kernel partition, control cases, ownership, scheduler, memory, and terminality boundaries.
- Retain only evidence needed to interpret or develop the formal foundations.
