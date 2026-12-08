# Skill: Koto Review

## Trigger

review Koto, review code, review diff, review module, review protocol, review effect, review handler, review session, semantics review, consistency review

## Scope

Identify the term and role whose behavior the implementation must preserve.
For a blocked read, for example, ask who still owns the buffer, which action
can be retried, and what result the endpoint observes. State the answers in
the relevant parts of the kernel judgment. [Specification authority](../authority.md)

```text
Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
  ; χ ; Σ ; Μ ; Φ ; Π

Obs[P,E] = P × Ctrl[E]
Ctrl[E] = {ok, wouldBlock, errMore} ∪ {fail(e) | e ∈ E}
```

## Result

For each finding, identify the relevant rule and the evidence that confirms it, refutes it or leaves it open. For a semantic correction, check the revised target against its model.

## Workflow

1. Read the relevant specification, target source, documentation, tests, build configuration, and existing models. Identify which parts of the judgment support the claim and which package implements the operation. [Runtime roles](../rules/runtime/packages.md)
2. Verify material theory or platform claims against primary sources. Classify each as a model, law, obligation, admissibility witness, counterexample, or uncertainty.
3. Lift target behavior as `⟦target⟧⁻¹ = e` and derive its judgment. Check public contracts against that same model.
4. Check the applicable [properties](../metatheory/properties.md): soundness, scoped completeness, composition, preservation, progress, adequacy, determinism/confluence, monotonicity, parametricity, fairness, linearity, affinity, duality/projection, and contextual/Kripke obligations. Reject hidden state, extra planes, collapsed controls, and unsupported public commitments.
5. Classify findings as confirmed, false positive, or uncertain; cite both the governing obligation and the exact supporting or violating surface.
6. Express confirmed corrections in Koto first. Respect review-only scope; otherwise apply the smallest corresponding edit and recheck it.
7. Update the specification directly for Koto work. Keep reusable target lifts and evidence with their owner under the [lift format](../rules/workflow/lift-format.md).
8. Revisit confirmed and uncertain findings, recheck source-dependent claims, and report only conclusions supported by the final evidence.

## Severity Classification

| Issue | Severity | Koto Rule |
|-------|----------|-----------|
| Effect operation neither handled nor declared residual | Error | T-HANDLE coverage |
| Session used after close | Error | T-CLOSE linearity |
| Duality violation | Error | DUAL-INV |
| Missing dual endpoint | Warning | PROJ-DUAL |
| Endpoint-control collapse | Error | NO-COLLAPSE |
| Hidden ownership transfer | Error | LINEAR / noHidden |
| A recursive session can return to its variable without a communication step | Error | [Session guardedness](../rules/modeling/guardedness.md) |
| Codec field order mismatch | Error | LayoutWitness |
| Cross-target type mismatch | Error | target/Koto correspondence |

## Constraints

- Load local authority and lift the relevant fragment before reporting semantic defects.
- Preserve the canonical partition and explicit uncertainty.
- Distinguish formal claims, source evidence, target artifacts, and verified correspondence.
