# Koto Reasoning

## Rule

State assumptions and explain the problem in ordinary English. When a claim depends on a type, a transition, or equivalence of observations, give the Koto judgment or law and the premises it uses. An implementation also needs a correspondence argument for its target.

Imported results remain external evidence until their assumptions and route into `Γ, Δ, Θ, χ, Σ, Μ, Φ, Obs, Π` are explicit. Persist only reusable framework artifacts in Koto; keep downstream implementation models with their target.

## Activation Rules

| Subject | Model explicitly |
|---------|------------------|
| Protocols | Sessions, duality, projection, branches, and typestate |
| Effects | Signatures, handlers, dispatch, retries, cancellation, and composition order |
| Polymorphism | Parametric versus F-bounded families and their laws |
| Control and staging | Continuations, suspension, `reify`/`reflect`, and Cont/Expr correspondence |
| Nonblocking behavior | `wouldBlock`, `errMore`, progress, ownership, and exact-once finalization |
| Semantic analysis | Target behavior, defects, and control-dependent performance claims |

The table also applies to API design, concurrency, documentation and refactoring when those tasks change a semantic claim. Wording, formatting and path corrections can be checked against the existing rule.

## Minimum Artifact per Task Class

| Task Class | Minimum Koto Artifact |
|-----------|------------------------|
| New design | `Γ \| Θ ⊢ e @ r : T \| Δ ▷ Θ'`, plus the relevant session/global type and required laws |
| Generic or self-typed API | A term of type `∀α. τ` or `∀α <: F[α]. τ`, with the laws each instantiation must preserve |
| Code review / reading target code | `⟦target⟧⁻¹ = e` plus `Γ \| Θ ⊢ e @ r : T \| Δ ▷ Θ'` |
| Bug diagnosis | `e_actual`, `e_expected`, and the violated typing/reduction/law statement |
| Performance analysis | Identify the Cont or Expr representation, the hot path, and where reification or allocation occurs |
| Semantic documentation | notation from [`../../notation.md`](../../notation.md) plus the invariant or law being documented |
| Other semantic work | The question, the relevant judgment or law, its derivation, and the remaining proof obligations |

If the program or its assumptions are still unknown, state what is missing before drawing a semantic conclusion.

## Operational Workflows

State the term, local session, or global protocol the result concerns. Check its obligations and show how it corresponds to the design decision or target behavior. Save the model if another derivation can use it. [Design and review workflows](two-world.md#canonical-workflows)

## Object Language vs. Meta-Language

| Level | Purpose | Examples |
|------|---------|----------|
| Object language | terms and types being reasoned about | `bind`, `perform`, `!τ.S`, `Outcome[τ_e]` |
| Meta-language | statements about derivability or equivalence | `Γ \| Θ ⊢ e @ r : T \| Δ ▷ Θ'`, `dual(S) = S'`, `e ↦ e'` |
| English prose | explanation and guidance | assumptions, examples, the scope of a theorem, or instructions for running a check |

## Target Correspondence

Use the target's parser, typechecker, compiler metadata, schemas, or documented interfaces; raw text is insufficient when types matter. Derive mappings through [abstraction](../../realization/abstraction.md), [compilation](../../realization/compilation.md), and [runtime roles](../runtime/packages.md).

## Three Laws to Check First

```text
bind (pure v) (λx. e) = e[v/x]
bind m pure       ≅  m       when rightUnitAdmissible(m)
reify (reflect ξ) ↦* nf_E(ξ)
canonical(ξ) ⇒ nf_E(ξ) = ξ
```

The right-unit equation is observational and conditional. Check handler/effect coverage, session compatibility, policy-relative control order, middleware order, deterministic elaboration, ownership on `wouldBlock`, named finalization, and hot-path allocation where applicable.

## Persistence

Retain artifacts that refine the calculus, generalize a target mapping, expose an invariant or counterexample, or support future verification. Keep definitions in the specification, procedures in workflows, brief rationale in notes, and verified provenance in references. Use the [lift lifecycle](lift-format.md) for target-owned models.
