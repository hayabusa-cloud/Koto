# Two-World Reasoning

## Principle

Specify higher-order behavior in Cont-world. To run it through the Expr
machine, show that staging produces an expression `ξ` in finitely many
steps. A well-typed recursive computation can keep evaluating at this point.
`reflect` takes a completed expression back to a computation whose behavior
can be compared with the original. [Staging domains](../../realization/runner.md#iv0--staging-domains)

## The Two Worlds

| Aspect | Cont-world | Expr-world |
|--------|-----------|-----------|
| Purpose | Specification, design, reasoning | Execution, performance, deployment |
| Medium | Closures, higher-order functions | Data frames, first-order dispatch |
| Representation | `Cont[R, τ_a]`, `Eff[τ_a]` | `Expr[τ_a]`, pooled frames |
| Allocation | Closures may capture or escape; realization is target-dependent | Explicit frames admit stack or pool realization; zero allocation requires proof |
| Strength | Expressiveness, compositional laws, semantic clarity | Explicit state, bounded realization, direct dispatch |
| Limitation | Captures may impose target allocation cost | Representation is more rigid and requires correspondence evidence |

## Canonical Workflows

| Design: Koto → target | Required result |
|----------------------|-----------------|
| Formalize | Term, operation row, protocol, and handler responsibilities; compose with `bind`, `map`, `then`, and `perform` |
| Typecheck | Derive `Γ \| Θ ⊢ e @ r : T \| Δ ▷ Θ'`; discharge handler coverage and session duality or declare residuals |
| Reduce | Simplify under the laws and their side conditions |
| Compile | Derive `⟦·⟧_Cont` for specification/testing and `⟦·⟧_Expr` for the selected realization; retain `D`, `ψ`, and exact source images in `Session*IR_D` until `checkedSessionErase_{Ω,𝓗}` |
| Verify | Check `reify(reflect(ξ)) ↦* nf_E(ξ)` and canonical `nf_E(ξ)=ξ`; use Cont tests and Expr benchmarks for the selected target |
| Persist | Save reusable artifacts in their owning specification or target model |

| Review: target → Koto | Required result |
|----------------------|-----------------|
| Lift | Apply abstraction rules to source idioms and effects; reconstruct the term and judgment |
| Reduce | Obtain the smallest semantically complete model |
| Verify | Check typing, scoped properties, and laws; express defects as violations of named obligations |
| Correct and map | Derive the corrected target through compilation and mapping rules |
| Report and update | State supported results and update reusable models |

## Constraints

1. **Design in Cont first.** Every async process, protocol, or effect begins as
   a Cont-world computation. Expr-world is a refinement step, not a starting
   point.

2. **Check what each round trip preserves.** For each host manifest satisfying
   `WFHostManifest(𝓗)` and each `⟨D,e⟩ ∈ compilerDomain(Ω,𝓗)`, the target must
   realize the behavior specified by that derivation. Starting with a typed
   expression `ξ`, reflection followed by reification must reach its normal
   form, `reify(reflect(ξ)) ↦* nf_E(ξ)`. Starting with a computation
   `m` in the staging domain, the reverse trip must preserve observable
   behavior, `reflect(reify(m)) ≅ m`.

3. **Effects declare intent, handlers interpret.** An effect operation
   (`perform op(v)`) is a statement of need, not an action. The handler,
   dispatcher, backend, or endpoint decides how to fulfill it. This separation
   is what makes Cont-world a specification language.

4. **Cont-world is the formal authority for reviews and reasoning.** When
   analyzing correctness, composability, or protocol adherence, reason about
   the Cont-world program. Expr-world is verified by the directional
   normalization and observational-equivalence laws.

5. **Cross the checked Expr boundary for allocation-sensitive realization.**
   When closure escape cannot be discharged, reify the affected computation,
   select an explicit frame realization, and verify its allocation and cost
   obligations. Expr representation alone does not prove zero allocation.

## Equational Reasoning Tools

### Monad Laws (`kont` bridge)

```text
bind (pure a) (λx. e) ↦ e[a/x]
rightUnitAdmissible(m) ⇒ bind m pure ≅ m
assocAdmissible(m,f,g,χ,Φ) ⇒ bind (bind m f) g ≅ bind m (λx. bind (f x) g)
```

Left identity opens the scoped continuation by capture-avoiding substitution.
For example, if the body is `pure fd`, opening it preserves its owned handle.
The premises on right identity and associativity specify which continuations,
contexts and scheduler interleavings admit the equations under `CUT`.

### Effect Laws (`kont` bridge)

```text
Handler return:
  handle (pure a) with {return x→e_r; …} ↦ e_r[a/x]        (H-RETURN)
Handler operation:
  handle 𝔈[perform op(v)] with h
    ↦ eᵢ[v/pᵢ, κ[handle 𝔈[□] with h]/kᵢ]                   (H-PERFORM)
       where h = {…; op(pᵢ,kᵢ)→eᵢ; …}
       and 𝔈 has no inner deep or shallow handler covering op
```

### Session Type Laws (`sess` bridge)

```text
dual(!τ.S) = ?τ.dual(S)
dual(?τ.S) = !τ.dual(S)
```

For well-formed payload types `τ₁` and `τ₂`, a role with type
`!τ₁.?τ₂.end` sends a value of type `τ₁` and then receives one of type `τ₂`. Its peer has
type `?τ₁.!τ₂.end` and performs the matching receive and send in that order.

### Endpoint-Control Algebra (`iox` bridge)

With a witness `W_E : OutcomeJoinCarrier_Π[E]`, `ok` is the identity for
the join. For example, `ok ⊔ₒ^Π wouldBlock = wouldBlock`.

When one endpoint reports `wouldBlock` and another reports `errMore`, the
progress policy selects `errMore` and the defer policy selects `wouldBlock`.
The strict policy selects the failure class `fail_cf` after failure payloads
are erased. To produce a result in `Ctrl[E]`, its witness must also supply
the least failure payload `s`, giving `fail(s)`. A source term that joins
two outcomes needs the type-indexed witness `OutcomeJoinWitness_Π[τ_e]`.
[Merge policies and payloads](../../metatheory/sessions-outcomes.md#viii22--payload-join-and-source-witness)

## Related Guidance

[Reasoning](reasoning.md) defines activation, required artifacts, and closure. [Abstraction](../../realization/abstraction.md) and [runtime roles](../runtime/packages.md) govern target correspondence. The [design note](../../notes/design.md) explains the separation.
