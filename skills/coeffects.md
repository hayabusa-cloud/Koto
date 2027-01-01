# Skill: Design with Coeffects and Comonads

## Trigger

design with context, coeffects, comonad, cove, contextual observation

## Result

Identify the context the operation can read and the usage of its focus. Check the requirement and comonad laws, preservation of focus usage (`P-COEFFECT-FOCUS`), and composition with any effects.

## Background

Effects (kont) model what a computation requests from the environment. Coeffects (cove) model what context a computation requires to be well-posed.

| Carrier | Package | Purpose |
|---------|---------|---------|
| `Eff[τ_a]` | kont | Requested interactions |
| `Req[τ_c]` | cove | Semantic requirements over context `τ_c` |
| `View[τ_c,τ_a]` | cove | Comonadic observation: focused `τ_a` under context `τ_c` |
| `Cmd[τ_c,τ_a,τ_b]` | cove | CoKleisli command: `View[τ_c,τ_a] → τ_b` |

## Workflow

### 1. Identify Contextual Requirements

Use `Req[Config]` for a predicate on configuration, or `Req[Capabilities]` for a predicate on the capabilities available to the caller. To inspect a suspended computation, use `SuspensionView[τ_c,τ_a;Δ]`. Its `Δ` records the operations the continuation may still perform.

### 2. Formalize in Koto

```text
ambientForm_{·,Γ}(τ_c)
Γ ⊢ c : τ_c | ε        Γ | Θ ⊢ a : τ_a | ε ▷ Θ'
Γ | Θ ⊢ observe(c,a) : View[τ_c,τ_a] | ε ▷ Θ'

Γ | Θ ⊢ v : View[τ_c,τ_a] | ε ▷ Θ'
Γ | Θ ⊢ extract v : τ_a | ε ▷ Θ'
Γ | Θ ⊢ duplicate v : View[τ_c,View[τ_c,τ_a]] | ε ▷ Θ'

Γ ⊢ f : View[τ_c,τ_a]→τ_b | ε
Γ | Θ ⊢ extend v f : View[τ_c,τ_b] | ε ▷ Θ'

use(View[τ_c,τ_a]) = use(τ_a)
un(τ_c)
```

Ambient context is duplicable; focused authority is not. When `τ_a` is affine or linear, `View`, `Checked`, and `Guarded` carriers remain in `Θ`. Observe them nondestructively only through a declared `borrowχ`; consuming eliminators must return or transfer the focus exactly once.

### 3. Verify Comonad Laws

```text
extract (extend v f) = f v
extend v extract = v
extend (extend v f) g = extend v (λw. g (extend w f))
```

### 4. Verify Requirement Laws

`CR-ALL` defines how to evaluate a conjunction at context `c`.

```text
needExpr(c, reqAll(χ₁,…,χₙ)) ↦ ∧ᵢ needExpr(c, χᵢ)
```

For pure, total predicates at a fixed context, adding a true requirement leaves the Boolean answer unchanged, and adding a false one makes the answer false. Swapping two requirements gives the same answer. In `code.hybscloud.com/cove/expr`, `expr.All` tests its operands from left to right and stops at the first false one. Swapping them can therefore change which predicates run. [Reduction rules](../reduction.md#iii11--coeffects-comonads-and-commands)

### 5. Compose with Effects

When both effects and coeffects are present:

```
Γ | Θ ⊢ e @ r : T | Δ ▷ Θ' ; χ ; Σ ; Μ ; Φ ; Π
Obs[P,E] = P × Ctrl[E]
```

where `Δ` is the effect row, `Θ` is the linear resource frontier, and `χ` is the coeffect/context evidence.

The effect handler discharges `Δ`; the coeffect evidence `χ` is supplied at the observation boundary.

### 6. Map to cove Carriers

Use the [contextual compilation rules](../realization/compilation.md#vi11--contextual-compilation) for `cove` and its `expr`, `step` and `world` subpackages.

| Koto | Go |
|------|----|
| `View[τ_c,τ_a]` | `cove.View[⟦τ_c⟧_T,⟦τ_a⟧_T]` |
| `Cmd[τ_c,τ_a,τ_b]` | `cove.Cmd[⟦τ_c⟧_T,⟦τ_a⟧_T,⟦τ_b⟧_T]` |
| `Req[τ_c]` | `cove.Req[⟦τ_c⟧_T]` |
| `ReqExpr[τ_c]` | `expr.Req[⟦τ_c⟧_T]` |
| `need(c,r)`, `needExpr(c,χ)` | `r(c)`, `χ.Eval(c)` after binding the operands in source order |
| `stepObserve(c,ξ)` | Decode the pair from `step.StartExpr(c,ξ)`. |
| `stepObserveIndexed(c,n,ξ)` | Keep the result of `kont.StepExpr(ξ)` and wrap its suspension `h` with `world.Observe(order, world.Point[C]{World: c, Index: n}, h)`. |
| `observe(c,a)` | `cove.Observe(⟦c⟧,⟦a⟧)` |
| `extract v` | `v.Extract()` |
| `duplicate v` | `cove.Duplicate(v)` |
| `extend v f` | `cove.Extend(v,f)` |

Retain the policy origin when projecting a tree with `χ.Predicate()`. For each indexed trace, record the preorder at observation. Verify that every `resumeTo` uses that binding before lowering to `s.ResumeTo(reply, after)`. Decode both observation and resumption by testing `Completed()` on the returned carrier.

### 7. Persist Reusable Output

Persist reusable coeffect terms in `{target-root}/{target-scope}/lift/{concept}.md` only when the target project supplies a documentation root and the term has future target or framework value. In the derivation, cite the [coeffect typing rules](../typing/coeffects.md), [reduction rules](../reduction.md) and [coeffect realization](../realization/coeffects.md). Update `{target-root}/{target-scope}/lift/INDEX.md` in that target-owned root.

## Constraints

- Must keep `Δ` effect demand distinct from `χ` coeffect/context evidence.
- Must require `ambientForm_{Ξ,Γ}(τ_c)` for contextual carriers and preserve `use(View[τ_c,τ_a])=use(τ_a)` through every eliminator.
- Must not collapse `Μ` runner observation memory into `Req`, `View`, or `Cmd`.
- Must cite the local coeffect/runtime rules when persisting reusable coeffect terms.
