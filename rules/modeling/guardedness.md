# Guardedness and Contractivity

Use the canonical [session formation rules](../../metatheory/sessions-outcomes.md#vii1--duality-and-local-well-formedness): `WF_S(S) iff · ⊢ₛ S`. They check scope and guarding at every recursion binder.

Guardedness must be invariant under renaming a bound variable and under
duality. Substitution must avoid capturing variables.

## Check

1. Derive `V ⊢ₛ S` from the outermost type, retaining enclosing binders.
2. At each `μα.S`, check `guarded_S(α,S)` and derive the body under `V,α`. Only free occurrences of this binder's `α` count; a shadowing binder starts its own check.
3. Require a closed derivation before admitting an endpoint. Distinguish an unbound variable, direct self-reference, and a longer path without a communication guard.

The guards are `!`, `?`, `⊕`, and `&`. A nested `μ` is not a guard, and a communication outside a binder does not guard that binder's body. Apply the same criteria in protocol design, duality review, and checker correspondence.

## Examples

| Session | `WF_S` | Reason |
|---------|--------|--------|
| `μα.!Int.α` | Yes | Output guards recurrence. |
| `μα.(α ⊕ end)` | Yes | Selection guards recurrence. |
| `μα.!Int.(μβ.?Bool.α)` | Yes | The inner body retains the outer binder; `β` is unused. |
| `μα.α` | No | Immediate self-reference. |
| `μα.μβ.α` | No | Neither binder guards the outer recurrence. |
| `μα.!Int.(μβ.β)` | No | The inner recurrence has no guard. |
| `μα.!Int.(μα.α)` | No | The inner binder shadows the outer one and is unguarded. |
| `μα.!Int.β` | No | `β` is unbound. |

## Checker Correspondence

```text
checkerCorrespondsGuardedness(checker) iff
  ∀S. accepts(checker,S) ⇔ WF_S(S)
```

Check the same finite session syntax and payload-formation assumptions. Preserve the three diagnostic categories above; implementation error codes are target evidence.
