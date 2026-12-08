# Skill: Verify Effect Handler Coverage

## Trigger

verify effects, check handler, effect coverage, unhandled operation

## Result

Identify which operations the handler covers and which effects remain. Check the session join across its arms, the resource and session conditions for leaving a continuation unused, and the agreement of each named policy with its staged form.

## Workflow

### 1. Identify Effect Row

Read the effect row `Δ` from the computation's typing judgment. Each
qualified operation name has an argument type and a result type.

```text
Γ | Θ_in ⊢ e @ r : Eff[τ] | Δ ▷ Θ_e
Δ = {family_i::op_i : τ_i ⇝ σ_i}_{i∈I}
```

### 2. Identify Handler

For each `handle e with h`, find its return clause and list the operations
with a clause of their own. Each name appears once.

```text
ops(h) = {family_i::op_i}_{i∈H}
```

### 3. Partition and Check Coverage

Split the input row into operations handled here and operations left for
the enclosing computation.

```text
Δ = Δ_handled ⊎ Δ_residual
dom(Δ_handled) ⊆ ops(h)
```

A generic handler may cover a resource-neutral operation whose parameter
and result are unrestricted. Session operations use the indexed session
rules. The two `iox` control operations use named policies. For each
generic clause, check the parameter type and the resource and session
transitions of its one-shot continuation `k`. A deep continuation runs
under the same handler. A shallow continuation runs the saved code outside
that handler. [Handler typing](../../typing.md#ii3--effects)

If a clause returns with `k` unused, ordinary `handlerExit` requires
`cap(k)=·⇒·` and `sessCap(k)=id_Σ`. For example, saved code that still
owes a `close` has a session step left to perform. Resume it once or
justify a terminal exit with a named `sessionAbort` witness. Check that
all clause outputs agree on their session state through `branchJoinΣ`.

For an `ioxControlOp`, find the matching `T-POLICY-*` derivation. If the
policy is staged, check its `T-EXPR-POLICY-*` image and the corresponding
`PolicyDelimiter_K`. The staged body and captured frames account for the
session transition. The delimiter itself contributes
`sessCap(pd)=id_{out(transformer(D))}`. [Policy typing](../../typing.md#ii8--endpoint-control--systems)

### 4. Identify Residual Effects

Let `Δ_h` contain the effects of the return and operation clauses. The
output row includes those effects and the input effects left unhandled.
The generic handler rules require empty input and output resource rows.

```text
Δ_out = (Δ \ ops(h)) ∪ Δ_h
Γ | · ⊢ handle e with h @ r : Eff[τ'] | Δ_out ▷ ·
```

For example, a clause can issue another operation while answering the first.
Include that operation in `Δ_h` even if the original computation never
requested it.

### 5. Check Composition

When handlers compose (`handle (handle m with h₁) with h₂`):

1. Inner handler h₁ transforms `Δ₀` to `(Δ₀ \ ops(h₁)) ∪ Δ_h₁`.
2. Partition that row into the subset handled by h₂ and the declared residual.
3. Include `Δ_h₂` in the final row.
4. Require the final residual to be empty or explicitly declared.

### 6. Verify a Declared Middleware Lift

Only `AffineMiddleware` with a declared Koto lift has the shallow-handler
coverage check described here. For such ordered chains:

1. Verify each lifted middleware intercepts only its declared operation footprint.
2. Verify composition order matches effect priority.
3. Make any overlapping interception and shadowing order explicit.

## Constraints

Treat `HostOnlyMiddleware` as an ordered target wrapper. Interpreting it
as a source handler requires a separate calculus and correspondence proof.
[Middleware rules](../../realization/middleware.md)
