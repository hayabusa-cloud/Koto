# Skill: Analyze Requirement

## Trigger

new task, understand requirement, analyze request, requirement intake

## Result

Identify the component’s inputs, guarantees and unresolved assumptions. Record changes to the calculus in Koto and implementation obligations with the target that must meet them.

## Workflow

1. Translate the requirement into a Koto object- or meta-language artifact before semantic reasoning.
2. Use the [modeling vocabulary](../rules/modeling/vocabulary.md) to identify types, sessions, effects, context, constraints, observations, ownership, runner evidence, temporal obligations, and policy.
3. Track owned `R[κ]` in `Θ` separately from copyable `Shadow[κ]`. For runner memory, name allocation, size, and exact-once finalization obligations.
4. State the applicable allocation, queueing, syscall, latency, and target-language constraints.
5. Apply calculus changes to the specification. Keep downstream models with their target under the [lift format](../rules/workflow/lift-format.md).

## Model Selection

| Need | Carrier |
|------|---------|
| Handler-mediated work | `Eff[τ]` |
| Observable continuations | `Cont[R,τ]` |
| Checked first-order realization, including suspension | `Expr[τ]`, usually after `reify` |
| Runtime progress and control | `Obs[P,E] = P × Ctrl[E]` |
| Endpoint-control projection | `Outcome[τ_e]` with explicit `Π` |

## Constraints

- Account for every explicit request constraint; require a target obligation when implementation is requested.
- Keep `Δ`, `Θ`, `χ`, `Μ`, `Φ`, and `Π` distinct. Neither `Outcome` nor delivered observations replace source typing or temporal evidence.
- Keep formal artifacts authoritative; prose explains them. Do not add target obligations outside the stated scope.
