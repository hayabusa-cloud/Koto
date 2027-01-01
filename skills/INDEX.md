# Koto Workflows

Use these procedures to apply the [calculus](../kernel.md) to a concrete question. Each gives its scope, expected result, steps and constraints. State the premises of a semantic claim and the evidence that supports it.

For a new multiplayer rule, [identify what each participant can observe](analyze.md), [design the protocol](design.md) and [check both sides of each exchange](verify/duality.md). If a running program disagrees with the prediction, [compare the traces](debug.md) before changing the endpoint or host.

## Active Framework Skills

| File | Trigger | Summary |
|------|---------|---------|
| [maintenance.md](maintenance.md) | fix Koto, polish Koto, complete Koto | Maintain local specification, proof guidance, product documentation, and navigation |
| [research.md](research.md) | research, web research, academic papers | Check each claim against its sources and record the assumptions it needs |
| [analyze.md](analyze.md) | new task, understand requirement | Extract goals, constraints, resources, effects, observations, policies, and target obligations |
| [design.md](design.md) | design protocol/effect/handler | Type-check and reduce the model, map it to the targets and record reusable guidance |
| [review.md](review.md) | review Koto, review code, full review | Check formal obligations and target correspondence |
| [debug.md](debug.md) | debug issue | Model the observed and expected behavior, locate the first difference and correct its cause |
| [lift.md](lift.md) | lift, abstract, formalize existing | Recover a Koto model from an implementation or its documentation |
| [coeffects.md](coeffects.md) | coeffects, comonad, cove | Describe contextual requirements, views and commands with `cove` |

## Active Verification Skills

| File | Trigger | Summary |
|------|---------|---------|
| [verify/effects.md](verify/effects.md) | verify effects, check handler | Coverage, residual effects, and policy delimiters |
| [verify/runtime-bridge.md](verify/runtime-bridge.md) | verify runtime bridge | Runtime ownership, session IR, and policy staging |
| [verify/layout.md](verify/layout.md) | verify layout witness | Verify message layout witnesses through target mapping |
| [verify/linearity.md](verify/linearity.md) | verify linearity | Authority, continuation ledgers, and checked erasure |
| [verify/duality.md](verify/duality.md) | verify duality | Verify session duality and projection properties |
| [verify/cross-target.md](verify/cross-target.md) | verify interop, codec parity | Verify byte-level parity across target mappings |
