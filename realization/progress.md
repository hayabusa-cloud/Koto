# Conditional Polling Bounds

[Progress.lean](../Proof/Progress.lean) and [BranchLaws.lean](../Proof/BranchLaws.lean) bound action attempts in the checked finite fragments. The bound assumes at most `b` noncommitting polls for each action. It does not establish that a scheduler polls or that a host satisfies this response contract.

For a program with maximum path length `n`, every admitted polling prefix has at most `n × (b + 1)` attempts. A run reaching that bound has returned. Returning can leave a session, resources, and live requests; the [lifetime obligations](execution.md) still apply.

## Budget and Proof

The checker starts with `b` credits. `wouldBlock`, `errMore`, and recoverable `fail` each spend one credit, regardless of their progress payload. A further noncommitting poll at zero credit is rejected. `ok` commits the current action and resets credit to `b` for the next action. Host events neither spend nor reset polling credit.

For `n` remaining actions and `k` credits, define:

```text
P(b, 0, k)     = 0
P(b, n + 1, k) = n × (b + 1) + k + 1

Run(c, observations, c') ∧ pollBudget(b, k, observations) = some k' ∧ k ≤ b
  ⇒ length(observations) + P(b, actions(c'), k') ≤ P(b, actions(c), k)
```

Every admitted poll decreases this potential. Starting with `k = b` gives the attempt bound. The theorem applies to incomplete prefixes as well as completed executions. Credits carry across prefix boundaries; checking a suffix with a fresh budget would permit extra retries.

| Declaration in `Koto.Sequence` | Result |
|--------------------------------|--------|
| `pollBudget_append` | Checking concatenated observations carries the first prefix's remaining credit into the second |
| `pollBudget_credit` | Accepted traces never increase credit beyond the limit |
| `Run.poll_potential`, `Run.poll_bound` | Potential decreases; the attempt bound holds for every admitted finite run |
| `Run.poll_completion` | Reaching the worst-case bound implies a returned source value |
| `no_unbounded_budgeted_run` | There cannot be arbitrarily long admitted polling runs under this budget |
| `MachineRun.poll_bound` | The same bound applies to the lowered machine's action attempts |
| `Run.poll_charge_bound` | If every observation has charge at most `d`, total charge is at most `n × (b + 1) × d` |

`Koto.Execution.Run.poll_bound` transports the result through the coupled source/lifetime model. Host events are erased from the polling projection. They may continue after source completion. Terminal machine polls make no host call and are outside the action-attempt trace.

Each [compiler certificate](../compiler.md#evidence-and-trust-boundary) also includes `Koto.Certificate.poll_bound`, which binds the result to that exact source and recovered flat target, universally over the limit and admitted run.

For `F_branch`, `Program.depth` counts the longest remaining path: a return has depth zero, an action adds one, and a receive adds one to the maximum of its two children. `Koto.Branch.Run.poll_potential`, `Run.poll_bound`, `Run.poll_completion` and `no_unbounded_budgeted_run` use that depth with the same credit checker. `MachineRun.poll_bound` and `Koto.BranchExecution.Run.poll_bound` transfer the bound to graph and coupled execution. `Koto.BranchCertificate.poll_bound` connects it to each recovered graph. A selected shorter path may leave unused potential.

## Check a Trace Budget

Add an optional unsigned 64-bit `max_noncommitting` to the [trace input](execution.md#trace-input):

```json
{
  "max_noncommitting": 1,
  "requests": [],
  "events": [
    {"kind": "poll", "progress": 3, "control": "wouldBlock"},
    {"kind": "poll", "progress": 0, "control": "ok"}
  ]
}
```

For a source with one `close` action and no loans, this completes within two attempts. Zero permits only successful polls. Omitting the field, or setting it to `null`, retains unrestricted finite-prefix checking.

Every accepted report includes `polls` and `noncommitting_polls`. When a limit is supplied, `poll_budget` also contains:

| Field | Meaning |
|-------|---------|
| `max_noncommitting` | Supplied per-action limit |
| `remaining_credit` | Credit after the accepted prefix; commitment resets it, including the final commitment |
| `attempt_bound` | Initial maximum path length multiplied by `limit + 1` |
| `remaining_attempt_bound` | Potential for the remaining source and current credit; zero after source completion |

Both bound fields are decimal strings because their exact values can exceed 64 bits. Lean checks the reported counts, final credit, both bound values, and `polls + remaining_attempt_bound ≤ attempt_bound`. A budget violation rejects the trace without a success report. See the [release example](../examples/execution/README.md).

## Retry credit at a worker handoff

With both `cutover` and `max_noncommitting`, the trace certificate records the credit at the final worker ticket. For every continuation up to the next committing poll, `resumed_budget` proves that its accepted waits plus the credit left equal the credit at the cut. A grant, a stale ticket, a refused proposal and a host report each spend zero. [Trace and proof](../examples/execution/README.md#handing-off-the-last-retry)

A finite host policy can describe which sequences of packet costs it permits. Give each edge weight one for an accepted noncommitting poll and zero for a silent move or host report. `RetryPolicy.infer` computes the greatest number of waits reachable from each state when all states have finite bounds. For an existing exact table `h`, an added edge from `x` to `y` with cost `c` preserves the table precisely when `c + h[y] ≤ h[x]`. This test composes over any family of additions that retain the original moves. [Policy model](../Proof/RetryPolicy.lean)

Supply `-retry-policy policy.json` to `koto trace` to check a proposed successor. For example, `{"entry":0,"states":[[[1,1]],[]]}` allows one wait. Each row lists the outgoing `[cost,target]` edges of its zero-based state. Use an empty row for a worker with no moves. Each cost is 0 or 1, and the entry and every target must index a row.

The report records the policy file's SHA-256 and a `retry_policy` object. `max_additional_waits` is the greatest number of waits on this pending action from the chosen entry. A finite maximum is attained by a permitted packet sequence. A `null` maximum means permitted sequences exceed every finite bound. After source return the maximum is zero, even with live loans. `fits` says whether every permitted sequence respects the remaining credit. A valid proposal that exceeds the credit produces a checked `false` result. [Entry allowance](../Proof/RetryEntry.lean) · [Maximum and verdict](../Proof/RetryRequest.lean)

Each rejection includes a `counterexample`. For a finite maximum, its `path` lists the edges of a walk from the entry that attains the maximum. For an unbounded entry, follow `prefix` once and then `cycle` for the given number of `repetitions`. The cycle returns to its start and spends at least one wait. The count is the least number of trips around this particular cycle needed to exceed the credit after the prefix. It is a decimal string and can exceed 64 bits. Each step uses the same `[cost,target]` format as the policy. The certificate proves that the displayed edges in that order admit a packet window at the captured endpoint and loans whose observations exceed the original budget. For a positive cycle it also derives the unbounded entry allowance directly from that cycle. The packet model assumes a fresh ticket for each grant or accepted poll. A host with fixed-width tickets needs a retirement or epoch rule to realize walks longer than its ticket space. [Walk and cycle proofs](../Proof/RetryWitness.lean)

With `-proof Cut.lean`, replay the decision using `lake env lean --run Cut.lean policy.json`. For a portable endpoint supply `endpoint.kir` before `policy.json`. To save the decision as JSON, add a new file path after the policy. Replay refuses an existing destination.

The reader checks the proposed entry and transitions and, for a portable endpoint, its embedded source and graph. The certificate also exposes `checkRetry g entry` and its equivalence to the window contract, `retry_policy`. [Endpoint proof](../Proof/CutoverProgress.lean)

The converse uses a fresh-ticket wait to realize a unit edge and a grant to realize a zero-cost edge. A concrete host with extra restrictions on packets needs evidence connecting its permitted moves to this cost model. A physical service guarantee additionally depends on continued polling and the host's responses.

## Scope

A checked prefix establishes the budget for its supplied observations. It does not predict future host responses. Conditional completion additionally requires continued polling and compliance with the budget on the continuation. The input declares a claim to check; it does not configure runtime retries.

The charge theorem uses natural-number charges supplied by its caller. A physical-time interpretation must account for the whole elapsed interval, including scheduling gaps and external service, and establish its bound independently. No physical deadline follows from poll counts alone.

Budget checking and proof construction occur in development tooling. Generated Go keeps its existing program counter and direct host calls, with no added counter, timer, instrumentation, or runtime dependency. This establishes no new general physical-cost or Go/kernel refinement theorem.
