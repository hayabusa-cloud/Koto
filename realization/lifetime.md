# Checked Request Lifetimes

The [Lean lifetime ledger](../Proof/Lifetime.lean) formalizes the resource retirement obligation at the host boundary. The [coupled execution model](execution.md) connects this ledger to the executable `F_seq` source fragment. Applying the ledger's laws to urex requires a correspondence between host events and ledger transitions.

## State and Events

`Key = (token, generation)` identifies one admitted operation. `Loans` maps each key to its borrowed resources, using the same `Resource` carrier as the finite source fragment. A finite `State` records issued keys, live keys, observed results, cancellation requests, and retired resources.

The [Go admission check](../custody/admission.go) belongs to the serialized owner. Keep one `custody.Admissions` for the entire history. Pass `Admit` a nonzero token and generation and a callback that reports whether the provider took custody. That Boolean decides whether to remember the key, even when the call also reports an error. A blocked attempt that transfers nothing can retry the same key. The callback must return before another submission or completion is processed.

Every accepted key stays in the set through settlement and worker changes. Keep the owner reachable and reject a move that would lose it. A fresh key still needs the required resources. The [memory bound](../metatheory/realization.md#the-cost-of-exact-freshness) explains why the live loan list alone cannot decide admission.

| Event | Admission and effect |
|-------|----------------------|
| `admit q` | Require a never-issued full key and unretired resources; add its live loans |
| `result q` | Record a result for a live request; retain its loans |
| `cancel q` | Record cancellation requested for a live target; retain its loans |
| `cqe q true` | Observe a completion with more work outstanding; retain its loans |
| `cqe q false` | Observe terminal completion; remove only this full key's live loans |
| `release r` | Require no live request borrowing `r` and no previous retirement |

Cancellation control requests have their own keys and are admitted separately. Their CQEs follow the same completion rule. An unknown or already-retired key is rejected by this checker. A concrete adapter may ignore its application effect, but must separately justify any cleanup for that event.

`result` records a value becoming available; it promises no authoritative remote outcome. A CQE that supplies both a result and terminality can be represented by consecutive result and terminal events under serialized dispatch. An adapter must account for callback loans during that interval. Failure to submit creates no `admit` event only when the host establishes that no external work was accepted.

## Checked Laws

A copied notification can outlive a physical token binding. Consider a finite schedule of deliveries from one poll, interleaved with changes to the binding table. For exact request identity, a sparse snapshot needs an old binding for each token read while its live association differs from its association at the poll. If only the order of operations is known, save each token written before a later delivery reads it. These conditions are necessary and sufficient. Matching all notices before re-entry yields a direct path with no saved historical bindings. [Completion batch proof](../Proof/CompletionBatch.lean) · [Reporting a capture](execution.md#copied-completion-batches)

The [composition extension](retirement.md) derives when independently checked words can retire shared loans, including across a transfer of the release checker.

```text
Safe(L,s) := ∀q∈s.live, ∀r∈L(q), r∉s.retired

Run(L,s,events,s') ∧ Safe(L,s) ⇒ Safe(L,s')

Run(L,s,events,s') ∧ Safe(L,s)
  ∧ q∈s.live ∧ r∈L(q) ∧ r∈s'.retired
  ⇒ cqe(q,false)∈events
```

The second theorem applies to every live borrower individually: completion of one request does not discharge another request's loan to the same resource.

| `Koto.Lifetime` declaration | Result |
|-----------------------------|--------|
| `advance_iff`, `execute_iff` | Executable event/trace acceptance exactly matches the declarative relations |
| `Step.preserves_safe`, `Run.preserves_safe` | Live loans never refer to retired resources |
| `Run.preserves_wellFormed` | Issued/live keys and retirements stay distinct; every live key was admitted |
| `Run.keeps_live` | A live key persists through any trace lacking its terminal event |
| `retirement_requires_terminal` | Retirement implies an intervening terminal event for each initially live loan |
| `live_loan_blocks_release` | Any outstanding loan excludes the release transition |
| `other_completion_keeps_target` | A distinct cancellation-control completion cannot retire its target |
| `generation_separates`, `unknown_completion_rejected` | Distinct generations are distinct model identities; unknown identities cannot complete |
| `safe_merge_iff` | Merging safe ledgers additionally requires both cross-ledger loan/retirement conditions |

The module includes checked accepted/rejected traces for early retirement after cancellation and result delivery, `MORE`, terminal completion, repeated release, and readmission of retired storage. Merge safety is a state property; no general interleaving, parallel composition, or online migration theorem is claimed.

## urex Correspondence

The following operations in `urex v0.3.0` supply the host events for the model.

| Source operation | Model obligation |
|------------------|------------------|
| `StreamBackend.Subscribe`, `nextRouteID` | Accepted work and full route identity |
| `StreamBackend.Cancel` | Cancellation request leaves the target route live |
| `writeStreamCompletion` | `HasMore` preserves a route; terminal completion removes it |
| `releaseControlCQE` | Retires the cancellation operation's ExtSQE separately |
| `Runtime.requestCancel`, `progressConnClose` | Distinct cancellation token; close waits for target routes |
| `Runtime.rememberRoute`, `handleExtCQE` | Keep the receive buffer reachable through the request route until its terminal completion |
| `Runtime.recycleCompletionExt` | No ExtSQE recycling while `HasMore` is true |

The source refinement checks the stream publication and retirement operations listed in the lifetime references. Relating every concrete runtime transition to a ledger step remains a host obligation. The stream backend attaches the generation after looking up the raw CQE's token. The host must preserve request identity across ExtSQE and token reuse, including when a machine generation counter wraps. [Source inputs and checked operations](../refs/lifetimes.md)

`Θ` retains resource authority, `Μ` supplies the observed completion evidence, and `Φ` contains loan safety. The ledger supplies no new source semantic plane. For a generated `release` action, the host must establish this retirement obligation in addition to the frontend's logical ownership contract. The current compiler does not infer a host's loan inventory. `koto trace` checks reported admissions and source releases against supplied loans; the producer must still establish physical correspondence and completeness.

## Host assumptions

Every external borrower must appear in `Loans`, including any retained callback or operation-specific notification obligation. The map is immutable for a key. Dispatch is serialized, full keys are never readmitted, and resource identities are not reused after retirement within this ledger lifetime. The model tracks retirement, not read/write exclusivity or buffer contents.

Physical terminality must come from the selected operation's contract. A send result, zero-copy notification, multishot termination, and provided-buffer lease have different meanings. This model does not provide those complete operation profiles. Kernel behavior, tracing/GC reachability, partial submission, concrete shutdown, no-alias/wraparound, and host-to-model simulation remain explicit implementation obligations. There is no deadline or eventual-completion claim. These proofs add no runtime machinery to emitted Go.

A live ledger covers requests already admitted. [Outstanding permissions](admission.md) determine when release is safe while other workers can still admit requests.
