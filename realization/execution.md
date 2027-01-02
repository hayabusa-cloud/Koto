# Checked Source Execution and Loans

A worker can close its session while the runtime still holds a buffer. A trace records both what the worker did and what the host observed. [Replay the echo example](../intake.md#follow-a-buffer-through-an-exchange) to see which event makes a release safe.

[Execution.lean](../Proof/Execution.lean) and [BranchExecution.lean](../Proof/BranchExecution.lean) couple sequencing and branching source machines with the [request-lifetime ledger](lifetime.md). The command `koto trace -events trace.json source.koto` checks a reported finite execution against both models and submits its exact final state to a fresh Lean build. It does not run the host or capture events automatically.

For a source beginning with `protocol` or its `koto/protocol/1` image, see [Replay one participant](ports.md#replay-one-participant). That command writes a [`koto/protocol-trace/1` report](../tooling.md#reading-a-trace) with the return rank and live requests at the top level.

For a [recurring role](#recurring-roles), follow the same ledger across any finite number of turns. The role may start another turn before an earlier request finishes.

## Coupled Contract

An execution state contains a `Sequence.Config` or `Branch.Config` and a `Lifetime.State`. Host events leave the source unchanged. Admission requires every declared loan to be backed by current source authority. A successful source action advances the source; a successful `release` also retires the resource in the ledger. Host events cannot independently release source authority. Noncommitting observations retain both states, including when their progress is nonzero. Replay starts at source entry with an empty request ledger. Importing a mid-execution checkpoint is outside this trace format.

```text
Owned(L,c) := ∀q∈c.lifetime.live, ∀r∈L(q), r∈c.source.state.owned

check(p,s)=some out ∧ Execution.Run(L,((p,s),empty),events,c)
  ⇒ c.source.state.WF ∧ Typed(c.source.program,c.source.state,out)
    ∧ Safe(L,c.lifetime) ∧ WellFormed(c.lifetime) ∧ Owned(L,c)
```

| `Koto.Execution` declaration | Checked result |
|------------------------------|----------------|
| `advance_iff`, `execute_iff` | Executable acceptance exactly matches declarative steps and runs |
| `Run.source_run`, `Run.lifetime_run` | Erasing the other event class produces valid source and lifetime runs |
| `checked_execution_preserves` | Source typing, lifetime safety, distinct identities, and authority for live loans survive a run |
| `Run.lowered` | A corresponding flat machine run has exactly the reported source observations |
| `source_release_clear`, `release_requires_terminal` | Source release requires no live borrower; each initially live loan needs its own intervening terminal event |

These are finite safety and correspondence results. The optional [polling extension](progress.md) adds a conditional attempt bound; it supplies no physical execution deadline. Source completion can retain resource authority, a session, and live host requests.

`Koto.BranchExecution` supplies the same step/run acceptance, source/lifetime projections, joint preservation and terminal-release results for received-value decisions. Its source projection retains each receive reply. The separate [graph replay](../Proof/BranchMachine.lean) checks exact target positions.

## Trace Input

The input is one JSON object with `requests` and `events` arrays. Empty arrays are allowed. Optional `max_noncommitting` declares a per-action polling budget under the [progress contract](progress.md#check-a-trace-budget). Each request declares an immutable full key and named loans:

```json
{
  "requests": [{"token": 7, "generation": 1, "loans": ["payload"]}],
  "events": [
    {"kind": "admit", "token": 7, "generation": 1},
    {"kind": "cqe", "token": 7, "generation": 1, "more": false},
    {"kind": "poll", "progress": 0, "control": "ok"}
  ]
}
```

Here the source's first action is `release payload`. See the [executable example](../examples/execution/README.md) for cancellation and nonterminal completions.

Tokens and generations are nonzero unsigned 64-bit integers. Keys cannot be declared twice or admitted twice, even after completion. Each loan names an initially declared source resource; duplicate or unknown loans are rejected. Use `loans: []` for a control request with no tracked resource loans.

| Event kind | Required fields | Meaning |
|------------|-----------------|---------|
| `admit` | `token`, `generation` | The host has accepted external work; establish its loans |
| `result` | `token`, `generation` | Record a result without discharging loans |
| `cancel` | `token`, `generation` | Request cancellation without discharging the target's loans |
| `cqe` | `token`, `generation`, `more` | Keep the request live when `more` is true; finish only this full key otherwise |
| `poll` | `progress`, `control` | Attempt the current source action; advance exactly once on `ok` |

`poll` control is `ok`, `wouldBlock`, `errMore`, or `fail`. `fail` additionally requires unsigned 64-bit `error`; other controls forbid it. `progress` is an unsigned 64-bit integer independent of control. Request fields are forbidden on polls and poll fields on host events. In a fully keyed trace, `more` is mandatory exactly on CQEs. Unknown fields, unknown event kinds, and trailing JSON values are rejected. In this format an omitted or null optional field is absent.

### Copied completion batches

Use `captures` when the host reports raw tokens from a poll and can deliver the notices later. Each batch has an `after` count of completed entries in `events` and an ordered `notices` array. A notice contains the physical `token` and the operation's `more` bit. A batch at zero precedes the first event. Batches at the same count run in array order. A batch at the final count can leave receipts waiting for the next worker.

Number the notices from zero across all batches. In this format each CQE delivery names one previously fetched notice, for example `{"kind":"cqe","capture":0}`. The checker obtains the owner from the active admission at the time of the fetch. An intermediate completion keeps that binding. Fetching a terminal ends the binding in the capture table. A later admission can establish a new one when the host reuses the token. In `urex` the target storage also waits for its outstanding control references to settle. Delivery consumes the saved receipt and applies its original key to the source loan ledger. A terminal waits for unread intermediate notices of its own request. The report lists each unread receipt in capture order. [urex storage lifetime](../refs/lifetimes.md#when-storage-can-return)

When the next source action releases a resource, `captures.next_release.terminals` answers whether delivering receipts already on hand can enable it. `null` means at least one borrower still needs a future terminal capture. An array lists the terminal indices every borrower needs collectively. An empty array means the loan check is already clear. The answer holds while draining this window with the current loans. Two participants give the same answer for every subset of terminal deliveries exactly when both require a future capture or their sets of required indices agree. [Release theorem](../Proof/CapturedRelease.lean)

A new admission can change that answer before the worker releases its buffer. Suppose the worker already knows which terminals its original borrowers require at the decision. A second participant can report just the additional positions its borrowers require, or that one of them still needs a future capture. Two borrower histories may share a report precisely when both need a future capture or their sets of additional positions agree. If an original borrower already needs a future capture, every delivery in the window leaves the buffer blocked. With `n` independent captured terminals and one possible uncaptured borrower, a release checker can need `2^n + 1` distinguishable reports. The proof reaches every case with the same admissions and physical notices. A distributed host must establish that the report still covers all borrowers when release occurs. [Admission reports and their exact bound](../Proof/CapturedAdmissions.lean)

The Lean certificate compares the reconstructed admissions and deliveries with those in the checked source execution and verifies the pending receipts. The host supplies the actual order, tokens, terminality and loan declarations. [Example with a worker change](../examples/execution/copied.json) · [Capture semantics](../Proof/CompletionCapture.lean)

### Branching Traces

For `recv Bool as name`, a successful poll requires a Boolean `value`:

```json
{"kind": "poll", "progress": 1, "control": "ok", "value": false}
```

A noncommitting poll of that action may include a placeholder `value`; it is ignored and cannot change the branch or binding. All other actions and host events forbid `value`. Unit bindings have no Boolean payload. Discarded Bool receives omit it. Later send values and returns follow the checked source and received values. See the [branching example](../examples/branching/README.md).

Koto writes `koto/execution/2` for branching source, for any `koto/ir/1` image and for a finite endpoint checked with [`-edit`](../tooling.md#check-a-continuation). Each case uses an instruction graph. The report identifies the fragment as `F_branch` and gives the zero-based instruction address in `execution.position`. Several paths can reach the same instruction, so the number of successful polls alone may not identify the address. Polling-budget errors use the same address.

Trace the input used to build the worker. A `.koto` source uses the compact layout shared by the compiler and `koto ir`. A `.kir` image uses its own addresses. To resume on a different graph, [translate the position](endpoint-ir.md#resume-in-another-layout) before polling.

For a checked branch trace, [`Koto.BranchTraceCertificate.recorded`](../internal/trace/branch_lean.go) relates that address to the numeric table. The certificate derives the slot kinds from the declarations. The guarded driver and the driver using only replies both reach the reported row. Replaying the owner's events recovers the held resources and the full request ledger. The [same relation](../Proof/KernelSchedule.lean) applies there to future I/O and checked worker changes, even if a loan is still live.

The trace also proves which slot kinds the guarded driver still needs. In the [mixed resource example](../internal/trace/branch_test.go), the endpoint has released slot 0. Both arms release slots 1 and 3 in opposite orders and return slot 2 to the caller. The `release_kinds` theorem shows that another map preserves every future dispatch exactly when it agrees on the kinds at 1 and 3. The owner still holds slot 2 and checks for outstanding loans on each resource before allowing its release.

`returned` appears only at source completion and contains the exact `Unit` or `Bool` value. Lean checks source execution, graph execution, final residuals, the loan ledger and completion flags. The optional polling budget uses maximum remaining path length.

Each poll records one source action attempt, with the expected action inferred from the checked source and current position. Terminal machine polls, which make no host call, are omitted. A poll after the source has returned is rejected; host completions may still follow. An unsuccessful release poll does not retire the resource. A successful release with a live borrower reports the one-based event index and blocking key.

Trace failures identify the input file. A blocked release also names its source location and the request’s token and generation. When two branches share a release instruction, Koto follows the committed replies to locate the selected branch. For a `.kir` image, the line and column refer to its embedded source.

```text
koto: trace trace.json: event 2 (poll): release "payload" at release.koto:3:1 blocked by live request (token=7, generation=1)
```

### Recurring roles

Start at the role entry with an empty ledger. Supply `requests` and `events` as above. A successful receive carries one Boolean bit of the role's wire representation. A pending receive keeps its address even if the poll carries a placeholder bit. Every successful action advances the role, including a jump back to a turn entry. The jump itself costs no poll.

The optional `offers` array records one numeric tag per poll, including waits. The [endpoint ABI](endpoint-ir.md) uses `4` and `5` to send false and true, `7` to receive a bit, `8` to close and `9 + i` to release resource slot `i`. A return has tag `0` and requires no poll.

Koto checks each recorded tag against the current instruction before it interprets the reply or matches a release with the owner. If a recording reports a receive where the role expects `close`, the error identifies the graph position and the `close` statement. For a `.kir` image, the line and column refer to the embedded source. If you omit `offers`, Koto derives the tags from the program and replies.

Read the `execution` object in a `koto/role-trace/1` report.

- `position` and `next_offer` identify the next instruction. `offers` contains the checked history.
- `owned` and `retired_resources` account for every declared handle. `source_done` records return. A request without a loan can still appear in `live_requests` after return.
- At a release, `blocked_by` lists the live borrowers of that slot. If a recording reports a successful release while the list is nonempty, Koto identifies both the graph position and the source statement. With [copied notices](#copied-completion-batches), `captures.next_release.terminals` gives the terminal deliveries needed while the admissions stay fixed.
- With `max_noncommitting`, `remaining_credit` counts the waits still allowed before the next successful poll. A recurring role has no general bound on the number of future turns.

The role input uses non-null fields. Omit optional fields you do not need. The sequence and branch options for admission policies, permission histories, worker cutovers and retry proposals do not apply here. A role recording follows a single layout. See [a loan across rounds](../examples/execution/README.md#a-loan-across-rounds) and [the proof for changes of layout](../Proof/RoleExecution.lean).

#### Separate worker and owner histories

For a role, add [`owner_events`](../examples/execution/independent.json) to supply two local histories. In this form `events` holds only polls. The owner records `admit`, `result`, `cancel` and `cqe` events in order. At each successful release the worker records the poll and the owner records a matching `{"kind":"release","resource":"banner"}` with the declared name. All other polls stay private to the worker. Use an empty array for a side with no events. A recording using `captures` needs a single ordered history because its positions refer to that order.

Both histories must reach the same sequence of committed releases. The [proof reader](../Proof/RoleRecording.lean) compares the original arrays separately with the two projections of the replay. The [order theorem](../Proof/RoleSites.lean) preserves the resulting program position, ownership, request ledger and one table read per poll across every compatible order. An adapter can impose additional ordering, as the frame counter does below.

`execution.service_span` counts steps under a model in which private work runs concurrently. Start both counts at zero and increment the corresponding count for each private event. At a release set both to the larger count plus one. Report the larger final count. Each release counts once. Real scheduling delays, transport time and extra dependencies need their own bounds. [Service model](../Proof/Service.lean)

#### Inferring loans from busy resources

A role recording can supply [`busy` readings](../examples/execution/busy.json) in place of loan declarations. Keep the token and generation of each request and omit its `loans` field. Start with `[]` for the entry reading. Each subsequent reading lists the distinct names of all busy resources. Use the same format with `koto trace` or [linked role recordings](roles.md#combine-independent-recordings).

- With a single history, give one reading after each entry in `events`, including unsuccessful polls.
- With [separate histories](#separate-worker-and-owner-histories), give one reading after each entry in `owner_events`, including a committed release. Private worker steps leave the last reading unchanged. The [two-round server](../examples/framed/README.md#two-rounds-share-one-frame-slot) samples a live receipt this way.

The provider must report every busy resource at each cut. A request borrows a fixed set from admission through the last cut before its terminal completion. A result, cancellation request or intermediate completion leaves that set intact. With captures, the terminal counts when the owner processes the corresponding `cqe`. Samples must use that same boundary.

Koto intersects the busy sets over the observed lifetime of each request. It then checks that the union for the live requests reproduces every reading. If a reading has no possible borrower, no fixed assignment explains the recording. Otherwise, `execution.inventory.rows` gives two sets for each admitted identity.

- `possible` contains every resource the request can borrow in some explanation. These rows together give the greatest table, which Koto uses for replay, `blocked_by` and any demand for captured completions.
- `required` contains the resources the request must borrow in every explanation. Each has a reading with that request as its only possible borrower.

All explanations give the same host replay result and the same clearance decisions for held resources. With separate histories, the result holds for every interleaving that preserves the two logs. Explanations can disagree on who uses a resource. Never use a possible assignment to route a completion or transfer ownership. Later readings can narrow the candidates. The [proof](../Proof/LoanInference.lean) covers the supplied history and assumes the readings and event identities are faithful.

#### One measured frame slot

Use the optional [`frame_slot`](../examples/execution/frame.json) object when a serialized owner sends through one dedicated record slot. Use the same role recording with `koto trace` or [`koto link -repeat -calls`](roles.md#combine-independent-recordings).

| Field | Meaning |
| --- | --- |
| `token` | Nonzero token for the slot. Generation numbers start at one. |
| `resource` | Declared buffer borrowed by every accepted send. |
| `blocks_per_send` | Fixed positive number of backing blocks per send. |
| `returned_blocks` | Cumulative blocks returned since entry, sampled before every poll and at the cut. |

Koto discards the reported owner events for this calculation. A committed send requires a free slot and creates the next generation. An increase by one frame’s worth of blocks retires that generation’s loan. The [reconstructed events](../Proof/RoleReceipts.lean) must equal the supplied sequence, including a terminal at the end if the last reading changed. The report gives the number of accepted frames and the number whose backing was returned. A successful release of this buffer at its release instruction is possible exactly when the counts agree.

The certificate also relates the ledger to a [model of provider blocks](../Proof/RoleReceipts.lean). The provider may return subsets in any order between samples. Each borrowed block has one live identity until returned. Given that model and an accurate final counter, the ledger is empty exactly when the provider holds no borrowed blocks. Sample at whole-frame boundaries.

The observer must see every return exactly once, without overflow or unrelated returns. Sample at a boundary where the owner has processed all reported changes. The provider must release the whole backing at terminal settlement. Shared counters, dropped drafts that return blocks and overlapping loans require separate evidence. For more general providers, supply the ordinary request ledger and the appropriate completion events.

## Acceptance and Output

Go computes the proposed source suffix, exact resource/session residual, and ledger lists. Numeric identities and validated constructors encode those inputs in Lean; raw input strings never become Lean code. Lean checks the source, replays all events to that exact final state, derives combined preservation, and constructs the corresponding machine run. The whole imported proof library receives the [axiom audit](../rules/workflow/proofs.md).

The JSON report records its `format`, source and trace SHA-256 hashes, proof identity, assumptions and the `execution` object. A sequence supplied as `F_seq` source uses `koto/execution/1` by default. With `-edit`, Koto builds the graph needed to check the proposed continuation and writes `koto/execution/2`. Read the following fields inside `execution` in either [report format](../tooling.md#machine-readable-results).

- `events` counts accepted events. `position` counts committed actions in version 1 and gives the graph address in version 2.
- `polls` counts all action attempts. `noncommitting_polls` counts the attempts that left the action pending.
- `poll_budget`, when requested, gives the checked limit, remaining credit and exact [attempt bounds](progress.md#check-a-trace-budget).
- `source_done` is true when the source has reached its return value.
- `requests_drained` is true when no admitted request remains live.
- `residual` records the endpoint’s remaining resources and session state at this prefix.
- `live_requests` and `retired_resources` list outstanding requests and recorded retirements in ledger order.

The optional [edit decision](../examples/branching/README.md#inspect-the-remaining-source) appears alongside `execution`. The count in `execution.events` covers only recorded events. A list in `edit.events` describes a possible future that distinguishes the two continuations. It leaves the recorded position, loans and polling budget unchanged.

Koto can check any finite prefix. The endpoint and the host can finish at different times.

| `source_done` | `requests_drained` | Meaning at this prefix |
|---------------|--------------------|------------------------|
| `false` | `false` | Source actions and live requests remain |
| `false` | `true` | Source actions remain and no request is live |
| `true` | `false` | The source returned and at least one admitted request is still live |
| `true` | `true` | The source returned and all admitted requests finished |

A live request may borrow no resources. To determine whether a particular buffer is still on loan, match the keys in `live_requests` to their loan declarations. The [cancellation example](../examples/execution/README.md) can finish releasing its buffer while a separate cancellation request remains live. Even when both flags are true, `residual` can still contain owned resources or a session.

Declaring a request does not admit it. Acceptance covers only the supplied prefix. The command leaves the source and trace unchanged. If checking exceeds the time or proof budget, the result remains unresolved.

## Release decisions after a handoff

`release_frontier` lists the source slots at which each live request can first prevent a successful release. Slot numbers are zero-based in resource declaration order. From the current instruction, follow both arms of each possible Boolean receive. On each path, stop at the first release of a slot that the request borrows.

For example, if both arms release the same borrowed buffer first, the row lists its slot once. If the arms release different borrowed buffers first, the row lists the slot from the true arm before the one from the false arm. Each row has at most one entry per borrowed slot. A request with no such release still appears in `live_requests` and has no row in `release_frontier`.

The certificate checks the complete table against the exact residual program and ledger reached by replay. For every future event sequence, installing those rows for previously issued keys gives the same acceptance, source state and ledger as the original loan inventory. A fresh admission uses its own host loan declaration. If the source is well typed, the owned resources are unretired and request terminals can arrive independently, every retained slot can be distinguished by a future sequence of reports and polls. A provider that orders its completions more tightly may admit a smaller table. [Proof and its assumptions](../Proof/LoanFrontier.lean) · [Two-buffer example](../examples/execution/README.md#pending-loans-at-a-handoff)

The installation uses the same issued and live identities and the same endpoint state. The old physical owner keeps the original backing for every borrowed resource until the terminal event for that request. Correlating and forwarding a real completion, transferring custody, and agreeing on a cut across hosts remain host obligations.

The trace certificate also provides `replacement_exact`. Given a proposed continuation and loan inventory, the comparison checks two things. The normalized programs must offer the same actions and return the same values along every branch. For each currently live request, the sets of first blockable releases computed for the two programs must agree. Under the same contract for new admissions, these conditions are necessary and sufficient for agreement on every finite experiment, including noncommitting polls. Delivering all terminals exposes differences in code. Keeping one selected request live exposes differences in its release decisions. A passing comparison gives matching instruction-graph executions while the original custodian retains its backing. [Comparison and machine correspondence](../Proof/HandoffObservation.lean)

## Worker retries at a surviving custodian

A custodian retains one endpoint, its physical request registry and the current worker ticket. It orders grants, physical reports and poll effects at this endpoint. A grant snapshots the reached state and spends the old ticket. A current worker can propose one poll. Acceptance spends its ticket even when the poll reports progress and stays at the same instruction. Refusing an inadmissible proposal leaves the ticket available and requires that no host action has run. A delayed proposal with a spent ticket has no effect. Original admissions and completions must pass the physical lifetime checks.

An optional `cutover` array describes delivery order. `{"op":"host","event":i}` delivers an original admission, cancellation, result or completion. `{"op":"poll","ticket":t,"event":i}` proposes the action and reply at zero-based index `i` of `events`. The initial ticket is zero. Every accepted event must occupy its original position. A future ticket or a missing physical event invalidates the schedule. The certificate replays the schedule and checks the final endpoint, ledger, ticket and counts of grants, stale proposals and refusals. [Runnable trace](../examples/execution/cutover.json) · [Proof](../Proof/Cutover.lean)

A worker can move to another host while a send is pending. Use `{"op":"take"}` when the successor can still use the original I/O owner through settlement. That owner keeps the borrowed bytes and receives their terminal completion. Use `{"op":"take-drained"}` when the successor will lose that route. Koto rejects this grant before issuing a ticket if any admitted request is still live at the move. A source return, cancellation, partial completion or later terminal cannot justify leaving earlier. Once every terminal has arrived, both grants have the same effect on the remaining schedule. The host supplies the route and the ordered physical reports. [Grant rule and proof](../Proof/Cutover.lean)

The drain check discharges the physical request obligation. The successor must also implement the remaining source actions. For example, the framed sender returns its settled receipt through the original host. It can use an empty replacement host once that release has committed. [Native send and handoff](../examples/framed/README.md)

A poll can also name an offer at an address in the checked endpoint. For example, `{"op":"poll","ticket":2,"offer":{"position":2,"progress":0,"control":"ok"}}` proposes the action at address 2. The reply follows the field rules for that instruction. A refused or stale proposal can end the capture immediately. An accepted proposal must match the next physical event, including its progress, control, failure code and any committed value. [Prefix ending at a blocked release](../examples/execution/blocked.json)

If a receive would block, the worker can omit the placeholder even when the physical record includes `"value":true`. The poll still spends a ticket. Only a successful receive can bind a value. The [handoff proof](../examples/execution/Pending.lean) shows that ignoring placeholders preserves the endpoint, loan ledger and final ticket for any sequence of worker packets.

Consider `recv Bool; recv Bool as vote;`. Both instructions receive a Boolean. The first discards it. If a worker takes over at the second instruction and receives `false`, its successful offer must include `"value":false`. An offer for the first instruction omits the value and cannot stand in for that reply.

Lean reads the proposed action from the checked layout. For a committed Boolean receive, it checks that the proposed instruction and the one reached during replay agree on whether to bind the value. For a portable endpoint, the [image reader](../Proof/EndpointImage.lean) also compares the source bytes and every instruction in the supplied `.kir` file with that layout.

At the packet level, every finite run has a command representation preserving its entire delivery sequence, physical events and final state. Conversely, decoding an accepted schedule yields the packets of a run with precisely those events and final state. The executable format admits offers for instructions present in the supplied endpoint. [Representation and replay](../Proof/Cutover.lean)

When the trace also declares a retry limit, its certificate carries the unused credit to the final ticket. Supply `-retry-policy policy.json` to obtain the successor's greatest additional wait count at that endpoint and ledger. [Policy format and replay](progress.md#retry-credit-at-a-worker-handoff)

Two individually enabled steps can complete in either order with the same state exactly when a fresh request's loans exclude the buffer being released. When they overlap, the first step disables the second. A different kind of information is needed for recovery. A waiting poll can report progress while leaving the endpoint and loan ledger unchanged. If every accepted attempt is observable and arbitrarily old genuine retries can arrive, zero through `n` such polls require at least `n+1` distinguishable recovery states. A monotone ticket distinguishes all these prefixes. [Coordination and recovery theorems](../Proof/Cutover.lean)

At a fixed typed endpoint with at least one enabled waiting poll, the ticket and each live request’s set of first blocked releases together determine exactly what a successor can observe. Two descriptions admit the same packet schedules and visible physical events if and only if both parts agree. The observer sees no internal counters or loan inventories. The distinguishing retry uses a ticket already issued in both histories. This result assumes well-formed ownership, independent terminal delivery, and agreement about new requests. [Observational equivalence](../Proof/CutoverEquivalence.lean)

A spent proposal receives a stale outcome. If a caller is entitled to replay its original payload or progress count, the host must also retain or reconstruct that answer. Two polls with different reported progress can reach the same endpoint, loan ledger and ticket.

The custodian must survive worker loss, correlate physical ingress and record each accepted host effect together with the updated state. The model assumes authentic, unreused tickets. The lobby implements a finite ticket counter and stops issuing tickets at exhaustion. Crash recovery for the custodian itself requires a host-specific atomicity argument. Trace checks run off the endpoint execution path. [Multiplayer recovery](../examples/lobby/README.md)

For a recurring service, the [installation proof](../Proof/ServiceInstallation.lean) decodes each private address into a public position. While reading, that position includes the state and the input prefix. While writing, it includes the exact remaining reply and the state that follows it. A replacement must have a certified address for that position, select a current member and preserve access to every retained record. The check includes records awaiting metadata return after their last byte was written.

Each installation issues a fresh grant, including when a former member rejoins. Until the next poll, any number of installations and owner completions preserve the answer to the last call and the number of the next one. A prior grant cannot spend that number. The proof assumes serialized owner events and a truthful report of reachability. The [process test](../examples/framed/README.md#generate-both-sides-of-round) exercises a surviving owner on one machine.

## Capture and Trust Boundary

A producer must include every relevant host action attempt, accepted request, and completion, with an accurate ordering and immutable inventory of every external loan, including callback retention. Source polls describe the admitted noncommitting host contract. A failed or partially accepted submission cannot be omitted unless it establishes that no external activity remains.

Full keys must correspond to physical requests without aliasing or unsafe reuse. `more: false` requires operation-specific terminality evidence; a transport result or cancellation-control completion cannot supply it for a different target. The producer must refine actual operation notifications to these events, including any additional retirement obligations.

For finite endpoints and recurring roles, Lean reads the source bytes as part of replay. JSON decoding, numeric encoding and faithful event capture remain assumptions. Fresh Lean checking validates the encoded trace and rejects a false proposed final state; it cannot detect an omitted physical borrower. Successful receive values must be the actual host results. A trace can check their consequences, but cannot independently establish that capture premise. The [generated Round owner](lifetime.md#derive-the-inventory-from-the-provider) has a separate proof for its output queue. Arbitrary recordings still need a faithful producer. The [urex mapping](lifetime.md#urex-correspondence) and its physical obligations still apply. Trace checking allocates only in development tooling and adds no instrumentation to emitted Go.

When a different host may still admit a borrower, supply its [physical admission contract and seal messages](admission.md).
