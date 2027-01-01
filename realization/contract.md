# Systems Realization Interface

A host can change while a message is in flight. To justify that change, identify what the application can observe, who still owns each resource and which obligations pass to the next host. This document specifies the evidence required for such a realization over the existing [kernel](../kernel.md). It introduces no source constructors, implemented APIs or additional checked theorems. See [current coverage](#current-coverage) for the fragments with checked results.

## Contract

A systems contract names a source fragment, its component judgments, observable behavior and environmental premises. It describes values and operations, authority flow, role-local protocol transitions, permitted failure behavior, and obligations remaining at each boundary. Use the existing [judgment and planes](../KOTO.md#kernel); a field may be omitted only when its meaning is supplied by a declared identity or enclosing contract.

The contract must distinguish evidence available to a participant from facts known only to a proof or an external observer. It also distinguishes:

- Work accepted by the host, progress already made, and the next permitted step.
- Protocol results, authoritative application outcomes, and physical retirement.
- Logical time, polling bounds, and elapsed physical time.

Protocol libraries supply these contracts for a named operation or negotiated subset. They preserve differences in ordering, message boundaries, delivery, flow control and cancellation. Matching method names or payload types does not establish substitutability.

## Realization Evidence

Let `E` denote the selected endpoint semantics, `N` the concrete execution, `A_N` and `A_E` their assumptions, `α` an observation map, and `R` a relation between their states. These are meta-level parameters, separate from source syntax. A realization binds them to the actual code, host and toolchain.

Finite observation preservation includes:

```text
α(Tr_fin(N,A_N)) ⊆ Tr_fin(E,A_E)
R ⊆ State(N) × State(E)
```

`Tr_fin` is the set of finite execution traces; `α` acts pointwise on traces. The relation `R` must account for initial states, allowed transitions and residual obligations, including physical loans hidden by `α`. The concrete environment must discharge `A_N`, and the realization must justify `A_E`.

The evidence has connected but distinct responsibilities:

| Claim | Required argument |
|-------|-------------------|
| Semantics and resources | Actual execution preserves allowed observations and invariants; every pending request and physical loan retains its required owner and discharge condition |
| Progress | Complete admissible executions correspond, including termination or divergence; the selected scheduler and fairness premises remain explicit |
| Physical time | Original deadlines and freshness bounds follow under stated admission, queueing, service, network, clock and failure assumptions |
| Cost | The admitted lowering adds no abstraction work relative to an independent direct implementation of the same selected plan, host and toolchain under the declared accounting |

Finite simulation alone does not establish the progress row. An argument must control hidden infinite activity in the selected execution semantics; see the [refinement reference](../refs/refinement.md). A retry count alone does not bound elapsed time. Cost evidence must account for allocation, copies, dispatch, synchronization, storage, communication and scheduling as applicable; proof erasure is only one part of that argument.

Each accepted claim names its fragment, assumptions, source/artifact identity, observation/resource interpretation and proof dependencies. A partial result retains that scope. A caller requiring a missing guarantee cannot treat the realization as admitted for its stronger contract. Failure to find evidence does not establish that every possible realization is impossible.

## Composition

Source composition uses the declared typing and composition rules. Composing realizations additionally requires compatible observation and resource maps, preserved environmental and peer assumptions, and an account of interference. Each assumption must follow from the environment or a proved guarantee of the composition; mutually dependent progress promises require a joint argument.

The host composition must account for shared buffers, completion routes, queue credits and scheduler capacity. Disjoint source authority does not by itself establish independence of those host resources. A framed resource remains outside the component's footprint under the frame rule's premises.

Progress, time and cost must compose on the same execution and resource model. For example, bounded queues can couple otherwise separate endpoints through service and admission. A composition proof must account for that coupling; adding independent endpoint bounds is not a general composition rule.

## Live Transitions

A live transition identifies both realizations, the procedure connecting them, and the relation required between their endpoint states. They may implement a common systems contract or different endpoint contracts related by an explicit caller-supplied relation. When a distributed plan changes, the caller must show that the relation preserves the behavior its application requires.

Let `R₀` and `R₁` be the old and new realization relations, `η` the required endpoint-state relation, and `U(n₀,n₁)` an execution of the transition procedure. Its boundary obligation includes:

```text
R₀(n₀,s₀) ∧ U(n₀,n₁)
  ⇒ ∃s₁. R₁(n₁,s₁) ∧ η(s₀,s₁)
```

This condition alone is insufficient. The transition must also preserve permitted intermediate observations and account for:

- Original logical request identities, accepted effects and pending results.
- Every old or new physical operation, resource loan and completion route.
- Authority fencing separately from host token/generation correlation.
- Remaining progress obligations and original deadlines through repeated changes.
- Temporary coexistence, buffering and communication costs of the transition.

Old I/O may be drained or serviced by a retained owner while the new plan runs. Copying logical state cannot move a kernel request or end its buffer loan. Rejecting a stale application effect still leaves its physical cleanup obligation. If the transition stalls or fails, its intermediate contract must retain custody and define the allowed outcome.

For retained host data, form a key from the producer's checkpoint, any supplement delivered at the cut, and the new service view. A partial decoder exists exactly when all reachable obligations with the same key require the same answer. On a finite list of obligations, `Checkpoint.collision` returns two conflicting rows or certifies that `Checkpoint.decode` recovers every listed answer. The host establishes that the rows cover its legal histories and that it can actually observe the key. For an admitted Boolean receive, `relocated_receive` joins the old prefix, the recovered answer and the revised suffix into an execution of the original surface program. [Proof and executable check](../Proof/Checkpoint.lean)

For example, a send may be accepted before authority moves, with its result and retirement arriving later. The new owner must preserve the request's meaning and permitted replay behavior. The designated host owner must still finish the original operation and retire its storage. Reissuing the request or dropping its old generation is not a substitute for those obligations.

### Retrying from durable state

A key identifies one deterministic operation and its original input. The reference executes its first delivery, records its answer and returns that answer on every repeat. The host can omit the receipt table exactly when direct execution agrees on the final durable state and every returned answer. Testing `k,k` and `k,j,k` for all admitted states and keys suffices for every finite delivery sequence. The first test checks that a completed operation can return its original answer from the new state while leaving it fixed. The second checks that each later operation preserves that property. The finite checker returns the starting state and a distinguishing delivery sequence on rejection. [Criterion, checker and composition](../Proof/Retry.lean) · [Executable examples](../examples/execution/retry.lean)

Two separately valid families sharing state compose when their operations preserve each other's settled answers in both directions. After a state publication, a successor can recover the original Boolean for a relocated receive even after arbitrary further deliveries. The host must serialize publication, make the new state recoverable before acknowledging it, reconnect retries to that state and retain the same interpretation of each key. A physical effect outside this publication requires its own recovery contract. [Receive correspondence](../Proof/Retry.lean)

## Current Coverage

| Interface part | Available evidence and boundary |
|----------------|---------------------------------|
| Source contract and composition | `F_seq` and `F_branch` checking, finite composition and disjoint resource framing in [correspondence](../correspondence.md) |
| [Staged execution](../correspondence.md#from-a-source-argument-to-a-running-endpoint) | A checked argument and body yield a graph. The driver and host independently replay the same events. A new address must represent the same residual and retain the original host ledger. |
| Synchronous networks | [Finite linking](linking.md) infers forced peers, checks joint execution, and binds [recorded role calls](linking.md#checking-observed-calls) to source occurrences under a shared order of entry and return marks. |
| Recurring roles | [Role checking](roles.md#checking-a-cycle) covers every finite poll prefix of the normalized program. [Recurring composition](roles.md#recurring-composition) checks a repeatable schedule for a fixed set of participants and routes. The host supplies committed transfers and disjoint resources. |
| Received-value decisions | [Finite branching](branching.md), all-arm source admission, checked specialization, graph/source correspondence and returned-value proofs |
| Pure utilities | A completed [role body](../examples/pure.md#callable-roles) compiles to ordered unary calls on all five targets. The certificate recovers each call from its binding position. The host supplies the callbacks and their value representation. |
| Specialized machine | Bidirectional finite source/machine correspondence and additive logical action cost. The [five target projections](endpoint-ir.md#project-to-a-host-driven-target) expose the checked offer and next address to a host-owned loop. Each target keeps its compiler and host premises. |
| Resource custody | Prefix ownership, the lifetime ledger, coupled execution and exact release order across finite lanes. The urex certificate checks retirement calls and, with the backend control table, the hand-back of one correlated context. The host supplies complete capture, physical identity and primitive behavior. [Ownership](../Proof/Ownership.lean) · [Ledger](lifetime.md) · [Execution](execution.md) · [Release order](retirement.md) · [Source refinement](../refs/lifetimes.md#stream-completion-refinement) |
| Conditional progress | [Polling bounds](progress.md) under a per-action noncommit limit; no physical deadline theorem |
| Host observations and protocol libraries | Koto checks the iox error classifier, HTTP/2 signed-window operations, WebSocket masking, QUIC integer width selection and decoding, and payload slice bounds on length-prefixed fields. A complete binding also covers connection state, peer behavior and physical I/O. [Source refinement](../refs/protocols.md#supported-go-operations) · [Protocol obligations](network.md) |
| Live transitions | [In-place revision](endpoint-ir.md#resume-in-another-layout) derives a resume address for an equal pending continuation in a separately admitted source. The original surface accounts for the combined execution. The [multiplayer example](../examples/lobby/README.md) transfers an active machine to a successor Go worker. Physical migration of pending operations remains open. |

The [Go tools](../tooling.md) check these fragments separately. A finite segment alone still needs a proof for the driver that repeats it. A recurring role supplies its own state transitions and entry invariants. The full interface, including the surrounding concurrent host, remains a specification.
