# Koto Architecture

In the [item contest](README.md#generate-a-go-service-and-two-clients), two players bid for one item. The table decides who wins and sends the same answer to both players. A player can know the result while the I/O runtime still holds the table’s first reply buffer. The decision, its delivery and the return of the buffer are three distinct events.

Koto describes each participant as a typed endpoint. You can check the [table’s program](examples/framed/testdata/award/table.koto) in isolation, link it with the players to inspect the exchange, then generate code for each host. The same local rule for choosing a winner applies whether the hosts run in one process or on separate machines.

## Responsibilities

| Question | Where to look |
| --- | --- |
| Which bid takes priority? | The table’s program examines the north bid first. The [manifest](examples/framed/testdata/award/round.json) assigns players to seats. |
| Do the players agree on the winner? | The [linker](realization/ports.md) computes the messages and results for this lineup. Compare both replies with the expected award. |
| Who sent the reply? | The host authenticates the route and reports the peer. The [linked endpoint](realization/ports.md#portable-linked-endpoints) checks that peer against the current action. |
| Which request completed? | Use `KotoCommitAt` with the position saved when issuing a local request. For a delivery, use `KotoCommitExchange` with the [exchange shared by both peers](realization/network.md#identify-a-delivery). |
| When is the buffer reusable? | The endpoint tracks the obligation to release it. The [Go host](examples/framed/README.md#what-to-retry) waits for the runtime to finish using it. |

Koto’s native Go runtime is the [code.hybscloud.com stack](https://code.hybscloud.com/). A server can [bind its endpoint to Go methods](compiler.md#concrete-host-contract) or run a [generated worker](realization/ports.md#run-a-role-inside-a-go-service) on `urex`. Clients can embed C# source or C++17 headers. Browsers can run JavaScript compiled from TypeScript or load WebAssembly directly. Each [client host](realization/endpoint-ir.md#project-to-a-host-driven-target) performs I/O and reports the outcome to its endpoint.

The [proof correspondence](correspondence.md) identifies the Lean results and host assumptions for finite endpoints, [recurring roles](realization/roles.md), the polymorphic recursive-function core and selected host and protocol operations. It also states the conditions for progress, timing and cost claims.

## Design Objects

| Object | Meaning | Developer value |
|--------|---------|-----------------|
| Systems contract | Required evidence, effects, authority, observations, protocol transitions and remaining obligations | Reason about components through precise interfaces |
| Realization | A selected implementation and host with scoped semantic, resource, temporal and cost evidence | Choose or specialize execution while retaining the required contract |
| Live transition | A procedure and evidence relating running realizations, including inherited work | Change execution without losing pending operations or their obligations |

These are specification and proof interfaces over the existing kernel. Their [realization contract](realization/contract.md) states the design target and current coverage; it does not introduce a runtime object model or a new CLI.

The semantic core defines computations, observations and authority. Contract libraries express reusable I/O and protocol behavior over it. Lean checks named fragments and connecting theorems. Go tools construct candidates, specialize execution and validate artifacts under the declared trust boundary. Concrete runtime packages retain scheduling, I/O and resource custody.

## Component Contract

A component's interface describes its required inputs, permitted observations and the state it leaves for its caller or successor. The [kernel judgment](kernel.md#1--source-and-realization) separates values, operations, owned authority, environmental evidence, protocol state, runner evidence, temporal obligations and control policy. A participant's decisions must use evidence available to that participant.

Which fields must a worker retain? Suppose a ballot contains a vote and a private mark. A counter that combines votes can discard the mark if every operation available to its clients preserves agreement on the vote. Adding a helper that swaps the fields changes the answer. An existing test can now read the mark. The [kernel proof](correspondence.md#what-a-client-can-observe) derives the distinction from the operations and checks whether the same representation still works after linking.

**Residual obligations** are what remains at an execution boundary: unfinished actions, retained authority, protocol state, pending requests, live resource loans, and temporal obligations. This is a view of the existing model and its host correspondence. It introduces no additional kernel plane or required runtime object.

Composition uses the declared [typing](typing.md) and [composition obligations](metatheory/properties.md#5--composability):

- The first component's results, authority and protocol state must meet the next component's requirements; unhandled effects remain explicit.
- Resource framing requires disjoint authority and the frame rule's premises. Shared resources require a separately justified invariant and composition rule.
- Peer and host assumptions must remain valid under the composed behavior. Mutually dependent progress assumptions need a joint argument.
- Outstanding requests, loans and temporal obligations need explicit continuation, transfer, or discharge. Returning a value alone does not discharge them.

Composition of concrete realizations also accounts for interference through shared queues, buffers, completion routes and scheduling. The current Lean library proves finite sequencing and resource framing; the general [composition interface](realization/contract.md#composition) remains a target.

## Realization Contract

For a supported Koto program `P`, assumptions `A`, and host description `H`, the intended realization interface is:

```text
Realize(P,A,H) ⇓ (N,π)
```

`N` is the selected implementation; `π` must identify its exact fragment, observation/resource correspondence, assumptions, and accepted guarantees. The [finite compiler](compiler.md) implements this shape for `F_seq`, with explicit host premises and a trusted Go target recognizer. The general calculus-wide realization interface remains an objective. The [compilation specification](realization/compilation.md) supplies the formal target-admission obligations.

| Part | Responsibility and current evidence |
|------|-------------------------------------|
| Semantic core and contract libraries | [Kernel](kernel.md) and supported contracts define meaning independently of a concrete host; protocol libraries elaborate through the same planes |
| Lean library | [Product-owned proofs](Proof.lean) cover source checking, preservation, finite composition/lowering, request lifetimes, coupled execution, and conditional polling bounds |
| Go tools | [Frontend and generator](compiler.md) check finite and recurring source, bind concrete host methods, emit direct Go, and construct certificates for recognized artifacts |
| Host correspondence | [Lifetime](realization/lifetime.md) and [execution](realization/execution.md) contracts state how actual admissions, requests, completions and resources must match the models |
| Acceptance | [Verification and trace checking](tooling.md) check saved artifacts or supplied execution prefixes; [standalone validation](validation.md) checks the product distribution |

The source-to-machine theorem and the emitted Go artifact are separate evidence boundaries. The Go parser, target recognizer, encoding, compiler and host retain the trust premises stated in [correspondence](correspondence.md). A host method with the expected Go signature still needs the specified behavioral contract.

`check` validates the source and the resources left after execution. `compile` generates code, and `check -target` compares the saved artifacts with the current inputs. `trace` checks reported action attempts and host events. The producer of the trace is responsible for capturing those events faithfully and completely.

A caller supplies endpoint contracts and the guarantees its application needs. For each admitted realization, Koto states its endpoint semantics, host assumptions and the guarantees proved under those assumptions. The caller must also prove that the composed endpoints implement the application plan.

## Live Evolution

The destination realization and the transition into it need separate evidence. The [live-transition interface](realization/contract.md#live-transitions) relates old and new endpoint states and checks the intermediate execution: inherited requests, messages, effects, physical loans, progress obligations and deadlines.

The caller justifies changes to authority, placement and application strategy. Koto accounts for host operations that remain live after ownership changes. A transition may drain those operations or retain an owner to complete them. The general transition checker remains a design target.

## Host and Protocol Boundary

Koto preserves distinctions between operation permission and ownership, progress and control, transport delivery and application commitment, and results and resource retirement. Cancellation does not supply termination evidence. An authority epoch and a host operation generation serve different contracts; neither alone permits reclamation.

Every host mapping must account for accepted external work, request identity, borrowed storage, operation-specific terminal evidence, and resource retirement. A noncommitting source attempt can coexist with pending host work. Retrying the source action must respect the host's admission contract and preserve that work.

For example, requesting cancellation of a read leaves its buffer loan live. A result or the completion of a separate cancellation request cannot release the target's loan. The [checked lifetime model](realization/lifetime.md) requires terminal evidence for each borrower before retirement. Applying that model to physical I/O also requires a complete loan inventory and correct correlation between physical events and model identities.

Koto models HTTP/2, WebSocket, and QUIC in the existing calculus. A binding identifies the operations its host supplies, the assumptions about its peers, and the evidence that each operation implements its contract. The caller checks that those guarantees meet the application's requirements. [Protocol models and checked operations](realization/network.md)

## The cost of a rule change

A local edit can have a visible effect on every participant. In [One gate, two rules](examples/penalty-kick/gate.md), changing a comparison reverses all four outcomes. The clients can stay unchanged because they display the decision they receive. The test still has to check every outcome.

This distinction matters when [working with a coding agent](intake.md#give-a-coding-agent-one-decision). The agent reasons about the rule while the toolchain reads the saved graphs, links the participants and generates code. To evaluate the workflow, hold the requested change and acceptance tests fixed and measure three costs separately.

| Question | What to measure |
| --- | --- |
| How much context did the agent need? | Count input and output tokens through the first passing solution, including tool results and retries. Repeat the task as unrelated parts of the application grow. |
| How much verification ran again? | Record the local checks, linked cases and host tests rerun, their elapsed time and the artifacts reused. Reusing a client graph still requires checking its interaction with the new gate. |
| What did the abstraction cost at runtime? | Compare generated code with [direct Go](examples/compiler/README.md#reproduce-cost-checks) on the same host and polling schedule. Inspect compiled instructions and allocations alongside timings. |

A one-line edit tells us where the rule lives. Establishing token savings, faster verification or zero additional runtime overhead requires separate evidence for each claim.

## Evidence and Cost

The [checked-fragment record](correspondence.md) states the implemented proof scope. The remaining theorem sheets describe obligations. A model proof, protocol standard, conformance test, and implementation-refinement theorem establish different claims. A successful finite trace check establishes its reported prefix, including residual obligations; it does not certify every future execution or detect unreported physical borrowers.

Progress requires an argument over complete executions under explicit assumptions. The [polling bound](realization/progress.md) is conditional on a per-action noncommit limit; it does not establish continued polling or a physical deadline.

Zero additional abstraction overhead is relative to a direct implementation of the same selected plan, host, and toolchain. Required buffers, identities, credits, messages, and coordination count in both implementations. Acceptance needs a scoped cost argument, emitted-code inspection, and matching measurements. Proof erasure or zero heap allocation alone does not establish that result. Physical deadline claims additionally need explicit service, load, network, clock, and failure assumptions. These obligations remain attached to the selected realization when components or execution strategies change.

## Development Direction

Source expressiveness and formal verification lead the next implementation stage. [Finite branching](realization/branching.md) now carries received values through decisions, sends and returns. Its specialized-tree checker and graph relation are mechanized; the original sequencing checker is preserved by embedding. [Checked specialization](realization/specialization.md) connects named source execution to that tree, with static admission of every source arm. Finite composition, resource framing, conditional polling bounds and coupled loan traces cover both fragments. Go emits direct control flow, and acceptance checks the graph recovered from the actual artifact.

[Recurring roles](realization/roles.md) extend interaction across turns. An entry invariant and a fixed session word bound the reasoning needed at each back edge. Synchronous composition checks one periodic schedule. The relocation checker requires a common arrival and agreement on every future offer. General concurrency, open participant sets and transfers of physical custody require further evidence.

Use one application contract to drive the next connected fragment: two valid execution plans, concrete I/O, and a change with a request and its physical completion still pending. Extend the language, proofs and realization together where that example requires more than `F_seq`. The finite compiler is one supported instance of the architecture.

Reusable contracts and theorem interfaces should make affected dependencies and failed obligations concise. Evidence reuse requires matching assumptions, artifacts and dependencies. This is an efficiency objective; the design alone establishes no measured reduction in development effort.
