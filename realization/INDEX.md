# Koto Realization

Start with the [compiler](../compiler.md) to generate code, or the [execution guide](execution.md) to check a recording. If you are implementing a host, the [implementation contracts](#implementation-contracts) describe the evidence needed to connect it to the [source calculus](../kernel.md). Each correctness or cost claim depends on its stated assumptions.

## Source and generated code

[What can a peer or an I/O owner observe?](finite-contract.md) shows how to distinguish two endpoints with identical messages by keeping one buffer on loan.

[From local observations to a shared protocol](atlas.md) gives the exact criterion for hiding a bounded message behind small tests.

[Choosing a least reader](lookout.md) derives adaptive requests, exact read cost and the information required after a handoff.

[Reading a changing causal world](prism.md) derives safe probes and worker placement when replicas disagree.

[What must a migrating reader remember?](mosaic.md) derives minimal sets of explanations and handoff alphabets from hidden receipts.

[When a destination carries information](pilot.md) gives exact placement and handoff costs under public routing.

[When may another writer act alone?](braid.md) derives maximal independent grants and a sharp serial order bound for linking groups.

[What may a sender keep doing during a handoff?](shuttle.md) derives the greatest grant compatible with old actions and promised work across repeated deliveries.

[When may a new action run?](facet.md) derives safe waits, supplemental report bits and a finite placement and page compiler.

[What must survive an inquiry?](sounding.md) derives communication and bounded response programs from synchronized local histories.

[What is the least state a moving worker must keep?](sextant.md) compares fixed-alphabet programs and minimizes the report and successive transfers.

[When can two workers answer one bit?](telltale.md) separates feasible communication deadlines from stable knowledge and derives direct tables.

[Deriving a communication schedule](weft.md) characterizes replacement in every calendar context and compiles feasible choices to direct tables.

[Bounded messages before a public choice](loom.md) characterizes joint requests and replacement when peers share packet values.

[Choosing return codes independently](grove.md) gives a complete two-pass compiler for product inputs, open replacement and a boundary for correlated histories.

[Which reports must remain available?](ridge.md) derives the least family of bounded reporting schemes for later distinction tests, with finite refutations of impossibility.

[What can a replacement still observe?](cairn.md) characterizes open networks on fixed histories and derives when a replacement can honor bits already published.

[Which observations or orders are necessary?](belfry.md) characterizes the resources needed for a shared bit across independently changing views.

[Choosing installation groups](tern.md) characterizes safe mixtures, the limits of testing a bounded number of versions and the effect of synthesizing local answers.

[Live changes after linking](skiff.md) derives prerequisites, atomic switches and the notices needed by a worker. It gives an exact test for replacing a component under client dependencies.

[Eliminating hidden workers](pennon.md) gives the exact worst-case number of fresh words required to preserve public changes when readiness admits alternatives.

[Page guards](page-guards.md) explains when placement can change the next request and how to complete a policy on unused observations.

[Service handoff](service-handoff.md) derives a deadline from local paths and bounds the size of a context that can distinguish two implementations.

[Recovery from local evidence](cut-evidence.md) characterizes the information a writer can leave for a future owner inside ordinary operations.
[Delayed updates](overlapping-helpers.md) derives read permissions and which pending writes can survive a placement change.

[Computing during moves](moving-values.md) derives early inputs, compiles a scan and characterizes replacement by Boolean tests.

[Deriving an order](convoy.md) composes arbitrary closed groups and checks publication.
[Choosing a home](ebb.md) derives the exact local information for a one-peer placement.
[Reusing an inbox](ripple.md) derives the minimum number of cells from observable read dependencies.
[Replacing a receiver](weir.md) derives the storage and disclosure needed to continue with unread words.
[Changing dependencies](tack.md) derives the permissible delay and word alphabet for changing a route after a send.
[Choosing a FIFO before decoding](furl.md) derives the queue budget, the two-state controller and the rule for reusing pending words.
[Scheduling a requested result](helm.md) derives the least work from local heads and checks a live replacement.
[Reading a receipt path](keel.md) characterizes reusable boards, minimum probes and the information needed to change encodings and placement.

[Replacing the return program](mast.md) characterizes bounded two-way protocols, finite failure witnesses and progress under feedback.

[Hidden outcomes](mist.md) derives the observations needed for a publication budget and proves closure under directed loss of information.

[Private requests](gybe.md) derives required decoder contents and when finite challenges imply one strategy.

[One marker stream](pennant.md) derives what every reader can recover and when progress must be published.

[Two probes](tether.md) derives paired placement and the minimum marker alphabet from local offers.

[Changing readers](castoff.md) derives the least order for exposed obligations and characterizes private batching.

[Moving permissions](roam.md) derives the state a replacement needs, including future vetoes.

[Local permissions](berth.md) derives which moves are possible under a budget and which choices require coordination.

[Moving a live store](travel.md) derives an optimal exchange program, exact probe sets and a refinement for clients that change one cell at a time.

[Shared addresses](chain-mail.md) gives the exact static cell bound and the test for independent layout choices.

[Hidden work](slot-mail.md) gives exact prefix costs and public futures through replacement and synchronized composition.

[FIFO replies](order-mail.md) characterizes what order reveals about stale packets and which plan changes preserve service.

[Repeated replies](trace-mail.md) derives local rules and readiness through changing observation modes.

[Replies with feedback](cyclic-mail.md) characterizes synthesis and safe mixing on arbitrary directed channels.

[Ranked replies](decision-mail.md) derives when a finite inbox determines a final answer.

[Overlapping permits](tiller.md) tracks tentative votes, independent decisions and installation from a stale snapshot.

[Withdrawal through changing routes](vane.md) identifies exactly which old copies must be neutralized.

[Simultaneous loans](halyard.md) characterize exact slot pressure and prove stable addresses under online reuse.

[Forward-closed filters](pelorus.md) derive a smallest family of conditional masks and a direct operation count.

[Positive prerequisites](parallax.md) derive minimal readiness state, a shortest completion and direct mask operations.

[Selecting cells in place](canopy.md) compiles nested selections to direct copies and checks installation in arrival order.

[Information flow through overwrites](spindle.md) gives the dependency bound for all local encodings and the cost of a direct implementation.

[Stamped observations](sundial.md) gives the exact criterion for retaining cutoff bits across an installation and counts flat operations.

[Snapshot transfers](trestle.md) separates publication from retirement and verifies flat execution with two scratch registers.

[Admission masks and untagged data](mooring.md) lowers a grant history to a mask and a word and preserves the ordered direct operations.

[Compiling typed merges and calls](ferry.md) covers a word stack and dense tables with an exact operation trace.

[Stopping a report stream](fabric.md) preserves the unread suffix and accounts for every inspection across chunks.

[Early publication](wake.md) derives the earliest safe reply from incomplete evidence and counts the operations of the emitted receiver.

[Persistent streams](horizon.md) selects a version by reading only cached depths on coherent inputs.

[Delayed conversion](current.md) keeps an in-flight packet stable while its destination changes.

[Running independent endpoints](weave.md) covers sparse commands, reordering and exact read counts.

| Guide | What it covers |
| --- | --- |
| [Packet requirements](repair.md) | Alternative offers and short-circuit compilation |
| [Moving a running instruction boundary](splice.md) | Replacing two arrays while preserving polls, loans and the uncommitted sequence |
| [Compiler](../compiler.md) | Source forms, supported targets, concrete Go bindings and verification |
| [Portable endpoint IR](endpoint-ir.md) | Graph exchange, independent Lean replay and direct execution |
| [Finite branching](branching.md) | Received values, conditional source, graph correspondence and return preservation |
| [Checked specialization](specialization.md) | Named source semantics, per-program specialization checks and finite execution correspondence |
| [Recurring roles](roles.md) | [Service laws and reductions](roles.md#check-a-service), recursive sessions, invariants and checked back edges |
| [Changing the scoreboard](role-memory.md) | Determine which past goals a keeper must remember to support a new view. |
| [Finite protocols](ports.md) | Structured messages, delegation, handoff and per-action service bounds |
| [Finite protocol linking](linking.md) | Inferred peers, joint execution from local projections, exact wire slots, [invalid polls](linking.md#locating-a-failed-retry) and [calls with no shared mark](linking.md#when-two-calls-cannot-meet) |

## A running game

| Guide | What it covers |
| --- | --- |
| [Peer discovery](discovery.md) | Keep a promised peer as participants arrive, withdraw and return. [Check a handoff](discovery.md#did-the-host-follow-the-plan), [find enabled changes](discovery.md#what-can-the-host-do-next) and [replay the log in Lean](discovery.md#replay-the-log-in-lean). |
| [One answer for two rooms](placement.md) | Compose two checked follow-up tables at one site or two independent sites. |
| [FIFO cuts](linking.md#changing-roles-or-queue-sizes-during-execution) | Reconstruct queued messages from committed positions before resizing a queue or replacing a role. |
| [Live role changes](role-guards.md) | Derive the progress condition and minimum set of current counts for a held role |
| [Branch programs](role-branches.md) | Compile open agreement into short-circuit tests on incomplete reports |
| [Retaining local reports](retained-reports.md) | Least information for future decisions, correlated observations and independent moves |
| [Replanning a round](exchanges.md) | Derive the report from permitted exchanges and identify the one question a later plan can reopen |

## Requests and storage

| Guide | What it covers |
| --- | --- |
| [Source execution and loans](execution.md) | Coupled source/lifetime preservation and checked finite traces |
| [Request lifetimes](lifetime.md) | Mechanized admission, cancellation, loan retirement, and source mapping |
| [Outstanding permissions](admission.md) | Decide whether a delayed grant could start a new read after release. |
| [Release across lanes](retirement.md) | Exact interleavings, compiled counter checks, optimal read count and outstanding checks at handoff |
| [Causal release checks](causality.md) | Derive shortest read certificates from enforced prerequisites and check them against the ledger |
| [Conditional polling bounds](progress.md) | Per-action noncommit budgets, decreasing potential, and checked trace bounds |

## Implementation contracts

| Guide | What it covers |
| --- | --- |
| [Systems interface](contract.md) | Design target for contracts, realizations, composition and live transitions; exact current coverage |
| [Coeffects](coeffects.md) | Commands, CQE observations, and runner memory |
| [Runner](runner.md) | Reify/reflect, trampoline, suspension, and realization |
| [Compilation](compilation.md) | Checked target emission and derivation-indexed session lowering |
| [Abstraction](abstraction.md) | Target-to-Koto correspondence and inverse mappings |
| [Proactor](proactor.md) | Submission disposition and completion-memory abstraction |
| [Middleware](middleware.md) | Ordered composition and affine shallow-handler correspondence |
| [Network protocols](network.md) | HTTP/2, WebSocket, and QUIC model admission and host/lifetime obligations |
