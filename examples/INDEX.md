# Koto Examples

Start with [one penalty kick](penalty-kick/README.md) to see how three local programs produce four messages. Reuse the players in [a two-room puzzle](penalty-kick/gate.md) or [follow the keeper](../KOTO.md#from-one-kick-to-a-match) across a match.

To run generated code, [bind an endpoint to a Go host](compiler/README.md) or [run a Go table with two clients](framed/README.md#generate-the-table-and-both-players). The [framed sender](framed/README.md#what-to-retry) shows why a worker may still have work to do after the peer has read its reply.

The examples below state their assumptions and use the [kernel judgment](../kernel.md) to distinguish effects, ownership, context, sessions, runner memory, progress, observations and control policy.

| File | Summary |
|------|---------|
| [Player and court](../realization/ports.md) | Commit a structured turn and move the frame after its last loan settles. |
| [Choosing an exit](../realization/ports.md#choose-from-one-observation) | Derive a [safe route](ports/exit.koto) from one bit, replay a [blocked send](ports/exit-closed.json) on another worker and see why pairwise agreement can fail. |
| [Overlapping pairs](../realization/ports.md#which-replies-stay-in-memory) | Receive four turns with two cells, discard a practice turn and change workers between polls. |
| [Scoreboard](../realization/ports.md#what-must-the-next-worker-know) | Determine which parts of a turn a worker needs while buffers are on loan and [update the prediction](../realization/ports.md#updating-a-prediction) as requests finish. |
| [Three lanes](../realization/ports.md#answering-after-a-cell-is-reused) | See why keeping one extra bit can reduce the number of possible messages from three to two. |
| [Late reports](../realization/ports.md#derive-a-handoff-table) | Derive tables from a [recorded cut](ports/testdata/score-events.json) and a [finite population](ports/testdata/score-updates.json). [Deliver updates in different orders](ports/testdata/clients/updates.mjs) after the owner reuses its cells. |
| [Combining scoreboards](ports/prediction.md) | Recover a player's ready bit from a team report and check when joining two groups invalidates that repair. |
| [Worker handoff](ports/handoff.md) | Derive the smallest message available from a different player's retained move. [Track earlier replies after the cut](ports/handoff.md#follow-replies-after-the-cut) and test the tables on three transports. |
| [Eight courts](../realization/ports.md#play-eight-matches) | Schedule sixteen participants while four frames are on loan, then finish play after settlement. |
| [Penalty series](penalty-kick/series/series.json) | Link three [recurring roles](../realization/roles.md) and check a period of four kicks. |
| [Gallery](../realization/discovery.md) | Keep the same guide as players arrive and leave. Derive [a handoff](gallery/handoff.json), [change the admission rule during play](../realization/discovery.md#can-publishers-follow-different-rules) and [derive one reply for several rooms](../realization/discovery.md#how-small-can-the-reply-be). [Run the native sessions](gallery/play.sh). |
| [Relay](../realization/roles.md#when-everyone-sends-first) | Size queues for three runners, change a role mid-message on WebAssembly and run the same protocol over Go session queues. |
| [Gates](../realization/roles.md#when-a-player-pauses) | Share four slots while the judge pauses, derive a local admission rule and resume with all queued bits intact. |
| [Detour](../realization/roles.md#when-one-queue-is-insufficient) | See why one queue cannot decide a send, then use one extra emptiness check to play nine moves while the judge waits. |
| [Finals](../realization/roles.md#one-comparison-for-several-players) | Decide who moves while the scoreboard waits. See why [one more slot](../realization/roles.md#adding-a-seventh-slot) changes which queues the worker must inspect. |
| [Changing the scoreboard](../realization/role-memory.md) | Derive how much player history a keeper must retain while a change is still cancellable. [Proof](penalty-kick/series/Memory.lean) · [Replay](penalty-kick/series/memory.mjs) |
| [Beacon](beacon/README.md) | Check joins, competing claims, retry receipts and expiry across 1,000 rounds on Go and WebAssembly. |
| [Go protocol operations](../refs/protocols.md#supported-go-operations) | Check an HTTP/2 flow window, a WebSocket mask, and a text receiver against their Lean contracts. |
| [Reading a ballot with one byte of credit](../refs/protocols.md#reading-the-ballot-with-one-byte-of-credit) | Advance a borrowed stream across a worker change and leave the following field for its reader. |
| [Retrying the last ballot read](../refs/protocols.md#retrying-the-last-ballot-read) | Check the Go reader and receipt together, then resume from the owner's acknowledged offset. |
| [Recovering from a ring slot](../refs/protocols.md#recovering-from-a-ring-slot) | Derive the smallest receipt from the buffer capacity and decode it at a wrapped cursor. |
| [Native target probes](targets/target_test.go) | Offer, commit, pending and return behavior across five target runtimes. [Run the probes](../validation.md) |
| [Inspect a WebAssembly utility](targets/wasm.lean) | Read its callback count and call order, or [bind a new source to the existing module](pure.md#binding-an-existing-module). |
| [Checked sequencing](checked-sequence.md) | Executable finite session, resource release, rejection cases, and exact proof scope. |
| [Compiler example](compiler/README.md) | Textual source, concrete Go host, certificates, runnable tests, and direct baseline. |
| [One native framed send](framed/README.md) | Follow a sealed record from admission to release in Lean, then run the generated and handwritten senders through handoff and late settlement. |
| [Regroup 64 players](framed/README.md#regroup-64-players) | Compose the generated table, players and relays on two providers. Check which changes to the grouping preserve everyone's award. |
| [Two players, one item](framed/README.md#retry-an-award-on-a-new-route) | Plan the remaining calls while the first award is on loan, follow the plan on a new route and replay both seat orders. |
| [One penalty kick](penalty-kick/README.md) | Two players choose a side. A referee decides the outcome and reports it to both. |
| [Multiplayer ready check](lobby/README.md) | Fifteen wired endpoints, two outcomes, typed streams and live table handoff. |
| [Repeated ballot rounds](lobby/rounds.lean) | Two legal cuts in one conversation and a closing continuation that characterizes substitution at the recurrent ballot state. |
| [Handling each ballot](lobby/README.md#handling-each-ballot) | Compile a local voting policy into the referee's portable endpoint and distinguish two policies with the same session type. |
| [Received-value protocol](branching/README.md) | Boolean receive, conditional echo, checked graph, loan trace and independent direct execution. |
| [Passing a vote and two buffers](joins/vote.koto) | One continuation for two release orders. [Link both roles and replay a pending loan](../realization/branching.md#passing-arguments-to-a-common-continuation). |
| [Owned local bindings](execution/README.md#moving-an-owned-buffer) | A pair of aliases, their original release operands, and a pending loan. |
| [Durable retry](execution/retry.lean) | A monotone operation, an intervening conflicting write and an old-value reply. [Recovery criterion](../realization/contract.md#retrying-from-durable-state) |
| [Retry credit across workers](execution/README.md#handing-off-the-last-retry) | Transfer a pending release with zero credit and compare two worker policies at that cut. |
| [Pending loans at a handoff](execution/README.md#pending-loans-at-a-handoff) | A receive chooses which of two borrowed buffers can first block a release. |
| [Execution trace](execution/README.md) | Source release after request and cancellation-control completions. |
| [Retirement schedules](retirement.lean) | Compare direct execution, compiled checks, ready-first scheduling and prefix handoff at every cut. [Model and commands](../realization/retirement.md) |
| [Causal receipts](causal.lean) | Compare a derived receipt check with direct ledger execution and enumerate read certificates. [Model and commands](../realization/causality.md) |
| [Possible inputs](port-support.lean) | Reuse a queue schedule across different inputs and prove when the same live changes are safe. [Lobby](lobby/README.md#when-can-the-host-skip-both-reports) |
| [Optional reports](optional-reports.lean) | Determine what a site must disclose when another site can stay silent. [Lobby and session replay](lobby/README.md#who-can-stay-silent) |
| [Participation](participation.lean) | Choose a receive order under a memory budget and check when the smallest alphabet requires more states. [Removing a table](lobby/README.md#why-read-table-four-before-table-three) |
| [Receive order](lobby/testdata/views/Precedence.lean) | Find a legal interleaving for two waiting states and three symbols, or identify the first impossible vote. [Six tables](lobby/README.md#what-does-one-extra-ordering-rule-cost) |
| [Live order](lobby/testdata/views/LiveOrder.lean) | Change future reads in a running room. [Derive the signal](lobby/testdata/views/Switch.lean) that lets a spectator keep its verdict without replay. [Two rounds](lobby/README.md#can-the-referee-change-order-during-a-round) |
| [Repeated changes](lobby/testdata/views/Repeated.lean) | Find the cheapest places to signal when the referee can switch again before the next vote. [Two safe changes](lobby/README.md#can-two-safe-changes-fail-in-sequence) |
| [Comparing queue policies](resize-equivalence.lean) | Check whether two rooms can share a decision or find a conflicting width and a report both can produce. [Replay the ballot](lobby/README.md#sharing-a-queue-guard-across-versions) |
| [Legal partners](exchange-support.lean) | Check which exchanges preserve a correlated set of inputs and compile the corresponding reports to direct reads. |
| [Collecting counts during play](lobby/testdata/resize/Collect.lean) | Derive which roles must report to preserve the decision when reads occur at different times. [One-count ballot](lobby/README.md#can-the-host-skip-the-player-report) |
| [Replanning](replanning.lean) | Derive the least state needed to compose further exchanges. [Model and lobby](../realization/exchanges.md) |
| [Evaluation](evaluation.md) | Value sequencing, finite staging, administrative machine controls, and fixed-answer continuations. |
| [Reviewing a pending ballot](lobby/README.md#reviewing-a-pending-ballot) | Which information lets a new worker discard or resume a callback after installing a review policy. |
| [Withdrawing a ballot](lobby/README.md#withdrawing-a-ballot) | A typed client exposes a changed request order. Two callbacks with different withdrawal branches can share a worker. |
| [Movement and score reviews](lobby/README.md#movement-and-score-reviews) | Derive the least fixed-width report for a worker who may choose a new discard test after receiving a two-route ballot. |
| [Leaving or timing out during review](lobby/README.md#leaving-or-timing-out-during-review) | Two authors report independent ballot edits. A replacement worker checks their combined effect on discard and resumes the original vote. |
| [Recurring reviews](lobby/README.md#recurring-reviews) | Compare two review schedules that can run forever, then install a separating handler while a vote is pending. |
| [Editing an unplayed ballot branch](lobby/README.md#editing-an-unplayed-ballot-branch) | Derive a two-byte handoff from the source alternatives and test each slot at the successor. |
| [A pending exception](suspension.lean) | Which saved frames may be discarded when an operation has no possible answer. |
| [Observable inputs](environment.lean) | Which bindings in an open endpoint's environment can any future typed role distinguish? |
| [Testing a consumer](indices.lean) | A single Boolean offer distinguishes arguments admitted at a lower index with more persistent evidence. |
| [Pure utility specialization](pure.md) | Check an owned utility, inspect its next named callback and compile the resulting calls for five targets. |
| [Recurring calls](pure.md#recurring-calls) | Derive the referee's repeating requests and compile one round for a host. |
| [Growing rounds](pure.md#when-rounds-grow) | Determine what to retain before [changing role bindings](pure.md#changing-role-bindings) and [finish a round in progress](lobby/README.md#resuming-a-growing-review). |
| [Resume after any reply](pure.md#resume-after-any-reply) | Choose a referee at handoff and repeat one block from the current value. |
| [Successive moves](pure.md#keeping-a-review-ready-for-another-move) | Derive what an inspection desk must remember for the next referee, [check an existing module](pure.md#can-the-installed-module-stay) and [change the policy](pure.md#changing-the-policy-mid-review). |
| [Reusing a pure callback](pure.md#reusing-a-callback) | Compare two utilities that tie on first use and distinguish them by caching the callback. |
| [A nonblocking send](nonblocking-session-runtime-bridge.md) | Compare the sender's and receiver's session states after a blocked or successful send, then follow the send into Go. |
