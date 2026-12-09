# Koto Examples

Each example identifies its assumptions, the rules it uses and the result
they establish. Values, effects, ownership, context, sessions, runner memory,
progress obligations, observations and control policy retain their roles in
the [kernel judgment](../kernel.md).

| File | Summary |
|------|---------|
| [Go protocol operations](../refs/protocols.md#supported-go-operations) | Check an HTTP/2 flow window, a WebSocket mask, and a text receiver against their Lean contracts. |
| [Reading a ballot with one byte of credit](../refs/protocols.md#reading-the-ballot-with-one-byte-of-credit) | Advance a borrowed stream across a worker change and leave the following field for its reader. |
| [Retrying the last ballot read](../refs/protocols.md#retrying-the-last-ballot-read) | Check the Go reader and receipt together, then resume from the owner's acknowledged offset. |
| [Recovering from a ring slot](../refs/protocols.md#recovering-from-a-ring-slot) | Derive the smallest receipt from the buffer capacity and decode it at a wrapped cursor. |
| [Native target probes](targets/target_test.go) | Offer, commit, pending and return behavior across five target runtimes. [Run the probes](../validation.md) |
| [Inspect a WebAssembly utility](targets/wasm.lean) | Read its callback count and call order, or [bind a new source to the existing module](pure.md#binding-an-existing-module). |
| [Checked sequencing](checked-sequence.md) | Executable finite session, resource release, rejection cases, and exact proof scope. |
| [Compiler example](compiler/README.md) | Textual source, concrete Go host, certificates, runnable tests, and direct baseline. |
| [One native framed send](framed/README.md) | Follow a sealed record from admission to release in Lean, then run the generated and handwritten senders through handoff and late settlement. |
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
| [Reusing a pure callback](pure.md#reusing-a-callback) | Compare two utilities that tie on first use and distinguish them by caching the callback. |
| [A nonblocking send](nonblocking-session-runtime-bridge.md) | Compare the sender's and receiver's session states after a blocked or successful send, then follow the send into Go. |
