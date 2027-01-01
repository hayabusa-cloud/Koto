# Runtime Package Roles

A Koto endpoint specifies which actions can commit and what the caller still owns. A binding explains how a host implements those actions. For each operation, identify the responsible package here or in the binding’s own correspondence note.

## Declared Package Roles

| Package | Role |
|---------|------|
| `iox` | Classify a host result as success, progress with more work, a blocked attempt or failure. Keep any transferred byte count separate. |
| `kont` | Represent an effect and the continuation waiting for its reply. Reify and reflect between computations and explicit frames. |
| `cove` | Describe what a computation needs from its context and which observations a caller can inspect. |
| `tempo` | Summarize the relevant event history in a residual. Combine observations for the host’s admission checks. |
| `takt` | Drive suspensions from completions, route operations to handlers and manage the runner’s observation memory. |
| `sess` | Execute session operations on a pair of endpoints. Koto or the caller accounts for local ordering, duality and projection. |
| `iobuf` | Buffer ownership, zero-copy buffer surfaces, and tiered slab substrate for built-in `takt.CompletionMemory` providers |
| `lfq` | Lock-free queue substrate |
| `zcall` | Syscall boundary |
| `iofd` | File-descriptor lifecycle model |
| `sock` | Socket abstraction |
| `uring` | io_uring ring and CQE/SQE substrate |
| `urex` | Own asynchronous I/O and its completions. Describe the acceptance and retirement events for each runtime interface the host uses. |
| `zqic` | QUIC-family packet and stream mechanisms; a concrete datagram host is an explicit binding obligation |
| `spin` | Spin-wait and pause primitives |
| `framer` | Stream framing substrate |
| `dwcas` | Double-word compare-and-swap primitive |
| `atomix` | Lock-free atomic primitives |

## Follow one visit

The [gate](../../examples/framed/gate/gate.koto) receives a visit and decides whether to spend a key. The Go binding separates three decisions that occur at different times.

| When | Decision | Where to look |
| --- | --- | --- |
| The player arrives | `tempo.Both` tracks party membership and the entry window. `mayEnter` checks the current pair once. | [Room](../../examples/framed/gate/room.go) and [`NewVisit`](../../examples/framed/gate/gate.koto) |
| The role receives the visit | `ReceiveBool` reads one `sess` message over two calls. The two Boolean fields and the saved key determine the reply. | [Go block](../../examples/framed/gate/gate.koto) and [generated method](../../examples/framed/gate/gate_koto.go) |
| The host offers the reply | `takt.Advance` drives one `kont` suspension. On `iox.ErrWouldBlock` the host keeps it. On acceptance the host holds a `urex.Receipt` until settlement. | [Host](../../examples/framed/gate/host.go) |

The entry window can close while the frame waits. [Run the example](../../examples/framed/README.md#carry-a-key-between-visits) to see why a retry preserves the original decision.

## Follow one ballot

1. The [lobby port](../../examples/lobby/wire/port.go) uses `tempo.Both` to track session progress and ownership of the ballot buffer. It checks a `cove` requirement before each exchange and a different one before release.
2. In the [bounded queue adapter](../../examples/lobby/session.go), `takt.Step` exposes the pending `kont` operation. If `sess.Advance` reports `iox.ErrWouldBlock`, the worker keeps the returned suspension and waits for its peer.
3. Once the queue accepts the byte, the sender still waits for the peer’s receipt before recording the ballot. [Run the vote](../../examples/lobby/README.md#bounded-session-transport) to compare the messages and results with the linked prediction.

In the [framed sender](../../examples/framed/README.md#what-to-retry), a receipt answers a different question. A `urex.Receipt` tracks the local frame. Returning it requires the runtime to have finished using the buffer. The peer’s application decision is a separate observation.

See [target mapping](../target/mapping.md) and the [network contract](../../realization/network.md) for correspondence requirements. For each intended binding, the [architecture](../../architecture.md) requires separate evidence that its implementation satisfies the systems contract.
