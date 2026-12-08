# Runtime Package Roles

The packages below supply mechanisms for Koto targets. For each binding,
identify the package responsible for the operation here or in a local
correspondence note. The Koto specification defines the operation's meaning
independently of the runtime package.

## Declared Package Roles

| Package | Role |
|---------|------|
| `iox` | Endpoint-control algebra, semantic I/O classifications, non-blocking result model |
| `kont` | Algebraic effects, continuations, reify/reflect bridge |
| `cove` | Requirement and view algebra, contextual environment reasoning |
| `tempo` | Event-history residuals and product observations used by host admission requirements |
| `takt` | Proactor execution model, runner-boundary observation memory, and handler structure |
| `sess` | Session effect operations and endpoint transport; Koto or the caller retains the local-session, duality, and projection contract |
| `iobuf` | Buffer ownership, zero-copy buffer surfaces, and tiered slab substrate for built-in `takt.CompletionMemory` providers |
| `lfq` | Lock-free queue substrate |
| `zcall` | Syscall boundary |
| `iofd` | File-descriptor lifecycle model |
| `sock` | Socket abstraction |
| `uring` | io_uring ring and CQE/SQE substrate |
| `urex` | Concrete asynchronous runtime and completion ownership; each selected host surface requires its own correspondence |
| `zqic` | QUIC-family packet and stream mechanisms; a concrete datagram host is an explicit binding obligation |
| `spin` | Spin-wait and pause primitives |
| `framer` | Stream framing substrate |
| `dwcas` | Double-word compare-and-swap primitive |
| `atomix` | Lock-free atomic primitives |

The multiplayer session adapter exercises `kont`, `takt`, and `sess` on each
queue operation. Its wire host checks `cove` requirements over `tempo`
observations before committing a message or releasing the ballot.
[Runnable binding](../../examples/lobby/README.md#bounded-session-transport)

See [target mapping](../target/mapping.md) and the
[network contract](../../realization/network.md) for correspondence requirements.
For each intended binding, the [architecture](../../architecture.md) requires
separate evidence that its implementation satisfies the systems contract.
