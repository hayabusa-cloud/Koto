# Echo a Boolean

The host reports `true` on the first poll and `false` on the second. The first poll also reports `wouldBlock`, so its value is only a placeholder. The second poll completes the receive. The endpoint echoes `false`, closes its session, releases its buffer, and returns `false`.

[Echo source](echo.koto) · [Go host](host.go) · [Trace](trace.json) · [Switch WebAssembly modules](#portable-image)

## Replay the receive

From the repository root, use the pinned Lean toolchain to replay the recorded polls.

```bash
GOWORK=off go run ./cmd/koto trace \
  -events examples/branching/trace.json examples/branching/echo.koto
```

The [trace](trace.json) also shows how long request 7 holds the buffer. The request reports a result, the host asks to cancel it, and the first completion arrives. The buffer remains on loan until the final completion. The `koto/execution/2` report lists the instruction address, return value, live requests, and conditional polling budget. Specialization allows up to 4,096 distinct residual nodes. [Semantics and proof scope](../../realization/branching.md)

## Compile both branches

The trace follows one branch. To exercise both possible replies, generate and verify the Go code for the in-memory host, then run the tests.

```bash
GOWORK=off go run ./cmd/koto check -json examples/branching/echo.koto
GOWORK=off go run ./cmd/koto compile \
  -binding examples/branching/host.json -host examples/branching \
  -o examples/branching/echo_koto.go examples/branching/echo.koto
GOWORK=off go run ./cmd/koto verify \
  -binding examples/branching/host.json -host examples/branching \
  -target examples/branching/echo_koto.go examples/branching/echo.koto
GOWORK=off go test ./examples/branching
```

The generated Go machine records the branch in its program counter. For either Boolean reply, the Lean certificate checks that the graph produced from the source offers the same actions and returns the same value. The evidence record lists the inputs and assumptions. [Generated Go](echo_koto.go) · [Certificate](echo_koto.go.proof.lean) · [Evidence record](echo_koto.go.json)

The tests compare each poll with a handwritten implementation. They cover a completed receive of each Boolean, a pending receive with nonzero progress and an invalid placeholder, and another poll after return. The allocation test measures zero heap allocations for both paths. The four-action exchange has a separate test that compares compiled instructions. [Handwritten echo](direct.go) · [Object-code comparison](../compiler/README.md#reproduce-cost-checks)

## Portable image

The [echo graph](echo.kir) and its [Lean companion](echo.kir.proof.lean) can be checked away from the source and host. The graph branches at the committed receive and returns the exact reply. [Replay commands and format](../../realization/endpoint-ir.md)

### Switch on a live connection

The [second layout](echo-relocated.kir) reverses the eight nonentry addresses. An endpoint waiting for close at address 2 can resume at address 7 while its host keeps the outstanding request. [Check the change](../../realization/endpoint-ir.md#resume-in-another-layout)

The [loopback example](relocate.mjs) runs both WebAssembly modules on the same connection. The peer waits until the layout switch to send its TCP FIN. The endpoint then finishes closing the connection, releases its buffer and returns the Boolean it received before the switch. Run these commands from the repository root with Node.js installed.

```sh
koto target -o /tmp/old.wasm examples/branching/echo.kir
koto target -o /tmp/new.wasm examples/branching/echo-relocated.kir
koto relocate -pc 2 -o /tmp/when-true.lean examples/branching/echo.kir examples/branching/echo-relocated.kir
koto relocate -pc 6 -o /tmp/when-false.lean examples/branching/echo.kir examples/branching/echo-relocated.kir
node examples/branching/relocate.mjs /tmp/old.wasm /tmp/new.wasm 7 3
```

The [revised echo](echo-revised.kir) always returns `true`. A client that received `true` can switch to this revision on its open socket. A client that received `false` must still return `false`. Reuse the original WebAssembly module to try the switch on the `true` branch.

```sh
koto target -o /tmp/revised.wasm examples/branching/echo-revised.kir
koto relocate -pc 2 -o /tmp/revised.lean examples/branching/echo.kir examples/branching/echo-revised.kir
node examples/branching/relocate.mjs /tmp/old.wasm /tmp/revised.wasm 7
```
