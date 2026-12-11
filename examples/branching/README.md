# Echo a Boolean

The endpoint receives a Boolean, sends the same value back, closes its session, releases its buffer, and returns the value it received. Its Go host supplies replies in memory, so you can exercise either branch on demand. The execution trace supplies the I/O events used to check the buffer loan. [Echo source](echo.koto) · [Go host](host.go) · [Trace](trace.json)

From the repository root, use the pinned Lean toolchain to check the endpoint, compile it for the example host, and replay the recorded replies.

```bash
GOWORK=off go run ./cmd/koto check -json examples/branching/echo.koto
GOWORK=off go run ./cmd/koto compile \
  -binding examples/branching/host.json -host examples/branching \
  -o examples/branching/echo_koto.go examples/branching/echo.koto
GOWORK=off go run ./cmd/koto verify \
  -binding examples/branching/host.json -host examples/branching \
  -target examples/branching/echo_koto.go examples/branching/echo.koto
GOWORK=off go test ./examples/branching
GOWORK=off go run ./cmd/koto trace \
  -events examples/branching/trace.json examples/branching/echo.koto
```

The generated Go machine remembers the chosen branch in its program counter. Its Lean certificate checks that specializing the parsed source yields a graph with the same actions and return for either Boolean reply. The evidence record identifies the inputs and assumptions. [Generated Go](echo_koto.go) · [Certificate](echo_koto.go.proof.lean) · [Evidence record](echo_koto.go.json)

The tests compare each poll with a handwritten implementation. They cover a completed receive of each Boolean, a pending receive with nonzero progress and an invalid placeholder, and another poll after return. The allocation test measures zero heap allocations for both paths. The four-action exchange has a separate test that compares compiled instructions. [Handwritten echo](direct.go) · [Object-code comparison](../compiler/README.md#reproduce-cost-checks)

In the example trace, a pending receive carries a `true` placeholder. The next poll actually receives `false`, so the endpoint echoes and returns `false`. The buffer stays on loan through the reported result, the cancellation request, and a nonterminal completion. The target request’s terminal completion permits release. The `koto/execution/2` report records the graph position, return value, live requests, and conditional polling budget. The host supplies the values and identifies terminal completions. Specialization allows up to 4,096 distinct residual nodes. [Trace](trace.json) · [Semantics and proof scope](../../realization/branching.md)

## Portable image

The [echo graph](echo.kir) and its [Lean companion](echo.kir.proof.lean) can be checked away from the source and host. The graph branches at the committed receive and returns the exact reply. [Replay commands and format](../../realization/endpoint-ir.md)

The [second layout](echo-relocated.kir) reverses the eight nonentry addresses. An endpoint waiting for close at address 2 can resume at address 7 while its host keeps the outstanding request. [Check the change](../../realization/endpoint-ir.md#resume-in-another-layout)

The [loopback example](relocate.mjs) runs both Wasm images. The peer withholds its FIN until after the checked layout switch. The same socket then receives the FIN and the endpoint commits close, releases its buffer authority and returns the original Boolean. From the product root, with Node available:

```sh
koto target -o /tmp/old.wasm examples/branching/echo.kir
koto target -o /tmp/new.wasm examples/branching/echo-relocated.kir
koto relocate -pc 2 -o /tmp/when-true.lean examples/branching/echo.kir examples/branching/echo-relocated.kir
koto relocate -pc 6 -o /tmp/when-false.lean examples/branching/echo.kir examples/branching/echo-relocated.kir
node examples/branching/relocate.mjs /tmp/old.wasm /tmp/new.wasm 7 3
```

The [revised echo](echo-revised.kir) returns true after either vote. A client that already received true can install this revision on its open socket. A client at the false close still requires the original false return. To exercise the certified true branch on loopback, reuse the old Wasm module above.

```sh
koto target -o /tmp/revised.wasm examples/branching/echo-revised.kir
koto relocate -pc 2 -o /tmp/revised.lean examples/branching/echo.kir examples/branching/echo-revised.kir
node examples/branching/relocate.mjs /tmp/old.wasm /tmp/revised.wasm 7
```
