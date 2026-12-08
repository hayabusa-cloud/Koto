# A Received-Value Protocol

[echo.koto](echo.koto) receives a Boolean, sends that value, closes its local
session, releases its payload authority, and returns the received value.
The [host](host.go) is a deterministic action-contract example. It supplies no
network, kernel-completion or physical buffer-lifetime claim.

From the repository root, with the pinned Lean toolchain installed:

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

The [generated machine](echo_koto.go) retains the selected path in its program
counter. Its [certificate](echo_koto.go.proof.lean) checks the parsed source's
specialization, both receive branches, the recovered control graph, surface-run
correspondence and exact returned values.
The [evidence record](echo_koto.go.json) identifies its inputs and premises.

The tests compare every poll with [an independent direct implementation](direct.go),
including both Boolean values, a noncommitting receive with nonzero progress
and an invalid placeholder value, and repeated polling after return. They also
check zero allocations for the exercised generated and direct paths. This does
not establish identical machine code or general performance equivalence.

See [finite branching](../../realization/branching.md) for the semantics,
4096-node specialization budget, trust boundary and remaining proof scope.
The [trace](trace.json) first reports a pending receive with a true placeholder,
then successfully receives false. The source echoes and returns false. A
result, cancellation request and nonterminal completion retain the buffer
loan; only the target's terminal completion permits release. The report uses
`koto/execution/2` and distinguishes the graph position, returned value, live
requests and conditional polling budget. Captured values and completion
terminality remain host evidence obligations.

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
