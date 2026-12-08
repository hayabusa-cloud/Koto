# Finite Protocol Compiler Example

[exchange.koto](exchange.koto) sends a Boolean, receives Unit, closes the
logical session, releases one buffer authority, and returns `true`.
[host.json](host.json) binds those actions to the concrete
[Host](exchange/host.go). The host is an executable in-memory model; it does
not perform network I/O or physical resource reclamation.

## Run

From the repository root, with Go 1.27+ and the pinned Lean installed:

```bash
GOWORK=off go run ./cmd/koto compile \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go run ./cmd/koto verify \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -race -count=1 -timeout 120s ./examples/compiler/exchange
```

The generated [Go file](exchange/exchange_koto.go),
[Lean certificate](exchange/exchange_koto.go.proof.lean), and
[evidence record](exchange/exchange_koto.go.json) are included for inspection.
The [runtime tests](exchange/exchange_test.go) execute the generated program,
compare all action boundaries with the [direct baseline](exchange/direct.go),
and check allocation and terminal behavior.

Each non-nil observation preserves progress/error identity and leaves the
logical action pending. Successful polls produce trace `[1 2 3 4]`, with the
result exposed only after the fourth action. Completion preserves any residual
resource and session obligations. Neither a return nor this model's trace is
physical retirement evidence.

## Reproduce Cost Checks

The generated machine and the handwritten baseline use the same concrete host,
four-action plan, polling schedule, program-counter representation and output
convention.

```bash
GOWORK=off go test -run '^(TestDirectCodeLayout|TestNoAllocation)$' -v -timeout 120s ./examples/compiler/exchange
GOWORK=off go build -gcflags=-m=2 ./examples/compiler/exchange
GOWORK=off go test -run '^$' -bench=. -benchmem -benchtime=100ms \
  -count=10 -cpu=1 -timeout 120s ./examples/compiler/exchange
GOWORK=off KOTO_COST=1 GOMAXPROCS=1 go test -run '^TestCostSample$' \
  -count=1 -v -timeout 120s ./examples/compiler/exchange
```

The object-code test compares the complete `Step` instructions and relocations
from your Go compiler, excluding debug metadata. It fails on different code,
different relocations or an allocation call. `TestNoAllocation` compares the
state sizes and checks allocations over a complete execution.
[Object-code test](exchange/code_test.go) · [Allocation test](exchange/exchange_test.go)

Each benchmark operation executes all four actions. The optional
`TestCostSample` warms up both implementations, alternates their measurement
order and reports the 99.9th percentile for each. The samples include timestamp
overhead and measure closed-loop execution on the in-memory host.

See the [compiler contract](../../compiler.md) for host, ownership, failure,
and certificate assumptions.
