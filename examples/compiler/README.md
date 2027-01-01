# A four-action exchange in Go

A worker sends `true`, waits for an acknowledgment, and closes its session. It still owns the buffer `payload`. Releasing that buffer is the fourth and final action. Koto compiles each action to a direct Go method call.

[Endpoint](exchange.koto) · [Method bindings](host.json) · [In-memory host](exchange/host.go) · [Compare with handwritten Go](#reproduce-cost-checks)

## Run

Use Go 1.27 or newer and the [pinned Lean toolchain](../../lean-toolchain). The checked-in files were generated for Linux/amd64. On that platform, run the commands below from the repository root. On another platform, [regenerate the files](#regenerate) first.

```sh
export GOWORK=off LAKE_ARTIFACT_CACHE=true
go run ./cmd/koto check -timeout 30m \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
go test -race -count=1 -timeout 120s ./examples/compiler/exchange
```

### Regenerate

After changing the endpoint, bindings or build target, run the following command from the repository root. It replaces the generated Go file, Lean certificate and JSON record. Then repeat the checks above.

```sh
GOWORK=off LAKE_ARTIFACT_CACHE=true go run ./cmd/koto compile -timeout 30m \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
```

## Follow one exchange

Each call to `Step` attempts one action. Follow the [bindings](host.json) from the [source](exchange.koto) to the [generated method](exchange/exchange_koto.go). The host log `[1 2 3 4]` records four successful calls in order.

| Log entry | Koto instruction | Go call |
| ---: | --- | --- |
| 1 | `send true` | `host.SendBool(true)` |
| 2 | `recv Unit` | `host.ReceiveUnit()` |
| 3 | `close` | `host.CloseSession()` |
| 4 | `release payload` | `host.ReleasePayload()` |

After entry 3, the session is closed and the worker still owns `payload`. The fourth successful poll releases the buffer and returns `true` with `done` set.

If the host reports an error, `Step` returns the error and the progress count without advancing. If the caller retries, the next poll attempts the same action. If it stops, the caller remains responsible for any open session or resource the endpoint still owns.

On a live socket, the host must also track when the kernel finishes using the buffer. The [framed TCP example](../framed/README.md) shows how a worker can retry the release without repeating the send.

The tests give the generated and handwritten endpoints the same sequence of polls and compare their results and host state after each one. [Generated Go](exchange/exchange_koto.go) · [Lean certificate](exchange/exchange_koto.go.proof.lean) · [Evidence record](exchange/exchange_koto.go.json) · [Runtime tests](exchange/exchange_test.go) · [Handwritten Go](exchange/direct.go)

## Reproduce cost checks

The generated and handwritten machines use the same four actions, concrete host, polling schedule, program-counter representation, and return convention. The Benchmarks workflow checks their compiled instructions and allocations, then times ten samples of each implementation. Each run publishes the samples in its summary and in the downloadable `exchange-benchmarks` artifact. [Benchmark runs](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)

```bash
GOWORK=off go test -run '^(TestDirectCodeLayout|TestNoAllocation)$' -v -timeout 120s ./examples/compiler/exchange
GOWORK=off go build -gcflags=-m=2 ./examples/compiler/exchange
GOWORK=off go test -run '^$' -bench '^Benchmark(Generated|Direct)$' -benchmem -benchtime=250ms \
  -count=10 -cpu=1 -timeout 120s ./examples/compiler/exchange
GOWORK=off KOTO_COST=1 GOMAXPROCS=1 go test -run '^TestCostSample$' \
  -count=1 -v -timeout 120s ./examples/compiler/exchange
```

The object-code test compares the complete instructions and relocations your compiler emits for `Step`. It excludes debug metadata and rejects allocation calls. `TestNoAllocation` compares the state sizes and checks allocations for one complete generated exchange. [Object-code test](exchange/code_test.go) · [Allocation test](exchange/exchange_test.go)

Each benchmark operation executes all four actions. The optional `TestCostSample` warms up both implementations, alternates their measurement order, and reports the 99.9th percentile for each. Its samples include timestamp overhead and measure closed-loop execution on the in-memory host.

The [compiler contract](../../compiler.md#concrete-host-contract) states the assumptions about the host, ownership and failure. To follow a release that spans several polls on a live connection, try the [framed sender](../framed/README.md#what-to-retry).
