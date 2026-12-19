# A four-action exchange in Go

A worker sends `true`, waits for an acknowledgment, and closes its session. Since it still owns `payload`, the worker must release the buffer before returning. Koto compiles each of these four actions to a direct Go method call.

[Endpoint](exchange.koto) · [Method bindings](host.json) · [In-memory host](exchange/host.go) · [Compare with handwritten Go](#reproduce-cost-checks)

## Run

Use Go 1.27 or newer and the [pinned Lean toolchain](../../lean-toolchain). The saved evidence records Linux/amd64. On that platform, run the following commands from the repository root to verify the files and test the in-memory host. On a different target, regenerate the example first.

```sh
export GOWORK=off LAKE_ARTIFACT_CACHE=true
go run ./cmd/koto verify -timeout 30m \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
go test -race -count=1 -timeout 120s ./examples/compiler/exchange
```

After changing the endpoint, bindings or build target, run the following command from the repository root. It replaces the generated Go file, Lean certificate and JSON record. Then repeat the checks above.

```sh
GOWORK=off LAKE_ARTIFACT_CACHE=true go run ./cmd/koto compile -timeout 30m \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
```

## Follow one exchange

Each call to `Step` attempts one action. The host records `1` for send, `2` for receive, `3` for close, and `4` for release. On the fourth successful poll, the endpoint returns `true` and the host log reads `[1 2 3 4]`.

If the host reports an error, `Step` returns it along with the progress count. The next poll retries the same action. The caller remains responsible for any open session or resource the endpoint still owns when it returns. On a live socket, the host must also track when the kernel finishes using the buffer. The [framed TCP example](../framed/README.md) shows what happens when release has to wait.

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

The compiler contract describes the host, ownership, and failure assumptions behind these checks. [Compiler contract](../../compiler.md)
