# A four-action exchange in Go

A worker sends `true`, waits for an acknowledgment and closes its session. Three actions have succeeded, but the worker still owns `payload`. Releasing the buffer is the fourth action. Koto compiles each action to a direct call to a Go method.

[Endpoint](exchange.koto) · [Method bindings](host.json) · [In-memory host](exchange/host.go)

## Run

From the repository root, use Go 1.27 or newer and the pinned Lean toolchain to regenerate the Go file, Lean certificate and JSON record. Then verify the generated code and run the tests.

```bash
GOWORK=off go run ./cmd/koto compile \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go run ./cmd/koto verify \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -race -count=1 -timeout 120s ./examples/compiler/exchange
```

The tests give the generated and handwritten endpoints the same sequence of polls and compare their results and host state after each one. [Generated Go](exchange/exchange_koto.go) · [Lean certificate](exchange/exchange_koto.go.proof.lean) · [Evidence record](exchange/exchange_koto.go.json) · [Runtime tests](exchange/exchange_test.go) · [Handwritten Go](exchange/direct.go)

Each call to `Step` attempts one action. The host records `1` for send, `2` for receive, `3` for close and `4` for release. After four successful polls the log is `[1 2 3 4]` and the fourth call returns `true`.

If the host reports an error, `Step` returns the error and the progress count. Polling again retries the same action. Any session or resource obligations still present at return remain with the caller. On a live socket, the host must also know when the kernel has finished using the buffer. The [framed TCP example](../framed/README.md) follows a release that has to wait.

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
