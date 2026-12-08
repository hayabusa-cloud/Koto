# Koto

[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)

Koto is a standalone systems language and verification toolset above `urex`, targeting direct Go execution on [code.hybscloud.com](https://code.hybscloud.com/). It provides mathematical specifications, Lean proofs for named fragments, and tools for checking and realizing systems contracts.

The [architecture](architecture.md) relates component contracts, concrete realizations, and live transitions between realizations. The goal is to preserve behavior, resource obligations, conditional timing and execution cost as systems compose and change.

The compiler checks finite sequencing (`F_seq`) and [received-value branching](realization/branching.md) (`F_branch`), then emits direct Go state machines. Lean certificates check source typing, specialization, execution correspondence and returned values. Trace checking accounts for pending requests, resource loans and optional polling budgets. The [linker](realization/linking.md) infers peer identities forced by local sessions and checks their shared delivery history in Lean. The [multiplayer lobby](examples/lobby/README.md) runs those endpoints with direct Go calls and live worker handoff. General concurrent composition, host refinement and live-transition checking remain [design targets](realization/contract.md#current-coverage).

An endpoint can travel as a self-contained `.kir` graph. Koto compiles, links and traces the supplied layout. Lean can verify the source witness and graph independently using the saved companion. [Portable IR and replay](realization/endpoint-ir.md)

An active endpoint can resume in a revised program after a receive has ruled out the branch that changed. Koto derives a new address and proves that every remaining operation, return and resource obligation agrees. The host keeps its pending I/O. [Live endpoint replacement](realization/endpoint-ir.md#resume-in-another-layout)

For fixed request traces, Koto derives which other lanes must make progress before a shared buffer can be released. An enforced receipt can certify several lanes with one read. If the receipt’s prerequisites change, Koto characterizes when the old checker remains exact and identifies the earliest false authorization in the causal order. [Release order and handoff](realization/retirement.md) · [Causal checks and reuse](realization/causality.md)

The [tooling guide](tooling.md) covers standalone binaries, source formatting, toolchain diagnosis, and JSON results for automation.

Use `koto target` to project a checked image into Go, C++17, C#, TypeScript or WebAssembly for a host-owned event loop. The pinned Lean companion can reproduce any of the five artifacts. [Target interface](realization/endpoint-ir.md#project-to-a-host-driven-target)

The same command compiles a terminating polymorphic utility to calls
on its input. The host supplies one callback for each distinct role
the source actually calls. [Native utility example](examples/pure.md#native-calls)

`koto link -fifo` derives the smallest uniform queue size that lets a finite
room finish. `koto link -placements` derives every minimal allocation when
the queues can have different sizes. The eight-desk ballot room needs twelve
slots to start and can shrink to eight while the deciding votes are still
in flight. [Buffered delivery](realization/linking.md#buffered-delivery)
· [Ballot ring](examples/lobby/README.md#moving-a-queue-slot)

## Installation

Use Go 1.27+ to [build Koto's tools](tooling.md#build) from this checkout. Checking, compilation, verification, and trace checking also require `elan` and the installed Lean version in [lean-toolchain](lean-toolchain). Koto's Go tools use only the standard library and bundled proof sources.

Set `version` to a published release tag to install both commands.

```sh
go install "code.hybscloud.com/koto/cmd/koto@$version" "code.hybscloud.com/koto/cmd/koto-validate@$version"
koto doctor -json
```

Get the full source archive for the same tag to run `koto-validate -root /path/to/Koto` or the multiplayer demo. Go distributes the compiler module separately from the nested example modules. [Run the lobby](examples/lobby/README.md#run) · [Test a framed send on urex](examples/framed/README.md)

For application I/O, choose runtime packages from the [code.hybscloud.com catalog](https://code.hybscloud.com/). Install them in your application's Go module. For example, from a new application directory, add the [iox nonblocking I/O primitives](https://github.com/hayabusa-cloud/iox):

```bash
go mod init example.com/world
go get code.hybscloud.com/iox
```

Existing modules need only the `go get` command. Add the other packages required by your selected host, following each package's README for platform and compiler prerequisites.

The multiplayer lobby binds compiled roles to bounded `sess` queues. Its host uses `kont` and `takt` to suspend typed operations and `cove` and `tempo` to admit them against the current session and ballot ownership. [Run the session transport](examples/lobby/README.md#bounded-session-transport)

Install host dependencies before [compiling for that host](compiler.md#concrete-host-contract); Koto does not download them. The included compiler example uses an in-memory host and needs no runtime packages. Generated programs call their host directly and have no Koto runtime dependency.

## Check a Program

The included [source example](examples/compiler/exchange.koto) starts with one buffer authority, sends a Boolean, receives Unit, closes the session, and releases that authority:

```text
resource buffer payload;
session !Bool.?Unit.end;
send true;
recv Unit;
close;
release payload;
return true;
```

From the repository root, with Go 1.27+ and the pinned Lean 4.35.0 installed:

```bash
GOWORK=off go run ./cmd/koto check examples/compiler/exchange.koto
```

Expected summary:

```text
checked examples/compiler/exchange.koto: 4 actions; 0 residual resources; session present: false
```

This describes the program's specified final state. The check validates source typing and residual obligations with Lean. To execute the program, bind it to a Go host.

## Compile a Program

The [compiler example](examples/compiler/README.md) supplies a concrete host and its binding. Compile and run it from the repository root:

```bash
GOWORK=off go run ./cmd/koto compile \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -race -run '^ExampleExchange$' -v -timeout 120s ./examples/compiler/exchange
```

Compilation writes Go, a Lean certificate, and an evidence record. The example returns `true` after the host records `[1 2 3 4]`; its host models the actions in memory. Generated programs have no Koto runtime dependency.

Recheck saved artifacts against the current source and host without rewriting them:

```bash
GOWORK=off go run ./cmd/koto verify \
  -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
```

Run `GOWORK=off go run ./cmd/koto --help` for commands. The [compiler guide](compiler.md) covers syntax, command outputs, host bindings, [error recovery](compiler.md#diagnostics), and certificate assumptions. Compilation checks the actual host package and a fresh Lean project before writing output; it never installs toolchains or downloads host dependencies.

## Check an Execution Trace

The [branching example](examples/branching/README.md) shows how to bind a
received value. The [multiplayer referee](examples/lobby/referee/role.koto)
uses `let ready = left && right;` to send and return the same decision.
Both fragments support execution-trace checking.

Check reported host events and source action attempts against the source and its resource loans:

```bash
GOWORK=off go run ./cmd/koto trace \
  -events examples/execution/release.json examples/execution/release.koto
```

The [example](examples/execution/README.md) checks cancellation, nonterminal completion, safe buffer release, and a [polling budget](realization/progress.md). The JSON report distinguishes source completion from outstanding requests. See the [trace guide](realization/execution.md) for the input format, diagnostics, and required capture assumptions.

## Read the Specification

- [Overview](KOTO.md): the kernel judgment and semantic planes.
- [Architecture](architecture.md): systems contracts, realizations, live transitions, and product responsibilities.
- [Realization interface](realization/contract.md): composition and evolution obligations, evidence, and current coverage.
- [Kernel](kernel.md): calculus contract and companion rules.
- [Notation](notation.md): symbols, sorts, and judgment forms.
- [Formal properties](metatheory/properties.md): theorem statements, assumptions, and proof obligations.
- [Using Koto](intake.md): modeling and correspondence.
- [Repository index](INDEX.md): complete navigation.

## Status

The compiler implements `F_seq` and `F_branch`. The [proof library](Proof.lean) covers source admission, finite received-value decisions, composition, framing, residual preservation, source/target correspondence, coupled loans and conditional polling bounds. [Correspondence](correspondence.md) gives the exact theorem and assumption boundaries.

The request ledger checks admission, cancellation and terminal completion. Its coupling to endpoint execution requires every borrower's terminal event before a source release. For one correlated urex request, Koto also checks when its completed context can return to the backend pool or reserved slot. The host supplies the physical identity and complete record of borrowers. [Request lifetime](realization/lifetime.md) · [Coupled execution](realization/execution.md) · [Control references](refs/lifetimes.md#when-storage-can-return)

[Conditional progress proofs](realization/progress.md) bound a run of maximum path length `n` by `n × (b + 1)` polls when each action allows at most `b` noncommitting attempts. The trace checker verifies optional budgets and exact remaining bounds with Lean. Generated Go contains no budget bookkeeping.

Run standalone acceptance from a clean temporary copy:

```bash
GOWORK=off go run ./cmd/koto-validate
```

This checks formatting, documentation links, vet, race tests, fresh Lean builds and axiom audits, saved example artifacts, and execution traces. It requires the installed pinned Lean toolchain and never downloads dependencies. See [validation](validation.md), [proof acceptance](rules/workflow/proofs.md), and the [checked example](examples/checked-sequence.md).

The unrestricted polymorphic recursive core has checked progress, preservation and exact logical call costs under type erasure. The protocol library covers selected arithmetic, byte and classification operations. Whole-calculus soundness, complete host and protocol refinement, physical timing and general physical cost bounds remain open. [Proof correspondence](correspondence.md) · [Reproduce the Go cost checks](examples/compiler/README.md#reproduce-cost-checks)

## License

[MIT](LICENSE).
