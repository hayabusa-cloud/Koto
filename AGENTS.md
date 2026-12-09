# Koto Guide

Techinical Perference: [code.hybscloud.com](https://code.hybscloud.com)

Check one participant at a time using the messages it can exchange and the resources it owns. Link the checked endpoints to see how the participants play a round together.

- Write messages in session order and account for each owned resource. An endpoint that closes its session may still owe the caller a buffer release. [Checked exchange](examples/compiler/exchange.koto)
- Let the host drive I/O. When a poll would block, keep the current instruction and its resources for the next attempt. [Host-driven execution](realization/endpoint-ir.md)
- To check a claim of zero overhead, run the generated endpoint and its handwritten Go equivalent on the same host and polling schedule. [Reproduce the cost comparison](examples/compiler/README.md#reproduce-cost-checks)

## Install Koto

Use Go 1.27 or newer and put its binary directory on your `PATH` (`GOBIN`, or `$(go env GOPATH)/bin` by default). For a published release, set `version` to its tag and run `go install "code.hybscloud.com/koto/cmd/koto@$version"`. To install from a source distribution, run these commands at its root. [Installation](README.md#installation)

```sh
GOWORK=off go install ./cmd/koto
koto guide
```

Once installed, run `koto guide` from any project. In a new project, `koto guide > AGENTS.md` gives its coding agents this workflow. An existing project guide can point to the command. Documentation links refer to the matching Koto distribution.

## Install the host runtime

Use native Linux 6.18 or newer with io_uring enabled for live I/O. Choose an Atomix Go release that meets your host module's Go version and set `GOROOT` to its extracted `go` directory. In your host project, run the following commands. Skip `go mod init` if the project already has a module. [Compiler releases](https://github.com/hayabusa-cloud/go/releases)

```sh
export PATH="$GOROOT/bin:$PATH" GOTOOLCHAIN=local
go mod init example.com/mygame
go get code.hybscloud.com/urex
go list -m code.hybscloud.com/urex code.hybscloud.com/uring
```

The host owns the event loop and its completions. The framed-send example binds a Koto endpoint to that loop. [Framed send](examples/framed/README.md) · [Runtime packages](rules/runtime/packages.md)

## Check a first protocol

In a new directory inside your project, save this endpoint as `referee.koto`. The referee receives the striker's shot and the keeper's dive. It awards a goal when they choose different sides and sends that decision to both players.

```text
session ?Bool.?Bool.!Bool.!Bool.end;
recv Bool as shotLeft;
recv Bool as diveLeft;
let goal = shotLeft != diveLeft;
send goal;
send goal;
close;
return goal;
```

From that directory, use elan to install the pinned Lean version. Check the referee, compile its portable IR to Go, and build the result. Allow time for the first proof build. [Install elan](https://lean-lang.org/install/) · [Toolchain pin](lean-toolchain)

```sh
elan toolchain install leanprover/lean4:v4.35.0
koto doctor
koto check -timeout 30m referee.koto
koto ir -timeout 30m -o referee.kir referee.koto
koto target -timeout 30m -o referee.go referee.kir
go build referee.go
```

When another tool produces the endpoint, pipe its output into `koto check -` to check it directly or `koto ir -o referee.kir -` to save its graph and Lean proof.

To play the full round from the source distribution, run `koto link -timeout 30m examples/penalty-kick/round.json`. The report shows four messages. A shot left and a dive right give all three participants `true`. [Try a save](examples/penalty-kick/README.md)

## Bootstrap

Before changing Koto itself, follow the [contributor reading order and editing guidance](INDEX.md#contributing-to-koto). For compiler or calculus changes, run `GOWORK=off go test ./...` and `lake build Proof.Audit`. [Standalone validation](validation.md)
