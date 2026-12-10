# Koto Guide

Techinical Perference: [code.hybscloud.com](https://code.hybscloud.com)

Check one participant at a time using the messages it can exchange and the resources it owns. Link the checked endpoints to see how the participants play a round together.

- Write messages in session order and account for each owned resource. An endpoint that closes its session may still owe the caller a buffer release. [Checked exchange](examples/compiler/exchange.koto)
- Let the host drive I/O. When a poll would block, keep the current instruction and its resources for the next attempt. [Host-driven execution](realization/endpoint-ir.md)
- To check a claim of zero overhead, run the generated endpoint and its handwritten Go equivalent on the same host and polling schedule. [Reproduce the cost comparison](examples/compiler/README.md#reproduce-cost-checks)

## Install Koto

Use Go 1.27 or newer. Add the directory where `go install` puts executables to your `PATH` (`GOBIN`, or `$(go env GOPATH)/bin` by default). For a published module, use `go install code.hybscloud.com/koto/cmd/koto@latest`. To install from a source distribution, run these commands at its root. [Installation](README.md#installation)

```sh
GOWORK=off go install ./cmd/koto
koto guide
```

Once installed, run `koto guide` from any project. In a new project, `koto guide > AGENTS.md` gives its coding agents this workflow. An existing project guide can point to the command. Documentation links refer to the matching Koto distribution.

## Check a first protocol

In an empty directory, save this endpoint as `referee.koto`. The referee receives the striker’s shot and the keeper’s dive. It awards a goal when they choose different sides and sends the decision to both players.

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

Use elan to install the matching Lean toolchain. From the same directory, check the referee and save its portable instruction graph. The first check also builds the proofs it needs. [Install elan](https://lean-lang.org/install/) · [Toolchain pin](lean-toolchain)

```sh
elan toolchain install leanprover/lean4:v4.35.0
koto doctor
koto check -timeout 30m referee.koto
koto ir -timeout 30m -o referee.kir referee.koto
```

The export writes `referee.kir` and its proof `referee.kir.proof.lean`. Use `koto ir -check -o referee.kir referee.koto` to check the saved pair against the source before reusing it.

## Link a round

Each player sends a direction and returns the referee’s reply. Save the player below as `left.koto`. For `right.koto`, copy it and change `send true;` to `send false;`.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

Save the round as `round.json` beside the three programs. It links the referee’s saved graph with the two player sources. The referee reads the striker’s choice first and replies to the striker first. Each `null` leaves a peer for Koto to infer.

```json
{
  "format": "koto/link/1",
  "roles": [
    {"name": "referee", "source": "referee.kir", "peers": ["striker", null, "striker", null]},
    {"name": "striker", "source": "left.koto"},
    {"name": "keeper", "source": "right.koto"}
  ]
}
```

```sh
koto link -timeout 30m round.json
```

The `messages` array records a left shot (`true`), a right dive (`false`), and two goal replies (`true`). All three roles in `participants` return `true`. For a save, change only the keeper’s `source` to `left.koto` and run `koto link round.json` again. The players now choose the same side, and all three roles return `false`. [Scoring test for all four choices](examples/penalty-kick/round_test.go)

## Compile the referee and striker

Build the referee as a Go package and the striker as a WebAssembly module. Each host asks its endpoint for the next action and supplies the result.

```sh
koto target -timeout 30m -o referee.go referee.kir
go build referee.go
koto target -o striker.wasm left.koto
```

Choose `.cs` or `.hpp` for a game client, or `.ts` for a browser’s JavaScript build. A coding agent can also pipe source into `koto target -o striker.ts -` or save a graph and proof with `koto ir -o player.kir -`. [Client targets and host calls](examples/penalty-kick/README.md#compile-the-striker-for-a-client)

For a live update, build the client from the same `.kir` image you give the linker. In the penalty kick, the keeper’s progress can establish that a goal is already waiting for the striker. The host can then switch the striker before it reads the reply. [Run the WebAssembly round](examples/penalty-kick/README.md#switch-with-a-queued-verdict)

## Install the host runtime

The linker checks a round offline. When your Go server connects live players, use Koto’s native `code.hybscloud.com` stack. For `urex`, use native Linux 6.18 or newer with io_uring enabled. Choose an Atomix Go release that meets your server module’s Go version and set `GOROOT` to its extracted `go` directory. Select that compiler in the server’s shell. [Compiler releases](https://github.com/hayabusa-cloud/go/releases)

```sh
export PATH="$GOROOT/bin:$PATH" GOTOOLCHAIN=local
```

For a new server module, run `go mod init example.com/mygame` first. Add the runtime to your module and inspect the selected versions.

```sh
go get code.hybscloud.com/urex
go list -m code.hybscloud.com/urex code.hybscloud.com/uring
```

The server owns the event loop and its completions. The framed sender uses `koto compile` to bind an endpoint to concrete Go methods that call `urex`. [Framed send](examples/framed/README.md) · [Runtime packages](rules/runtime/packages.md)

## Bootstrap

Before changing Koto itself, follow the [contributor reading order and editing guidance](INDEX.md#contributing-to-koto). For compiler or calculus changes, run `GOWORK=off go test ./...` and `lake build Proof.Audit`. [Standalone validation](validation.md)
