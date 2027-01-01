# Koto Guide

Techinical Perference: [code.hybscloud.com](https://code.hybscloud.com)

Start with one participant. Describe the messages it exchanges and the resources it owns. Check its endpoint, then link it with the others to test what each player sees.

- Write messages in session order and account for each owned resource. An endpoint that closes its session may still owe the caller a buffer release.
- Let the host drive I/O. When a poll would block, keep the current instruction and its resources for the next attempt.
- To check a claim of zero overhead, run the generated endpoint and its handwritten Go equivalent on the same host and polling schedule. The Koto sources include that comparison in `examples/compiler/exchange/`.

## Install Koto

Use Go 1.27 or newer. Add Go’s executable directory to `PATH` (`GOBIN`, or `$(go env GOPATH)/bin` by default). To install the published CLI in a separate Go module, start in an empty directory.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
GOWORK=off go install code.hybscloud.com/koto/cmd/koto
```

If you have the Koto sources, you can install the matching CLI from the repository root instead.

```sh
GOWORK=off go install ./cmd/koto
koto guide
```

Run `koto guide` from any project. In an empty directory, `koto guide > AGENTS.md` gives a coding agent this workflow. If the project already has a guide, ask the agent to read both.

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

Use [elan](https://lean-lang.org/install/) to install the matching Lean toolchain. Then check the referee and export its portable instruction graph. Lake can reuse the compiled proof library as you edit.

```sh
elan toolchain install leanprover/lean4:v4.35.0
export LAKE_ARTIFACT_CACHE=true
koto doctor
koto check -timeout 30m referee.koto
koto ir -timeout 30m -o referee.kir referee.koto
```

Keep `referee.kir` and its proof `referee.kir.proof.lean` together. You can check the pair against the source before generating code.

## Check a local rule

For a repeated request and reply, write a pure function of state and input. Return a record whose first field is the reply and whose second field is the next state. In the role, use `serve(initial, step)` to repeat it. Each `law` names the state, input and actual result. Use `reduce` for a concrete case or `reduce fn` to specialize a function.

Run `koto check -json dungeon.koto` to inspect the laws, reductions and host requirements. Keep an accepted source as a reference. After a change, run `koto check -against dungeon.koto revised.koto`. If a law fails, replay the reported call. Pass the same `-against dungeon.koto` to `compile` and `check -target` to carry the laws into the saved proof. Check a live handoff separately with `koto relocate`.

Run `koto compile dungeon.koto` for Go or `koto compile -target ts dungeon.koto` for TypeScript. Check the generated client and its proof with `koto check -target dungeon_koto.ts dungeon.koto`. Compilation runs the local checks itself.

## Link a round

Each player sends a direction and returns the referee’s reply. For a direction, `true` means left and `false` means right. Save this player as `left.koto`.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

The striker always shoots left. Export that player once. For the keeper, make a copy that dives right.

```sh
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

Save this lineup as `round.json` beside the programs. The referee reads the striker’s choice first and replies to the striker first. Koto infers the keeper in both `null` slots.

```json
{
  "format": "koto/link/1",
  "roles": [
    {"name": "referee", "source": "referee.kir", "peers": ["striker", null, "striker", null]},
    {"name": "striker", "source": "striker.kir"},
    {"name": "keeper", "source": "right.koto"}
  ]
}
```

Play twice with the same referee and striker. For the second kick, change only the keeper’s direction.

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

The session checks the type of the verdict. Test the scoring rule by comparing the last two entries of `messages` and the return values in `participants` with the expected results.

| Lineup | Shot | Dive | Both replies | All three returns |
| --- | --- | --- | --- | --- |
| `round.json` | Left | Right | `true` | `true` |
| `save.json` | Left | Left | `false` | `false` |

## Compile the referee and striker

Check both graphs and their proofs against the sources. Generate the Go referee and WebAssembly striker from the same graphs you just linked.

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto compile -o referee.go referee.kir
go build referee.go
koto compile -o striker.wasm striker.kir
```

Each host asks its endpoint for the next action and supplies the result. For a different client, change the output extension to `.cs`, `.hpp`, or `.ts`. A coding agent can also pipe a draft into `koto check -json -` for feedback before saving it.

## Change a running player

Can a practice striker that always returns `true` take over mid-kick? If the keeper has received its verdict and the striker is still waiting, the striker’s reply is already queued. A reported goal lets the host switch before the striker reads it. A save or an undisclosed verdict keeps the original striker in play. Run all three cases from the Koto source tree with `node examples/penalty-kick/queued-verdict.mjs`.

## Install the host runtime

The linker checks a round offline. When your Go server connects live players, use Koto’s native `code.hybscloud.com` stack. The `urex` runtime requires Linux 6.18 or newer with io_uring enabled. Standard Go 1.27+ works. [Atomix Go](https://github.com/hayabusa-cloud/go/releases) is optional.

For a new server module, run `go mod init example.com/mygame` first. Add the runtime to your module and inspect the selected versions.

```sh
go get code.hybscloud.com/urex
go list -m code.hybscloud.com/urex code.hybscloud.com/uring
```

The server owns the event loop and its completions. By default, `koto compile` generates a portable endpoint whose host inspects each action. To bind Go methods directly, supply `-binding host.json -host directory -o directory/role.go`. A trailing Go block selects the source directory and its `host.json` automatically for Go output. For a linked protocol, `koto link -protocol -role` can generate a Go service with a `urex` transport. See `koto help link` for the options.

Before writing a Go host, run `koto check -json referee.koto`. For each key in `required_bindings`, choose a method name and implement the type in `go_signatures`. For example, the referee reads both players’ choices through one `recv.bool` method returning `(bool, uint64, error)`.

You can put Go imports and host methods in a single `go { ... }` block after the endpoint. Keep the game rule in Koto and use the methods to supply observations or perform actions. `koto check` parses the block. For Go output, `koto compile` and `koto check -target` use the adjacent `host.json` by default. Pass `-portable` to both commands to generate and check a Go endpoint without the host. The portable image includes the source, so keep private server code in separate Go files.

To follow a decision through a real host, open `examples/framed/gate/gate.koto` in the Koto sources. A player spends a key to enter a dungeon. The Go block checks eligibility once per visit. When a send blocks, the host retries the same reply. Run these checks from the repository root.

```sh
koto check -json examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -count=1 -run '^TestGate$' -v .
```

The two reachable entries represent a player with and without a key. The test closes the entrance while the second reply waits. The player still gets in, then needs another key on the next visit.

## Bootstrap

A compiler installed from a published module lists its version on the `mod` line of `go version -m "$(command -v koto)"`. Use the corresponding source tag for the examples and reference manuals. [Koto repository](https://github.com/hayabusa-cloud/Koto)

Before changing Koto itself, follow the contributor reading order in the checkout’s `INDEX.md`. For compiler or calculus changes, run `GOWORK=off go test ./...` and `lake build Proof.Audit`. The standalone checks are described in `validation.md`.
