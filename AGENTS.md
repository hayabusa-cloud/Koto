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

## Check a local rule

A player who finds a key before the dungeon opens keeps it for the next visit. Save this role as `dungeon.koto` in a new directory. The gate and referee both define `KotoOffer` and `KotoNext` in Go, so they need separate packages.

```text
role Gate {
  type Visit = (foundKey: Bool, mayEnter: Bool);
  type Turn = (open: Bool, keep: Bool);
  fn decide(ready: Bool, allowed: Bool): Turn = Turn(ready && allowed, ready && !allowed);
  fn enter(held: Bool, v: Visit): Turn = decide(held || v.foundKey, v.mayEnter);
  reduce enter(false, Visit(true, false));
  reduce fn holding(v: Visit): Turn = enter(true, v);
  serve(false, enter) {
    law access(held, v, t) = t.open == ((held || v.foundKey) && v.mayEnter);
    law inventory(held, v, t) = t.keep == ((held || v.foundKey) && !t.open);
  }
}
```

`serve` starts with no key. Each visit calls the pure function `enter`, sends the first result field (`open`) and retains the second (`keep`). Each law checks the actual result for every state and input.

```sh
koto check -json dungeon.koto
koto compile dungeon.koto
koto compile -target ts dungeon.koto
koto check -target dungeon_koto.ts dungeon.koto
```

The report covers eight cases. The first `reduce` returns `Turn(false, true)`. The door stays closed and the player keeps the key. `reduce fn` specializes the next visit for a player who already holds a key.

Copy `dungeon.koto` to `revised.koto` and change `decide` in the copy. Check the revision against the original laws. Give it a separate Go package so you can build both versions together.

```sh
koto check -against dungeon.koto revised.koto
mkdir -p revised
koto compile -against dungeon.koto -o revised/gate.go revised.koto
koto check -against dungeon.koto -target revised/gate.go revised.koto
```

If a law fails, replay the call Koto reports. Use the same `-against` reference when generating and checking the proof. Check a live handoff separately with `koto relocate`.

## Install the host runtime

The linker checks a round offline. When your Go server connects live players, use Koto’s native `code.hybscloud.com` stack. The `urex` runtime requires Linux 6.18 or newer with io_uring enabled. Standard Go 1.27+ works. [Atomix Go](https://github.com/hayabusa-cloud/go/releases) is optional.

For a new server module, run `go mod init example.com/mygame` first. These commands use the server’s own `go.mod` even if a parent directory contains a `go.work` file.

```sh
GOWORK=off go get code.hybscloud.com/urex
GOWORK=off go list -m code.hybscloud.com/urex code.hybscloud.com/uring
```

The server owns the event loop and its completions. It can drive a portable endpoint one action at a time or call a generated `Step` method that invokes the host’s Go methods directly. For a linked protocol, `koto link -protocol -role` can generate a Go service with a `urex` transport. See `koto help link` for the options.

To bind the gate, use the report from `koto check -json dungeon.koto`. In `host.json`, map each key in `required_bindings` to a method with the signature in `go_signatures`. Following the order in `wire_fields`, the `recv.bool` method supplies `Visit.foundKey` and then `Visit.mayEnter` from the same visit. The gate sends its decision through `send.bool` and keeps the key state locally.

For a separate Go host, pass `-binding host.json -host directory -o directory/role.go` to `koto compile`. You can also put Go imports and methods in a single `go { ... }` block after the endpoint. `koto check` parses the block. For Go output, `koto compile` and `koto check -target` use the adjacent `host.json` by default. Pass `-portable` to both commands to generate and check a Go endpoint without the host. The portable image includes the source, so keep private server code in separate Go files.

The Koto checkout pairs the same gate with a Go host. Compare `examples/framed/gate/host.json` with the report and run both tests from the repository root.

```sh
koto check -json examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -count=1 -run '^(TestGate|TestVisitSnapshot)$' -v . ./gate
```

`TestVisitSnapshot` checks eligibility in all four room states. In `TestGate`, the entrance closes while the second reply waits for a free buffer. The host retries the same reply. The player gets in and needs another key on the next visit.

## Bootstrap

A compiler installed from a published module lists its version on the `mod` line of `go version -m "$(command -v koto)"`. Use the corresponding source tag for the examples and reference manuals. [Koto repository](https://github.com/hayabusa-cloud/Koto)

Before changing Koto itself, follow the contributor reading order in the checkout’s `INDEX.md`. For compiler or calculus changes, run `GOWORK=off go test ./...` and `lake build Proof.Audit`. The standalone checks are described in `validation.md`.
