# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Benchmarks](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go coverage reports](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![CLI reference](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**English** | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Koto is an intermediate representation language for multiplayer protocols. Each program, called an *endpoint*, describes what one participant sends, receives, and owns. Koto checks each endpoint independently. Linking the endpoints shows who receives each message and what each participant returns.

A `.kir` file pairs the endpoint’s `.koto` source with a portable instruction graph. Koto uses this graph to generate server or client code. On the server, the compiler lowers the graph to a Go state machine that calls host methods backed by the [code.hybscloud.com](https://code.hybscloud.com/) I/O runtime.

[Installation](#installation) · [First round](#a-two-player-penalty-kick) · [Coding agent](#work-with-a-coding-agent) · [Code generation](#generate-server-and-client-code) · [Multiplayer examples](#multiplayer-examples) · [Go I/O](#connect-an-endpoint-to-its-host) · [Specification](#read-the-specification)

## Installation

Use Go 1.27 or newer and [elan](https://lean-lang.org/install/). Put Go’s executable directory on `PATH` (`GOBIN`, or `$(go env GOPATH)/bin` by default). Choose one installation method.

### CLI only

With the CLI, you can play the [first round](#a-two-player-penalty-kick) and generate server and client code. Start in an empty directory to give the CLI its own Go module.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

The guide gives the `elan` command for the installed compiler. Run it, then use `koto doctor` to check your setup.

### From source

The [multiplayer examples](#multiplayer-examples) and [Go I/O examples](#connect-an-endpoint-to-its-host) use files from the repository. From the repository root, install the matching Lean toolchain, CLI, and validator.

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

To check the installation, run the included [penalty kick](examples/penalty-kick/round.json). The striker shoots left, the keeper dives right, and both receive `true` for a goal.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

## A two-player penalty kick

The referee awards a goal (`true`) when the striker and keeper choose different sides. If they choose the same side, the keeper saves the shot (`false`).

### Check one role

Start in an empty directory. Save the [referee’s program](examples/penalty-kick/referee.koto) as `referee.koto`. It compares the directions once and sends the same `goal` to both players.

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

Read the first line from the referee’s point of view. Each `?Bool` receives a Boolean, each `!Bool` sends one, and `end` allows the session to close.

You can check the referee before writing either player. The final `-` reads the draft from standard input. Use `-json` for a [machine-readable report](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json - < referee.koto
```

The report gives `Bool` for `result_type` and `false` for `residual.HasSession`. The referee returns a verdict with its session closed. The server will supply the three operations listed under `required_bindings` (`recv.bool`, `send.bool`, and `close`).

If you check several drafts, `export LAKE_ARTIFACT_CACHE=true` lets Lake reuse the compiled proof library between runs. Lean checks the certificate for each draft.

### Play a goal and a save

Both players send a direction and wait for a verdict. Save this player as `left.koto`. A direction of `true` means left and `false` means right.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

Export the referee and striker as `.kir` graphs. Keep each graph with its proof, such as `referee.kir` and `referee.kir.proof.lean`. For the keeper, copy the player’s source and change the direction.

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

Save this lineup as `round.json`. It links the referee and striker graphs with the keeper’s source.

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

The referee receives from the striker first and replies to the striker first. Each player sends and receives once, so Koto fills both `null` slots with the keeper. [How peer inference works](realization/linking.md#which-peers-follow-from-the-declarations) · [Try an ambiguous lineup](examples/penalty-kick/README.md)

The second lineup changes only the direction of the keeper’s dive.

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

Look at `value.Bool` in the last two entries of `messages` to see each player’s verdict. Compare those two replies with `value.Bool` for all three roles in `participants`.

| Lineup | Shot | Dive | Both replies | All three returns |
| --- | --- | --- | --- | --- |
| `round.json` | Left | Right | `true` | `true` |
| `save.json` | Left | Left | `false` | `false` |

The scoring rule appears only in the referee’s program. Both players return the verdict they receive. The [scoring test](examples/penalty-kick/round_test.go) covers all four combinations of shot and dive.

### Work with a coding agent

A coding agent can work on the referee alone and use the two lineups to check the result. Give the agent the [guide](AGENTS.md) from `koto guide` alongside the project’s instructions. In an empty directory, you can save it directly.

```sh
koto guide > AGENTS.md
```

> Check `referee.koto` without changing either player. For a shot to the left, verify a save when the keeper dives left and a goal when the keeper dives right. Report both replies and all three return values for each case. Then generate Go code for the referee and browser code for the striker.

The session requires two Boolean replies. The rule `let goal = true;` satisfies that requirement and passes `koto check`, but fails the save case. Both lineups read `referee.kir`, so the agent must export the graph again after each edit.

```sh
koto check referee.koto
koto ir -o referee.kir referee.koto
koto link round.json
koto link save.json
```

## Generate server and client code

Run these commands in the directory containing `round.json`. `koto ir -check` confirms that each graph and its proof still match the source. `koto target` then generates the referee for the Go server and the striker for the browser.

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
```

| Target | Using the generated code |
| --- | --- |
| Go server | `go build referee.go` checks that the generated `endpoint` package compiles. |
| Browser | Load `striker.wasm` directly or import the JavaScript compiled from `striker.ts`. Send the shot, pass the referee’s reply to the striker, and display the verdict it returns. |
| [Native client](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | Choose an output file ending in `.cs` for C# or `.hpp` for a C++17 header. |

Each target provides the same [two functions](realization/endpoint-ir.md#project-to-a-host-driven-target). The host calls `KotoOffer` to find the next operation, attempts the I/O, and passes the outcome to `KotoNext`. If the operation would block, `committed = 0` keeps the current instruction for the next attempt.

For direct calls to Go methods, pass a binding and a host to `koto compile`. In the [framed sender](#from-a-message-to-a-go-method), the generated `Step` method calls the host to send a frame through `code.hybscloud.com/urex`, close the output, and release the buffer. [Install the host runtime](AGENTS.md#install-the-host-runtime) · [Go I/O packages](https://code.hybscloud.com/)

## Multiplayer examples

Run these examples from the root of a Koto checkout with the [CLI built from the same source](#from-source). [Tooling guide](tooling.md) · [Example index](examples/INDEX.md)

### Play a series of kicks

In a series, the [keeper](examples/penalty-kick/series/keeper.koto) starts on the right and changes sides after a goal. The [striker](examples/penalty-kick/series/striker.koto) changes sides after a save.

```text
role Keeper {
  session !Bool.?Bool.repeat;
  start Dive(false);
  state Dive(left: Bool) {
    send left;
    recv Bool as goal;
    become Dive(select(goal, !left, left));
  }
}
```

`repeat` specifies the message sequence for each turn. `become` carries the keeper’s next direction into the following turn. These commands check the formatting and the keeper’s program, then link all three roles.

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

The keeper’s graph has four instructions (`graph_nodes`). For each side, one instruction sends the direction and the other receives the verdict. The `period` in the link report consists of a goal, a save, another goal, and another save. All three roles return to their starting instructions, so [the schedule can repeat](realization/roles.md#carry-a-decision-into-the-next-turn).

After four kicks the keeper faces right again, but two goals have been scored. A [replacement that tracks goals modulo four](realization/roles.md#move-to-the-state-reached-by-this-match) needs to distinguish that moment from kickoff. For this pair of programs, `koto relocate -history` derives a table the host can follow from kickoff using one extra bit alongside the instruction address.

In [Beacon](examples/beacon/README.md), the referee sends `Award` to the first eligible claimant and remembers the winner until the round expires. If the winner tries again, the reply is `Receipt`. The other player gets `Refused`.

### Change a player during a round

The [practice version of the striker](examples/penalty-kick/practice.koto) sends the same shot and receives the same verdict as the original. It always returns `true`, even after a save. `koto relocate` checks each instruction to find where a switch would preserve the remaining actions and return value.

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

```text
[null,null,2,3,null,null]
```

Use the old instruction address as an index, starting at zero. At address 1 the striker is waiting. Either verdict could arrive, so the entry is `null`. After a goal, entry 2 lets the practice version resume at address 2, close, and return `true`. After a save, entry 4 is `null` because the striker owes its caller `false`. [Play through the change](examples/penalty-kick/README.md#change-a-player-during-a-round) · [What a resume entry proves](realization/endpoint-ir.md#resume-in-another-layout)

Linking the three roles gives Koto one more fact. The referee sends the striker’s verdict first, so by the time the keeper gets a reply, the waiting striker has one in its queue. `koto link -replace` can take that queued verdict into account. Run the three WebAssembly participants with Node.js. [Run the queued-verdict example](examples/penalty-kick/README.md#switch-with-a-queued-verdict)

```sh
node examples/penalty-kick/queued-verdict.mjs
```

The last three lines show which striker finished each kick and what it returned.

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

The first two runs produce the same goal. At address 1, the host can switch once the keeper has received the verdict and the referee’s report confirms that `true` is queued for the striker. Without the report, or after a save, the host keeps the original program.

### Link a multiplayer lobby

Eight players vote on whether to start a game. Six tables combine the votes in pairs, and the referee sends the decision back down the tree. The room description names some peers and leaves the rest for Koto to infer. Use `koto link` to predict the messages and return values, then run the Go host to check them. [Room description](examples/lobby/inferred.json) · [Referee](examples/lobby/referee/role.koto)

```sh
report=$(mktemp)
koto link examples/lobby/inferred.json > "$report"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json -expect "$report" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

`player7` votes `false`, so all 15 participants return `false`. Each of the six tables transfers its endpoint to another Go worker in the same process. Replacing `inferred.json` with [unanimous.json](examples/lobby/unanimous.json) in both commands changes the result to `all_ready=true`. Both runs exchange 28 messages and perform six handoffs.

The same roles can exchange ballots over bounded queues. If a queue fills up, the worker keeps the pending send and resumes it when space opens. Before releasing the ballot buffer, the host checks that the session has closed and that it still owns the buffer. [Bounded session transport](examples/lobby/README.md#bounded-session-transport) · [Ballot lifetime](examples/lobby/wire/port.go)

For a finite room, `koto link -fifo` finds the smallest common queue capacity that lets everyone finish. Use `-placements` for different capacities per route. In the [recurring relay](realization/roles.md#when-everyone-sends-first), three equal queues need two slots each. A 2–1–1 split also works. [Queue placement](realization/linking.md#buffered-delivery)

### State retained across handoffs

In a [score review](examples/lobby/README.md#choosing-a-referee-at-handoff), the inspector always calls `inspect`. If the review stays there, the inspector can forget the reply count. If it can go back to either referee, the count matters. One referee repeats `camera, score` and the other repeats `camera, camera, score`.

The two cycles line up every six replies. From the [allowed handoffs](examples/lobby/referee/routes.json), Koto derives that the inspector needs to keep the reply count modulo six alongside the current value. [How to read the result](examples/pure.md#keeping-a-review-ready-for-another-move)

### When players join and leave

The lobby has a fixed roster. In the [gallery](realization/discovery.md), Pip wants to keep the same guide while Aya and Bo leave and Cy joins. Both the initial and final rosters guarantee Pip a guide from Grove. If Cy joins first, Pip could be paired with Lantern in the meantime.

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto puts Aya’s departure in `handoff.wait_for` and Cy’s arrival in `handoff.hold`. Under this plan, Cy can join as soon as Aya leaves. Bo can leave at any time. [Replay the changes](realization/discovery.md#did-the-host-follow-the-plan) with `-applied` and read `applied.enabled` to see what the host can do next.

## Connect an endpoint to its host

Run the examples from the [repository root](#from-source). Choose an [in-memory host](#check-a-program), a [recorded exchange](#check-an-execution-trace), or a [TCP sender on `urex`](#run-the-sender-on-urex).

Closing the session ends the exchange. An outstanding I/O request may still be using the buffer. The endpoint specifies when to request its release, and the host determines when the release can complete.

### Check a program

This endpoint sends `true`, waits for an acknowledgment, closes its session, and releases its buffer. [Exchange source](examples/compiler/exchange.koto)

```text
resource buffer payload;
session !Bool.?Unit.end;
send true;
recv Unit;
close;
release payload;
return true;
```

Read `!Bool.?Unit.end` from left to right. `!Bool` means send a Boolean, `?Unit` means receive an acknowledgment with no payload, and `end` allows the session to close. The worker still owns `payload` after `close`, so it releases the buffer before returning.

Check the exchange before choosing a host. Koto reports how many actions it checked and what the endpoint still owns on return.

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions; 0 residual resources; session present: false
```

To see what the session declaration checks, copy the file and change `send true;` to `send ();`. Run `koto check` on the copy. It points to the changed line and reports `expected send Bool`. Here `()` is a value of type `Unit`.

### Compile a program

Once the exchange checks locally, give each of its four actions a Go method. The binding names the methods, and the in-memory host implements them. Compile the endpoint, verify the saved Go file against the same source and host, then run it. [Binding](examples/compiler/host.json) · [Go host](examples/compiler/exchange/host.go)

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

The Go test checks the output `true [1 2 3 4]`. The Boolean is the return value. The four numbers are the host’s record of send, receive, close, and release, in order. Alongside the Go file, `koto compile` writes a Lean certificate and a JSON record of the inputs used to check it. [Runnable Go example](examples/compiler/exchange/exchange_test.go) · [Compiler and host contract](compiler.md)

On this in-memory host, the generated `Step` and its handwritten counterpart compile to identical instruction bytes and relocations with the tested Go toolchain. The generated machine completes all four actions with zero heap allocations. [Reproduce the Go comparison](examples/compiler/README.md#reproduce-cost-checks)

### Check an execution trace

The in-memory host answers each operation immediately. On a socket, a receive can take several polls. The echo example comes with its `.koto` source, a portable `.kir` instruction graph, and a recording of the replies the host supplied. Check the graph and replay those replies to see which value the endpoint sends back. [Echo source](examples/branching/echo.koto) · [Portable IR](examples/branching/echo.kir) · [Recorded events](examples/branching/trace.json)

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

The first receive reports `wouldBlock` with a placeholder value of `true`. The next receive succeeds with `false`, so the endpoint echoes and returns `false`. Its buffer stays on loan until the matching request’s terminal completion. In the JSON report, `execution.source_done` tells you whether the endpoint returned and `execution.requests_drained` whether all outstanding I/O requests have finished.

In a copy of the trace, change the final completion’s `"more": false` to `"more": true`. Koto rejects `release payload` because the request still holds the buffer. [Trace format and loan checks](realization/execution.md)

### From a message to a Go method

A referee can report the result of a penalty kick with one bit. The player may receive that bit while the I/O runtime still holds the server’s send buffer. The [sender](examples/framed/send.koto) therefore treats closing the output and releasing the buffer as separate actions.

```text
resource buffer payload;
session !Bool.end;
send true;
close;
release payload;
return true;
```

`koto ir` produces four instructions. Using the example’s [binding](examples/framed/host.json), `koto compile` generates a `Step` method with direct calls to the [Go host](examples/framed/host.go). The host implements the three I/O operations with `urex`. Each call to the generated method returns `(progress, result, done, err)`.

| Address | Instruction in `send.kir` | Go call or return | `urex` method |
| ---: | --- | --- | --- |
| 0 | `["send",true,1]` | `host.SendBool(true)` | `Framed.TrySend` |
| 1 | `["close",2]` | `host.CloseOutput()` | `Framed.End` |
| 2 | `["release",0,3]` | `host.ReleasePayload()` | `Receipt.Return` |
| 3 | `["return",true]` | `return 0, true, true, nil` | — |

`Framed.TrySend` returns a receipt when it accepts the frame. Closing the output prevents further sends. The host uses the receipt to check when it can release the buffer.

In `["release",0,3]`, `0` identifies `payload` and `3` is the next address on success. If `Receipt.Return` reports `ErrWouldBlock`, `Step` stays at address 2. The next call retries the release without resending the verdict. The call that completes the release also returns `true` with `done` set.

### Run the sender on urex

In the test for the [four-instruction sender](#from-a-message-to-a-go-method), the Go host deliberately encodes `true` as 8,193 bytes. The last byte occupies a separate block, allowing the test to pause before the runtime processes the final completion. The peer can already read the entire message while the sender still cannot reuse its buffer.

Run the following from the repository root on Linux 6.18 or newer with `io_uring` enabled. Standard Go and a C compiler for the race detector are sufficient. Atomix Go is optional.

The commands compile `send.kir` in a temporary copy of the [example module](examples/framed/go.mod), verify the generated Go against that graph and host, then compare the sender with a handwritten implementation over loopback TCP.

```sh
work=$(mktemp -d)
cp -R examples/framed "$work/"
(
  set -e
  cd "$work/framed"
  export GOWORK=off
  go mod download
  koto ir -timeout 30m -o send.kir send.koto
  cat send.kir
  koto compile -binding host.json -host . -o send_koto.go send.kir
  koto verify -binding host.json -host . -target send_koto.go send.kir
  go test -race -count=1 -run '^TestFramedSend$' -v .
)
```

The peer reads all 8,193 bytes while `Receipt.Return` still reports `ErrWouldBlock`. Another worker can take over at address 2 as long as the original I/O owner stays reachable. Once the runtime finishes the send and releases the storage, `Step` gives the receipt back to `urex` and returns `true`. The peer receives one frame. [Framed TCP sender](examples/framed/README.md) · [Handoff test](examples/framed/send_test.go)

## Read the specification

For finite endpoints, Lean checks that the source and its compiled graph offer the same actions and return the same values given the same replies. For [recurring roles](realization/roles.md#checking-a-cycle), it checks agreement through any finite sequence of polls. The host drives I/O, schedules the participants, and keeps track of outstanding loans.

A host can resume a revised endpoint at a checked position while keeping outstanding I/O with its original owner. For a fixed event sequence on each execution lane, Koto can also derive how far each lane must advance before a shared buffer may be released.

For a terminating utility, Koto can also emit direct calls to host functions.

Run `koto-validate -timeout 2h` from the source tree to replay the standalone checks. The architecture and metatheory describe the wider language and its proof obligations. Polling bounds depend on the host’s retry budget, and physical deadlines require their own evidence.

| Topic | Further reading |
| --- | --- |
| Language | [Language overview](KOTO.md) · [Kernel](kernel.md) · [Notation](notation.md) · [Proofs and assumptions](correspondence.md) |
| Execution | [Handoff and I/O custody](realization/execution.md#worker-retries-at-a-surviving-custodian) · [Release order](realization/retirement.md) · [Receipt checks](realization/causality.md) |
| Code generation | [Portable targets](realization/endpoint-ir.md) · [Utility example](examples/pure.md#native-calls) |
| Checks and limits | [Validation](validation.md) · [Polling bounds](realization/progress.md) · [Architecture](architecture.md) · [Proof obligations](metatheory/properties.md) · [Repository index](INDEX.md) |

## License

[MIT](LICENSE). © 2026 Robin He and [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
