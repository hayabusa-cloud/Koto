# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Benchmarks](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go coverage reports](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![CLI reference](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**English** | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Koto is an intermediate representation language for multiplayer protocols. Each participant runs an *endpoint*, a program that describes the messages it exchanges and the resources it owns.

Consider a [penalty kick](#a-two-player-penalty-kick). The striker sees “Goal” and the keeper sees “Save.” Both received a Boolean, exactly as the protocol requires. With Koto, you can check the referee’s endpoint in isolation, then link it with both players and see where their verdicts diverge.

Once the round plays as intended, you can generate server and client code from those endpoints and choose how they communicate. In the [race for an item](#generate-a-go-service-and-two-clients), a Go service handles claims from TypeScript and WebAssembly clients. The [framed sender](#from-a-message-to-a-go-method) follows a single `send` through a Go method to `urex`, the I/O runtime from [code.hybscloud.com](https://code.hybscloud.com/).

[Installation](#installation) · [First round](#a-two-player-penalty-kick) · [Code generation](#generate-server-and-client-code) · [Coding agent](#work-with-a-coding-agent) · [Multiplayer examples](#multiplayer-examples) · [Go I/O](#connect-an-endpoint-to-its-host) · [Specification](#read-the-specification)

## Installation

You’ll need Go 1.27 or newer and [elan](https://lean-lang.org/install/) to install the version of Lean that Koto uses. Add Go’s executable directory to `PATH` (`GOBIN`, or `$(go env GOPATH)/bin` by default). Choose either installation below.

### CLI only

For the penalty kick and the [coding agent exercise](#work-with-a-coding-agent), all you need from Koto is the CLI. Start in an empty directory.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Run the `elan toolchain install` command printed by `koto guide`, then run `koto doctor` to check that the tools are available.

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

Each player sends a direction. The striker chooses where to shoot and the keeper chooses where to dive. For both players, `true` means left and `false` means right. The referee sends back a verdict. Different directions mean a goal (`true`). Matching directions mean a save (`false`).

### Check one role

Start with the [referee](examples/penalty-kick/referee.koto). Save this program as `referee.koto` in a new directory.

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

Read the session from left to right. Each `?Bool` means “receive a Boolean” and each `!Bool` means “send a Boolean.” At `end` the referee can close the session. One expression, `shotLeft != diveLeft`, determines both replies and the return value.

Check the referee before writing either player. The final `-` reads the program from standard input. Use `-json` for a [structured report](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json - < referee.koto
```

The report shows `Bool` in `result_type` and `false` in `residual.HasSession`. The referee returns a verdict with the session closed. The `required_bindings` list tells the host which operations to implement (`recv.bool`, `send.bool` and `close`).

If you check several drafts, `export LAKE_ARTIFACT_CACHE=true` lets Lake reuse the compiled proof library between runs. Lean checks the certificate for each draft.

### Play a goal and a save

The two players follow the same protocol. Each sends a direction, receives the verdict, and returns it. Save the player who chooses left as `left.koto`.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

Use `left.koto` for the striker. Export the referee and striker with `koto ir`, then copy the player program and change the keeper’s direction to right.

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
sed 's/send true;/send false;/' left.koto > right.koto
```

Keep editing the `.koto` files. Each `.kir` file captures the source at the time of export and a portable instruction graph. Keep it with its Lean certificate, for example `referee.kir` and `referee.kir.proof.lean`.

Save this lineup as `round.json`. It combines the two graphs with the keeper’s source.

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

The entries in `peers` follow the referee’s actions in order. The referee receives the striker’s shot first and sends the striker’s verdict first. Since each player sends and receives exactly once, Koto can [infer the keeper](realization/linking.md#which-peers-follow-from-the-declarations) in both `null` positions. See [what happens when two assignments fit](examples/penalty-kick/README.md).

Link the same three participants twice. The striker always shoots left. The keeper dives right on the first kick and left on the second.

```sh
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link round.json
koto link save.json
```

### Compare the verdicts

Reproduce the disagreement from the opening example. In a copy of the referee, change the first `send goal;` on line 5 to `send true;`. Replay the save with that referee.

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]kir/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

In the link reports, the last two `messages` are the referee’s replies. Compare their `value.Bool` fields with the referee’s `value.Bool` in `participants`.

| Lineup | Keeper dives | Striker receives | Keeper receives | Referee returns |
| --- | --- | --- | --- | --- |
| `round.json` | Right | `true` | `true` | `true` |
| `save.json` | Left | `false` | `false` | `false` |
| `split.json` | Left | `true` | `false` | `false` |

All three rounds pass the protocol checks. In `split.json`, the referee sends a Boolean to the right player at the right time, yet announces a goal after a save. The [scoring test](examples/penalty-kick/round_test.go) checks the game rule directly. For all four combinations of shot and dive, it compares both replies and all three return values with `shotLeft != diveLeft`.

## Generate server and client code

Go back to the original referee. The change in `split.koto` left `referee.kir` untouched. If you change `referee.koto` itself, export it again and relink both rounds.

First check that the saved graphs and certificates still match their sources. Then use `koto target` to generate each endpoint in the language selected by the file extension. The final `-check` compares the saved WebAssembly module and its certificate with a fresh build.

```sh
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto
koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
koto target -check -o striker.wasm striker.kir
```

| Target | Using the generated code |
| --- | --- |
| Go server | `referee.go` defines an `endpoint` package. `go build` checks that it compiles. Your server supplies the I/O loop. |
| Browser | Load `striker.wasm` directly or import the JavaScript compiled from `striker.ts`. Send the shot, pass the referee’s reply to the striker, and display the verdict it returns. |
| [Native client](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | Choose an output file ending in `.cs` for C# or `.hpp` for a C++17 header. |

For this graph, all five targets expose [the same two functions](realization/endpoint-ir.md#project-to-a-host-driven-target). The host starts at address 0. It calls `KotoOffer(pc)` to read the next action or return value and `KotoNext(pc, committed, received)` to get the next address after an I/O attempt.

At address 1 the striker is waiting for the referee. A zero in `received` can mean that nothing arrived or that the keeper made a save. The `committed` bit tells the two cases apart.

| Receive | Call | Next address | Next step |
| --- | --- | ---: | --- |
| Pending | `KotoNext(1, 0, 0)` | 1 | Wait for the verdict |
| Goal | `KotoNext(1, 1, 1)` | 2 | Close and return `true` |
| Save | `KotoNext(1, 1, 0)` | 4 | Close and return `false` |

Try the three calls above with Node.js 24. The next addresses are `1 2 4`.

```sh
node --input-type=module <<'JS'
import { readFile } from 'node:fs/promises'
const { instance } = await WebAssembly.instantiate(await readFile('striker.wasm'))
const { KotoNext } = instance.exports
console.log(KotoNext(1, 0, 0), KotoNext(1, 1, 1), KotoNext(1, 1, 0))
JS
```

The host routes messages and tracks how many bytes have already crossed the connection. A [linked endpoint](#generate-a-go-service-and-two-clients) can also check which peer sent a reply. On the server, `koto compile` can bind actions directly to Go methods, as in the [framed sender](#from-a-message-to-a-go-method). [Install the host runtime](AGENTS.md#install-the-host-runtime) · [Go I/O packages](https://code.hybscloud.com/)

## Work with a coding agent

Imagine a puzzle in which two players choose symbols to open a gate. You can reuse the penalty-kick players. Each still sends one choice and waits for one reply. The gate takes the referee’s place.

Start with [`left.koto`](examples/penalty-kick/left.koto) and [`right.koto`](examples/penalty-kick/right.koto). Ask the agent to read the project instructions and run `koto guide`. In a new project, you can save the [guide](AGENTS.md) as `AGENTS.md` with the command below. Skip this step if the file already exists.

```sh
koto guide > AGENTS.md
```

Ask the agent to implement the rule in Koto and test what each player sees.

> Build a gate for two players. Use `left.koto` for Sun and `right.koto` for Moon. Open the gate only if the symbols match. Both players must see the same result.
>
> Write `gate.koto` first. Check each endpoint with `koto check -json -`. Link all four pairs of choices and check both replies against the rule. Fix any mismatch in the Koto source.
>
> Export and verify the `.kir` graphs. Generate Go for the gate, TypeScript for one client and WebAssembly for the other. Give each client both choices. Replay the four cases with the generated code.

Once all four cases pass, ask for one change.

> Open the gate only when the symbols differ. Keep both clients and rerun all four cases.

Only one line in the gate’s endpoint needs to change.

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

If both players choose Sun, the gate now stays closed. If one chooses Moon instead, it opens. The agent can relink the existing player graphs with the new gate and regenerate only the Go endpoint. The same four cases check what both players see.

## Multiplayer examples

Run the next examples from the [repository root](#from-source) with the CLI built from that checkout. [Tooling guide](tooling.md) · [Example index](examples/INDEX.md)

| Task | Examples |
| --- | --- |
| Continue a match | [Play a series of kicks](#play-a-series-of-kicks) · [Replace the striker’s program](#change-a-player-during-a-round) |
| Manage a lobby | [Link 15 participants](#link-a-multiplayer-lobby) · [Plan arrivals and departures](#when-players-join-and-leave) |
| Work with limited information | [Resume a score review](#state-retained-across-handoffs) · [Choose a safe exit](#choose-an-exit-with-one-bit) |
| Follow a message | [Replay a turn](#replay-both-sides-of-a-turn) · [Recover a lost reply](#recover-a-lost-reply) · [Send over TCP](#run-the-sender-on-urex) |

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

Use the [original striker’s instruction address](#generate-server-and-client-code) as a zero-based index. A number tells the practice program where to resume. A `null` entry means the two programs alone cannot justify a switch at that point.

| Original address | State | Switch based on the endpoint alone? |
| --- | --- | --- |
| 0 or 1 | Before the shot or waiting for the verdict | No. A save is still possible. |
| 2 or 3 | Goal | Yes. Both versions return `true`. Resume at the same address. |
| 4 or 5 | Save | No. The original must return `false`. |

[Play through the change](examples/penalty-kick/README.md#change-a-player-during-a-round) · [What a resume entry proves](realization/endpoint-ir.md#resume-in-another-layout)

At address 1, the linked round can tell us more. The referee replies to the striker first. If the keeper has already read its verdict while the striker is still waiting, the striker’s reply must be queued. Run the [three WebAssembly participants](examples/penalty-kick/README.md#switch-with-a-queued-verdict) with Node.js to see how `koto link -replace` uses this information.

```sh
node examples/penalty-kick/queued-verdict.mjs
```

The last three lines show which striker finished each kick and what it returned.

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

The first two kicks both score. The keeper has read its reply, so the host knows the striker’s reply is queued. In the first run, the referee also confirms its value, `true`, allowing the switch. With no report or a confirmed save, the original striker finishes the kick.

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

### Choose an exit with one bit

One of three exits is closed. A player can see only whether the east exit is closed. If it’s open, east is the only safe choice in both possible layouts. If it’s closed, north and west are both open. The [player](examples/ports/exit.koto) uses `choose` to pick the first safe route in the declaration `East | North | West`.

```sh
koto check examples/ports/exit.koto
koto trace -events examples/ports/exit-closed.json examples/ports/exit.koto
```

In the [recorded turn](examples/ports/exit-closed.json), east is closed. The first send returns `wouldBlock`. Worker 1 takes over and sends `North`. The report shows `"returned": 1` because routes are numbered from zero. [Try sending `West` instead](realization/ports.md#choose-from-one-observation).

### Replay both sides of a turn

A [player](examples/ports/player.koto) sends `Play(Turn(Scout, true))`, then hands the buffer to the [court](examples/ports/court.koto). The court replies `Scout`. That reply confirms the move but tells us nothing about the ready bit. Replay the [recorded calls](realization/ports.md#check-a-running-game) to check both fields and the transfer of ownership.

```sh
koto link -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

Each action allows two retries. In `execution.roles`, the player reports seven polls and the court six. [Replay just six player events and two court events](realization/ports.md#which-call-can-commit-next). The court already knows the move. The player still has to wait for request 7 to finish before handing over the buffer.

A new worker may take over while requests are pending. In the [scoreboard example](realization/ports.md#derive-a-handoff-table), `koto trace -updates` builds a table for the sender and identifies which updates the new worker needs. The host chooses the [transport](realization/network.md). The same tables work over a pipe, a bounded session queue and TCP.

A reply sent before a handoff can still arrive afterward. In the [two-player example](examples/ports/handoff.md#follow-replies-after-the-cut), `live.json` lists the messages each delivery report could refer to. Run `koto handoff -monitor monitor.go live.json` to generate a Go monitor that tracks which earlier replies can still arrive.

### Recover a lost reply

Ada and Bo claim the same item. The table awards it to Ada, but the first reply is lost while the I/O runtime still holds its buffer. A new worker must deliver the decision without awarding the item again.

From the calls and deliveries so far, `koto link` can [plan the remaining work and compute the minimum number of buffer slots](realization/ports.md#plan-a-route-change). This round needs two. One holds the original frame. The other carries Bo’s reply and then the retry for Ada.

The [live example](examples/framed/README.md#retry-an-award-on-a-new-route) runs that schedule on a Go server with TypeScript and WebAssembly clients. It requires Node.js 24 and the [Linux I/O setup](examples/framed/README.md#run).

```sh
sh examples/framed/award.sh
```

Both clients see Ada win. Swap their seats and both see Bo win. The original I/O owner returns the first buffer after the last completion.

To run this round entirely in Go, [generate the table and both players](examples/framed/README.md#generate-the-table-and-both-players) with `sh examples/framed/native.sh`. It plays the round over framed messages and again over a byte stream.

### Generate a Go service and two clients

The [table](examples/framed/testdata/award/table.koto) gives the north seat first claim. The [lineup](examples/framed/testdata/award/round.json) seats Ada in the north and Bo in the south. The table reads Ada’s bid first, even if Bo’s arrives earlier. Use the same lineup to generate an [importable Go service](realization/ports.md#run-a-role-inside-a-go-service) and two [client endpoints](realization/ports.md#portable-linked-endpoints).

From the repository root on Linux, build the service with the example’s runtime dependencies.

```sh
out=$(mktemp -d)
cp examples/framed/go.mod examples/framed/go.sum "$out/"
round=examples/framed/testdata/award/round.json
mkdir "$out/award"
koto link -protocol -role table -transport framed -package award -o "$out/award/table.go" "$round"
koto link -protocol -role north -o "$out/north.ts" "$round"
koto link -protocol -role south -o "$out/south.wasm" "$round"
go -C "$out" build ./award
```

The Go service uses `urex.Framed`. Each client host supplies its own transport. While the north client waits for the verdict, `KotoPeer()` returns `1`, the table’s position in the lineup. Pass the actual sender’s position to `KotoCommit(peer, rank)`. For a reply from the south seat, `KotoCommit(3, 1)` leaves the client waiting. For the same value from the table, `KotoCommit(1, 1)` advances it.

The service keeps the I/O owner alive when a worker changes. Even after a player sees the award, that owner may still need to release the buffer.

## Connect an endpoint to its host

A host can drive a portable endpoint by inspecting `KotoOffer`. In Go, you can also bind each action to a host method at compile time. The generated `Step` calls those methods directly.

Run the examples from the [repository root](#from-source). Choose an [in-memory host](#check-a-program), a [recorded exchange](#check-an-execution-trace), or a [TCP sender on `urex`](#run-the-sender-on-urex).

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

Here `?Unit` is an acknowledgment with no payload. After `close`, the endpoint still owns `payload`. It must release the buffer before returning.

Check the exchange before choosing a host. Koto reports how many actions it checked and what the endpoint still owns on return.

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions; 0 residual resources; session present: false
```

To see what the session declaration checks, copy the file and change `send true;` to `send ();`. Run `koto check` on the copy. It points to the changed line and reports `expected send Bool`. Here `()` is a value of type `Unit`.

### Compile a program

The [binding](examples/compiler/host.json) maps each action to a method on the [in-memory Go host](examples/compiler/exchange/host.go). These commands regenerate the example’s Go file, Lean certificate, and JSON record of the verification inputs. They verify the generated code against the source and host, then run the exchange.

```sh
koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

The [Go test](examples/compiler/exchange/exchange_test.go) expects `true [1 2 3 4]`. The endpoint returns `true`. The host records `1` for send, `2` for receive, `3` for close, and `4` for release. [Compiler and host contract](compiler.md)

On this in-memory host, the generated `Step` and its handwritten counterpart compile to identical instruction bytes and relocations with the tested Go toolchain. The generated machine completes all four actions with zero heap allocations. [Reproduce the Go comparison](examples/compiler/README.md#reproduce-cost-checks)

### Check an execution trace

The in-memory host answers immediately. On a socket, one receive can take several polls. Check the [portable graph](examples/branching/echo.kir) for this [echo program](examples/branching/echo.koto), then replay the [recorded replies](examples/branching/trace.json) to see which value it sends back.

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

The first poll reports `wouldBlock`, so the endpoint ignores the placeholder `true`. The next poll delivers `false`, which the endpoint echoes and returns.

The [report](realization/execution.md#acceptance-and-output) tracks two conditions separately. `execution.source_done` means the endpoint has returned. `execution.requests_drained` means all admitted I/O requests have finished. Both are `true` in this trace.

In a copy of the trace, change the last completion from `"more": false` to `"more": true` and replay it. Koto rejects `release payload` because request 7 still holds the buffer. [Trace format and loan checks](realization/execution.md)

### From a message to a Go method

A player can read the referee’s verdict while the runtime still holds the sender’s buffer. The [sender](examples/framed/send.koto) can advance past `send` as soon as the host accepts the frame. It closes the output and releases the buffer in separate steps.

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

The [test host](examples/framed/host.go) deliberately encodes `true` as 8,193 bytes, all set to `1`. That size puts just one byte in a second block. The [test](examples/framed/send_test.go) can then pause after the peer reads the verdict and before the runtime processes the final completion.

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

The peer has read all 8,193 bytes, yet `Receipt.Return` still reports `ErrWouldBlock`. A new worker can resume at address 2 if it keeps access to the original I/O owner. Once the runtime releases the buffer, the next `Step` returns the receipt to `urex` and finishes with `true`. The peer gets exactly one frame. [Framed TCP sender](examples/framed/README.md) · [Handoff test](examples/framed/send_test.go)

## Read the specification

For a finite endpoint with sequencing and branching, Lean checks that source and graph offer the same actions and return the same values given the same replies. For [recurring roles](realization/roles.md#checking-a-cycle), the comparison covers every finite sequence of polls.

The host schedules participants, performs I/O, and tracks outstanding loans. A bound on the number of polls depends on the host’s retry budget. A wall-clock deadline also needs a bound on how long those polls take and how long each participant waits to run.

A replacement endpoint can resume at a checked instruction while the original I/O owner handles outstanding requests. Given a fixed sequence of events on each execution lane, Koto can derive how far each lane must advance before the host can release a shared buffer.

Run `koto-validate -timeout 2h` from the repository root to check the standalone distribution. The references below describe the wider language, the results proved so far, and the assumptions behind each one.

| Topic | Further reading |
| --- | --- |
| Language | [Language overview](KOTO.md) · [Kernel](kernel.md) · [Notation](notation.md) · [Proofs and assumptions](correspondence.md) |
| Execution | [Handoff and I/O custody](realization/execution.md#worker-retries-at-a-surviving-custodian) · [Release order](realization/retirement.md) · [Receipt checks](realization/causality.md) |
| Code generation | [Portable targets](realization/endpoint-ir.md) · [A utility that calls host functions directly](examples/pure.md#native-calls) |
| Checks and limits | [Validation](validation.md) · [Polling bounds](realization/progress.md) · [Architecture](architecture.md) · [Proof obligations](metatheory/properties.md) · [Repository index](INDEX.md) |

## License

[MIT](LICENSE). © 2026 Robin He and [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
