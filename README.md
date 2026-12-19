# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Benchmarks](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go coverage reports](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![CLI reference](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**English** | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Multiplayer protocols compiled to Go, C#, C++17, TypeScript and WebAssembly.

## Overview

Koto is a language and compiler for describing and checking how participants in a multiplayer game communicate.

In the [penalty kick example](#a-two-player-penalty-kick), the referee sends each player a Boolean answer to “Was it a goal?” Suppose the striker shoots left and the keeper dives left. It’s a save. If the striker sees “Goal” and the keeper sees “Save,” both replies have the right type, but only one is correct.

In Koto, each participant has a small program called an *endpoint*. It describes the messages the participant exchanges and the resources it owns. Only the referee’s endpoint needs the scoring rule.

`koto check` verifies the types and order of one endpoint’s messages. The faulty referee passes this check. To see what each player receives, use `koto link` to simulate the round and [compare both replies](#compare-the-verdicts) with the expected result. A [coding agent](#work-with-a-coding-agent) can then fix the referee’s program and replay the round before anyone writes networking code.

The same endpoints form a typed intermediate representation (IR) from which Koto [generates server and client code](#generate-server-and-client-code). The [Go service example](#generate-a-go-service-and-two-clients) connects TypeScript and WebAssembly clients to a Go server running on `urex`, the I/O runtime from [code.hybscloud.com](https://code.hybscloud.com/).

[Installation](#installation) · [First round](#a-two-player-penalty-kick) · [Code generation](#generate-server-and-client-code) · [Coding agent](#work-with-a-coding-agent) · [Go service](#generate-a-go-service-and-two-clients) · [Go I/O](#connect-an-endpoint-to-its-host) · [Multiplayer examples](#multiplayer-examples) · [Platforms](#platform-support) · [Specification](#read-the-specification)

## Installation

Install Go 1.27 or newer and [elan](https://lean-lang.org/install/). Koto uses Lean to check the certificates it generates for your programs. Both installation paths below show how to select the matching Lean version. Add Go’s executable directory (`GOBIN`, or `$(go env GOPATH)/bin` by default) to your `PATH`.

### CLI only

To try the penalty kick, install the published CLI in an empty directory. For the full walkthrough, [build from source](#from-source) so the CLI matches the examples.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
GOWORK=off go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Run the `elan toolchain install` command shown by `koto guide`. Then use `koto doctor` to check that the tools are available. You can now skip the source build and [play the first round](#a-two-player-penalty-kick).

### From source

For the [coding agent exercise](#work-with-a-coding-agent), [Go service](#generate-a-go-service-and-two-clients), and [multiplayer examples](#multiplayer-examples), install the tools from the repository root.

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

To check the installation, play the included [penalty kick](examples/penalty-kick/round.json). The striker shoots left and the keeper dives right. Both players receive `true` for a goal.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

## A two-player penalty kick

The striker chooses where to shoot and the keeper chooses where to dive. Each sends the referee `true` for left or `false` for right. If they choose different sides, the referee sends both players `true` for a goal. If they choose the same side, both receive `false` for a save.

### Check one role

Start in a new directory and save the [referee’s program](examples/penalty-kick/referee.koto) as `referee.koto`.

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

Read the session from left to right. Each `?Bool` means “receive a Boolean” and each `!Bool` means “send a Boolean.” At `end`, the referee can close the session. The expression `shotLeft != diveLeft` determines both replies and the referee’s return value.

You can check the referee before writing either player’s program. The final `-` tells Koto to read from standard input. The `-json` flag requests a [structured report](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json - < referee.koto
```

The referee returns a Boolean and closes its session. In the report, `result_type` is `Bool` and `residual.HasSession` is `false`. The `required_bindings` field lists the operations the host must implement (`recv.bool`, `send.bool`, and `close`).

If you check several drafts, `export LAKE_ARTIFACT_CACHE=true` lets Lake reuse the compiled proof library between runs. Lean checks the certificate for each draft.

### Play a goal and a save

Both players follow the same protocol. Each sends a direction and returns the referee’s reply. Save the program for a player who chooses left as `left.koto`.

```text
session !Bool.?Bool.end;
send true;
recv Bool as goal;
close;
return goal;
```

Use this program for the striker. For the keeper, make a copy and change the value it sends so the keeper dives right.

```sh
sed 's/send true;/send false;/' left.koto > right.koto
```

Now assign the programs to their roles in `round.json` and specify who exchanges each message.

```json
{
  "format": "koto/link/1",
  "roles": [
    {"name": "referee", "source": "referee.koto", "peers": ["striker", null, "striker", null]},
    {"name": "striker", "source": "left.koto"},
    {"name": "keeper", "source": "right.koto"}
  ]
}
```

The `peers` list follows the referee’s message order. The referee reads the striker’s choice first and replies to the striker first. Since each player sends and receives exactly once, Koto can [infer that both `null` entries refer to the keeper](realization/linking.md#which-peers-follow-from-the-declarations). The [penalty kick guide](examples/penalty-kick/README.md) shows what happens when two assignments fit.

Run `koto link` to see the goal. Then have the keeper run the same program as the striker. Both choose left, so the keeper saves the shot.

```sh
koto link round.json
sed 's/right[.]koto/left.koto/' round.json > save.json
koto link save.json
```

### Compare the verdicts

To reproduce the disagreement, copy the referee’s program and replace `send goal;` on line 5 with `send true;`. This changes only the reply to the striker. Replay the save with the revised referee.

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]koto/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

In each link report, the last two entries in `messages` are the referee’s replies. Compare their `value.Bool` fields with the referee’s `value.Bool` in `participants`.

| Lineup | Keeper dives | Striker receives | Keeper receives | Referee returns |
| --- | --- | --- | --- | --- |
| `round.json` | Right | `true` | `true` | `true` |
| `save.json` | Left | `false` | `false` | `false` |
| `split.json` | Left | `true` | `false` | `false` |

All three rounds pass the protocol checks, yet in `split.json` only the striker sees a goal. The [scoring test](examples/penalty-kick/round_test.go) checks the game rule across all four combinations of shot and dive by comparing both replies and all three return values with `shotLeft != diveLeft`.

## Generate server and client code

| Starting point | Command | Generated code |
| --- | --- | --- |
| One endpoint | `koto target` | An endpoint your host drives one action at a time |
| A linked `protocol` role | `koto link -protocol -role` | An [endpoint that checks the peer reported by the host](#generate-a-go-service-and-two-clients) |
| A linked role on `urex` | Add `-transport framed` or `-transport stream` | A Go command by default, or an importable package with `-package` |
| A Go host with existing I/O methods | `koto compile` | A [`Step` method](#from-a-message-to-a-go-method) that calls those methods directly |

### Export a portable endpoint

You can generate a client directly from source with `koto target -o striker.ts left.koto`. To use the same instruction graph across several targets, save it with `koto ir`. Keep each `.kir` file with its Lean certificate. For the referee, the pair is `referee.kir` and `referee.kir.proof.lean`.

Return to the original referee and striker programs. The commands below export both graphs and use `-check` to compare the saved files with a fresh export. The output extension tells `koto target` which language or binary format to generate.

```sh
koto ir -timeout 30m -o referee.kir referee.koto
koto ir -o striker.kir left.koto
koto ir -check -o referee.kir referee.koto
koto ir -check -o striker.kir left.koto

koto target -o referee.go referee.kir
go build referee.go
koto target -o striker.ts striker.kir
koto target -o striker.wasm striker.kir
koto target -check -o striker.wasm striker.kir
```

Use the original input again with `koto target -check`. Here, `striker.wasm` came from `striker.kir`, so its certificate checks that graph. Compiling `left.koto` directly can produce [the same code with a different certificate](realization/endpoint-ir.md#project-to-a-host-driven-target).

| Target | Using the generated code |
| --- | --- |
| Go server | `referee.go` defines an `endpoint` package. `go build` checks that it compiles. Your server supplies the I/O loop. |
| Browser | Load `striker.wasm` directly or import the JavaScript compiled from `striker.ts`. Send the shot, pass the referee’s reply to the striker, and display the verdict it returns. |
| [Native client](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | Choose an output file ending in `.cs` for C# or `.hpp` for a C++17 header. |

For this graph, all five targets expose [the same two functions](realization/endpoint-ir.md#project-to-a-host-driven-target). Starting at address 0, the host calls `KotoOffer(pc)` to read the next action or return value. After each I/O attempt, it calls `KotoNext(pc, committed, received)` to find the next address.

At address 1, the striker is waiting for the referee. A zero in `received` can mean either that the reply is still pending or that the keeper saved the shot. The `committed` bit distinguishes the two cases.

| Receive | Call | Next address | Next step |
| --- | --- | ---: | --- |
| Pending | `KotoNext(1, 0, 0)` | 1 | Wait for the verdict |
| Goal | `KotoNext(1, 1, 1)` | 2 | Close and return `true` |
| Save | `KotoNext(1, 1, 0)` | 4 | Close and return `false` |

Try all three calls with Node.js 24. The program prints `1 2 4`, the next address in each case.

```sh
node --input-type=module <<'JS'
import { readFile } from 'node:fs/promises'
const { instance } = await WebAssembly.instantiate(await readFile('striker.wasm'))
const { KotoNext } = instance.exports
console.log(KotoNext(1, 0, 0), KotoNext(1, 1, 1), KotoNext(1, 1, 0))
JS
```

The host chooses the connection and tracks the bytes transferred. The striker only needs to know whether the reply arrived and what value it carried.

## Work with a coding agent

Suppose you’re designing a puzzle for two players. Each chooses Sun or Moon and waits to see whether a gate opens. You can reuse the players from the penalty kick. Each already sends one Boolean and receives one in reply.

Give the agent the two player programs, [`left.koto`](examples/penalty-kick/left.koto) and [`right.koto`](examples/penalty-kick/right.koto). Ask it to read the project instructions and run `koto guide` for the [commands to check, link and compile the endpoints](AGENTS.md).

If the project has no `AGENTS.md` yet, you can save the guide there.

```sh
koto guide > AGENTS.md
```

Start with what the players should see.

> Two players each choose Sun (`left.koto`) or Moon (`right.koto`). Open the gate only when their symbols match. Send both players the same decision and return it from the gate. Use `true` for open and `false` for closed.
>
> Write `gate.koto` first. Check it with `koto check -json gate.koto`. Link it with the players for all four pairs of symbols. Compare both replies and all three return values with the rule. Fix any discrepancy in the Koto source.
>
> Export and check the `.kir` graphs. Generate Go for the gate, TypeScript for one player and WebAssembly for the other. Build both choices for each player and replay all four cases with the generated code.

Now add a second room.

> Open the gate only when the symbols differ. Keep both clients and rerun all four cases.

The decision changes in one place.

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

The players still send one choice and display the reply. An agent can change [the gate](examples/penalty-kick/gate.koto) without reading the generated clients. It can link the new gate with the saved player graphs, check all four outcomes and regenerate only the Go endpoint.

From the repository root, run the [two-room puzzle](examples/penalty-kick/gate.md) with Node.js 24 and `koto` on your path.

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

The same TypeScript and WebAssembly clients play against both Go gates. Look for `first sun sun open` and `second sun sun closed`. The message types stay the same, but all four results reverse.

## Generate a Go service and two clients

Swapping the players leaves the puzzle’s outcome unchanged. In the next game, the winner depends on where the players sit. Ada and Bo both claim the last item, and the [table](examples/framed/testdata/award/table.koto) gives priority to the north seat. With [Ada in the north and Bo in the south](examples/framed/testdata/award/round.json), Ada wins even if Bo’s claim arrives first.

Use that lineup to generate an [importable Go service](realization/ports.md#run-a-role-inside-a-go-service) and [both client endpoints](realization/ports.md#portable-linked-endpoints). The service uses `urex.Framed`, while each client host supplies its own transport. Run these commands on Linux from the [repository root](#from-source).

```sh
export LAKE_ARTIFACT_CACHE=true
out=$(mktemp -d)
cp examples/framed/go.mod examples/framed/go.sum "$out/"
round=examples/framed/testdata/award/round.json
mkdir "$out/award"
koto link -timeout 30m -protocol -role table -transport framed -package award -o "$out/award/table.go" "$round"
koto link -protocol -role north -o "$out/north.ts" "$round"
koto link -protocol -role south -o "$out/south.wasm" "$round"
koto link -protocol -role south -check -o "$out/south.wasm" "$round"
GOWORK=off go -C "$out" build ./award
```

### Check who replied

Ada’s client expects a reply from the table. While it waits, `KotoPeer()` returns `1`, the table’s position in the lineup. The host records the pending instruction and identifies the sender from the connection. In the same shell, use Node.js 24 to simulate three replies that name the same winner.

```sh
(cd "$out" && node --input-type=module <<'JS'
import { Endpoint } from './north.ts'

const north = new Endpoint()
const table = 1, south = 3
const wonByAda = 1

const send = north.KotoPosition()
north.KotoCommit(table, 0)
const receive = north.KotoPosition()

console.log(north.KotoCommitAt(send, table, wonByAda))
console.log(north.KotoCommitAt(receive, south, wonByAda))
console.log(north.KotoCommitAt(receive, table, wonByAda))
JS
)
```

The first reply refers to an earlier instruction. The second comes from the south seat, role `3`. In both cases, `KotoCommitAt` returns `0` and the client keeps waiting. The third reply comes from the table and matches the pending request, so the call returns `1` and the client advances.

### Recover a lost reply

Now suppose the table has decided who won, but its first reply is lost while the I/O runtime still holds the buffer. A new worker must deliver that decision without awarding the item twice.

From the calls and deliveries so far, `koto link` can [plan the remaining work and calculate the minimum number of buffer slots](realization/ports.md#plan-a-route-change). This round needs two slots. One holds the original frame. The other carries Bo’s reply and then the second copy of Ada’s reply.

The [live example](examples/framed/README.md#retry-an-award-on-a-new-route) runs that schedule on a Go server with TypeScript and WebAssembly clients. It requires Node.js 24 and the [Linux I/O setup](examples/framed/README.md#run).

```sh
sh examples/framed/award.sh
```

Both clients report that Ada won. Swap the seats and both report that Bo won. In either case, the original I/O owner returns the first buffer only after it processes the final completion.

You can also [generate all three roles in Go](examples/framed/README.md#generate-the-table-and-both-players). The command `sh examples/framed/native.sh` runs the same round over framed messages and again over a byte stream.

## Connect an endpoint to its host

In each of these games, the host handles I/O. For a portable endpoint, it reads the next action with `KotoOffer`. In Go, you can bind actions to host methods at compile time so the generated `Step` calls those methods directly.

Run the examples from the [repository root](#from-source). Choose an [in-memory host](#check-a-program), a [recorded exchange](#check-an-execution-trace), or a [TCP sender on `urex`](#run-the-sender-on-urex).

[Install the host runtime](AGENTS.md#install-the-host-runtime) · [Go I/O packages](https://code.hybscloud.com/)

### Check a program

The [first endpoint](examples/compiler/exchange.koto) sends `true`, waits for an acknowledgment, closes its session, and releases its buffer.

```text
resource buffer payload;
session !Bool.?Unit.end;
send true;
recv Unit;
close;
release payload;
return true;
```

Here `?Unit` means the acknowledgment carries no data. Even after `close`, the endpoint still owns `payload` and must release it before returning.

You can check these obligations before choosing a host. Koto reports how many actions it checked and what the endpoint still owns when it returns.

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions; 0 residual resources; session present: false
```

To see what the session declaration checks, copy the file and change `send true;` to `send ();`. Run `koto check` on the copy. It points to the changed line and reports `expected send Bool`. Here `()` is a value of type `Unit`.

### Compile a program

The [binding](examples/compiler/host.json) maps each action to a method on the [in-memory Go host](examples/compiler/exchange/host.go). The commands below regenerate the Go file, Lean certificate, and JSON record of verification inputs. They then verify the generated code against the source and host before running the exchange.

```sh
GOWORK=off koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off koto verify -binding examples/compiler/host.json -host examples/compiler/exchange \
  -target examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off go test -count=1 -run '^ExampleExchange$' -v ./examples/compiler/exchange
```

The [Go test](examples/compiler/exchange/exchange_test.go) expects `true [1 2 3 4]`. The first value, `true`, is the endpoint’s result. The numbers record the order of the host calls, with `1` for send, `2` for receive, `3` for close, and `4` for release. [Compiler and host contract](compiler.md)

For this in-memory exchange, the tested Go toolchain produces identical instruction bytes and relocations for the generated and handwritten versions of `Step`. The generated endpoint completes all four actions without allocating on the heap. [Reproduce the comparison](examples/compiler/README.md#reproduce-cost-checks)

### Check an execution trace

The in-memory host answers immediately. A socket may need several polls to complete a single receive. To see how the endpoint handles that delay, check the [portable graph](examples/branching/echo.kir) for the [echo program](examples/branching/echo.koto) and replay the [recorded replies](examples/branching/trace.json).

```sh
koto check examples/branching/echo.kir
koto trace -events examples/branching/trace.json examples/branching/echo.kir
```

The first poll reports `wouldBlock`, so the endpoint ignores the placeholder `true`. The next poll delivers `false`, which the endpoint echoes and returns.

The [report](realization/execution.md#acceptance-and-output) tracks the endpoint and the host separately. `execution.source_done` tells you whether the endpoint has returned. `execution.requests_drained` tells you whether all admitted I/O requests have finished. Both fields are `true` at the end of this trace.

In a copy of the trace, change the last completion from `"more": false` to `"more": true` and replay it. Koto rejects `release payload` because request 7 still holds the buffer. [Trace format and loan checks](realization/execution.md)

### From a message to a Go method

On a live connection, a player can read the verdict while the runtime still holds the sender’s buffer. The [sender](examples/framed/send.koto) closes its output and releases the buffer in separate steps.

```text
resource buffer payload;
session !Bool.end;
send true;
close;
release payload;
return true;
```

For this program, `koto ir` produces four instructions. With the example’s [binding](examples/framed/host.json), `koto compile` turns them into a `Step` method that calls the [Go host](examples/framed/host.go) directly. The host implements the three I/O operations with `urex`. Each step returns `(progress, result, done, err)`.

| Address | Instruction in `send.kir` | Go call or return | `urex` method |
| ---: | --- | --- | --- |
| 0 | `["send",true,1]` | `host.SendBool(true)` | `Framed.TrySend` |
| 1 | `["close",2]` | `host.CloseOutput()` | `Framed.End` |
| 2 | `["release",0,3]` | `host.ReleasePayload()` | `Receipt.Return` |
| 3 | `["return",true]` | `return 0, true, true, nil` | — |

`Framed.TrySend` returns a receipt when it accepts the frame. Closing the output prevents further sends. The host uses the receipt to check when it can release the buffer.

In `["release",0,3]`, `0` identifies `payload` and `3` is the next address on success. If `Receipt.Return` reports `ErrWouldBlock`, `Step` stays at address 2. The next call retries the release without resending the verdict. The call that completes the release also returns `true` with `done` set.

### Run the sender on urex

To make the wait visible, the [test host](examples/framed/host.go) encodes `true` as 8,193 bytes, each set to `1`. The last byte occupies a block of its own. This lets the [test](examples/framed/send_test.go) pause after the peer reads the verdict but before the runtime processes the final completion.

On Linux 6.18 or newer with `io_uring` enabled, compare the generated and handwritten senders over loopback TCP. The race detector needs a C compiler. [Build and verify the sender from its graph](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramedSend$' -v .
```

At that point the peer has read all 8,193 bytes, and `Receipt.Return` still reports `ErrWouldBlock`. A new worker can resume at address 2 as long as it can reach the original I/O owner. Once the runtime finishes using the buffer, the next call to `Step` returns the receipt to `urex` and finishes with `true`. The peer receives exactly one frame. [Framed TCP sender](examples/framed/README.md) · [Handoff test](examples/framed/send_test.go)

## Multiplayer examples

A game can span many rounds. Players may join or leave, and a new worker may take over in the middle of a turn. The examples below show how to check these changes. Run them from the [repository root](#from-source) with the CLI built from that checkout. [Tooling guide](tooling.md) · [Example index](examples/INDEX.md)

| Task | Examples |
| --- | --- |
| Continue a match | [Play a series of kicks](#play-a-series-of-kicks) · [Replace the striker’s program](#change-a-player-during-a-round) |
| Manage a lobby | [Link 15 participants](#link-a-multiplayer-lobby) · [Plan arrivals and departures](#when-players-join-and-leave) |
| Work with limited information | [Resume a score review](#state-retained-across-handoffs) · [Choose a safe exit](#choose-an-exit-with-one-bit) |
| Follow a message | [Replay a turn](#replay-both-sides-of-a-turn) · [Recover a lost reply](#recover-a-lost-reply) · [Send over TCP](#run-the-sender-on-urex) |

### Play a series of kicks

Return to the penalty kick and [play a series](realization/roles.md#carry-a-decision-into-the-next-turn). The [keeper](examples/penalty-kick/series/keeper.koto) switches sides after a goal and the [striker](examples/penalty-kick/series/striker.koto) after a save. In the keeper’s `repeat` session, `become` carries the chosen direction into the next turn.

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

Check the keeper, then link the three roles to see how the series repeats.

```sh
series=examples/penalty-kick/series
koto fmt -check "$series/keeper.koto"
koto check -json "$series/keeper.koto"
koto link -repeat "$series/series.json"
```

The link report shows a four-kick `period` in which goals and saves alternate. All three roles then return to their starting instructions.

The keeper is ready to dive right again, just as at kickoff. A [replacement that counts goals modulo four](realization/roles.md#move-to-the-state-reached-by-this-match) must distinguish those two moments because two goals have been scored. For this pair of programs, `koto relocate -history` derives a table that the host follows from kickoff. The host needs just one extra bit alongside the instruction address.

In [Beacon](examples/beacon/README.md), the referee sends `Award` to the first eligible claimant and remembers the winner until the round expires. If the winner tries again, the reply is `Receipt`. The other player gets `Refused`.

### Change a player during a round

A program change can also affect a single kick. The [original striker](#generate-server-and-client-code) and the [practice striker](examples/penalty-kick/practice.koto) take the same shot, but the practice version always returns `true`, even after a save. When can it safely take over?

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
```

The [resume table](realization/endpoint-ir.md#resume-in-another-layout) is `[null,null,2,3,null,null]`. At addresses 2 and 3, the striker already knows it scored, so the practice version can [resume at the same address](examples/penalty-kick/README.md#change-a-player-during-a-round). A `null` entry means the two programs alone cannot establish that a switch is safe.

At address 1, the striker is still waiting. The referee may already have queued a reply. If it confirms that the queued verdict is a goal, `koto link -replace` can justify a switch even here. Run the [WebAssembly example](examples/penalty-kick/README.md#switch-with-a-queued-verdict) with Node.js.

```sh
node examples/penalty-kick/queued-verdict.mjs
```

The last three lines show which striker finished each kick and what it returned.

```text
goal: switched, returned true
goal-without-report: kept original, returned true
save: kept original, returned false
```

The first two shots both score. Only the first run supplies the report that allows the switch.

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

### When players join and leave

The lobby has a fixed roster. In the [gallery](realization/discovery.md), Pip wants to keep the same guide as Aya and Bo leave and Cy joins. Both the initial and final rosters guarantee Pip a guide from Grove. The order of events matters. If Cy joins first, Pip could briefly be paired with Lantern.

```sh
koto link -discover examples/gallery/handoff.json examples/gallery/pair.json
```

Koto puts Aya’s departure in `handoff.wait_for` and Cy’s arrival in `handoff.hold`. Under this plan, Cy can join as soon as Aya leaves. Bo can leave at any time. [Replay the changes](realization/discovery.md#did-the-host-follow-the-plan) with `-applied` and read `applied.enabled` to see what the host can do next.

### State retained across handoffs

What a worker needs to remember depends on who can take over next. In a [score review](examples/lobby/README.md#choosing-a-referee-at-handoff), the inspector always calls `inspect`. It can forget the reply count if the review stays with it. To hand the review back to either referee, it needs that count. One referee repeats `camera, score` and the other repeats `camera, camera, score`.

The two cycles line up every six replies. Given the [allowed handoffs](examples/lobby/referee/routes.json), Koto derives that the inspector must keep the reply count modulo six along with the current value. [How to read the result](examples/pure.md#keeping-a-review-ready-for-another-move)

### Choose an exit with one bit

One of three exits is closed. A player can see only whether the east exit is closed. If it’s open, east is the only safe choice in both possible layouts. If it’s closed, north and west are both open. The [player](examples/ports/exit.koto) uses `choose` to pick the first safe route in the declaration `East | North | West`.

```sh
koto check examples/ports/exit.koto
koto trace -events examples/ports/exit-closed.json examples/ports/exit.koto
```

In the [recorded turn](examples/ports/exit-closed.json), east is closed. The first send returns `wouldBlock`. Worker 1 takes over and sends `North`. The report shows `"returned": 1` because routes are numbered from zero. [Try sending `West` instead](realization/ports.md#choose-from-one-observation).

### Replay both sides of a turn

In the next example, a [player](examples/ports/player.koto) sends `Play(Turn(Scout, true))` and then hands the buffer to the [court](examples/ports/court.koto). The court’s reply, `Scout`, confirms the move but reveals nothing about the ready bit. Replay the [recorded calls](realization/ports.md#check-a-running-game) to check both fields and the transfer of ownership.

```sh
koto link -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

Each action allows two retries. The `execution.roles` report shows seven polls for the player and six for the court. [Stop after six player events and two court events](realization/ports.md#which-call-can-commit-next). The court already knows the move, but the player must still wait for request 7 to finish before handing over the buffer.

A new worker may take over while requests are pending. In the [scoreboard example](realization/ports.md#derive-a-handoff-table), `koto trace -updates` builds a table for the sender and identifies which updates the new worker needs. The host chooses the [transport](realization/network.md). The same tables work over a pipe, a bounded session queue and TCP.

A reply sent before a handoff can still arrive afterward. In the [two-player example](examples/ports/handoff.md#follow-replies-after-the-cut), `live.json` lists the messages each delivery report could refer to. Run `koto handoff -monitor monitor.go live.json` to generate a Go monitor that tracks which earlier replies can still arrive.

## Platform support

The first round runs locally with Go and Lean. It needs no network server. The browser examples use Node.js 24 to exercise TypeScript and WebAssembly outside a browser. The [live Go examples](examples/framed/README.md#run) use `urex` on Linux 6.18 or newer with `io_uring` enabled.

## Read the specification

The specification separates what Koto checks from what the host must provide. For a finite endpoint built from sequences and branches, Lean checks that the source and the graph offer the same actions and return the same values when given the same replies. For [recurring roles](realization/roles.md#checking-a-cycle), the comparison covers every finite sequence of polls.

The host schedules participants, performs I/O, and tracks outstanding loans. A bound on the number of polls depends on the host’s retry budget. To establish a wall-clock deadline, you also need bounds on how long each poll takes and how long each participant waits to run.

A replacement endpoint can resume at a checked instruction while the original I/O owner handles outstanding requests. Given a fixed sequence of events on each execution lane, Koto can derive how far each lane must advance before the host can release a shared buffer.

The [validation guide](validation.md#full-acceptance) explains how to check the distribution. For each guarantee, the references below identify the supported language features and the assumptions it depends on.

| Topic | Further reading |
| --- | --- |
| Language | [Language overview](KOTO.md) · [Kernel](kernel.md) · [Notation](notation.md) · [Proofs and assumptions](correspondence.md) |
| Execution | [Handoff and I/O custody](realization/execution.md#worker-retries-at-a-surviving-custodian) · [Release order](realization/retirement.md) · [Receipt checks](realization/causality.md) |
| Code generation | [Portable targets](realization/endpoint-ir.md) · [A utility that calls host functions directly](examples/pure.md#native-calls) |
| Checks and limits | [Validation](validation.md) · [Polling bounds](realization/progress.md) · [Architecture](architecture.md) · [Proof obligations](metatheory/properties.md) · [Repository index](INDEX.md) |

## License

[MIT](LICENSE). © 2026 Robin He and [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
