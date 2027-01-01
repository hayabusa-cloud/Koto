# Koto

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/koto.svg)](https://pkg.go.dev/code.hybscloud.com/koto)
[![CI](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/ci.yml)
[![Benchmarks](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml/badge.svg?branch=main)](https://github.com/hayabusa-cloud/Koto/actions/workflows/benchmarks.yml)
[![Go coverage reports](https://img.shields.io/badge/Go_coverage-reports-2f6f9f.svg)](validation.md#go-statement-coverage)
[![CLI reference](https://img.shields.io/badge/Koto-CLI_reference-425466.svg)](tooling.md#workflow)
[![Go 1.27+](https://img.shields.io/badge/Go-1.27%2B-00ADD8.svg)](go.mod)
[![MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

**English** | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Compile multiplayer protocols to Go, C#, C++17, TypeScript, and WebAssembly.

## Overview

Koto is a typed intermediate representation (IR) and compiler for composing multiplayer protocols over completion-driven I/O.

Start with one participant. Its program, called an *endpoint*, describes the messages it sends and receives, their order, and the resources it owns. You can check each endpoint on its own, then link the endpoints to play a round without setting up a server.

Consider a [penalty kick](#a-two-player-penalty-kick). `koto check` can catch a missing reply from the referee before you write either player’s program. The referee could still tell the striker “Goal” and the keeper “Save.” Both replies are valid Booleans. Use `koto link` to trace the shot, the dive, and the two replies, then [compare each verdict with the scoring rule](#compare-the-verdicts).

Once the round plays as intended, Koto can [generate server and client code](#generate-server-and-client-code) from the same endpoints. The generated code decides what to send and when to wait. Your application handles the I/O. In the [network example](#generate-a-go-service-and-two-clients), TypeScript and WebAssembly clients compete for the last item through a Go service running on `urex`, the I/O runtime from [code.hybscloud.com](https://code.hybscloud.com/).

[Install Koto](#installation) · [Play a round](#a-two-player-penalty-kick) · [Work with a coding agent](#work-with-a-coding-agent) · [Connect a host](#connect-an-endpoint-to-its-host) · [More examples](#multiplayer-examples) · [Specification](#read-the-specification) · [Platforms](#platform-support)

## Installation

Install Go 1.27 or newer and [elan](https://lean-lang.org/install/), the tool that manages Lean versions. Add Go’s executable directory (`GOBIN`, or `$(go env GOPATH)/bin` by default) to your `PATH`.

Koto uses Lean to check each program’s certificate. The first build can take several minutes. To reuse the proof library on subsequent runs, set this variable before installing Koto by either method below.

```sh
export LAKE_ARTIFACT_CACHE=true
```

### CLI only

To try the penalty kick without cloning the repository, install the published CLI in an empty directory. For the full walkthrough, [build from source](#from-source) so the CLI matches the examples.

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

Try the [bundled round](examples/penalty-kick/round.json) before writing any code. The striker shoots left and the keeper dives right. In `messages`, the last two entries both carry `true` for a goal.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

## A two-player penalty kick

The striker shoots left and the keeper dives left. Both players should see “Save.” If the keeper dives right instead, both should see “Goal.”

### Check one role

Each player sends a direction (`true` for left, `false` for right). The referee replies with a verdict (`true` for goal, `false` for save). Start in a new directory and save the [referee’s program](examples/penalty-kick/referee.koto) as `referee.koto`.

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

The first line is the referee’s *session type*. Read it from left to right. Each `?Bool` means “receive a Boolean” and each `!Bool` means “send a Boolean.” At `end`, the referee can close the session.

The striker scores when the directions differ. The referee computes `goal` once with `shotLeft != diveLeft`, sends it to both players, and returns it.

Check the referee before writing either player’s program. Use `-json` for a [structured report](tooling.md#machine-readable-results).

```sh
koto check -timeout 30m -json referee.koto
```

The report shows that the referee closes the session (`residual.HasSession` is `false`) and returns a Boolean (`result_type` is `Bool`).

Now omit the first reply without editing the file. The final `-` reads the modified program from standard input.

```sh
sed '5d' referee.koto | koto check -
```

Koto reports `close requires the end session`. The referee still owes one reply.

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

The referee’s session type calls for two incoming Booleans. Which one represents the shot? The lineup assigns a program to each role and tells Koto whose message comes first. Save it as `round.json` beside the three programs.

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

What if the referee sends both replies but gets one wrong? Replay the save with a copy of the referee that always tells the striker “Goal.”

```sh
sed '5s/send goal;/send true;/' referee.koto > split.koto
sed 's/referee[.]koto/split.koto/' save.json > split.json
koto check split.koto
koto link split.json
```

Both commands succeed. `koto check` confirms that the referee sends two Booleans in the required order. `koto link` shows that each player receives one. To check the scoring rule, look at the values in the link report.

Read the shot and dive from the first two entries in `messages`. If the directions match, both replies should be `false`. Otherwise, both should be `true`. In the last two entries, check `value.Bool` for each `recipient`. The referee’s own return value appears in `participants`.

| Lineup | Shot / dive | Expected verdict | Striker receives | Keeper receives | Referee returns |
| --- | --- | --- | --- | --- | --- |
| `round.json` | Left / right | Goal (`true`) | `true` | `true` | `true` |
| `save.json` | Left / left | Save (`false`) | `false` | `false` | `false` |
| `split.json` | Left / left | Save (`false`) | `true` | `false` | `false` |

In `split.json`, the referee returns the correct verdict but sends the striker the wrong one. Comparing the replies catches the disagreement. Checking each reply against the shot and dive also catches a referee who tells **both** players “Goal” after a save.

The [scoring test](examples/penalty-kick/round_test.go) compares both replies and all three return values with `shotLeft != diveLeft` for all four combinations of shot and dive. To run it against the bundled programs, use `GOWORK=off go test -v ./examples/penalty-kick` from the repository root.

## Generate server and client code

Now compile the three programs from `round.json` for different platforms. Use Go for the referee on the server, TypeScript for the striker, and WebAssembly for the keeper. The extension of each output file selects the target.

```sh
koto compile -o referee.go referee.koto
koto compile -o striker.ts left.koto
koto compile -o keeper.wasm right.koto

koto check -target referee.go referee.koto
koto check -target striker.ts left.koto
koto check -target keeper.wasm right.koto
go build referee.go
```

For each endpoint, `koto check -target` verifies the generated file and its proof against the Koto source. The application that runs the endpoint is its *host*. The host chooses the connection, performs the I/O, and tells the endpoint when it can advance.

| Target | Using the generated code |
| --- | --- |
| Go server | `referee.go` defines an `endpoint` package. `go build` checks that it compiles. Your server supplies the I/O loop. |
| Browser | Import the JavaScript compiled from `striker.ts` or load `keeper.wasm` directly. Give each player the referee’s reply and display the verdict it returns. |
| [Native client](examples/penalty-kick/README.md#compile-the-striker-for-a-client) | Choose an output file ending in `.cs` for C# or `.hpp` for a C++17 header. |

### Export a portable endpoint

A `.koto` file is enough to generate code. If two clients need the same instruction addresses, export the endpoint once with `koto ir`. The resulting `.kir` file holds the source and its instruction graph. Keep `striker.kir` with its certificate, `striker.kir.proof.lean`.

```sh
koto ir -o striker.kir left.koto
koto ir -check -o striker.kir left.koto
```

`koto ir -check` verifies the graph and its certificate against the exact source text. One source can have [several valid layouts](realization/endpoint-ir.md#check-an-installed-layout). To use this one for both TypeScript and WebAssembly, compile the striker twice from `striker.kir`.

```sh
koto compile -o replay.ts striker.kir
koto compile -o striker.wasm striker.kir
koto check -target replay.ts striker.kir
koto check -target striker.wasm striker.kir
cmp striker.ts replay.ts
```

Here `cmp` prints nothing. The two TypeScript files are identical byte for byte. Their [certificates](realization/endpoint-ir.md#project-to-a-host-driven-target) identify different inputs, `left.koto` for `striker.ts` and `striker.kir` for `replay.ts`.

## Work with a coding agent

You can reuse both player programs in a different game. Each sends one Boolean and waits for one in return. This time, each player chooses Sun or Moon. A gate opens when their choices match.

Give the agent [one decision to implement](intake.md#give-a-coding-agent-one-decision) and the two programs it needs to work with, [`left.koto`](examples/penalty-kick/left.koto) and [`right.koto`](examples/penalty-kick/right.koto). Ask it to read the project instructions and run `koto guide` for the [Koto workflow](AGENTS.md).

If the project has no `AGENTS.md` yet, you can save the guide there.

```sh
koto guide > AGENTS.md
```

Give the agent a small, testable task.

> Each player chooses Sun (`left.koto`, `true`) or Moon (`right.koto`, `false`). Open the gate when the symbols match and keep it closed when they differ. Send both players the same decision and return it from the gate. Use `true` for open.
>
> Write `gate.koto` first. Run `koto check -json gate.koto`, then use `koto link` to try all four pairs of symbols. Check both replies and all three return values against the rule. Fix any discrepancy in the Koto source.
>
> Export the `.kir` graphs with `koto ir` and verify them with `koto ir -check`. Use `koto compile` to generate a Go gate and clients in TypeScript and WebAssembly. Build both choices for each client and replay all four cases with the generated code.

Now add a second room.

> In the second room, open the gate when the symbols differ and keep it closed when they match. Reuse both clients and rerun all four cases.

Only [the gate](examples/penalty-kick/gate.koto) sees both choices. The entire rule change fits on one line.

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

The players still send one choice and receive one decision. The agent can link the revised gate with the saved player graphs, check all four cases, and regenerate just the Go gate. If a case fails, give the agent the choices, the expected result, and the messages from that run. The generated client code can stay out of the prompt.

From the repository root, run the [two-room puzzle](examples/penalty-kick/gate.md) with Node.js 24 and `koto` on your `PATH`.

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

Look for `first sun sun open` and `second sun sun closed`. All four outcomes reverse. Only the Go gate changes. Both rooms use the same TypeScript and WebAssembly clients.

## Connect an endpoint to its host

The host connects the participants. In the penalty kick it chooses a peer for each send and receive. For a linked protocol, Koto can generate endpoints that check the sender and the exchange number. In Go, the generated code can also call your I/O methods directly.

| Starting point | Command | Generated code |
| --- | --- | --- |
| One endpoint | `koto compile` | An endpoint your host drives one action at a time |
| A Go host with existing I/O methods | `koto compile -binding host.json -host .` | A [`Step` method](#from-a-message-to-a-go-method) that calls those methods directly |
| A linked `protocol` role | `koto link -protocol -role` | An [endpoint that can check both the sender and the exchange](#generate-a-go-service-and-two-clients) |
| A linked role on `urex` | Add `-transport framed` or `-transport stream` | A Go command by default, or an importable package with `-package` |

### Wait for the verdict

Return to the two versions of the striker generated from `striker.kir`. For this graph, all five targets expose [the same two functions](realization/endpoint-ir.md#project-to-a-host-driven-target). Starting at address 0, the host calls `KotoOffer(pc)` to read the next action or return value. After each I/O attempt, `KotoNext(pc, committed, received)` gives the next address.

At address 1 in `striker.kir`, the instruction `["branch",2,4]` waits for the verdict. A `0` in `received` alone is ambiguous. Did the keeper save the shot, or is the striker still waiting? Check `committed` first.

| Receive | Call | Next address | Next step |
| --- | --- | ---: | --- |
| Pending | `KotoNext(1, 0, 0)` | 1 | Wait for the verdict |
| Goal | `KotoNext(1, 1, 1)` | 2 | Close and return `true` |
| Save | `KotoNext(1, 1, 0)` | 4 | Close and return `false` |

In the directory where you built `replay.ts` and `striker.wasm`, try all three calls with Node.js 24. Both versions print `1 2 4`.

```sh
node --input-type=module <<'JS'
import { readFile } from 'node:fs/promises'
import * as striker from './replay.ts'

const { instance } = await WebAssembly.instantiate(await readFile('striker.wasm'))
for (const { KotoNext } of [striker, instance.exports]) {
  console.log(KotoNext(1, 0, 0), KotoNext(1, 1, 1), KotoNext(1, 1, 0))
}
JS
```

The host chooses the connection and tracks the bytes transferred. The striker only needs to know whether the reply arrived and what value it carried.

### Bind actions to Go methods

A binding maps each action to a Go method on the host. Koto generates `Step` to call these methods in the order the endpoint specifies.

For example, the referee’s `koto check -json` report lists `recv.bool`, `send.bool`, and `close` under `required_bindings`. The `go_signatures` field gives the Go method signature for each operation.

In the [multiplayer lobby](examples/lobby/README.md#bounded-session-transport), for example, you can switch from TCP to bounded queues. That changes how the host waits for a ballot. The same generated programs still decide whether play can begin.

Run the examples from the [repository root](#from-source). Choose an [in-memory host](#check-a-program), a [recorded exchange](#check-an-execution-trace), or a [TCP sender on `urex`](#run-the-sender-on-urex).

To follow a decision from the game rule to the socket, try the [dungeon gate](#carry-a-key-between-visits). It remembers whether the player qualified on arrival, even if the gate closes before the reply goes out.

[Install the host runtime](AGENTS.md#install-the-host-runtime) · [Follow a ballot through the Go runtime](rules/runtime/packages.md#follow-one-ballot) · [Go I/O packages](https://code.hybscloud.com/)

#### Check a program

This [endpoint](examples/compiler/exchange.koto) sends `true`, waits for an acknowledgment, closes its session, and releases its buffer.

```text
resource buffer payload;
session !Bool.?Unit.end;
send true;
recv Unit;
close;
release payload;
return true;
```

Here `?Unit` means the acknowledgment carries no data. After `close`, the endpoint still owns `payload`. The next action releases that buffer.

Before choosing a host, check which obligations remain when the endpoint returns.

```sh
koto check examples/compiler/exchange.koto
```

```text
checked examples/compiler/exchange.koto: 4 actions
at return: no resources, session none
```

Try removing both `close;` and `release payload;` in a copy. The report now reads `at return: buffer payload, session end`. The caller still owns the buffer and the session. At `end`, all messages have been exchanged, but the session is still open. After `close`, the report shows `session none`.

To see what the session declaration checks, copy the file and change `send true;` to `send ();`. Run `koto check` on the copy. It points to the changed line and reports `expected send Bool`. Here `()` is a value of type `Unit`.

#### Compile a program

The [binding](examples/compiler/host.json) maps each action to a method on the [in-memory Go host](examples/compiler/exchange/host.go). The commands below regenerate the Go file, Lean certificate, and JSON record of verification inputs. They then verify the generated code against the source and host before running the exchange.

```sh
GOWORK=off koto compile -binding examples/compiler/host.json -host examples/compiler/exchange \
  -o examples/compiler/exchange/exchange_koto.go examples/compiler/exchange.koto
GOWORK=off koto check -binding examples/compiler/host.json -host examples/compiler/exchange \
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

The [report](realization/execution.md#acceptance-and-output) records whether the endpoint has returned (`execution.source_done`) and whether all admitted I/O requests have finished (`execution.requests_drained`). Both are `true` here. In the [cancellation example](examples/execution/README.md#replay-the-cancellation), the endpoint can return while a cancellation request is still pending.

In a copy of the trace, change the last completion from `"more": false` to `"more": true` and replay it. Koto rejects `release payload` because request 7 still holds the buffer. [Trace format and loan checks](realization/execution.md)

What can change while the request still holds the buffer? [Pause just after `close`](examples/branching/README.md#inspect-the-remaining-source) and use `koto trace -edit` to compare three ways to finish the echo. Only one releases the buffer and returns the received value.

### From a message to a Go method

A player can read the verdict while the I/O runtime is still using the sender’s buffer. The [sender](examples/framed/send.koto) can close its output as soon as the host accepts the frame and release the buffer later.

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

`Framed.TrySend` returns a receipt when it accepts the frame. Closing the output prevents further sends. The host keeps the receipt until the runtime has finished using the buffer.

If a worker sees `iox.ErrWouldBlock`, the [saved address tells it what to retry](examples/framed/README.md#what-to-retry). At address 2, the worker retries the release without sending the verdict a second time.

| Address | Why the endpoint is waiting | What to retry |
| ---: | --- | --- |
| 0 | The only record slot still belongs to an earlier frame. | Send the verdict once the host returns the earlier receipt. |
| 2 | The verdict was accepted and its buffer is still in use. | Return the receipt for this frame. |

In `["release",0,3]`, `0` identifies `payload` and `3` is the next address on success. The call to `Step` that releases the buffer also returns `true` with `done` set.

#### Run the sender on urex

To make the wait visible, the [test host](examples/framed/host.go) encodes `true` as 8,193 bytes, each set to `1`. The last byte occupies a block of its own. This lets the [test](examples/framed/send_test.go) pause after the peer reads the verdict but before the runtime processes the final completion.

On Linux 6.18 or newer with `io_uring` enabled, compare the generated and handwritten senders over loopback TCP. The race detector needs a C compiler. [Build and verify the sender from its graph](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramed(ReceiptReuse|Send)$' -v .
```

In `TestFramedReceiptReuse`, the host returns the previous receipt and the sender retries at address 0. The new frame uses the same slot. A copy of the old receipt can no longer release it.

In `TestFramedSend`, the peer has read all 8,193 bytes while `Receipt.Return` still reports `ErrWouldBlock`. A new worker resumes at address 2 with access to the original I/O owner. After the final completion, `Step` returns the receipt. The peer receives the verdict once, and the test reports `records=0, receipts=0`.

[Framed TCP sender](examples/framed/README.md) · [Handoff test](examples/framed/send_test.go)

### Carry a key between visits

What if the game changes while a reply is waiting for a frame slot? Imagine a dungeon where each player can carry one key. Party members can spend a key to enter during a brief window. A player who arrives too early keeps the key.

The room checks eligibility when the player arrives. The [gate](examples/framed/gate/gate.koto) remembers whether the player has a key.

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

`serve` receives one `Visit`, sends `open`, and carries `keep` into the next turn. Koto checks both [laws](realization/roles.md#check-a-service) for all eight combinations of the key and the two visit fields. The first `reduce` evaluates to `Turn(false, true)`. The player finds a key and keeps it after being denied entry.

The second `reduce` produces `fn holding(v: Visit): Turn = Turn(v.mayEnter, !v.mayEnter);`. Once the player has a key, only eligibility affects the decision. The endpoint still receives both fields of `Visit`.

The [room](examples/framed/gate/room.go) uses `tempo` to track party membership and the entry window. When the player arrives, `NewVisit` in the [Go block](compiler.md#embedding-go) reads both conditions once and records the result in `mayEnter`. The room sends one `Visit` through `sess`. `ReceiveBool` returns `foundKey` first and saves `mayEnter` for the second read.

`koto compile` puts the Go declarations and the [generated method](examples/framed/gate/gate_koto.go) in one file. The method calls [`SendBool`](examples/framed/gate/host.go) to reply. The host uses `takt` to submit the pending `kont` operation to `urex`. If the slot is busy, `iox.ErrWouldBlock` leaves the reply pending. Even if the entry window closes, each retry uses the original decision.

After receiving `foundKey`, the gate binds the bit and tests it before asking for `mayEnter`. The first command checks that [two consecutive internal reductions](realization/roles.md#bound-internal-work) suffice throughout every visit, however long the I/O takes.

The second command runs the [loopback test](examples/framed/README.md#run) on Linux 6.18+ with `io_uring` enabled and a C compiler for the race detector.

```sh
koto check -max-silent 2 examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestGate$' -v .
```

The [test](examples/framed/gate_test.go) holds the first receipt until the entry window closes during the second visit. The player sees **closed, open, closed**. The second reply arrives late, but the player qualified on arrival and spent the saved key. The third visit requires another one. [Compile the gate and check the rule](examples/framed/README.md#carry-a-key-between-visits)

## Generate a Go service and two clients

Now put a Go service between two players. Ada and Bo both claim the last item. The [table](examples/framed/testdata/award/table.koto) gives priority to the north seat. With [Ada in the north and Bo in the south](examples/framed/testdata/award/round.json), Ada wins even if Bo’s claim arrives first.

Use that lineup to generate an [importable Go service](realization/ports.md#run-a-role-inside-a-go-service) and [both client endpoints](realization/ports.md#portable-linked-endpoints). The service uses `urex.Framed`, while each client host supplies its own transport.

On Linux, run these commands from the [repository root](#from-source). The temporary Go module uses the [same runtime dependencies as the framed sender](validation.md#check-the-go-modules). `GOWORK=off` keeps an enclosing workspace from changing the selected versions.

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

The table sends both players the same result, “Ada won.” How can Ada’s client tell which reply is hers?

The [link report](realization/ports.md#bind-a-custom-transport) gives each message an exchange number. The table sends Ada’s reply at instruction `3` and her client receives it at instruction `1`. Both refer to exchange `2`. Bo’s reply is exchange `3`.

In the same shell, use Node.js 24 to simulate three deliveries. Both replies in the schedule carry `Won(Ada)`, encoded as `1` in the `rank` field. Only the sender or the exchange number changes.

```sh
koto link -protocol "$round" > "$out/schedule.json"
(cd "$out" && node --input-type=module <<'JS'
import { readFileSync } from 'node:fs'
import { Endpoint } from './north.ts'

const { schedule } = JSON.parse(readFileSync('schedule.json', 'utf8'))
const sent = (from, to) => schedule.find(s =>
  s.role === from && s.peer === to && s.action.startsWith('send.'))

const bid = sent('north', 'table')
const toAda = sent('table', 'north')
const toBo = sent('table', 'south')
const table = bid.peer_code
const south = toBo.peer_code

const north = new Endpoint()
north.KotoCommitExchange(bid.exchange, table, 0)

const deliver = (reply, sender) =>
  north.KotoCommitExchange(reply.exchange, sender, reply.rank)

const wrongExchange = deliver(toBo, table)
const wrongSender = deliver(toAda, south)
const accepted = deliver(toAda, table)
console.log(wrongExchange, wrongSender, accepted)
JS
)
```

The output is `0 0 1`. The first reply comes from the table but belongs to Bo. The second carries Ada’s exchange number but comes from the south seat. Ada’s client keeps waiting in both cases. It advances only when the sender and exchange both match.

In a live game, the host reads the result from the message, identifies the sender from the connection, and gets the exchange number from the message or the original request. The [two-seat example](examples/framed/testdata/award/seats.mjs) uses one connection per player for one bid and one reply. Run `node examples/ports/channels.mjs` to see the exchange number travel with the result.

### Recover a lost reply

Now suppose the table has decided who won, but its first reply is lost while the I/O runtime still holds the buffer. A new worker must deliver that decision without awarding the item twice.

The host reports the calls and deliveries so far. `koto link` uses that history to [plan the remaining work](realization/ports.md#plan-a-route-change). If the runtime keeps the original frame until both replies arrive, the host needs [at least two buffer slots](examples/framed/README.md#check-the-cost-of-the-retry). One holds the original frame. The other carries Bo’s reply, then Ada’s retry.

The [live example](examples/framed/README.md#retry-an-award-on-a-new-route) runs that schedule on a Go server with TypeScript and WebAssembly clients. It requires Node.js 24 and the [Linux I/O setup](examples/framed/README.md#run).

```sh
sh examples/framed/award.sh
```

Both clients report that Ada won. Swap the seats and both report that Bo won. In either case, the original I/O owner returns the first buffer only after it processes the final completion.

You can also [generate all three roles in Go](examples/framed/README.md#generate-the-table-and-both-players). The command `sh examples/framed/native.sh` runs the same round over framed messages and again over a byte stream.

In the [64-player game](examples/framed/README.md#change-routes-with-an-award-in-flight), the host needs to change routes after eight players have learned that Ada won. Both proposed routes keep Ada as the winner. Only one preserves every exchange that has already taken place. Koto checks where each relay stopped to determine which route works and which messages are still due.

## Multiplayer examples

A game can span many rounds. Players may join or leave, and a new worker may take over in the middle of a turn. The examples below show how to check these changes. Run them from the [repository root](#from-source) with the CLI built from that checkout. [Tooling guide](tooling.md) · [Example index](examples/INDEX.md)

| Task | Examples |
| --- | --- |
| Continue a match | [Play a series of kicks](#play-a-series-of-kicks) · [Replace the striker’s program](#change-a-player-during-a-round) |
| Change a rule during play | [Choose a new tie breaker](realization/roles.md#change-a-rule-during-a-request) · [Honor an award while both sends are in flight](examples/framed/README.md#change-a-tie-breaker-during-play) |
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

Now pause just after the first goal. The keeper has sent the direction of the next dive. Has the referee received it? Replay [the three recordings](examples/penalty-kick/README.md#which-messages-are-still-in-flight) with one queue for each sender–recipient pair.

```sh
koto link -repeat -fifo -calls "$series/cut.json" "$series/series.json"
```

The report lists the keeper’s dive (`true` for left) in `in_flight`. One bit per queue suffices for these recordings. Run the command again without `-fifo` to require each send and its matching receive to happen together. Koto identifies the unmatched send as `role "keeper" action 3 (send to "referee")`.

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

Eight players can start a game only when everyone is ready. Six tables combine votes in pairs, and the referee sends the decision back down the tree. The [room description](examples/lobby/inferred.json) names the children of each table and the [referee](examples/lobby/referee/role.koto). Koto infers the remaining peers.

Use `koto link` to predict the vote. The Go host compares each message and return value with that prediction (`-expect`) and records the calls it makes (`-record-calls`).

```sh
room=$(mktemp -d)
koto link examples/lobby/inferred.json > "$room/expected.json"
GOWORK=off go -C examples/lobby run -mod=vendor . -network inferred.json \
  -expect "$room/expected.json" -record-calls "$room/calls.json" -rooms 1
```

```text
rooms=1 participants=15 messages=28 handoffs=6 all_ready=false
```

`player7` votes `false`, so all 15 participants return `false`. Each table hands its endpoint to another Go worker in the same process. To check what happened across those handoffs, replay the recorded calls against the same room description.

```sh
koto link -calls "$room/calls.json" examples/lobby/inferred.json
```

Lean checks who exchanged each vote, whether each send overlapped its matching receive, and whether each participant closed its session and released its ballot buffer. The `koto/checked-calls/1` report identifies the recording by its `calls_sha256` digest. [Replay a second recording with the same certificate](examples/lobby/README.md#checking-a-recorded-room)

Try [unanimous.json](examples/lobby/unanimous.json) in place of `inferred.json` in all three commands. The decision changes to `all_ready=true`. The room still exchanges 28 messages and completes six handoffs.

The same roles can exchange ballots over [bounded queues](examples/lobby/README.md#bounded-session-transport). If a queue fills up, the worker keeps the pending send and resumes it when space opens. The [Go host](examples/lobby/wire/port.go) uses `tempo` to track session progress and ballot ownership together. A `cove` guard allows release only when the session has closed and the host still owns the ballot buffer.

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
koto link -timeout 30m -protocol -max-noncommitting 2 \
  -calls examples/ports/calls.json examples/ports/pair.json
```

The `execution.roles` report shows seven polls for the player and six for the court. Each action allows two retries. In the [call log](examples/ports/calls.json), the first attempt to hand over the buffer stalls. A new worker retries the transfer. Both attempts carry `"exchange":1`. Whenever the host records an exchange number, Koto [checks it against the plan](realization/ports.md#record-and-replay-calls).

[Stop after six player events and two court events](realization/ports.md#which-call-can-commit-next). The court already knows the move. The player must still wait for request 7 to finish before handing over the buffer.

A new worker may take over while requests are pending. In the [scoreboard example](realization/ports.md#derive-a-handoff-table), `koto trace -updates` builds a table for the sender and identifies which updates the new worker needs. The host chooses the [transport](realization/network.md). The same tables work over a pipe, a bounded session queue and TCP.

A reply sent before a handoff can still arrive afterward. In the [two-player example](examples/ports/handoff.md#follow-replies-after-the-cut), `live.json` lists the messages each delivery report could refer to. Run `koto handoff -monitor monitor.go live.json` to generate a Go monitor that tracks which earlier replies can still arrive.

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

## Platform support

The first round runs locally with Go and Lean. It needs no network server. The browser examples use Node.js 24 to exercise TypeScript and WebAssembly outside a browser. The [live Go examples](examples/framed/README.md#run) use `urex` on Linux 6.18 or newer with `io_uring` enabled.

## License

[MIT](LICENSE). © 2026 Robin He and [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com/).
