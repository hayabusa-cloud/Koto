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

In a [penalty kick](#a-two-player-penalty-kick), the striker and keeper tell the referee which way they moved. The referee owes each player a verdict. Miss one reply and a player keeps waiting. Send conflicting replies and one player sees “Goal” while the other sees “Save.”

You write one program per participant. Each program, called an *endpoint*, describes the messages it exchanges, their order, and the resources it owns. With just the referee’s endpoint, `koto check` can catch the missing reply.

Conflicting replies are harder to spot. Both have the right type, `Bool`. Link the three endpoints with `koto link` to see all four messages and [check each verdict against the shot and the dive](#compare-the-verdicts) before starting a server.

Those same endpoints become [server and client code](#generate-server-and-client-code). The generated code decides when to send, wait, or close. Your application performs the I/O and reports when each operation completes. The [network example](#generate-a-go-service-and-two-clients) connects TypeScript and WebAssembly clients to a Go service using `urex`, the I/O runtime from [code.hybscloud.com](https://code.hybscloud.com/).

[Install](#installation) · [Play a round](#a-two-player-penalty-kick) · [Work with a coding agent](#work-with-a-coding-agent) · [Connect a host](#connect-an-endpoint-to-its-host) · [Explore the examples](#multiplayer-examples) · [Read the specification](#read-the-specification)

## Installation

Install Go 1.27 or newer and [elan](https://lean-lang.org/install/), the tool that manages Lean versions. Add Go’s executable directory (`GOBIN`, or `$(go env GOPATH)/bin` by default) to your `PATH`.

Koto uses Lean to verify program certificates. The first check can take several minutes while Lean builds Koto’s proof library. Enable caching to reuse compiled modules in later checks.

```sh
export LAKE_ARTIFACT_CACHE=true
```

### From source

For this walkthrough, build the compiler from the same checkout as the examples. Run these commands at the root of the [Koto repository](https://github.com/hayabusa-cloud/Koto).

```sh
elan toolchain install "$(cat lean-toolchain)"
GOWORK=off go install ./cmd/koto ./cmd/koto-validate
koto doctor
```

Try the [bundled round](examples/penalty-kick/round.json) before writing any code. The striker shoots left and the keeper dives right. In `messages`, the last two entries both carry `true` for a goal.

```sh
koto link -timeout 30m examples/penalty-kick/round.json
```

### CLI only

To try Koto without a checkout, install the published CLI in an empty directory.

```sh
go mod init example.com/koto-tools
go get code.hybscloud.com/koto/cmd/koto
GOWORK=off go install code.hybscloud.com/koto/cmd/koto
koto guide
```

Run the `elan toolchain install` command shown by `koto guide`, then run `koto doctor`. The guide walks you through a penalty kick using the commands supported by your installed CLI.

## A two-player penalty kick

The striker and keeper each choose left (`true`) or right (`false`). If they choose different sides, the striker scores. Both players should receive the same verdict, `true` for a goal or `false` for a save.

### Check one role

In a new directory, save the [referee’s endpoint](examples/penalty-kick/referee.koto) as `referee.koto`.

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

The first line is the referee’s *session type*. Read `?Bool` as “receive a Boolean” and `!Bool` as “send a Boolean.” After two receives and two sends, `end` allows the referee to close. The line `let goal = shotLeft != diveLeft;` supplies the scoring rule.

```sh
koto check -timeout 30m -json referee.koto
```

The [report](tooling.md#machine-readable-results) shows a Boolean result (`result_type` is `Bool`) and a closed session (`residual.HasSession` is `false`). Try dropping the first reply. This command sends the edited program to Koto through standard input, leaving the file intact.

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

Save the lineup as `round.json`. The `peers` list follows the referee’s four actions. The referee reads the striker’s direction first and replies to the striker first. Each player sends and receives once, so Koto can [infer the keeper](realization/linking.md#which-peers-follow-from-the-declarations) for both `null` entries.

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

Both checks pass. The referee sends two Booleans and each player receives one. To see the mistake, read `messages` in the link report. The first two values give the shot and dive. Compare the last two (`value.Bool` for each `recipient`) with the verdict those directions imply.

| Lineup | Shot / dive | Expected verdict | Striker receives | Keeper receives | Referee returns |
| --- | --- | --- | --- | --- | --- |
| `round.json` | Left / right | Goal (`true`) | `true` | `true` | `true` |
| `save.json` | Left / left | Save (`false`) | `false` | `false` | `false` |
| `split.json` | Left / left | Save (`false`) | `true` | `false` | `false` |

In `split.json`, the referee’s return value in `participants` is correct. The striker’s reply is wrong. Comparing the replies alone would still miss a referee who tells both players “Goal” after a save.

The [scoring test](examples/penalty-kick/round_test.go) covers the programs in `examples/penalty-kick/`. Run it from the repository root to check both replies and all three return values for all four combinations.

```sh
GOWORK=off go test -run '^TestPenaltyKick$' -v ./examples/penalty-kick
```

## Generate server and client code

Use the [source build](#from-source) for the commands below. If `koto check -h` omits `-target`, follow the compilation example in `koto guide` for your installed CLI.

Back in your working directory, compile the original referee to Go, the striker to TypeScript, and the keeper to WebAssembly. The output file extension selects the target.

```sh
koto compile -o referee.go referee.koto
koto compile -o striker.ts left.koto
koto compile -o keeper.wasm right.koto

koto check -target referee.go referee.koto
koto check -target striker.ts left.koto
koto check -target keeper.wasm right.koto
go build referee.go
```

`koto check -target` verifies each file and its certificate against the source. For [native clients](examples/penalty-kick/README.md#compile-the-striker-for-a-client), use `.cs` for C# or `.hpp` for a C++17 header.

`go build` compiles the referee as a package. Your server supplies the I/O loop. If you also generate the players in Go, give each participant a separate package. All three define `KotoOffer` and `KotoNext`.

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

### Wait for the verdict

The striker’s host is the application that runs its endpoint. Starting at address 0, it reads the next action with `KotoOffer(pc)` and reports the outcome with `KotoNext(pc, committed, received)`. In [this layout](realization/endpoint-ir.md#project-to-a-host-driven-target), the striker waits for the verdict at address 1.

A zero in `received` could mean “Save” or “still waiting.” The `committed` bit tells them apart.

| Receive | Call | Next address | Next step |
| --- | --- | ---: | --- |
| Pending | `KotoNext(1, 0, 0)` | 1 | Wait for the verdict |
| Goal | `KotoNext(1, 1, 1)` | 2 | Close and return `true` |
| Save | `KotoNext(1, 1, 0)` | 4 | Close and return `false` |

<details>
<summary>Try both clients with Node.js 24</summary>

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

</details>

## Work with a coding agent

Reuse the player programs in a two-room puzzle. Each player still sends one choice and waits for a decision. Only the gate needs to know which pairs open the door.

Give the agent [one rule](intake.md#give-a-coding-agent-one-decision), `left.koto` and `right.koto`. Ask it to read the project instructions and run `koto guide` for the [Koto workflow](AGENTS.md). If the project has no `AGENTS.md` yet, save the guide there.

```sh
koto guide > AGENTS.md
```

> Each player chooses Sun (`left.koto`, `true`) or Moon (`right.koto`, `false`). Open the first door only when both symbols match. Send the decision to both players and return it. Use `true` for open.
>
> Write `gate.koto` and run `koto check -json gate.koto`. Link all four pairs of choices with `koto link`. Check both replies and all three return values against the rule. Fix any mismatch in Koto.
>
> Export and verify the endpoint graphs with `koto ir` and `koto ir -check`. Compile the gate to Go and both choices to TypeScript and WebAssembly. Replay all four cases with the generated code.

The second door opens when the symbols differ. Have the agent change one line in a copy of the first gate, check all four pairs again, and regenerate only the Go code.

```diff
-let open = sunA == sunB;
+let open = sunA != sunB;
```

The [two-room example](examples/penalty-kick/gate.md) reads the [first room’s gate](examples/penalty-kick/gate.koto) and creates the second version in a temporary directory. Leave the example file unchanged. Run the script from the repository root with Node.js 24 and `koto` on your `PATH`.

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

Look for `first sun sun open` and `second sun sun closed`. All four outcomes reverse. Only the Go gate changes. Both rooms use the same TypeScript and WebAssembly clients.

## Connect an endpoint to its host

The host chooses the transport, identifies the peer, and keeps track of pending I/O. Koto can expose the next action to your host, call existing Go methods directly, or generate a Go service for a linked protocol.

| Starting point | Command | Generated code |
| --- | --- | --- |
| One endpoint | `koto compile` | An endpoint your host drives one action at a time |
| A Go host with existing I/O methods | `koto compile -binding host.json -host .` | A [`Step` method](#from-a-message-to-a-go-method) that calls those methods directly |
| A linked `protocol` role | `koto link -protocol -role` | An [endpoint that can check both the sender and the exchange](#generate-a-go-service-and-two-clients) |
| A linked role on `urex` | Add `-transport framed` or `-transport stream` | A Go command by default, or an importable package with `-package` |

Run the remaining examples from the [repository root](#from-source). The [host guide](AGENTS.md#install-the-host-runtime) covers the Go runtime dependencies.

### From a message to a Go method

When can the referee reuse the buffer that held a verdict? The player may have read every byte while the runtime still needs the buffer. This [sender](examples/framed/send.koto) makes closing the output and releasing the buffer separate steps.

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

When `Framed.TrySend` accepts a frame, the host gets a receipt. Once `urex` releases the buffer, the host returns the receipt to free the record slot. If `Step` reports `iox.ErrWouldBlock`, the [saved address](examples/framed/README.md#what-to-retry) tells the worker which operation is still pending.

| Address | Why the endpoint is waiting | What to retry |
| ---: | --- | --- |
| 0 | The only record slot still belongs to an earlier frame. | Send the verdict once the host returns the earlier receipt. |
| 2 | The verdict was accepted and its buffer is still in use. | Return the receipt for this frame. |

The [loopback test](examples/framed/send_test.go) deliberately encodes `true` as 8,193 bytes so the last byte occupies a separate block. It pauses after the peer has read the frame and before the runtime handles the final completion. A new worker resumes at address 2 with access to the original I/O owner. It returns the receipt without sending the verdict again.

<details>
<summary>Run the sender on Linux and compare it with handwritten Go</summary>

On Linux 6.18 or newer with `io_uring` enabled, compare the generated and handwritten senders over loopback TCP. The race detector needs a C compiler. [Build and verify the sender from its graph](examples/framed/README.md#build-from-the-instruction-graph)

```sh
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestFramed(ReceiptReuse|Send)$' -v .
```

In `TestFramedReceiptReuse`, the host returns the previous receipt and the sender retries at address 0. The new frame uses the same slot. A copy of the old receipt can no longer release it.

</details>

### Carry a key between visits

A dungeon admits party members for only a few seconds. A player who arrives with a key during that window gets in, even if the reply arrives late. An early visitor keeps the key for next time.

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

The [room](examples/framed/gate/room.go) uses `tempo` to track party membership and the entry window. On arrival, [`NewVisit`](examples/framed/gate/gate.koto) records eligibility in `mayEnter`. The room passes that visit through `sess`. The [Go host](examples/framed/gate/host.go) uses `takt` to submit the suspended `kont` operation to `urex`. A busy send slot leaves the same decision pending.

The first command checks both laws and confirms that the gate takes [at most two internal steps in a row](realization/roles.md#bound-internal-work). The second runs the [live test on Linux](examples/framed/README.md#run).

```sh
koto check -max-silent 2 examples/framed/gate/gate.koto
GOWORK=off go -C examples/framed test -race -count=1 -run '^TestGate$' -v .
```

The [test](examples/framed/gate_test.go) holds the first receipt until the entry window closes during the second visit. The player sees **closed, open, closed**. The second reply arrives late, but the player qualified on arrival and spent the saved key. The third visit requires another one. [Compile the gate and check the rule](examples/framed/README.md#carry-a-key-between-visits)

## Generate a Go service and two clients

Ada and Bo both claim the last item. The [table service](examples/framed/testdata/award/table.koto) gives priority to the north seat, regardless of which request arrives first. With [Ada in the north and Bo in the south](examples/framed/testdata/award/round.json), both clients should see `Won(Ada)`.

On Linux, generate all three roles from one lineup. The [Go package](realization/ports.md#run-a-role-inside-a-go-service) uses `urex.Framed`. The TypeScript and WebAssembly clients leave [transport selection](realization/ports.md#bind-a-custom-transport) to their hosts.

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

Both replies carry the same value. To deliver the right one, the host identifies the sender from the connection and supplies the exchange number. Ada’s client expects exchange 2 from the table. Exchange 3 belongs to Bo.

<details>
<summary>Try the wrong exchange, the wrong sender, and the expected reply</summary>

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

</details>

### Recover a lost reply

Now suppose the table has decided who won, but its first reply is lost while the I/O runtime still holds the buffer. A new worker must deliver that decision without awarding the item twice.

The host reports the calls and deliveries so far. `koto link` uses that history to [plan the remaining work](realization/ports.md#plan-a-route-change). If the runtime keeps the original frame until both replies arrive, the host needs [at least two buffer slots](examples/framed/README.md#check-the-cost-of-the-retry). One holds the original frame. The other carries Bo’s reply, then Ada’s retry.

The [live example](examples/framed/README.md#retry-an-award-on-a-new-route) runs that schedule on a Go server with TypeScript and WebAssembly clients. It requires Node.js 24 and the [Linux I/O setup](examples/framed/README.md#run).

```sh
sh examples/framed/award.sh
```

Both clients report that Ada won. Swap the seats and both report that Bo won. In either case, the original I/O owner returns the first buffer only after it processes the final completion.

You can also [generate all three roles in Go](examples/framed/README.md#generate-the-table-and-both-players). The command `sh examples/framed/native.sh` runs the same round over framed messages and again over a byte stream.

## Multiplayer examples

In the [lobby](examples/lobby/README.md#checking-a-recorded-room), eight players vote on whether to start a match. Six tables combine the votes in pairs. One referee announces the decision. Replay a recorded round to check 28 messages and six worker handoffs across all 15 participants.

The same roles can exchange ballots over [bounded queues](examples/lobby/README.md#bounded-session-transport). If a queue fills up, the worker keeps the pending send and resumes it when space opens. The [Go host](examples/lobby/wire/port.go) uses `tempo` to track session progress and ballot ownership together. A `cove` guard allows release only when the session has closed and the host still owns the ballot buffer.

| Question | Example |
| --- | --- |
| Has the referee seen the next dive? | [Inspect the queues](examples/penalty-kick/README.md#which-messages-are-still-in-flight) and [size each route](realization/linking.md#buffered-delivery). |
| Can a new striker take over before the reply arrives? | [Use a queued verdict to justify a switch](examples/penalty-kick/README.md#switch-with-a-queued-verdict). |
| What must the next worker remember? | [Count goals across kicks](realization/roles.md#move-to-the-state-reached-by-this-match) or [resume a score review](examples/pure.md#keeping-a-review-ready-for-another-move). |
| Can the rules change after an award? | [Change the tie breaker](examples/framed/README.md#change-a-tie-breaker-during-play) or [reroute a 64-player game](examples/framed/README.md#change-routes-with-an-award-in-flight) while replies are in flight. |
| Who can join next? | [Keep a visitor’s guide as the roster changes](realization/discovery.md). |
| What can one player decide alone? | [Choose a safe exit with one bit of information](realization/ports.md#choose-from-one-observation). |
| Which operations are still pending? | [Replay both sides of a turn](realization/ports.md#check-a-running-game), [inspect a buffer loan](examples/branching/README.md#inspect-the-remaining-source), or [track late replies](examples/ports/handoff.md#follow-replies-after-the-cut). |

[All examples](examples/INDEX.md) · [CLI reference](tooling.md#workflow) · [Follow a ballot through the Go runtime](rules/runtime/packages.md#follow-one-ballot)

## Read the specification

The specification separates what Koto checks from what the host must provide. For a finite endpoint built from sequences and branches, Lean checks that the source and the graph offer the same actions and return the same values when given the same replies. For [recurring roles](realization/roles.md#checking-a-cycle), the comparison covers every finite sequence of polls.

[Two versions of a voting endpoint](realization/branching.md#when-the-release-order-matters) show why the host matters. Both echo the player's vote. After a `false` vote, one releases the right buffer first and the other starts with the left. If I/O still holds the left buffer, only the first version can complete its next action. [What can each side observe?](realization/finite-contract.md)

The host schedules participants, performs I/O, and tracks outstanding loans. A bound on the number of polls depends on the host’s retry budget. To establish a wall-clock deadline, you also need bounds on how long each poll takes and how long each participant waits to run.

The [in-memory exchange](examples/compiler/README.md#follow-one-exchange) compares a generated Go `Step` method with a handwritten one. On the tested Go toolchain, the two methods have identical instruction bytes and relocations. The generated endpoint completes the four actions without heap allocations. [Reproduce the comparison](examples/compiler/README.md#reproduce-cost-checks) for this host and polling schedule.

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
