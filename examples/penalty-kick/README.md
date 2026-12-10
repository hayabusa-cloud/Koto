# One penalty kick

The striker shoots left or right. The keeper chooses a side to defend. The
[referee](referee.koto) receives both choices, awards a goal when they differ,
and sends the decision to each player. A player sends `true` for left or
`false` for right. The referee replies `true` for a goal or `false` for a save.

From the repository root, check the referee on its own and then link one round.

```sh
koto check examples/penalty-kick/referee.koto
koto link examples/penalty-kick/round.json
```

The [round](round.json) assigns the [left choice](left.koto) to the striker
and the [right choice](right.koto) to the keeper. The referee's peer list,
`["striker", null, "striker", null]`, says to read the striker's choice first
and reply to the striker first. Each player sends one choice and receives one
verdict, so the referee's second receive and second send must involve the keeper.
The report lists `inferred_actions` as `[2, 4]` for the referee and `[1, 2]`
for each player.

| From | To | Value | Meaning |
| --- | --- | --- | --- |
| striker | referee | `true` | Shot left |
| keeper | referee | `false` | Dive right |
| referee | striker | `true` | Goal |
| referee | keeper | `true` | Goal |

Copy `round.json` beside the original, change the keeper's source in the copy
to `left.koto`, and link the copy.
Both choices now come from separate instances of the same program. The keeper
saves the kick, and all three participants return `false`. To exercise all
four rounds together, run `GOWORK=off go test -v ./examples/penalty-kick`.

To see why the round names the striker twice, try clearing one entry at a time
in a copy of the original peer list. Replacing the first `"striker"` with
`null` lets either player supply the first choice. Replacing the third entry
instead lets either player receive the first reply. Link each version to see
both candidate names at action 1 or action 3. [How Koto infers peers](../../realization/linking.md#which-peers-follow-from-the-declarations)

## Run the referee in Go

Compile the referee directly from its source. The [test host](testdata/referee_test.go) supplies both choices, reads the two replies, and checks the close and final result for every shot and dive.

```sh
out=$(mktemp -d)
koto target -o "$out/referee.go" examples/penalty-kick/referee.koto
cp examples/penalty-kick/testdata/referee_test.go "$out/"
GOWORK=off go test -v "$out/referee.go" "$out/referee_test.go"
```

## Compile the striker for a client

The [striker](left.koto) shoots left, waits for the referee’s verdict, and closes. Choose an output for the client that plays this role. Each command compiles the same player.

```sh
out=$(mktemp -d)
koto target -o "$out/Striker.cs" examples/penalty-kick/left.koto
koto target -o "$out/striker.hpp" examples/penalty-kick/left.koto
koto target -o "$out/striker.ts" examples/penalty-kick/left.koto
koto target -o "$out/striker.wasm" examples/penalty-kick/left.koto
```

The C# file exposes static methods on `KotoEndpoint`. In C++, include `striker.hpp` and call the functions in namespace `koto`. A browser client imports the JavaScript built from `striker.ts` or loads `striker.wasm` directly. In each client, `KotoOffer` tells the host when to send the shot. When the receive completes, the host passes the referee’s verdict to `KotoNext`. [Host calls](../../realization/endpoint-ir.md#project-to-a-host-driven-target)

## Change a player during a round

The practice striker returns `true` after every kick. It sends the same shot and receives the same verdict as the original. Where can a player already on the field switch versions and still return the result it owes? Compare the two programs. [Original striker](left.koto) · [Practice striker](practice.koto)

```sh
out=$(mktemp -d)
players=examples/penalty-kick
koto relocate -o "$out/resume.json" "$players/left.koto" "$players/practice.koto"
cat "$out/resume.json"
# [null,null,2,3,null,null]
```

Index the table with the original striker’s current address. After a goal it can switch at address 2, close, and return the promised `true`. After a save it owes its caller `false`, so the entry at address 4 is `null`. The entry at address 1 is also `null`. From the striker’s program alone, either verdict could arrive there. [What a resume entry proves](../../realization/endpoint-ir.md#resume-in-another-layout)

### Switch with a queued verdict

Leave the striker at address 1 and let the referee send its first reply. If a goal is already waiting in the striker’s queue, both versions will receive it, close, and return `true`. A queued save still distinguishes the versions. The original returns `false` and the practice striker returns `true`.

Run the three participants in WebAssembly with the installed `koto` and Node.js. The in-memory host follows the sender and recipient of each message in the linked round. The sending player or referee supplies the actual bit. While the striker’s queue is empty, its receive stays pending. A queued `false` completes that receive with a save. [Host source](queued-verdict.mjs)

```sh
node examples/penalty-kick/queued-verdict.mjs
```

| Round | What the linker may use at address 1 | Host action | Striker returns |
| --- | --- | --- | --- |
| Goal | One queued goal | Switch to the practice striker at address 1 | `true` |
| Same goal | No message disclosed | Keep the original | `true` |
| Save | One queued save | Keep the original | `false` |

In the directory printed by the example, `goal-change.json` asks for `"reports": {"referee": 1}`. The `1` counts messages. Koto derives the value from the linked round. Inspect the decision and the progress reports that justify it.

```sh
koto link -replace goal-change.json goal-round.json
```

The referee’s third action sends the striker’s verdict. The keeper’s second action receives its own verdict, which the referee sends afterward. Either count therefore establishes that the striker’s reply is waiting, as long as the striker stays at the receive. The host uses the keeper’s count from this round, keeps the same queue across the switch, and lets the selected striker consume its verdict exactly once. [How Koto checks a replacement](../../realization/linking.md#replacing-a-role-when-some-inputs-are-already-queued)
