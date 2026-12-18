# One penalty kick

The striker shoots left and the keeper dives right. Both players should see a goal. Follow the four messages that decide the kick, then try changing the striker’s program while the verdict is in flight.

[Referee](referee.koto) · [Left player](left.koto) · [Right player](right.koto)

Both players send a direction (`true` for left, `false` for right). The referee replies to each with `true` for a goal if the directions differ or `false` for a save if they match. From the repository root, check the referee’s session on its own and then link the round.

```sh
koto check -timeout 30m examples/penalty-kick/referee.koto
koto link -timeout 30m examples/penalty-kick/round.json
```

The [round](round.json) lists the referee’s peers in message order. In `["striker", null, "striker", null]`, the striker sends the first direction and receives the first reply. Each player sends and receives once, so the keeper fills the other two positions. In the report, `inferred_actions` is `[2, 4]` for the referee and `[1, 2]` for each player.

| From | To | Value | Meaning |
| --- | --- | --- | --- |
| striker | referee | `true` | Shot left |
| keeper | referee | `false` | Dive right |
| referee | striker | `true` | Goal |
| referee | keeper | `true` | Goal |

For a save, make a copy of `round.json` in the same directory, set the keeper’s `source` to `left.koto`, and link the copy. Both players now run separate instances of the same program. They each receive `false`, and all three participants return `false`.

To play all four combinations, run `GOWORK=off go test -v ./examples/penalty-kick` from the repository root. The [conflicting verdicts example](../../README.md#compare-the-verdicts) shows why checking the message types alone can miss a scoring mistake.

To see which details matter, clear one named peer at a time in a copy of the original round. Replace the first entry with `null` and either player could send the first direction. Replace only the third and either could receive the first reply. Koto names both candidates and points to the ambiguous action, 1 or 3. [How Koto infers peers](../../realization/linking.md#which-peers-follow-from-the-declarations)

## Run the referee in Go

Export the referee’s graph and compile it into a Go package. The test host supplies both choices, reads the two replies, and checks that the referee closes and returns the expected verdict for all four combinations of shot and dive. [Go test host](testdata/referee_test.go)

```sh
out=$(mktemp -d)
koto ir -o "$out/referee.kir" examples/penalty-kick/referee.koto
koto target -o "$out/referee.go" "$out/referee.kir"
cp examples/penalty-kick/testdata/referee_test.go "$out/"
GOWORK=off go test -v "$out/referee.go" "$out/referee_test.go"
```

## Compile the striker for a client

The striker shoots left, waits for the referee’s verdict, and closes. Export its graph once. Each of the four client targets below reads that same file. In your own project you can also name `striker.kir` in the round and see both players’ replies before choosing a client target. [Striker source](left.koto) · [Link the graphs](../../README.md#play-a-goal-and-a-save) · [Generate both sides](../../README.md#generate-server-and-client-code)

```sh
out=$(mktemp -d)
koto ir -o "$out/striker.kir" examples/penalty-kick/left.koto
koto target -o "$out/Striker.cs" "$out/striker.kir"
koto target -o "$out/striker.hpp" "$out/striker.kir"
koto target -o "$out/striker.ts" "$out/striker.kir"
koto target -o "$out/striker.wasm" "$out/striker.kir"
```

The C# file exposes static methods on `KotoEndpoint`. In C++, include `striker.hpp` and call the functions in namespace `koto`. A browser client imports the JavaScript built from `striker.ts` or loads `striker.wasm` directly. In each client, `KotoOffer` tells the host when to send the shot. When the receive completes, the host passes the referee’s verdict to `KotoNext`. To verify the saved browser module and its proof against the graph, run the following in the same shell. [Host calls](../../realization/endpoint-ir.md#project-to-a-host-driven-target)

```sh
koto target -check -o "$out/striker.wasm" "$out/striker.kir"
```

## Change a player during a round

The practice striker takes the same shot and receives the same verdict as the original. It always returns `true`, even after a save. Compare the programs to find the points where switching preserves the result the player is owed. [Original striker](left.koto) · [Practice striker](practice.koto)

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
