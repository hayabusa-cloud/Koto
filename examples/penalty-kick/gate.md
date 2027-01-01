# One gate, two rules

Two players choose Sun or Moon. In the first room the gate opens when the symbols match. In the second it opens when they differ. Only the gate sees both choices. Each player sends one choice and displays the answer.

| Player A | Player B | First room | Second room |
| --- | --- | --- | --- |
| Sun | Sun | Open | Closed |
| Sun | Moon | Closed | Open |
| Moon | Sun | Closed | Open |
| Moon | Moon | Open | Closed |

## Run both rooms

Use the [source build](../../README.md#from-source) with `koto` on your path, Go 1.27 or newer and Node.js 24. From the repository root, run the [example](gate.mjs).

```sh
export LAKE_ARTIFACT_CACHE=true
node examples/penalty-kick/gate.mjs
```

The first line gives the directory containing both rooms. The next eight lines show the results. For example, `first sun sun open` becomes `second sun sun closed`. The same TypeScript and WebAssembly clients play both rooms.

The example checks each row twice. First, `koto link` computes the four messages and the three return values for the [lineup](../../realization/linking.md). The example compares each message’s sender, recipient and value with the expected exchange. It then runs the generated clients and Go gate. Both runs use the table above as an independent test.

## What the agent needs to change

The [left](left.koto) and [right](right.koto) players from the penalty kick already send a Boolean and return the reply. In this game `true` means Sun and `false` means Moon. The [gate](gate.koto) receives A’s choice first, then B’s. It replies in the same order.

```text
session ?Bool.?Bool.!Bool.!Bool.end;
recv Bool as sunA;
recv Bool as sunB;
let open = sunA == sunB;
send open;
send open;
close;
return open;
```

For the second room, the only source change is `sunA != sunB`. Both gates have the same session, so the player programs still fit. Every expected result changes, so the example checks all four pairs again.

A client that predicts the outcome would also depend on the rule. A change [during a round](README.md#change-a-player-during-a-round) would have to account for any replies already sent or queued.

## Replay a pair

Run the remaining commands from the directory printed by the example. Each room has its own source, graph, lineups and Go code. The lineups refer to the same player graphs one directory above.

```sh
koto check -json first/gate.koto
koto link first/sun-sun.json
koto link second/sun-sun.json
```

The local report gives `Bool` for `result_type` and `false` for `residual.HasSession`. The gate returns a decision and finishes its session. To see which decision, compare the last two entries of `messages` in each link report. Both carry `true` in the first room and `false` in the second. The three values in `participants` should agree with the replies.

Try replacing the first `send open;` with `send true;` in a copy of the first gate. Keep the saved room intact by giving the new graph and lineup their own names.

```sh
sed '5s/send open;/send true;/' first/gate.koto > first/split.koto
koto check first/split.koto
koto ir -o first/split.kir first/split.koto
sed 's/gate[.]kir/split.kir/' first/sun-moon.json > first/split.json
koto link first/split.json
```

The edited gate still passes the local check. For Sun–Moon the gate should stay closed, yet A receives `true` and B receives `false`. Comparing only the gate’s return value would miss the mistake.

## Follow the generated code

The [driver](gate.mjs) reads A’s choice from TypeScript and B’s from WebAssembly. It passes those two bits to a [Go host](testdata/gate/main.go) that drives the generated gate through two receives, two sends and a close. The host returns both replies and the final result separately. Each client consumes its own reply and returns the decision. The driver checks all three results. This local test uses [endpoint calls](../../realization/endpoint-ir.md#project-to-a-host-driven-target) and process I/O. For a game over a network, see the [Go service and two clients](../framed/README.md#generate-the-table-and-both-players).

Use `koto ir -check` for the graphs and `koto check -target` for the generated code. Both commands also check the accompanying proofs and leave all files untouched.

```sh
for room in first second; do
  koto ir -check -o "$room/gate.kir" "$room/gate.koto"
  koto check -target "$room/endpoint/gate.go" "$room/gate.kir"
done
for choice in sun moon; do
  koto ir -check -o "$choice.kir" "$choice.koto"
  koto check -target "$choice.ts" "$choice.kir"
  koto check -target "$choice.wasm" "$choice.kir"
done
```
