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
and the [right choice](right.koto) to the keeper. It names the referee's peers in
message order. The linker infers the peers for the two players. Its report
contains four messages and all three return values.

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
