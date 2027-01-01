# One beacon per round

Two players race to claim a beacon. The first player on the roster to claim it gets `Award`. If the winner claims it again, the referee replies with `Receipt`. The other player gets `Refused` until the round expires.

[Referee source](referee.koto) · [Retry a send or claim again](#what-survives-a-retry) · [Recurring roles](../../realization/roles.md)

## Play

Run the example from the repository root with Go 1.27 or newer, the pinned Lean toolchain and a version of Node.js that supports WebAssembly.

```sh
sh examples/beacon/play.sh
```

The script compiles the same referee program to Go and WebAssembly. It verifies the Go code in a temporary module using the [lobby’s runtime dependencies](../lobby/go.mod) and prints the path to the generated files. Both versions run locally.

The [Go driver](testdata/room_test.go) plays 1,000 rounds, alternating the winner each round. Every turn consists of three incoming bits and two outgoing bits. The host reports `iox.ErrWouldBlock` once before each bit goes through. The [WebAssembly driver](compare.mjs) replays the same turns and compares each decision with the Go trace. Look for `Go and WebAssembly agree on 10000 turns.`

## What survives a retry

While the referee is in `Open`, either player can join, leave or rejoin. The first claim from a player on the roster earns `Award`. The referee records the winner in `Won`, whose invariant requires exactly one winner.

Suppose the referee sends the first bit of `Award` and the second send blocks. The next poll retries the second bit. The referee can accept a new `Claim` only after it has sent the full reply.

| Event | What the referee does |
| --- | --- |
| A send blocks | Retry just the pending bit. Deliver both bits of the reply before accepting another event. |
| The winner submits a new claim | Keep the original decision and reply with `Receipt`. |

### Message encoding

| Message | Bits |
|---|---|
| Command | `00` Join, `01` Leave, `10` Claim, `11` Expire |
| Seat | `0` Red, `1` Blue |
| Reply | `00` Accepted, `01` Refused, `10` Award, `11` Receipt |

The [host](testdata/host.go) models a deadline with a pure `tempo.Residual`. Two trusted ticks cause the driver to submit `Expire`. The seat bit is ignored for expiry. The next round starts empty.

The driver assumes authenticated seats, ordered admission and round-scoped requests. It keeps the same live referee throughout. A real server would also need to reject stale round IDs before delivering requests and persist decisions to survive process loss. The allocation test covers a repeated join on this in-memory Go host.
