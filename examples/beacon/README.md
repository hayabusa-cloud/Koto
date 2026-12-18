# One beacon per round

Two players race to claim a beacon. What happens if the winner asks again? The referee awards the beacon once, then answers the winner’s next claim with `Receipt`. The other player gets `Refused` until the round expires.

[Referee source](referee.koto) · [Recurring roles](../../realization/roles.md)

## Play

Run the example from the repository root with Go 1.27 or newer, the pinned Lean toolchain and a version of Node.js that supports WebAssembly.

```sh
sh examples/beacon/play.sh
```

The script builds a Go referee and a WebAssembly referee from the same Koto program. It copies the [lobby’s runtime dependencies](../lobby/go.mod) into a temporary module, verifies the generated Go code and prints the directory containing the artifacts. Both referees run locally without a network service.

[The Go driver](testdata/room_test.go) plays 1,000 rounds with alternating winners. Each turn has three incoming bits and two outgoing bits. The host reports `iox.ErrWouldBlock` before committing each transfer, including both bits of the award. The [WebAssembly driver](compare.mjs) replays the 10,000 turns and checks every decision against the Go trace.

## What survives a retry

In `Open`, either player can join, leave or rejoin. The first claim from a player on the roster earns `Award` and determines the winner stored in `Won`. The invariant on `Won` requires exactly one winner.

A blocked send and a repeated claim have different consequences. If a send blocks, the referee retries just the pending bit of the current reply. The host admits the next event only after both bits arrive. A later claim from the winner is a new event, so it gets a new reply, `Receipt`.

| Message | Bits |
|---|---|
| Command | `00` Join, `01` Leave, `10` Claim, `11` Expire |
| Seat | `0` Red, `1` Blue |
| Reply | `00` Accepted, `01` Refused, `10` Award, `11` Receipt |

The [host](testdata/host.go) models a deadline with a pure `tempo.Residual`. Two trusted ticks cause the driver to submit `Expire`. The seat bit is ignored for expiry. The next round starts empty.

The driver assumes authenticated seats, ordered admission and round-scoped requests. It keeps the same live referee throughout. A real server would also need to reject stale round IDs before delivering requests and persist decisions to survive process loss. The allocation test covers a repeated join on this in-memory Go host.
