# One beacon per round

Two players race to claim a beacon. Either can join, leave and rejoin while the round is open. The referee replies `Award` to the first player on the roster to claim the beacon. Until the round expires, it answers a retry from the winner with `Receipt` and a claim from the other player with `Refused`.

[Referee source](referee.koto) · [Recurring roles](../../realization/roles.md)

## Play

From the Koto repository root, use Go 1.27+, the pinned Lean toolchain and Node.js with WebAssembly support.

```sh
sh examples/beacon/play.sh
```

The script prints the directory holding the generated files. It copies the [lobby's runtime dependencies](../lobby/go.mod) into a temporary module, exports a portable referee, compiles and verifies a Go machine, then projects the same graph to WebAssembly. No network service is required.

[The Go driver](testdata/room_test.go) plays 1,000 rounds with alternating winners. Each turn has three incoming bits and two outgoing bits. The host reports `iox.ErrWouldBlock` before committing each transfer, including both bits of the award. The [WebAssembly driver](compare.mjs) replays the 10,000 turns and checks every decision against the Go trace.

## What survives a retry

The open state holds the current roster. The first successful claim selects an award reply and the successor that remembers the winner. If a send blocks, the referee remains at the pending bit. The host admits another event only after the complete reply settles. At entry to `Won`, the invariant excludes both zero winners and two winners.

| Message | Bits |
|---|---|
| Command | `00` Join, `01` Leave, `10` Claim, `11` Expire |
| Seat | `0` Red, `1` Blue |
| Reply | `00` Accepted, `01` Refused, `10` Award, `11` Receipt |

The [host](testdata/host.go) models a deadline with a pure `tempo.Residual`. Two trusted ticks cause the driver to submit `Expire`. The seat bit is ignored for expiry. The next round starts empty.

The driver assumes authenticated seats, ordered admission and round-scoped requests. It keeps the same live referee throughout. A real server would also need to reject stale round IDs before delivering requests and persist decisions to survive process loss. The allocation test covers a repeated join on this in-memory Go host.
