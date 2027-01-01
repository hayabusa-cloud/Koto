# Retaining stamped observations

[Correspondence](../correspondence.md) · [Lean source](../Proof/Sundial.lean) · [Standalone validation](../validation.md)

A report (i,k) states that clock i was observed at logical time k. A layout assigns each clock a distinct natural bit index. A strict cutoff d admits a report when k < d[i]. A bank is the bitwise union of admitted rows. The test for a list of ports succeeds when its mask is contained in the bank. Duplicate reports, packet order, repeated port names and empty masks are all covered by `entry`, `split` and `accept`.

## Which time changes survive?

Suppose every report in the old history has time below h. We want the new bank restricted to the requested ports, given only the old word. For each requested i write

```text
aᵢ = min(old[i], h)
bᵢ = min(new[i], h)
```

[`Layout.movable`](../Proof/Sundial.lean) proves that some deterministic translation works on **all** such histories exactly when each bᵢ is zero or equal to aᵢ. The implementation retains just the requested bits with positive bᵢ. If aᵢ < bᵢ, the empty log and a singleton at aᵢ collide. If 0 < bᵢ < aᵢ, singletons at 0 and bᵢ collide. Their requested new bits differ in each case.

The quantification over arbitrary logs matters. A domain that relates two clocks may justify copying a bit from another index. Such a copy requires a separate domain proof. The target theorem assumes no calendar.

[`Layout.in_flight`](../Proof/Sundial.lean) splits the old history into two lists. Applying the mask to each old word and merging them around a new word agrees, on the requested ports, with replaying all reports under the new cutoff. The result holds for arbitrary new reports. The application determines when the delivery set is complete enough to act.

## Direct execution

Staging binds the layout, strict row function and constant masks. The flat machine uses a bank and one scratch register. The result log records observable replies.

| Event | Operations | Count |
|---|---|---:|
| Report | Indexed load, OR into bank | 2 |
| Merge | OR packet into bank | 1 |
| Retain | AND with constant mask | 1 |
| Poll | Mask into scratch, compare for equality | 2 |

`compiled` equates the source and target final bank and every reply for any event list and both initial registers. It proves emitted length equals the sum of the corresponding direct costs. `observation` specializes this to m reports followed by a poll, at 2m+2 operations. These are natural-number words with unit-cost operations and a supplied row function. Dense table size, finite-width representation, allocation, transport and runtime speed require separate evidence.

## Replay

From the project root with the pinned Lean toolchain, run

```sh
lake build
work=$(mktemp -d)
lake env leanexport Proof.Sundial -- Koto.Sundial.Layout.movable \
  Koto.Sundial.Layout.in_flight Koto.Sundial.Layout.compiled \
  Koto.Sundial.Layout.observation > "$work/sundial.export"
lake check --from-export "$work/sundial.export" --paranoid
```

The module imports only `Proof.Core`. The library audit requires the intermediate theorems as well.
