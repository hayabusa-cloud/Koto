# Selecting a persistent stream

[Realization](INDEX.md) · [Proof](../Proof/Horizon.lean) · [Lifetime](../Proof/Lifetime.lean)

An endpoint has several versions of one stream. It needs the version containing all received events. Suppose an origin keeps its own order and publishes immutable heads. Each head contains a reference and a cached depth. The receiver can select a head by reading just the depths.

## Contract

Write streams newest first. The logical relation `Merge store xs v` requires both conditions.

1. Every stream named by the roster `xs` is a suffix of `v`. The suffix is a chronological prefix.
2. If `v` is nonempty, some roster entry names exactly `v`.

The empty roster yields the empty stream. For nonempty rosters the result is unique. Equal depths imply equal contents only under these premises. Two divergent versions [a] and [b] of equal length with a ≠ b fail the contract. `checked` inspects contents and `accepts` proves that it returns `some v` exactly for legal merges. A client that proves both premises and depth accuracy can erase that check.

## Target and cost

The instruction language consists of returning a head or loading a depth at an identity and choosing the continuation with that value. Each load costs one descriptor access. The emitter starts with no candidate and scans in roster order. A strictly deeper head replaces the accumulator. Keeping the older candidate on ties makes the reference deterministic. `group` and `fusion` justify a reduction tree whose leaves retain roster order. `resume` prepends a fresh event to the selected version.

| Theorem | Guarantee |
| --- | --- |
| `exact_run` | With any incoming accumulator the entire trace of loads equals the roster in order, including repetitions. The outgoing accumulator combines the initial head with the batch maximum. |
| `realize` | With an empty accumulator, accurate depths and a legal merge, dereferencing the emitted result gives the specified stream. |
| `lower` | For every deterministic adaptive target program returning the correct maximum depth on every assignment of natural lengths, every input execution reads every distinct roster identity. |
| `retention` | Under a safe host run, an initially live loan without its own terminal completion keeps its resource out of the retired set, regardless of which head wins. |

The lower bound follows by raising an unread descriptor above the observed maximum. `replay` keeps the entire execution unchanged, contradicting correctness. For duplicate-free rosters the emitted program is optimal on every input in this model. A receiver that only returns an address can skip a singleton load. Known depth bounds, redundant sources or correlated inputs can also invalidate this lower bound.

Relative to a direct scan returning the cached maximum, there are **zero extra descriptor reads and zero payload copies**. The load language has no payload operation. Storage validity, counting or bounding depths, encoding a frame, receiving the bytes, allocating a fresh event and inspecting the eventual payload have separate costs. The proof makes no machine instruction or wall-clock claim. The lifetime result assumes faithful completion evidence and the full loan inventory.

## Replay

Run with the project toolchain. The arithmetic root keeps the standard division context available to the independent checkers.

```sh
lake build Proof.Audit
lake env leanexport Proof.Horizon -- Nat.mod_add_div \
  Koto.Horizon.group Koto.Horizon.exact_run Koto.Horizon.fusion Koto.Horizon.winner \
  Koto.Horizon.realize Koto.Horizon.resume Koto.Horizon.replay Koto.Horizon.lower \
  Koto.Horizon.retention Koto.Horizon.accepts > /tmp/koto-horizon.export
lake check --from-export /tmp/koto-horizon.export --paranoid
```

This is a standalone target semantics and emitter. It adds no source syntax to the command-line compiler.
