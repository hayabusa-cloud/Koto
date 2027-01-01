# Delaying a packet conversion

[Checked models](../correspondence.md) · [Lean source](../Proof/Transit.lean) · [Lifetime ledger](../Proof/Lifetime.lean)

A packet leaves in format `i`. The receiver changes format twice before delivery. If the host can combine the two changes as metadata, the receiver can read the transport copy once and convert it directly to the last format. The logical specification still applies each change when it occurs.

## Interface

A `Transit.Kit` supplies a payload type `W i` for each layout, a logical type `X`, a representation relation and an action type `A`. Representations need not be unique. Assume these three laws for all inputs in their domains.

    act unit x             = x
    act (thenDo a b) x     = act b (act a x)
    rep i w x              implies rep j (translate i j a w) (act a x)

The composition order matters. No equality of physical translations is required. A system with restricted changes can carry validity proofs in the type of actions.

A route holds a destination and one accumulated action. The original source layout remains available to the decoder.

| Event | Logical machine | Emitted operation |
|---|---|---|
| `install j a` | Apply `a` and switch to `j` | Update the route, with no payload access |
| `host e` | Check the local lifetime transition | Keep the route and advance the ledger or reject |
| `deliver` | Observe the current logical value | Request one conversion from the original transport slot to the current destination |

## What the proofs check

- `accepts` characterizes success in both directions. The output equals the pure emitter's code and residual route. The host projection has exactly the claimed lifetime run. Rejection follows when no such run exists.
- `resume` permits splitting the event stream anywhere. Concatenate the first emitted code with the code produced by resuming from its residual route.
- `fusion` relates each evaluated output to the corresponding eager observation, including its layout. The final route also denotes the eager residual. Code length equals the number of deliveries, including retries.
- `safety` combines these results for an initially valid packet and safe ledger. A resource borrowed by an initially live key cannot appear retired without that key's terminal completion in the host projection.

The direct baseline performs one payload conversion per delivery from the original transport slot. The emitter requests exactly those conversions. An arbitrary number of installations before a delivery introduces zero additional payload conversions. Neither emitter nor route needs an intermediate payload. The execution model charges requests. A converter can itself traverse its payload, and a representation of `thenDo` as function composition can defer unbounded work. A fixed-cost implementation needs a bounded representation of the composite action, such as an accumulated rotation.

## Host obligations

`eval` receives a stable transport copy for the packet. This assumption is independent of the sender's storage lifetime. Delivered copies, application acknowledgments and terminal completions have different meanings. The application is responsible for copy availability, authentic packet identity and a policy on retries. The ledger assumes faithful host evidence and an accurate loan inventory. The model gives no publication atomicity for a rejected batch, release of a physical kernel request, delivery deadline or instruction count for a native compiler.

## Replay

Run from this repository with the pinned toolchain. The last command uses Lake's sandbox.

```sh
lake build Proof.Audit
lake env leanexport Proof.Transit -- Nat.mod_add_div \
  Koto.Transit.accepts Koto.Transit.resume Koto.Transit.fusion Koto.Transit.safety \
  > /tmp/koto-transit.export
lake check --from-export /tmp/koto-transit.export --paranoid
```

The extra standard arithmetic root supplies the division and remainder context needed by two of the independent checkers in Lean 4.35. The four product theorems are also required by the [library audit](../Proof/Audit.lean).
