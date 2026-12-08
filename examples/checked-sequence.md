# Checked Sequencing

The [executable example](../Proof/Examples.lean) composes a finite session
with a separate resource-release obligation. It starts with one descriptor
authority, `socket`, and session `!Bool.?Unit.end`:

```text
send true; recv Unit; close; release socket; pure ()
```

| Committed action | Remaining authority | Remaining session |
|------------------|---------------------|-------------------|
| Initial state | `socket` | `!Bool.?Unit.end` |
| Send Boolean | `socket` | `?Unit.end` |
| Receive Unit | `socket` | `end` |
| Close session | `socket` | Absent |
| Release descriptor | Empty | Absent |

`exchange_checked` proves that the checker accepts the exact final state.
`exchange_completes` supplies a possible successful abstract execution.
`checked_run_preserves` applies to every admitted finite execution, including
traces with noncommitting observations.

The cases reject duplicate initial authority, missing authority, double
release, a wrong payload or direction, premature close, and use after session
close. Returning a value preserves any residual authority. The `wouldBlock`,
live `errMore`, and recoverable-failure cases retain the pending action and
both frontiers under the fragment's explicit noncommitment premise.

Run `lake build` from the repository root with the pinned toolchain installed.
The [correspondence](../correspondence.md) states the source fragment and proof
limits. This example models logical session close and authority consumption;
it does not establish physical descriptor or kernel-request retirement.
