# Snapshot transfers with two independent release conditions

[Correspondence](../correspondence.md) · [Source](../Proof/Trestle.lean) · [Standalone validation](../validation.md)

A fresh handle has a private seed, an ordered list of input slots and a cell holding its phase, a frozen sender word and an installed word. Capture merges the seed with the currently published bank words by bitwise OR. Publication copies the frozen value into the bank. Retirement clears sender storage and preserves the bank. Handles are never recycled inside a program.

## Protocol

| Event | Effect |
|---|---|
| Capture from idle | Freeze the word and begin the send. |
| Publish once after capture | Make the result visible and enable an installation acknowledgement. |
| Result, cancel request or completion with more pending | Leave the physical debt outstanding. |
| Terminal completion | Discharge the physical debt, before or after publication. |
| Installation acknowledgement | Discharge the receiver debt after publication. |
| Release | Require both debts discharged and the data installed. Enter the terminal phase. |

`next` rejects other transitions. `release` gives the exact immediate precondition. From idle, `retirement` recovers the actual terminal completion and acknowledgement from any accepted control trace reaching retirement. The model assumes truthful, handle-specific input events. Cancellation requests have no power to certify physical completion.

## Lowering and cost

The application supplies a relation `past i e` for the publications visible at each sample. `Equations` specifies each handle's word by merging its seed with precisely those input words. `Cut` requires this relation to equal the observed bank visibility on each declared input at capture. `Trace` checks the control transitions and these cuts. A trace can end at any prefix.

`execution` proves that the encoded phase, frozen value and persistent bank simulate the trace with the ordered operations emitted by `direct`. `resume` factors execution over concatenation. The separate `machine` interprets a flat list using memory and two arbitrary initial scratch registers. It sees pre-bound seeds, phase checks, reads, merges, freezes, copies and clears. The predecessor lists and visibility relation have been erased.

`reads` verifies the unrolled accumulation. `block` relates a whole emitted block to one event in the presence of arbitrary following instructions. `erasure` proves equality of the optional final memory for all event lists and initial memories, including refusal. This equality says nothing about rollback after a refused prefix. `compiled` combines the simulation and length results.

| Accepted event | Direct instruction count |
|---|---|
| Capture with r declared slots | 3 + 2r |
| Publication or release | 2 |
| Each other event | 1 |

The comparison is with the direct sequence of indexed operations, including permit checks. There is no extra target instruction for a proof, a lookup of logical time, or an iteration over the source program. An absent input still incurs its read and merge. This is a unit-cost instruction model. It charges neither seed production nor the variable cost of natural-number OR. The semantics uses mathematical lists and functional updates. No claim about allocations, generated binary code, physical time, fairness or device behavior follows.

## Independent replay

The proof module imports only `Proof.Core`. Use the [pinned toolchain](../lean-toolchain) at the repository root.

```sh
lake build
lake env leanexport Proof.Trestle -- Koto.Trestle.compiled Koto.Trestle.erasure \
  Koto.Trestle.resume Koto.Trestle.retirement > /tmp/koto-trestle.export
lake check --from-export /tmp/koto-trestle.export --paranoid
```

The library audit also requires the intermediate theorems. No client project or runtime is needed to check this fragment.
