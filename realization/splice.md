# Moving a running instruction boundary

A suspended receiver has committed two actions. Its next action has been polled and is still pending. Can the host install a different pair of instruction arrays and start at position zero?

[Splice](../Proof/Splice.lean) gives a sufficient condition. Concatenating the new arrays must give exactly the old **uncommitted** actions. Keep the return value, source state and host lifetime ledger. Repeated equal actions occupy different positions. A pending poll leaves the current action outstanding.

## Execution

An image contains two arrays and one unrestricted return value. A frame contains the position, the sequence state and the [lifetime state](../Proof/Lifetime.lean). The specification concatenates the arrays, removes the committed prefix and raises the remaining instructions to a [sequence](../Proof/Lowering.lean). The executor indexes the selected array directly.

| Question | Checked result |
| --- | --- |
| Which instruction is next? | `fetch_eq` covers either array, empty arrays and positions at or beyond the end. |
| What if the event is rejected? | `advance_eq` equates the partial step with [Execution.advance](../Proof/Execution.lean), including failure. |
| Can the position change? | `resume` permits a fresh origin. `Run.move` also permits a nonzero position with the same remaining instructions and return. |
| Can a move create or suppress an accepted execution? | `simulation` projects every physical run. `realize` implements every finite source run from the current representation. |
| Can a move retire an outstanding loan? | A move preserves the entire ledger. `safety` carries the checker's residual typing, lifetime safety, well-formedness and ownership from a checked start with an empty ledger. |

The conservation law `balance` states that the initial remainder equals the successful poll actions followed by the final remainder. Every successful poll counts once. Host events and noncommitting observations consume no instruction.

## Cost and assumptions

The instrumented executor issues either a direct result or a request for one physical instruction address. `reads` counts exactly one indexed instruction lookup per accepted poll, including waits. Host events and moves add none. The trace describes the selected side and index. Concatenation and dropping belong to the logical view. The cost model excludes copying or installing arrays, host operations, scheduler time and instrumentation.

An external owner must serialize grants, establish the current committed position, preserve all resources and honor the event contract. The receipt or retirement event for an old request can arrive after a move. This model alone cannot establish that a particular driver supplied the right event or that service eventually occurs.

Check the standalone library with `lake build Proof.Audit` in the project root using the pinned toolchain.
