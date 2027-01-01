# Stopping an immutable report stream

[Realization index](INDEX.md) · [Source masks](wake.md) · [Checked receiver](../Proof/Fabric.lean)

A receiver may finish in the middle of a chunk. The contract exposes the unread suffix and the exact state of the consumed prefix. This matters when one buffer contains evidence for other work or is still owned by a host operation.

## Semantics

For a source q, a prefix p determines the surviving rows satisfying every report in p. A value v is stable at p precisely when some row survives and all surviving rows produce v. The compiled state is a bit mask of these rows. The output table stores an answer and its complete equivalence class for each slot.

```text
run(image, mask, chunk)     inspect the entry mask, then continue if unresolved
more(image, mask, chunk)    accept one item, inspect, stop or continue
extend(image, stop, chunk)  append to unread data after success
                            otherwise resume without a second entry test
```

[Correctness](../Proof/Fabric.lean) factors any input into a consumed prefix and the returned suffix. No strict prefix of the consumed part justified a reply. The final state equals the source mask after exactly that prefix. The answer characterizes stability there, and suspension implies the suffix is empty. This handles an initially stable source and impossible evidence. The latter can eliminate all rows.

For every image, mask and pair of chunks, `resume` equates one run on the concatenation with extending the first run. Equality covers state, answer, suffix and the operation trace. On a stopped receiver extension leaves the suffix uninterpreted. If one row fits the complete history, `answer` also equates the early result to stability on all the evidence. Without this hypothesis, a later contradiction might erase every row.

## Zero-overhead fragment

[Direct operations](../Proof/Wake.lean) supply an independent trace for each accepted report and requested inspection. The comparison uses a direct implementation required to stop at the first sufficient prefix.

| Operation | Charged actions |
|---|---|
| Consume | Look up the report mask and intersect it with the current mask |
| Inspect a viable state | Test emptiness, find the highest live slot, fetch its answer class and check containment |
| Inspect an empty state | Test emptiness |

Theorem `correct` gives equality of the ordered operations, including report identities and data-dependent slot addresses. Theorem `work` gives `trace.length + 6 × unread.length = 4 + 6 × input.length` when the entire input has a witness. Resuming across chunks charges the entry check only once. The empty authentic input costs four actions. A pre-established answer leaves all new reports unread.

These are operations of a target model. Constant-time running steps require bounded masks and directly addressable masks and answer classes. The proof uses natural numbers for masks and includes no physical word-size guarantee. It excludes table construction, serialization, transport, control bookkeeping, proof instrumentation, allocation and CPU timing. `safe` combines the result with a separately supplied valid [host lifetime run](../Proof/Lifetime.lean). The early answer does not retire a pending loan.

The implementation and proof are self-contained. A downstream client may instantiate the report alphabet and table externally. No downstream package is required for this project.

## Recheck

From the Koto root with the pinned toolchain and the project's dependencies available, run

```sh
lake build Proof.Audit
lake env lean -DwarningAsError=true Proof/Fabric.lean
```
