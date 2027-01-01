# Selecting cells in place

[Correspondence](../correspondence.md) · [Lean model](../Proof/Canopy.lean) · [Validation](../validation.md)

A bank maps a source name and cell name to a value. A mask names a set of cells. A selection tree produces a new row by choosing between two subtrees at each cell. The tree, masks, destination and order are available during specialization.

```text
t ::= source r | branch m t t
choose(source r,i)     = r
choose(branch m a b,i) = if mask(m,i) then choose(a,i) else choose(b,i)
value(t,i)             = bank[choose(t,i),i]
```

The target instruction copies one named cell to the same index in the destination. The compiler evaluates the source choice at each index and drops a copy whose source is already the destination. It emits a flat list. The list is the formal target program. There is no test of a mask in an instruction.

## Aliasing and cost

`resolve` connects this source map to the tree evaluator. Every instruction writes only the destination. A copy that reads the destination at its own index is the identity. A copy at any other index cannot affect that read. `install` specifies the result for an arbitrary partial list, including repeated indices. `frame` preserves every other row and `direct` establishes the complete result and the exact number of nonidentity copies for a covering order.

Take a complete order without duplicates. Count a physical write of one destination cell as one operation. Against any data-dependent competitor whose untouched cells retain their original values, `least` gives a matching worst-case lower bound for Boolean banks. The single input with destination false and every other source true forces every selected nonidentity cell to change. This argument allows scratch storage and arbitrary computation. A different representation that can replace several cells at once changes the unit of cost.

## Delayed installation

`needed` enumerates the unpaid copies. A delivery names an epoch and an index. `accept` consumes the first current delivery of an unpaid cell and removes the index. Stale epochs, duplicates and unrelated cells do not generate an extra copy. For a unique debt list, `release` equates full coverage with equality of the accepted and required counts. `delivered` proves the same result and copy count for any complete arrival order.

`eventual` requires a monotonically growing set of observed tickets and eventual delivery for each debt. A finite debt admits one common threshold after which all are covered. This is conditional progress. Delivery assumes the right value remains available from a stable source. Payment discharges the logical installation obligation. A caller borrowing external storage also needs its own terminal I/O event before reuse.

Specialization, packet processing, filtering and the cost of testing membership are outside the copy count. The theorem covers the selection fragment of the model. It does not certify elapsed time or the code emitted by the general compiler.
