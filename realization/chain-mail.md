# When can independent sends share an address?

[Realization](INDEX.md) · [Lean](../Proof/ChainStorage.lean) · [Visible behavior and hidden work](slot-mail.md)

Suppose an application supplies an order `r x y` that guarantees that use of `x` has finished before `y` can need storage. It must justify that interpretation, including at every move where these addresses remain installed. The allocation problem then has an exact interface, separate from serialization and causality discovery.

## Installation

Choose a finite support `xs` of arbitrary values and any transitive relation with a strictly increasing natural rank. A natural number `n` bounds the cell indices. A layout assigns a cell to each value. Ignore assignments outside `xs`. In mathematical notation the rule is

    Γ ⊢ x ≺ y                when r x y
    Γ ⊢ x ∥ y                when x ≠ y and neither precedes the other
    Γ ⊢ f : xs ⇒ n           when f x < n for x in xs
                              and x ∥ y implies f x ≠ f y on xs
    Γ ⊢ xs fits n            iff each pairwise parallel subset has size ≤ n

A singleton with repeated occurrences still describes one use. To count distinct uses of the same payload, supply distinct identities. No finite type or decidable order is required. Zero cells admit exactly the empty support.

`ChainStorage.width` proves both directions of the last rule. For necessity, a layout injects each antichain into the cell range. For sufficiency, the proof follows the finite chain decomposition argument of Perles. A largest antichain away from the ends separates smaller lower and upper problems. The two layouts agree after identifying their addresses along the common antichain. If that split is unavailable, remove a chain meeting the extreme antichains and allocate the remainder with a smaller bound. See [Dilworth's theorem](https://mathweb.ucsd.edu/~asuk/dilworth.pdf) and [Singh's mechanization of the Perles proof](https://arxiv.org/pdf/1703.06133). This classical proof establishes existence. A compiler can use any algorithm whose result passes the two layout checks.

## Changing layouts at a send

Let `plans i x` be the address offered by plan `i` to use `x`. `Compatible` checks every address against every offered address of a parallel use, even across different plans. By `independent` this is equivalent to validity of every function selecting a plan separately for each use. The reverse implication fixes two offending selections and extends them to the remainder. `addPlan` gives the incremental check against the old plans together with validity of the new one.

Two safe layouts may swap the addresses of two parallel uses. Combining them without a check can assign both uses the first address. At exact capacity, `rigid` proves that every member of a full antichain must keep its address across compatible plans. Its other members already occupy every remaining cell. Reusing the same index in two different plans does not itself convey a right to overwrite a live word.

The rule concerns independently selected cells on a fixed support. Moving an already written payload, or replacing the underlying order, needs a separate simulation. [Residual work](slot-mail.md) states what is sufficient to preserve the visible language when replacing a machine at a related state.
