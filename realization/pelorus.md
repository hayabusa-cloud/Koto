# How many masks does a filter need?

[Correspondence](../correspondence.md) · [Proof](../Proof/Pelorus.lean) · [Validation](../validation.md)

A staged monitor maintains a set of possible endpoints. Unobserved transitions can extend a history before the next observation, so its set U is forward closed under a preorder R. An observation asserts a static predicate P. Retain the endpoints satisfying P and close the result under R.

```text
Up(R,U)        ⇔ ∀ x y, x ∈ U ∧ x R y → y ∈ U
step(R,P,U)    = {y | ∃ x ∈ U, P(x) ∧ x R y}
```

Both R and the predicate for each observation are known at staging. `stable` proves that the result is again forward closed. `decreases` proves that every output already belonged to a forward-closed input. No antisymmetry is needed.

## One row per relevant component

Write x ≃ y if x R y and y R x. All members of a class have the same successor cone and the same membership in U. Select one **satisfying** representative of each class that meets P. A class may also contain states failing P. Using an arbitrary representative and subsequently testing P on it could lose an entire class.

`basis` shows that the executable `pick` produces exactly such a list on a full enumeration. `expansion` identifies the result with the union of the selected cones whose input bit is set. For example, let a and b reach one another, let both reach c and let P hold at b and c. The rows are the full cone of b and the singleton cone of c. On input {c} the second row is necessary even though its output is contained in the first.

### Lower bound

An alternative implementation starts from the empty output and adds constant sets Mⱼ, each guarded by any predicate Gⱼ of the entire original U. Assume it computes the exact result on every upward-closed input.

For each satisfying x use ↑x as a test input. Some enabled row must contain x. If x and y select the same row, the result on ↑x includes y and the result on ↑y includes x. Since these results lie inside their inputs, x ≃ y. Thus different satisfying classes require different rows. `diagonal` gives the separation map without enumerating the inputs. `minimum` and `Word.fewest` give the finite length bound.

This is a minimum in the guarded union model. It allows arbitrary guards and counts rows even when a guard is expensive. Arithmetic encodings, more restrictive reachable-input languages, shared work across output lanes and general Boolean circuits would require other lower bounds.

## Direct word realization

For a fixed width w, assign the states the indices `Fin w`. A row stores the input bit index and the constant successor mask. `Word.emit` performs representative selection and mask construction. At execution, the input word stays immutable for the whole filter.

```text
out ← 0
for (index,mask) in the static rows
    if input[index] then out ← out OR mask
return out
```

`Word.correct` relates the result to the relational step. The direct reference uses one test per selected class and one OR per hit. `Word.exact_cost` counts precisely these operations. `Word.specialize` proves both the final value and the sum of those direct costs over arbitrary sequences of staged filters, including empty sequences and zero-hit inputs. It charges each step against its actual intermediate word.

The zero additional cost claim is confined to these tests and ORs relative to this direct implementation. The proof does not measure host cycles, dispatch, loading masks, word decomposition, staging, allocation, transport or synchronization. It assumes a stable bit assignment and a suitable representation of the chosen width. The list semantics specifies the straight-line operations that a client can unroll.

The module uses the mask construction from [positive prerequisites](parallax.md). Its proof and audit use only the Koto project. An external client must justify the preorder, the initial closure invariant, the filter, the meaning of each bit and the host implementation.
