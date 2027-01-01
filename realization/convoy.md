# Deriving an order for simultaneous fields

[Realization](INDEX.md) · [Observation and support](moving-values.md) · [Audit](../examples/convoy-check.lean)

A group changes at one logical instant. Each field returns a value of the old world. A host can retain samples and acquire the next field's input at the same step that emits the current result. No preview is available. Can the host choose an order at all?

## Local language

    e ::= n | get a | e + e | e − e
    group G returns (i ↦ eᵢ)ᵢ∈G

[Signed expressions](../examples/ConvoyField.lean) denote mathematical integers. For every coordinate a, varying only a changes the result by its signed coefficient times the change in a. Thus the exact interface contains just the coordinates with nonzero coefficients. In `get a + get b − get b` only a is required. A syntactic union could reject a possible deployment. The constructor `term` also accepts the product language over a domain with two different inputs.

The general interface `Field A V W` packages a function on valuations, a finite locality proof and a list enumerating precisely the coordinates whose individual variation can affect the result. Finite locality matters. The individual tests alone need not characterize a function on an infinite world.

## Composition

Write `Works P xs` when each result reads only previously retained fields P, its own prefix through the current name, and the next name if one exists. P retains *old* inputs. A later expression cannot borrow an earlier output as an old observation. `Feasible P G` existentially hides the permutation. [ConvoyField.realization](../examples/ConvoyField.lean) identifies this check at empty P with the existence of any uniform implementations over the observed inputs.

For distinct G, choose **any** distinct block B contained in G that works with P and closes without looking past B. [ConvoyLink.commit](../examples/ConvoyLink.lean) gives

    Feasible P G   ↔   Feasible (B ++ P) (G ∖ B).

Deleting B from an arbitrary witness preserves every remaining observation. A deleted successor is already in the retained inputs. Conversely B can be followed by a valid residual order. This proves that selecting a block never needs backtracking. The equivalence concerns existence. It need not preserve the destinations of the original witness.

## Algorithm and rejection

Try each remaining name as a start. At each name compute the missing inputs. None closes the block. One distinct missing input forces the next name. Two distinct missing inputs rule out this prefix. Reject a walk leaving the group or repeating a name. Select the first closed block, retain its inputs and repeat on the remainder. Each walk is bounded by the residual length. Each successful selection strictly decreases it.

If a solution exists, starting at its first name discovers a prefix of that solution. This proves progress, while `commit` justifies **any** selected block. `output`, `success` and `rejection` prove soundness and completeness for any finite, duplicate-free roster. `assemble` accepts the empty residual. `plan` asks for an opening field and therefore returns `none` on the empty group.

[ConvoyOrder.unique](../examples/ConvoyOrder.lean) gives a sharper result when every nonempty internally closed subset contains the whole group. In that case the first name determines every subsequent name. Completeness of the general algorithm does not need this hypothesis.

## Visibility

[ConvoyGate](../examples/ConvoyGate.lean) treats closed execution and public visibility separately. With fresh old reads still permitted, accepting a new result before an old one admits an impossible history for a simultaneous false-to-true change. A readiness bit on the last distinct port suffices on prefixes. Two consecutive states agreeing elsewhere force every exact readiness test to include that port. This minimality uses observations of the given state. A separate indicator would change the interface.

A delayed comparison may reuse authorization only if it cannot match an unpublished later generation. `generations` gives the exact separation condition for the declared surviving pairs. `joint` composes clients by union of those pairs. Neither result fixes a representation, supplies a scheduler or bounds the survival of calls.
