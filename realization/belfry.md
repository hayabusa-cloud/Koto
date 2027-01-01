# Which observations or orders are necessary?

A deployment may buy a report or impose an order on two changes. Either can make a local answer implementable. This fragment characterizes all successful choices before fixing a budget. It extends [open networks](cairn.md) to changes that the endpoints can observe independently.

## Contract

A possible receipt carries an answer, a reader observation and an origin. The origin is a fresh sensor reading or a bit that has already been published. The sender sees only its own local observation of a fresh reading. A reader sees its own observation and the bit. One encoder and one decoder must serve **all** admitted receipts. There is no ambient cut, sender version or message tag. Role and version can enter a local key only when observable.

For policy P, write miss(P,L) when none of the resources in the finite list L are selected. Each row w gives a finite list of exclusions. It is live if P misses that list. A view gives a key and a relation on two raw observations and a finite list. Two keys agree exactly when at least one related list is missed. This relation may have arbitrarily many witnesses. In particular a constant view can use just the empty list.

The source judgment in [Scene.Local](../examples/BelfryLocal.lean) is

    live(P,w) ⇒ D(readerKey(P,w), bit(P,w)) = answer(w)
    bit(P,w)  = b                         for an existing b
              = F(senderKey(P,x))          for a fresh x

Thus a receipt can distinguish schedules without forcing the sender to distinguish them. Answer types are inhabited. No finiteness assumption on histories, resources, names or answers enters this judgment.

## Eliminate local programs

Build a signed graph on raw readings and two literal vertices. Record a finite list on each edge. The edge is active while its list is missed.

* The two literals must differ, unconditionally.
* Equal sender keys force equal colors. Use their equality witness as the list.
* Two live rows with equal reader keys and different answers force different colors at their origins. Concatenate the two exclusion lists and the reader equality witness.

A walk accumulates parity by exclusive or and lists by concatenation. Let loss be the family of lists of odd closed walks. [Scene.criterion](../examples/BelfryLocal.lean) proves that local programs exist exactly when P meets every list in loss. An empty list is incurable. Reverse the whole coloring if necessary to make the false literal false. Equalities then let the encoder factor through its key. Each reachable reader address has a unique answer. Inhabitation fills the remaining addresses.

## Hide and link

Keep the private loss family and the lists of all signed walks between exposed names. [hide](../examples/BelfrySupport.lean) characterizes extension of any assignment to those names. Under linkage, meet each private family and the odd walks of the union of both projections. An alternating walk can rule out a policy which passes each component in isolation.

For replacement preserving every old extension at every policy, [basis](../examples/BelfryContext.lean) gives the converse as well. Each new loss must contain an old loss. Each new port walk must contain an old loss or an old walk of the same parity between those names. Containment ignores multiplicity. For necessity, enable every resource outside the one list being tested. Restricting the legal policies can invalidate this necessity test.

## How expressive is this fragment?

[Language.universal](../examples/BelfryLanguage.lean) realizes every family of finite positive clauses. A sender names a list. A first test fixes the empty list to false. For each head a, a test forces the color of a cons cell to differ from its tail unless the private bit for a is available. Each demanded list must differ from its length parity. Missing the entire list makes these equations inconsistent. Otherwise use length parity toggled exactly when the list is hit. Each reader address has at most one candidate optional bit.

Consequently a deployment predicate is expressible exactly when each rejecting policy misses some finite list whose absence suffices for rejection. This is stronger than monotonicity on infinite resource sets.

[Scene.uniform](../examples/BelfryUniform.lean) allows each finite sample of receipts to choose its own programs and its own at most k additions to a base policy, subject to the same arbitrary static constraint. Success for every sample gives one policy and one pair of programs for the entire scene. An odd walk uses finitely many rows. To prove [budget](../examples/BelfryBudget.lean), choose an unmet clause, spend one slot on a member, and combine the finitely many failed subproblems if all choices fail.

[Limit](../examples/BelfryLimit.lean) shows both boundaries. All singleton demands allow finite installations on every finite sample but no finite installation overall. If a sensor with threshold i resolves every ambiguity numbered at most i, one threshold suffices on every finite sample. No single threshold suffices everywhere. The second example drops the finite witness for equality.

## Executable boundary

A receipt can require some changes already seen and others still pending. [Order](../examples/BelfryOrder.lean) checks that no seen event requires a pending event transitively. On a finite event cover with a strictly increasing dependency rank, [prefixExact](../examples/BelfrySchedule.lean) proves equivalence with occurrence at a prefix of a complete schedule. Without the rank, an ideal alone need not be reachable.

[Job.compile](../examples/BelfryCompile.lean) solves a finite Boolean job, respecting literals and retaining an already valid seed. Failure excludes every pair of local programs. [Scene.synthesis](../examples/BelfryCompile.lean) connects a finite job to the resource criterion by semantic erasure. Arbitrary propositions and classical views do not become executable by that theorem. Supply executable keys, support and finite covers for computation.

The [audit](../examples/belfry-check.lean) names the theorem roots. The fragment establishes a local one-bit interface. It assumes the supplied world and observation maps account for the histories of interest. It does not decide unrestricted distributed synthesis, fairness or host transport correctness.
