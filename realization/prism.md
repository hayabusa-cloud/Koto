# Reading a changing causal world

[Realization laws](INDEX.md) · [Prerequisite on reader prices](lookout.md) · [Theorem selection](../examples/prism-check.lean)

Suppose entering a gate precedes launching. A reader asks about entry, gets “no”, then asks about launch and gets “yes”. Each reply was current when sent. The two replies cannot describe the same causal history. Which observation programs can use an ordinary branch for every remaining question?

## Worlds and observations

A world is an ideal of a preorder on named events. Write i ≤ j when j requires i. Worlds may be infinite. They need only be downward closed. Distinct equivalent names are individually priced. There is no conflict relation or requirement that the chosen world was ever physically present.

A local observation denotes a result on worlds. The finite executable fragment has two forms.

```text
t ::= ret y | probe i t_yes t_no
⟦ret y⟧w       = y
⟦probe i l r⟧w = if i ∈ w then ⟦l⟧w else ⟦r⟧w
```

[Sequencing](../examples/PrismStage.lean) replaces return leaves by continuations. Its denotation uses the same w throughout. Compose before specializing, or pass the facts accumulated on the incoming branch. Two independent compilations from empty facts may disagree on a shared world.

## Derivation

On each branch carry P, the downward closure of positive replies, and N, the upward closure of negative replies. Start with both empty. Replace a test in P by its yes branch and one in N by its no branch. At any other test retain the probe and specialize both children under the corresponding extended facts. For a disjoint, closed context, P and the complement of N are the least and greatest possibilities. They disagree exactly on the surviving tests.

* [Exact boundary](../examples/PrismExact.lean). Every transcript under every stream of replies fits some admissible cut exactly when this transformation fixes the script. The proof can force either first answer and splice in any later stream. The transformation preserves static meaning, is idempotent and never increases the number of probes in the syntax tree.
* [Moving execution](../examples/PrismRun.lean). Every retained probe occurs at most once along a path. Suppose every positive reply belongs to an upper cut and every event from a lower cut answers positively. Even with arbitrary regressions between replicas the complete transcript occurs on one cut between those bounds. The original observation returns the same result there. The bounds may always be chosen empty and full.
* [Placement](../examples/PrismPlace.lean). At an internal node choose the site minimizing the cost to move and read plus the larger of the two remaining optimal costs from that site. The site menu must cover all choices. The policy may use preceding answers. Every worst branch sequence is realizable on a fixed cut. Consequently every moving bill of the generated policy is at most some static bill of any rival policy on the same residual script. Competitors cannot reorder probes or observe the current reply before choosing a site.

This is an exact cost result for a direct tree of tests and returns. The program carries no causal inference machinery at run time. A predicate independent of its branch can still admit a cheaper script. A binary tree can already be large before pruning.

## Different quantifiers give different boundaries

**All field prices.** [Price rigidity](../examples/PrismOrder.lean) and [reduction](../examples/PrismFactor.lean) address a stronger question. A single deterministic reader must beat every correct reader on each world at every nonnegative field tariff. Over all cuts this is possible exactly when the outcome factors through isolated names and the extension obtained by clearing all other names admits a least reader on the unrestricted Boolean cube. An isolated name has no distinct comparable name. This rules out even a single essential prerequisite on a nontrivial chain. Restricting the domain of cuts can change the conclusion.

**A fixed batch.** For every growing history to admit one joint cut, [reverse the dependencies](../examples/PrismSchedule.lean) among the queried occurrences. A consequence must be queried no later than its cause. Tied occurrences see equal worlds. This is the least sufficient preorder. If an edge is missing, assign the full cut to the upset of the consequence query and the empty cut elsewhere. This produces the gate failure above.

**Result receipts.** A fiber is the set of cuts yielding a particular result. For pointwise finitely observable outcomes, a nonempty fiber has the following equivalent descriptions.

1. Whenever individual literals from a finite record of a valid world can each agree with the result, the whole record can agree with it.
2. The fiber is closed under binary union and intersection and contains every cut between any two of its members.
3. A single finite list of event values characterizes the entire fiber.

[Intervals](../examples/PrismWindow.lean) prove the first equivalence and joint consistency of arbitrary families of pairwise compatible intervals. [Receipts](../examples/PrismReceipt.lean) build the list from local certificates at the two endpoints. Given a reader least for every price, the result determines its full transcript exactly when every realized fiber passes this test.

**An unbounded adaptive reader.** For [growing raw histories](../examples/PrismLive.lean), hide the upward cones of earlier misses. This returns the greatest subcut of the current cut preserving earlier answers, with a limit for infinite conversations. A reader total on every fixed cut cannot make infinitely many completed queries under that discipline. [Handoff](../examples/PrismCarry.lean) characterizes a sufficient label by agreement on the hidden set restricted to the future query menu. It assumes a future reader can test any allowed name on a full world. These results concern completed replies. They impose no delivery deadline.
