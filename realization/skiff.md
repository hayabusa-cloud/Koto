# Which changes can finish after linking?

An encoder changes its payload before its consumer changes the decoder. An old payload may still arrive after the decoder changes. Which combinations preserve the promised result? Which live changes require an atomic installation across machines? Can a component answer both questions without revealing its internal graph?

This [semantic fragment](../examples/SkiffPolicy.lean) uses predicates and a recursive query machine as source languages. The [executable fragment](../examples/SkiffSolve.lean) takes local delivery judgments with covers of the declared inputs. Neither adds a surface keyword.

## From local meaning to an order

A cut `u : E → Prop` records decisions already using the new code. A query `ask i k` runs the installed code for decision `i` at key `k` and branches on its Boolean reply. A program admits a cut if no finite path reaches a bad state. Define `x R y` when every admitted cut containing `x` also contains `y`. Arrows point to prerequisites.

[characterize](../examples/SkiffPolicy.lean) proves that the admitted cuts are exactly the downward closed sets of this preorder iff the policy contains the empty and full cuts, preserves binary intersection and union, and each rejection persists under agreement on finitely many decisions. To approximate a downward closed set on a finite list, separate each requested positive from each requested negative. Intersect each positive's witnesses, then take their union. A rejected approximation would contradict finite refutation. [extraction](../examples/SkiffPolicy.lean) discharges that last condition by replaying an offending path. The policy allowing either of two predecessors to enable a third fails intersection. It cannot be compiled exactly by this rule.

## Atomic change and progress

A [step](../examples/SkiffRun.lean) adds a finite set authorized by a downward closed permission and leaves a closed cut. A finite run starts at the empty cut. Write `↓x` for all prerequisites including `x`, and `[x]` for mutually dependent decisions.

* [realizable and live](../examples/SkiffProgress.lean) characterize exactly the reachable finite cuts and individual changes. A change can finish iff its past is finite and every class there has permission. Each class must enter together. Conversely, build strict prerequisites first and install the remaining class.
* [enabled and notices](../examples/SkiffNotice.lean) characterize a local decision to fire. For each strict predecessor `z`, the worker must see some strict predecessor `y` with `y R z`. Otherwise the strict past and the same past with every dependent of `z` removed look identical. This lower bound permits arbitrary computation over the chosen current flags.
* [completion](../examples/SkiffFair.lean) equates the limit of a fair schedule with the set of live changes. [delivered](../examples/SkiffDelivery.lean) allows different notice delays. Safety requires truthful positive notices. Progress uses persistent delivery and service for continuously enabled live changes. An infinite prerequisite chain may have no first step.

## Linking hidden workers

Expose distinct public names by `p : P → E`. Each decision has a site. A client adds arbitrary dependencies between public names. The [summary](../examples/SkiffInterface.lean) contains public reachability, the live public names and the following sets of sites.

    B(a,b) = { site(x) | p(a) R x and x R p(b) }

Close public reachability with the new dependencies to obtain `D`. Form `B′(a,b)` by taking the union of `B(i,j)` for `a D i` and `j D b`. A public change `a` is now live iff its public past in `D` is finite and each `b` there was live and has permission for `B′(b,b)`. A newly enlarged class must touch a port. The [path decomposition](../examples/SkiffLink.lean) accounts for every hidden decision on such a cycle.

[client](../examples/SkiffTrace.lean) gives one hidden run for an entire increasing stream of finite closed public checkpoints consisting of live names. The checkpoints can sample arbitrary finite batches. They do not report intervening steps.

For a fixed site permission, observe possible checkpoint streams and whether a first switch at a named port can use only a given set of sites. [Component.full and Component.basis](../examples/SkiffContext.lean) prove three equivalent refinement tests.

1. Every such observation of the source remains possible under every client.
2. [Sim](../examples/SkiffCompare.lean) preserves live names, introduces no new prerequisites at them, and uses only original sites on each retained interval whose original footprint is authorized.
3. Check constant streams without added edges and first switches after adding a single reverse edge.

For the last test, closing `a R b` with `b → a` makes precisely the sites of `B(a,b)` necessary at the first switch of `a`. [probe](../examples/SkiffFirst.lean) proves attainability within that budget whenever `a` was live and the budget is permitted. This result does not observe per-step timing, order of hidden messages, or failures.

## Executable fragment and costs

[Serves](../examples/SkiffBuffer.lean) requires a current reader to accept any version a sender could already have issued. Reject an invalid old pair, a new reader unable to consume an old message, or an invalid new pair. Each failing new-sender, old-reader combination contributes one edge. The reflexive transitive closure is the unique semantic preorder. This contract is appropriate when old messages can be delayed arbitrarily. A protocol that drains channels may admit more choices.

[solve](../examples/SkiffSolve.lean) rejects precisely when no covered deployment can finish with site-local atomic edits. It minimizes the supplied fee among feasible choices. [chooseReads](../examples/SkiffGuard.lean) minimizes a supplied observation cost. The specialized guard does one flag access per emitted address. Search, closure and proofs stay outside that count. Duplicate addresses count twice. Message latency, transport, memory management and machine instructions are outside the model.

[Audit declarations](../examples/skiff-check.lean) · [Installation groups](tern.md) · [Realization index](INDEX.md)
