# What must a migrating reader remember?

[Realization laws](INDEX.md) · [Causal probes](prism.md) · [Lean audit](../examples/mosaic-check.lean)

A client claims that either A or B has charged. The application may admit that claim without disclosing a harbor. If the reader records A, it must later deny a request to observe A uncharged. That denial is wrong whenever B alone could have justified the earlier admission. Committing to B has the symmetric problem. After a change of worker, which explanations must still be available?

## Source contract

Mosaic reuses [Prism's scripts](../examples/PrismStage.lean) with Boolean leaves. An event preorder specifies prerequisites. A cut is any downward closed set of events. This model permits infinite sets and has no conflicts. The order need only be decidable for compilation.

```text
receipt  ::= ret Bool | probe event receipt receipt
rule     ::= Fin n → receipt
program  ::= [] | rule :: program
history  ::= sequence of admitted receipts

Accept(w, probe i l r) = if i ∈ w then Accept(w,l) else Accept(w,r)
May(g₁ … gₖ)           = ∃ cuts w₁ ⊆ … ⊆ wₖ, ∀ j, Accept(wⱼ,gⱼ)
```

Every probe within a receipt uses the same cut. [Atomic conjunction](../examples/MosaicCompiler.lean) sequences the second script on successful leaves. Two consecutive receipts can use different cuts. For example, absence followed by presence is possible across a step and impossible in one conjunction.

At a rule, a private request picks a receipt g. [Source evaluation](../examples/MosaicLanguage.lean) emits whether appending g to the admitted history is possible. Admission appends g. Rejection leaves the history alone. Both consume one rule. Output ends when either requests or rules run out. The public verdict is the contract. It certifies existence of a compatible history at each finite prefix. Different prefixes can use different explanations for earlier admissions. This excludes irreversible effects tied to a hidden choice, real-time freshness and promises of one physical execution.

## Deriving possible worlds

A finite list x generates its causal closure ↓x, possibly infinite. Retain a finite family S of such lists. A cut v is allowed if it contains some generator. Initially the sole generator is empty. An empty family denotes impossibility.

For each generator, explore the accepting branches of g. Collect their positive and negative names. Extend the generator with the positives. Discard it if its closure contains a negative. An antichain reduction removes duplicates and strict supersets modulo causal closure. This works because each consistent path has a least witness. Negative answers constrain that witness only. Later worlds can add the missing events.

* [Step](../examples/MosaicCompiler.lean) proves that v is allowed after g exactly when it bounds an allowed cut satisfying g.
* [Factorization](../examples/MosaicHistory.lean) replaces any admitted prefix by its compiled family before any suffix. [Reduction](../examples/MosaicMinimum.lean) retains every necessary minimal cone. Distinct lists may name the same cone.
* [Future tests](../examples/MosaicFuture.lean) can depend on any menu M, even an infinite one. Every possible M-local continuation from S is possible from T exactly when each x in S has a y in T with ↓y ∩ M ⊆ ↓x ∩ M. Union with ↓y transfers the witnessing chain. If the inclusion fails, choose one forbidden event for each opposing generator. A single receipt requiring all their absences separates the states.
* [Projection](../examples/MosaicProject.lean) restricts closures to a finite remaining menu, then reduces. It attains the minimum explicit support count against all such tests. Mutual refinement survives admission, denial and decreasing menus. Dropping a name before closing prerequisites would be unsound.

## Irrevocable choices

An endpoint must actually end a chain witnessing the admitted prefix. A finite collection is complete if every permitted future that remains possible can start from one of its endpoints. A projected support need not satisfy the last receipt. Keeping it as a claimed historical world would be an error.

[Witness bounds](../examples/MosaicWitness.lean) give an exact operational interpretation.

1. Every retained minimal cone is an endpoint. With all events available, every complete finite collection of actual endpoints must contain each minimal cone, even when the competitors use arbitrary infinite cuts.
2. For finite M, the size of the projected family is exactly the least number of actual endpoints. To attain it, lift each projected representative to a compatible genuine endpoint.
3. From **any** complete collection, a local receipt and a smaller finite menu admit an optimal successor collection. Every new endpoint extends some old endpoint and satisfies the receipt. One old endpoint can branch. Rejection permits pruning alone. This is an existence proof for actual explanations. The executable compiler uses symbolic projection.

[Intersection closure](../examples/MosaicHorn.lean) characterizes the special case of one explanation. For every finite positive prior, at most one actual endpoint suffices for all future tests exactly when the receipt's satisfying cuts are closed under binary intersection. An impossible receipt needs zero. The converse tests just the finitely many names of the receipt on an intersection. With n independent disjoint pairs, one disjunctive receipt per pair requires [exactly 2^n endpoints](../examples/MosaicWidth.lean). A conjunction of n disjunctions still describes the family compactly.

## What crosses the wire

A declared program can be much less expressive than the set of all future tests. [Table construction](../examples/MosaicMachine.lean) computes reachable states forward and numbers distinct rows backward. The terminal has one continuation. Each row maps every request to a verdict and a successor number. [Label equality](../examples/MosaicLabel.lean) holds exactly for states giving equal verdict streams on all remaining request words.

A fresh receiver with just the phase and program needs at least the number of distinct reachable rows in its deterministic handoff alphabet. A singleton requires no state payload. This count depends on distinguishable histories at the phase. It can be one even if a single such history has exponentially many explanations. A cached verdict prefix, route side information, an interactive decoder or additional shared storage changes the comparison.

The table interpreter uses one abstract lookup per consumed input. Building the table can be exponential. The result concerns the transition model, without a bound on host instructions, list indexing time, control traffic or allocation. The example is standalone within Koto.
