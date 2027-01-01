# How many words can replace a hidden worker?

Suppose a sender must multicast one word to two readers during a format change. A left flag works while only the left reader is old. A right flag works while only the right reader is old. Both work after the two readers change. The sender can switch after **either** reader. Intersect the two minimal successful histories and the sender loses permission. This is where a single set of prerequisites, as in [an order of switches](skiff.md), loses information.

[Pennon](../examples/PennonResult.lean) is a typed Lean model of one-shot changes. With at most `h` hidden workers and `b ≥ 1` possible fresh words per key, the exact worst-case alphabet for eliminating the workers is

    b + (b − 1) h.

The observer can synchronize with every public name and ask whether any one target can occur. Each public name has at most one owner in the implementation being simplified. The replacement may redesign keys and reader tests. The bound counts distinct words available to a key. It gives neither the number of bits per packet nor a conversion of existing payloads.

## Local meaning and execution

Take workers E, public names P, local request keys K and fresh words W. A worker announces at most one name. An unnamed worker is hidden. The [local law](../examples/PennonWidth.lean) is a predicate D(i,k,w,j,t). It says that the decoder of reader j in phase t can use word w on **every** input with issuer key k. A nonrecipient imposes no constraint. With U the set already switched, the installation rule is

    V = U ∪ {i}
    for every k there exists w such that for every j
        D(i,k,w,j,new) and (j outside V implies D(i,k,w,j,old))
    ------------------------------------------------------------
                         U → V

The choice forms a page indexed by k. It precedes the arrival of private inputs and cannot depend on a recipient or an unobserved field. Truthful notices understate the switched set. Knowledge can be stale because the outstanding old-reader obligations only shrink. A retiring issuer needs a separate check that its outstanding messages work in both phases.

A [plant](../examples/PennonRun.lean) generalizes this rule to any monotone enabling predicate. Start empty, take one installation at a time and retain earlier installations. A public cut is the set of names announced after finitely many steps. Write F for the family of these cuts. Replaying a witness from any larger state reaches the union. Thus one can extend **any** internal representative of a public cut to any larger attainable cut, even when a different hidden route originally reached it.

## What an observer can tell

[Linking](../examples/PennonLink.lean) interleaves steps that preserve the public view. First announcements synchronize. The linked family consists of cuts reachable from empty by adding one name at a time through the intersection of the two families. Two plants requiring opposite orders of a pair each allow the final pair in isolation. Their link cannot make a first announcement.

The following four tests for replacing A by B are equivalent.

1. Every public cut of A is a public cut of B.
2. For every allowed set U and target i, if A can reach i without leaving U, so can B.
3. Under every synchronizing partner, every target possible with A is possible with B.
4. Every predicate of infinite public checkpoint sequences satisfied by some run of A is satisfied by some run of B.

[Recovery and streams](../examples/PennonContext.lean) prove that a cut is attainable exactly when it has finite support and passes the separate tests for its members. Union combines the witnesses. For streams, extend the current representative at each checkpoint. [The operational tests](../examples/PennonTest.lean) include a partner that admits exactly the allowed names. These are existential observations. They hide elapsed time, private traffic and divergence.

## Necessary and sufficient word capacity

Consider an attainable U with i absent where adding i alone is impossible. Look for a set of names outside U and different from i that intersects **every** attainable cut containing i. The empty set works if i never occurs. The [width criterion](../examples/PennonWidth.lean) requires such a set of size at most b at each blocked extension.

* Necessity follows from one failed key. Discard words rejected by a new reader. For each remaining word pick one old reader that rejects it at U. Every history reaching i must have removed at least one of these objections.
* Sufficiency uses one potential obstruction per key. At a genuine obstruction, each usable word demands the switch of its assigned witness. Other keys impose no restriction. Adding i at an illegal cut fails its own key. At a legal extension every obstruction has a witness already present. Induction on first appearances proves equality of families.

For a nonempty alphabet this is an exact representation theorem. The construction uses classical choice and may introduce a key for every public subset. [One word](../examples/PennonUnary.lean) suffices exactly for families closed under binary intersection. With unique owners, hiding additional one-word workers preserves this closure. [Two words](../examples/PennonBinary.lean) suffice for any plant with a finite cover of public names if hidden workers are available without a budget. [The relay construction](../examples/PennonRelay.lean) uses a head-or-tail choice on lists. Only sublists of the cover can activate. The number of helpers can be exponential.

## What if the number of keys is fixed?

Suppose both K and W are fixed. Define a search problem for each public name i. The first party knows an attainable U that blocks i. The second knows an attainable V containing i.

1. The first party chooses a key k from U.
2. The second party chooses a word w from k and V.
3. Knowing U and w, the first party must identify a name in V outside U ∪ {i}. The name may depend on U. All positive inputs giving the same reply to that key must contain it.

[The fixed-budget theorem](../examples/PennonSearch.lean) says that such strategies exist exactly when some direct law over K and W passes every partner test. The search is a proof device. The two parties need no counterparts on the deployment network.

From a law, ask a failed key and answer with a word valid in V. Some old reader must object at U. That reader must be present in every V giving this answer. Conversely, declare unused answers invalid. For an answer in use, require exactly the switches common to its positive inputs. Every attainable extension satisfies this rule. The chosen key refutes every forbidden extension. This works for arbitrary types, even when no effective search is available.

### Independent groups

Consider a publisher that can switch once *some* reader from *each* group has changed. Readers can change independently. For a finite cover of readers and a nonempty alphabet, [the product theorem](../examples/PennonGroups.lean) gives a sharper test. Assign each group to a key. The word for that key must distinguish all combinations of one alternative from each assigned group, assuming each group has an alternative.

To force the assignment, withhold precisely one group. The questioner must issue some key for that obstruction. For successes containing one alternative per group, equal answers to that key must pick the same alternative in the missing group. Apply this simultaneously to every group assigned to the key. Conversely, ask for any missing group and encode the chosen alternatives of the groups assigned to its key.

For n independent pairs, k keys and b ≥ 1 words per key, [capacity](../examples/PennonCapacity.lean) proves

    direct implementation exists  ⇔  n ≤ k × floor(log₂ b).

The necessity proof permits arbitrary laws, even ones that mix groups. A key assigned t pairs must distinguish 2^t answers. The construction divides the pairs into consecutive blocks and packs their choices into bits. With one key the required alphabet is exponential in n. With one key per pair it has size two for n positive. This trade concerns the size of the request space in a redesigned law. An application with fixed key contents and decoders still needs its own row checks.

## Why each hidden worker costs at most b − 1

Take a blocked public extension. [Saturate](../examples/PennonPrice.lean) the current cut with all compatible hidden installations by finite union. Each remaining hidden worker is now blocked there. Start with at most b objections to the target. When one objection names a hidden worker, remove it and insert at most b objections to that worker.

A cycle could appear to justify itself. [The replacement lemma](../examples/PennonFrontier.lean) tracks a set S of names already expanded, initially the target. In any run meeting S, examine the **first** arrival in S. Its witness must lie outside S. The same argument works on adjoining the next hidden name to S. Each private name is expanded at most once, including shared names. The resulting public witness list has length at most b + (b − 1)h. The width criterion constructs the replacement.

For sharpness, [a chain](../examples/PennonChain.lean) offers b − 1 independent entrances at every intermediate stage and b at its end. Each entrance alone can precede the target. [The fan lower bound](../examples/PennonGap.lean) must hit each of those distinct two-name cuts. [Sharpness](../examples/PennonSharp.lean) and [trade](../examples/PennonResult.lean) quantify over every budget, including b = 1 and h = 0. The worker, key and public types in the upper bound need no finite enumeration.

## Executable fragment

[Finite tables](../examples/PennonWire.lean) check admissibility and issue a word in one indexed read from a prepared page. [Solving](../examples/PennonSolve.lean) greedily adds enabled workers to obtain the largest reachable cut and minimizes a supplied fee over a cover of feasible placements. [Fairness](../examples/PennonFair.lean) identifies the computed cut with eventual installation in any execution with truthful observations, persistent delivery and weak service. The solver operates on supplied matrices. It does not enumerate the general representation theorem.

The cost counts table reads after selection. It excludes setup, indexing arithmetic, serialization, transport and scheduling. The model assumes irreversible installations and omits faults and rollback. The [audit](../examples/pennon-check.lean) lists the checked statements. This example uses Lean definitions outside the standalone Koto parser.
