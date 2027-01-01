# Deriving a communication schedule

A keeper knows two barrier states. A pilot knows which passage a crew will take. The keeper may disclose only the barrier on that passage. Can a successor settle the crossing in time? Where must the choice travel first? Weft answers these questions for a fragment with public transmission opportunities and private values.

The [proof inputs](../examples/WeftCut.lean) use the channel equivalence from [Telltale](telltale.md). The development is local to Koto. The [audit](../examples/weft-check.lean) lists its theorem roots.

## Language

    history W
    site i senses u(i,t) at t
    offer e from i to j at t after δ releases g(e)
    decide i at t by d(i,t)
    P ∧ Q
    place p in P

A history resolves the legal exogenous inputs, including future readings. Each observation, release and decision is a function of a history. Interpret a function by its kernel, the pairs of histories receiving equal results. The semantic interface also accepts relations directly. Use a universal decision relation where no answer is requested.

Each placement instantiates endpoints, local evidence, disclosure rights and delay. It must implement the intended readings and answer meanings at the assigned roles. A caller who changes the observation contract must justify that change. The planner checks each instance against its own contract.

A site retains its readings. A time is a natural number. Delivery is usable at its arrival time. Duration is strictly positive. For different send times or release rules, use a separate opportunity identifier. The source gives the available opportunities. The compiler selects the calendar A, the set of identifier and time pairs it actually uses. Private data cannot condition the existence, time or destination of a send. No feedback is possible within one instant.

## Meaning of a local program

Write U(i,t) for raw observational equality and G(e) for required equality of released values. Let M(e,s) be an arbitrary message function. Local indistinguishability K is

    K(i,t) = U(i,t) ∩ ⋂ ker M(e,s)
       for (e,s) in A, dst(e) = i and s + δ(e) ≤ t.

Every chosen message must be equal on both K(src(e),s) and G(e). A decision relation D succeeds if K(i,t) ⊆ D(i,t) everywhere. For kernels, [factor](../examples/TelltaleChannel.lean) gives actual functions on reachable observations with an arbitrary fallback off the image. Thus locality follows from equality of histories. The general existence theorem permits arbitrary alphabets and classical functions.

## The distinction calculus

A judgment A ⊢ (i,t) separates x,y has two rules.

* **Reading.** U(i,t) distinguishes the pair.
* **Transmission.** Choose a send in A arriving at i by t. Choose a Boolean test constant on G(e) which separates x,y. Every pair u,v separated by that test must have a derivation at the source by the send time.

Each branch decreases time. The rule may have infinitely many premises. Following only x,y is unsound. For the keeper, vary the selector while holding both barrier states fixed. The message must remain equal because the inputs at the keeper are equal. Now hold the selected barrier fixed and vary the unselected barrier. The message must again remain equal by disclosure. Alternating these two operations connects all four choices of barriers. Without the selector the keeper can send no nonconstant allowed message.

[necessary](../examples/WeftCut.lean) turns any actual unequal pair of message symbols into a Boolean test by selecting a fibre. Every pair separated by the fibre has different sender evidence. Induction on time proves necessity.

Conversely, write B for the complement of derivable separation. At each opportunity publish the equivalence class under the reflexive, symmetric and transitive closure of B at the sender together with G(e). Every derivable test is constant on each class. [same_best](../examples/WeftProtocol.lean) proves that the resulting receiver equality is exactly B. This single family of messages realizes all individually feasible decisions at once. For a common plant and calendar, conjunction composes for arbitrary families. Changing disclosure rights or bounding the joint message size changes the hypotheses.

## Deriving the required transmissions

Guess a family R of pairs that remain equal at all sites and times. An obstruction has R ⊆ U and some R-pair forbidden by D. Its clause is the set of all offers (e,s) for which some R-pair at the destination, at or after arrival, lies outside the closure of R(src(e),s) together with G(e).

[transversal](../examples/WeftObstruction.lean) proves that a calendar succeeds exactly when it intersects every obstruction clause. If it misses a clause, induction on separation shows that all pairs claimed by R do remain equal. If a calendar fails, its B is an obstruction whose clause it misses. The conjunction of contracts takes the union of their obstruction families. An empty clause witnesses impossibility even with all offers enabled.

Discard the clauses already hit by a component. The remaining clauses specify exactly the additional offers that would make it work. [contextual](../examples/WeftContext.lean) compares two components with a shared offer vocabulary. Every extension working for the old one works for the new one iff each remaining new clause contains a remaining old clause. For necessity, extend by every opportunity outside the offending new clause. This test requires neither finite histories nor minimal clauses. It compares feasibility under extensions. It does not promise equal messages, equal price or a continuation after earlier sends.

## How expressive are the clauses?

[coverage and characterization](../examples/WeftExpressive.lean) prove a converse. Take any family of clauses indexed by J. Use two sites and one tick. The history is absent or names one clause. The sender sees it. The receiver starts with no evidence. An opportunity may distinguish a named clause from absence exactly when it belongs to that clause. Require the receiver to recognize each requested name. Missing a clause identifies its name with absence on every selected channel. Hitting every clause lets the receiver recognize all names. The construction uses just one history per clause plus absence.

For any upward-closed property P of calendars, take one coordinate per candidate calendar Z, put e in its clause exactly when e is outside Z, and request only names Z that fail P. A selected A hits every requested clause iff P holds of A. Otherwise the name A witnesses failure. Thus upward closure exactly characterizes the expressive power at this interface. The number of names can be exponential in the number of offers.

## Executable fragment

| Proof input | Result |
| --- | --- |
| [Circuit](../examples/WeftCircuit.lean) | Finite sensor, permit and answer rows. Select predecessors by destination, chosen mask and arrival time. Compute connected components by graph search. |
| [Lower](../examples/WeftLower.lean) | Row equality at every scheduled send agrees with the unrestricted optimal message kernel. The induction processes a send only after its predecessors. |
| [Planner](../examples/WeftPlanner.lean) | One decision time per site. Reflection over all pairs decides feasibility. Search every placement and mask admitted by the caller. A missing result means no legal encoding works for any allowed candidate. |
| [Table](../examples/WeftTable.lean) | An address agrees exactly when the local reading and every predecessor agree. The first predecessor is the low digit. The read returns the selected value after one vector access. |
| [Machine](../examples/WeftMachine.lean) | Every selected send and decision executes using only the local reading and its incoming cells. The winning cost is globally minimal in the specified family. |

For n positive histories and k predecessors, the dense layout has n^(k+1) entries. A worker needs k multiply-adds and one result lookup, the same as direct mixed-radix indexing. Sensor acquisition, loading the input digits, machine integer bounds, scheduling, copies and I/O are outside this vector-read model. The planner enumerates exponentially many masks. There is no claim about asymptotic storage optimality, native instruction counts or memory latency.

The finite rows are a typed input language. Translation of arbitrary Koto expressions, automatic discovery of the history domain and proof of a transport implementation are separate obligations.
