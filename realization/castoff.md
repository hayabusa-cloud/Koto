# When must a reader change its rule?

[Realization](INDEX.md) · [Proofs](../Proof/Castoff.lean) · [Retained permissions](roam.md) · [Live storage](travel.md)

A reader may use only the old address before it switches and only the destination afterward. The old address must work until pickup. The new one must work from deposit onward. The reader can switch at any time in between. How much of this protocol is forced by the local application rule? What disappears if the change itself is private?

## Semantic fragment

Events name occurrences. Two identical values delivered twice have different events. A local clause specifies when an obligation is present, the event changing the reader and which phases can serve it. The client need not name a message, lock, route or barrier.

    term   ::= base R | span enter leave switch old fresh
             | term ∧ term | expose f term | resume D term
    R      ⊆ E × E
    D      ⊆ E
    old, fresh ∈ Prop
    f      ∈ V → E

This is a mathematical language interpreted in [Lean](../Proof/Castoff.lean). There is no parser extension. A base edge x → y requires x to have happened whenever y has happened. Inclusion in the reflexive transitive closure R* allows coincidence. A closed cut D contains all predecessors of every event it contains. A span requires

    enter ∈ D ∧ leave ∉ D  ⇒
        (switch ∉ D ⇒ old) ∧ (switch ∈ D ⇒ fresh).

Conjunction shares event names. Exposing an interface restricts observations along f. Resuming removes an already closed past. The judgment for implementing a term by an order S quantifies over **all** S-closed cuts. The distinction from asking which individual cuts satisfy the formula is essential.

Suppose old is true and fresh false. The cuts {enter} and {switch} each satisfy the formula, but their union does not. Any family of cuts of an order is union closed. Representing exactly those individually safe cuts by an order is impossible. Instead ask for the least restriction on complete executions in which the interval really occurs.

## Derivation and its converse

For any sets P and N, no closed cut contains all of P while avoiding N exactly when some n ∈ N reaches some p ∈ P. For the difficult direction, take the downward closure of P. This proof of `separation` needs neither enumeration nor a finite-support hypothesis. It handles empty or overlapping sets.

Apply this test to each forbidden combination of exposure and phase. The compiler emits the following requirements in `Need`.

| Locally rejected phase | Dependency |
| --- | --- |
| Old | switch → enter |
| Fresh | leave → switch |

The rule `forced` gives the precise exception. The candidate order can also satisfy the span if leave already reaches enter. In that case the interval never appears. Otherwise every emitted edge must be reachable. Suppressing an interval can compete with enforcing its changes, so an optimizer cannot assume there is a least order across those alternatives.

For an arbitrary family of spans, `derive` takes the union of the base and the emitted edges. It is always sound. Among implementations in which each interval can occur, `weakest` proves that satisfying all clauses is equivalent to including the derived reachability. A usable least implementation must itself pass the exposure test. For complete natural timestamps with entry strictly before exit, `histories` gives the corresponding equivalence for all time prefixes. Dependencies permit equal times. An executable strict schedule needs an additional ordering argument. If both phases reject a nonempty interval, the two requirements already force it to be empty.

## Optional exposure and a complete two-cut test

There is a more general synthesis question when the implementation may skip intervals. A caller supplies an arbitrary family F of observations that must remain possible. A supporting order S must admit every cut in F. Every cut S admits must be safe, including any additional cuts introduced by the order. Safety means satisfying the base dependencies and every local clause at that cut.

**Two-cut characterization** (`pairTest`). One supporting order exists iff for every D and E in F, both D ∩ E and D ∪ E are safe. The test includes D = E. It does not require F to be closed. Its unions and intersections only need to be safe. Neither F nor the event type needs to be finite.

Necessity follows from the closure of cuts of any relation. For sufficiency, `synthesize` keeps the base and makes a local choice for every span.

1. If no requested cut witnesses its exposure, emit leave → enter. All requested cuts satisfy this dependency.
2. Otherwise take a witnessing cut W. For a rejected old phase, consider any requested cut D containing entry. The intersection D ∩ W still exposes the obligation. Safety forces the switch into D. For a rejected fresh phase, take any D containing the switch. If D omitted exit then D ∪ W would expose a forbidden fresh phase. Hence D contains exit.
3. These are exactly the ordinary emitted edges. They suffice for every closed cut of the generated order. Different spans may use different witnesses. Their combined requirements still preserve every request.

The implementation can use a single pass over a finite request list to mark witnessed spans, followed by checking the candidate edges against each cut. The Lean definition uses existential quantification over F. It assumes no decision procedure for an arbitrary predicate.

There are three useful consequences.

- **Impossibility certificates.** If no solution exists, `obstruction` yields one fixed pair of requested cuts that no sound order admits together. The pair may coincide.
- **A greatest protocol.** Every safe cut alone is attainable (`attainable`). Thus a sound order encompassing all sound orders exists precisely when the family of all safe cuts passes the two-cut test (`greatestIff`). This conclusion uses orders allowing coincidence. A strict schedule is a separate question.
- **Multiple protocols.** Join two requests by a conflict if their union or intersection is unsafe. For any assignment of requests to identifiers, `policyCover` proves that one sound order per identifier suffices exactly when the assignment separates every conflict. Unsafe individual requests have self-conflicts. For finite nonempty safe requests the least number of policies is therefore the graph's chromatic number. This construction selects an order before the run. It does not splice incompatible orders midway through an execution.

The form of the local rule matters. In a language allowing three independent positive prerequisites to imply a fourth event, three separate singleton requests can pass all pair tests while their union violates the implication. Any order admitting the three also admits their union. The two-cut theorem depends on the two phases of an exposure interval.

## Linking and live change

A visible edge i → j holds when f(i) reaches f(j) internally. Every closed visible cut extends to an internal one by downward closure of its image, even if multiple ports name one event. Conversely every internal cut restricts to a visible cut. This is `projection`. By `projectedLink`, a cut of the union of two interface orders is exactly a pair of extendible cuts with a common visible observation. This form of linking synchronizes the declared interface. Additional shared state needs its own contract.

Given a closed past D, the residual system keeps edges with both ends unfinished. For any disjoint extension U, closedness of D ∪ U in the whole system is equivalent to closedness of U in the residual system (`resume`). Check closure again when adding dependencies across a live boundary. Requiring an unfinished event before a completed one invalidates that past.

## Private control and batching

Let each request i supply predecessor set Lᵢ and successor set Hᵢ. The map c assigns a switch to each request. An assignment of completed switches fits a cut precisely when a completed switch has every predecessor complete and each completed successor has its switch complete.

Eliminating a switch shared by i and j adds every edge Lᵢ × Hⱼ with c(i) = c(j), including i = j. `eliminate` proves necessity and sufficiency for an individual cut. A witnessing assignment marks the classes with a completed successor. `hidden` says every original cut extends exactly when every such cross edge was already reachable. This property survives adding visible dependencies (`context`).

Reachability alone admits a dangerous degenerate case. A single event required on both sides of a switch gives a reflexive path. Each cut extends, yet a real instruction cannot occur strictly between the event and itself. For a bounded natural timeline t strictly increasing on base edges, join i to j by a conflict when some x ∈ Lᵢ fails to strictly precede some y ∈ Hⱼ. A self-conflict rules out every assignment. Then `colorExact` proves

    no conflict shares a code
      ⇔ every old cut extends
        ∧ ∃ stamp. ∀ i.
            (∀ x ∈ Lᵢ. 2t(x)+1 < stamp(c(i)))
          ∧ (∀ y ∈ Hᵢ. stamp(c(i)) < 2t(y)+1).

The construction picks an even slot after all predecessors of each class. The time bound permits arbitrarily many events. Classes may share a timestamp. This is a feasibility characterization for a given assignment. It imposes no capacity bound on parallel execution and supplies no general graph coloring algorithm.

## Price of observable dependencies

For target reachability R* ranked strictly on R edges by natural numbers, suppose every supplied base dependency is reachable. Emit each cover of R* missing from the base closure. Every exact extension on the same alphabet must include every one of those direct edges (`factor`, `lower`). Conversely they suffice by induction on the rank difference (`realize`). The argument permits infinite orders with finite natural distances. It minimizes added dependencies by inclusion. New hidden events, packet aggregation and local implementation costs change the comparison class.

For a move, instantiate two spans. The old site rejects the fresh rule until pickup. The destination rejects the old rule from deposit onward. `bracket` reduces their requirements to pickup → switch → deposit. Determining when a real move has exactly this shape and whether a private reader can implement it without a notification are separate obligations for a storage machine.
