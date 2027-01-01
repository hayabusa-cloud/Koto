# What can a replacement still observe?

A participant knows a sensor reading and a few incoming reports about one legal history. Different readings can be correlated. Keep the history type W fixed, even when hiding a whole network. This prevents a replacement from relying on cases that could never occur.

Cairn separates two questions. Before any message is sent, a receiver may adapt to another encoding of the same distinctions. After a bit has been published, a replacement may have to honor its exact value. The [audit](../examples/cairn-check.lean) covers both questions.

## Open networks

A supply a maps a port i and history x to a value. Write i[x=y] when a i x = a i y. A [network](../examples/CairnPort.lean) has ranked senders, exposed wires and separation requests. Each sender has a private sensor, a finite input list, finitely many predecessors of lower rank and a finite menu of messages.

    address e x = (sensor e x, inputs e x, predecessor messages e x)
    require (I,E,x,y)   iff   some input in I or wire in E separates x and y
    Fits p q            iff   one legal code respects input coincidences p
                              and all requested output distinctions q

Legality includes menu membership, equality of messages at equal addresses, and satisfaction of every request. Input coincidences act as assumptions in the address and request rules. For actual supplies, factorization gives local encoders with an inhabited message type. Readers that require a result request separation of each pair with different results. The same factorization yields decoders. A code is chosen for the whole supply before the history becomes known.

## Expressiveness at fixed ports

A property P is closed if a supply passes whenever every finite list of its true coincidences can be matched by some passing supply. Equivalently, rejection has a finite witness of lost distinctions. The witness may mix several pairs of histories.

1. [Finite support](../examples/CairnFinite.lean) and compactness of the finite message choices give closure for every network. Neither the history type nor the set of senders needs to be finite.
2. Given two distinct histories s and t, [representation](../examples/CairnBoundary.lean) constructs a parallel bank of independent one-bit senders with three-valued sensors for every closed P. For each forbidden list a single reader must distinguish s and t. The construction preserves the original histories, ports and supply alphabet. It may use infinitely many readers and sensors.
3. The [switch](../examples/CairnSwitch.lean) carries a distinction at another pair x,y to s,t. Orient the pairs as x,y and l,r with y and r distinct from each other and from x,l. A bit h ties x to l, must separate y from r, and together with the input must separate x from y. If the input collides, h must tie l to r. Otherwise it can separate l from r. Direct tests handle the anchor pair. Diagonal coincidences are automatic.
4. With [Boolean private sensors](../examples/CairnSharp.lean), independent senders and both bit values available, sending each sensor unchanged dominates every code. Rejection then has a witness at **one pair**. [Direct requests](../examples/CairnDirect.lean) realize exactly these properties without auxiliary senders. For distinct u,v,w the disjunction that port 0 separates u,v or port 1 separates u,w is closed and has no such representation.

This is a semantic characterization. It gives no algorithm for listing all forbidden sets of an arbitrary predicate.

## Sharing and replacement

[Composition](../examples/CairnJoin.lean) hides one intermediate relation M.

    link(P,Q)(p,q) = ∃ M. P(p,¬M) ∧ Q(M,q)

One can always take M to be the actual output coincidences of one producer. This also holds with two simultaneous consumers. Linking associates. At a fixed input, replacement preserves feasibility in every downstream network exactly when each legal old code has one legal new code whose output equalities imply the old ones at every port. A per-port adapter recovers the old values when their type is inhabited. The converse uses finite downstream tests and compactness to obtain one common code. No packet contents or times are visible beyond these observations.

## Published bits

A [relay](../examples/CairnRelay.lean) observes X. Connect readings x and y by an inequality when some reader retains the same local view on two histories with those readings but requires different answers. A decoder exists precisely when the bit assignment respects all such inequalities, assuming an inhabited answer type.

For general signed edges, [paths](../examples/CairnPath.lean) accumulate exclusive-or. An assignment on named readings extends precisely when every closed walk has even sign and every path between names agrees with their bits. This includes aliases, infinitely many names and hidden components. After consistency is checked, any failed handoff has a two-name witness. [Substitution](../examples/CairnCut.lean) preserves every admissible assignment exactly when either the old problem is inconsistent or the new problem is consistent and every new path constraint on names already follows from the old problem.

With finite covers of histories and readers, the [compiler](../examples/CairnCompile.lean) constructs the inequalities and represents literal pins relative to one reference bit. [Contraction](../examples/CairnSolve.lean) substitutes one name and its sign through the remaining edges, then lifts a solution back. It rejects exactly inconsistent inputs. Every legal seed survives unchanged. This computes a code without enumerating all bit functions.

## Replacing both endpoints during delivery

An old claim is the reader, its retained view, the bit already sent and its promised answer. The new relay can have an entirely different sensor and history type. It must serve all new histories and all still pending claims with one decoder per reader. Readers cannot inspect a version tag.

The [overlap theorem](../examples/CairnOverlap.lean) reduces this problem to three tests. Old claims at the same address must agree. Fresh conflicts impose their usual edges. Whenever a fresh history gives a reader the old view but demands a different answer, the new sender must emit the complement of the old bit there. No other old observation constrains that sender. Fill the old entries of the fresh decoder with their promised answers. Every overwritten reachable entry already agrees by the third test.

This gives a two-claim criterion for an arbitrary family. Check the new task alone, then check every pair of old claims together with that entire task, allowing a different implementation per pair and repeating a claim for a singleton. The two-pin property collects the forced symbols into one solution even for infinite families. The resulting decoder works for the whole family. This criterion concerns one common bit and deterministic readers. The obligations depend on what remains unanswered at the cut.

## Why the common alphabet matters

With [three symbols](../examples/CairnColors.lean) no fixed bound on the number of old claims tested together suffices. Make each vertex of a graph a possible fresh reading. One reader per edge confuses only the endpoints and needs different answers there. One further reader knows the vertex and expects true on fresh histories. A claim on vertex v asks that reader for false when it sees v and the third symbol. This forbids that symbol only at v.

For every odd cycle of length at least three, all claims together leave only two colors and no code. Omit any claim, give its vertex the third symbol and alternate the other two along the remaining path. Thus the obstruction concerns old addresses required simultaneously. The fresh task is feasible, and the old claims agree as a partial function. This uses the same deterministic observation rule as the binary theorem.

See also [bounded reports](ridge.md) for planning across future demands. Delivery, public choice of plan, and the cost of physical transport are separate obligations.
