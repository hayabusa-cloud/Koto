# When can two reads follow every move?

[Realization](INDEX.md) · [Proof](../Proof/Tether.lean) · [Moving permissions](roam.md) · [Reader activation](castoff.md)

A service decides which sites may carry each mailbox. It also promises a reader the ability to reach any shared mailbox in two probes without receiving a program counter or remembering the last location. These two local obligations determine a placement language and a minimum marker alphabet.

## Meaning

The following is semantic notation for a realization fragment. Its constructors are represented directly in Lean.

```
offer a at i       P(a,i)
share a at i       p(i) = resident(a)
hold a             no i carries a
visit a            choose first(a), then optionally next(a,p(first(a)))
exchange x y       accept an offered pair and interchange its occupants
F | G              the reader must handle either deployment
```

A frame maps sites to a mailbox identity or a marker. The two sorts are disjoint. An idle mailbox still has an identity. A held identity is temporarily unavailable. A probe touches one site and observes its tag. Success requires touching the site of the requested identity if it is shared. Deducing the answer without touching it would change the bound. Reads are assessed on a stationary frame. The application observes successful actions. The lookup may be retried after interference.

`Basis P F` requires uniqueness of shared identity, respect for local permissions, the initial home frame and the isolated swap for every offer. Thus the diagonal and reciprocal offers are necessary for this basis. The compiler can take the mutual part of directed offers. All identically tagged payloads are indistinguishable for routing. Readers may use arbitrary static information about the family.

## An inverse from a single observation

Write `loc(p,a)` for the partial inverse at a shared identity. The key result is

```
two probes cover F
    iff
∀ p,q ∈ F.  p(a) = q(a) implies loc(p,a) = loc(q,a)
            whenever both locations exist.
```

Suppose a reader starts away from home. On the initial placement it must spend its second probe at home. An isolated swap avoiding its first probe is indistinguishable until then. Hence with two different alternatives the first probe is forced to be home. With at most one alternative, uniqueness already forces agreement when both frames show the same home tag. Conversely a partial function from that tag to the destination can be extended by any default for unused keys. See `first`, `necessary`, `decoder` and `exact`. `oneImpossible` handles a single nontrivial swap.

On full frames let f map a site to its resident. Comparing a frame to the swap with the current home occupant forces **f(f(i)) = i**. This also suffices. Thus fixed points and disjoint transpositions are the greatest full placement language within the offers (`reciprocal`, `greatest`). A third site on a cycle breaks the inverse. Without the isolated offers, a known cycle and its precomputed inverse can be legal.

For alternatives, `link` separates internal determinacy of each component from cross-component agreement on equal observations. Only keys used by a shared identity on both sides need to agree. This is a semantic linking test even for infinite families.

## The transient alphabet

A simple undirected service edge is listed once. Choose one endpoint x and a marker c from its menu. A mover uses a private hand and three whole-cell exchanges at x, y, x. After the first, x is marked and its old occupant is held. After the second, x still has the marker while y has the old occupant of x. After the third both are resident and the hand is empty. The same code works for the return. The intermediate frame of the outgoing trip forces the meaning of (x,c) to be y. Two different neighbors cannot share that key (`signal`, `forced`).

`Moves` checks each shared identity independently. Its home must either name its site directly or carry a marker naming that site under the selected code. `sufficient` makes the inverse independent of the rest of the frame. `synthesize` proves that a selection and a two-probe reader exist exactly when every subfamily of edges has at least as many available keys as edges.

The matching proof `Allocation.hall` has a finite, duplicate-free list of requests. Its option type and predicates can be infinite. A counterexample consists of a request sublist and a shorter list covering every one of its options. In a tight proper subfamily reserve the entire covering list and solve the remainder without it. Otherwise choose one option and charge its loss to the strict slack of every nonempty remaining subfamily. The result is classical existence. Deciding arbitrary menu predicates remains outside the fragment.

## Cost

If every edge can use either endpoint and the same k distinct markers, the exact bound is

```
∀ site sets U.    |edges induced by U| ≤ k |U|
```

`density` proves both directions through the rectangular set of endpoints and colors. `capacity` combines this with synthesis. The minimum is zero for an empty graph, otherwise the ceiling of maximum induced edge density. A star can use a single marker regardless of its degree, by opening the hole at each leaf. For a clique on n sites, k must reach ⌈(n−1)/2⌉. These are consequences of the general theorem.

This optimizes distinguishable in-flight tags within the one-hole exchange protocol. The reader's static table, movement count, memory width, cost of constructing a plan and retries have distinct prices. The lower bound assumes the full offer menu remains usable in isolation. Pruning unused offers, exposing the itinerary, using mutable side information or allowing a third probe changes the optimization problem.
