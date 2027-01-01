# When may another writer act alone?

[Realization laws](INDEX.md) · [Lean audit](../examples/braid-check.lean)

A participant offers a language of operations it may perform without checking with anyone. The other participant wants to know when it can do the same. Both may write the same field. A permission must preserve each immediate answer and the meaning of the merged state under every future request.

## Source and observations

Braid is a semantic fragment embedded in Lean. A local clause gives a total deterministic answer and successor on a state and action. Rejection can be an answer. A participant supplies a prefix-closed language of private orders, expressible by a finite labeled menu with a starting vertex and permission to stop at every vertex. The word model also admits infinite state spaces and nonregular languages.

    program   ::= world answer next
                | product program program
    party     ::= leaf menu | link party party
    execution ::= fork party dual | close | serve word | move side destination

This grammar names the semantic constructors. There is no text parser. Product feeds the same action to both components and exposes both answers. Link composes independently chosen streams. The compiler may reject a link. In a fork the second side can request the greatest permission compatible with the first. A move freezes only the moving side. Close requires both owners to be ready. Repeated forks may have different sites and permissions.

Write s·u for the state after word u, O(s,u) for the reply sequence and s ≈ t for equality of O on every future finite word. Two parties choose u and v independently from L and R at common base s. Every interleaving must give each participant exactly its isolated answers and end equivalent to s·vu. This quantifies over every order preserving the two local orders. It also includes both serial extremes. No global visibility is promised while the fork remains open.

## Greatest permission

At the right worker's current state q, test candidate b against every u in L.

    O(q,u)             = O(q·b,u)
    answer(q·u,b)      = answer(q,b)
    (q·u)·b            ≈ (q·b)·u

Call this test Permit. Start at s, check each right action and advance the right state alone. The resulting language L⊥ is prefix-closed. [greatest](../examples/BraidShuffle.lean) proves compatibility exactly when R is included in L⊥ for prefix-closed L and R. In the forward direction truncate to the first right action, compare both extremes and peel the action. In the reverse direction commute the first right action across the preceding left prefix. Its final equivalence transports the rest of the run. Prefix closure is essential at that cut.

[duality and changeGrant](../examples/BraidRights.lean) give a reversed inclusion law. L can grow to L⊥⊥ while exactly preserving the right continuations after any already admitted prefix. This preserves the same base and the original right grant. The pair (L⊥⊥, L⊥) is maximal under joint inclusion. Different starting promises may produce incomparable pairs. For a synchronous product with visible component replies, [intersect](../examples/BraidDecoder.lean) gives the intersection of the component permissions.

## Groups of writers

The compiler can avoid enumerating all interleavings of an existing group. Fix at the base one witness for each observable source state and outgoing operation. More precisely, use a prefix-closed sublanguage D of L such that for each ua in L there is wa in D with s·u ≈ s·w. Then L⊥ = D⊥. [compress](../examples/BraidEdge.lean) proves the single-edge step by comparing both prefixes and their extensions. After either language admits the same right prefix, exchange transports each witness to the new right state. The induction starts from coverage at s alone.

[assemble](../examples/BraidCoalition.lean) maintains one serial order representing endpoints and one order per possible final writer representing edges. At a link, prepend the other child's endpoint order to each child test. If the final event belongs to the left child, move the right child first, replace its history by an equivalent endpoint representative, and place the left edge witness last. The other case is symmetric. Each order ranges over all allowed words of its constituent parties, including early stops. Testing a new writer against these orders is exact. Testing two groups needs the cross product of their order lists.

[orderFloor](../examples/BraidLower.lean) gives a matching worst case in this test model. Each of n existing writers may tick once. A probe i changes only the reply when i is the nth tick. Without a probe all ticks commute. If no chosen order ends with i, testing every subsequence of every chosen order misses the violation. The bound applies to suites of order templates of length at most n shared across probes. It does not bound arbitrary symbolic decision procedures.

[chainLanguage and nodeCost](../examples/BraidChain.lean) implement a serial test with the disjoint sum of its menu vertices. Switching takes the second menu's first edge. The [linker](../examples/BraidLink.lean) retains these menus. [linkExact, linked and groupCost](../examples/BraidAdmission.lean) certify the Boolean group check, optional link and staged permission at any reachable right state. Each order has additive vertex count. Edge count, equivalence search, and construction time have separate costs.

## Coordination, communication and movement

For finite covers, [allow](../examples/BraidCheck.lean) explores a graph of two world states and one peer menu vertex. The pair starts at q and q·b. Check all reachable final conditions and outgoing reply equalities. Another paired search over the free alphabet decides ≈. [principal and pairSynthesis](../examples/BraidSynthesis.lean) build menus with world states alone for the inferred writer. The general supplied menu still needs its current vertex.

A failed check rules out extending the independent language while keeping the other promise and all observations fixed. The controller may close and serve the deferred request once. In the [movement semantics](../examples/BraidMove.lean), ready, sent and installed are distinct. Only ready owners act. The administrative steps preserve the residual and menu continuation. [everySchedule](../examples/BraidEpoch.lean) ranges over arbitrary finite series of closures, coordinated suffixes and new forks.

For compatible languages containing the empty word, two independent final codes admit a decoder exactly when each code separates inequivalent isolated endpoints. Necessity sets the peer idle. Sufficiency exchanges the two words to substitute the endpoints one at a time. The abstract converse uses choice. The [finite merger](../examples/BraidMerge.lean) searches the left menu from both s and the right endpoint, returning the second result when the first matches the left summary. A canonical representative can be selected by first equivalent state. This alphabet result assumes a common base, no other side channel and unrestricted later observations.

## Cost boundary

[hot and staged](../examples/BraidTable.lean) use a flat vector of guard, answer and successor, and a separate join vector. The first has |S| × |A| cells, the second |S|³. The guard adds no vector reads over direct evaluation of an action. A join needs one more read. The model charges neither bits per cell nor index arithmetic. It excludes graph construction, control traffic, transfer, waiting and host costs. [Market.optimal](../examples/BraidPlace.lean) minimizes the worst supplied price among distinct initial pairs and responses moving the first owner while avoiding the second. It assumes finite nonempty requests, one response and no probability model.

The proofs leave concrete code generation, scheduling fairness, transport faults, variable membership during a fork and unrestricted application-language elaboration open.
