# Bounded messages before a public choice

An official knows two bids. One of the bidders will take over, but the official must send before learning which one. The successor knows its own bid and needs the other. A single binary symbol suffices for two binary bids. If the successor loses its local bid and must recover both, the same channel must distinguish every pair of bids. This difference arises from the application contract.

Loom studies a fragment with public offers, finite alphabets and local readings. Its [proof roots](../examples/loom-check.lean) are self-contained in Koto.

## Language and judgments

    history W
    offer e at stage k reads u after L releases g over D
    require separate x y using L
    future i reads v after L decides d
    P and Q
    choose placement from P by price
    expose j by h

A history records all exogenous choices relevant to the program. Each branch can have its own future requests. Earlier samples must omit private choices that have yet to occur. A placement supplies the local samples, finite ordered lists of available messages, strict precedence, disclosure policy, physical opportunities and price. Silence has a public schedule. A value-dependent choice of destination or timing would add an observation and must be modeled.

For one placement write C(e,x) for the symbol of offer e in history x. Each offer has a finite menu, possibly different from the others. A candidate is legal when all the following obligations hold.

1. C(e,x) belongs to the menu of e.
2. If the release g has equal values at x and y, the two symbols must agree.
3. If the sensor u and all earlier symbols in L agree, the two symbols must agree.
4. Each mandatory distinction has at least one input whose symbols differ.

The [network](../examples/LoomNetwork.lean) accepts equal-observation and equal-release relations directly. In the functional fragment, clauses 2 and 3 require the same symbol on the equivalence closure of their union. They do not allow separate choices of encoder for each receiver. Clause 3 is equivalent to the existence of a local function on the reachable sensor and input tuples, extended arbitrarily off the image when the output is inhabited. The elementary factorization is [Telltale.factor](../examples/TelltaleChannel.lean).

A decision generates one distinction (L,x,y) whenever v(x) = v(y) and d(x) ≠ d(y). Such distinctions are also sufficient, by factorization. A mandatory distinction is an elementary test on two histories. It can stand for a reader whose sensor identifies only this pair and whose answer separates them.

Write S(C) for all requests answered by C. A set A of public futures is admitted if

    ∃ C. Legal(C) ∧ A ⊆ S(C).

This order of choice makes the early code uniform. Composition with an additional set B requires A ∪ B under that same existential. Independently choosing witnesses for A and B is unsound.

## Which combinations of requests are possible?

A profile is a family of sets of futures. It is hereditary if it contains every subset of each member. It has finite character if a set belongs whenever all its finite subsets do. The empty family describes an impossible mandatory contract.

**Characterization.** These are exactly the profiles of bounded networks, over arbitrary types in the model. Every such profile can be presented on three histories with Boolean messages, one packet per reader and at most two inputs per relay. Two histories cannot present even a conflict between two separately possible requests.

The upper direction uses [compactness](../examples/LoomCompact.lean). For each cell (e,x), pin a symbol while retaining simultaneous solvability of every finite set of tests and pins. A chain union has this property since a finite set of pins is already covered by a single member or is empty. [Inflationary iteration](../examples/LoomChain.lean) and [maximality](../examples/LoomMaximal.lean) give a maximal set of pins. If a cell has no pin, each menu value has a finite refutation. Their union together with the menu test contradicts finite solvability. Pinning the finite support of one test transfers it to the chosen assignment. This classical proof uses choice. It supplies no algorithm on arbitrary histories.

Each sender test consults the two rows and the finitely many predecessors. Each reader test consults two rows on its input list. A finite set of checks therefore mentions only finitely many requested futures. [Network.finite](../examples/LoomProfile.lean) projects to those futures. Conversely, failing to find a simultaneous code always admits a finite separating set of checks. [Boundary](../examples/LoomBoundary.lean) shows why unbounded palettes and an infinitary reader invalidate the general compactness principle. Finite witnesses have no uniform bound on their arity.

For the converse use histories 0, 1 and ⋆. Require every offer i to separate 0 from 1. Request i asks that its offer separate 0 from ⋆. The two demands together force the symbols on 1 and ⋆ to agree. For each forbidden finite list L require that some member separate 1 from ⋆. If all of L were requested this would be impossible. For an admitted set A assign 0 and 1 their names and assign ⋆ the membership bit of i in A. Every forbidden list contains a nonmember.

[Representation](../examples/LoomRepresentation.lean) uses one offer per name. [Relay](../examples/LoomRelay.lean) implements the list tests through chains of blind relays. An empty list starts with a constant. A nonempty list uses its head symbol and the relay for its tail. A conjunction works for the constructed code. Every legal relay must propagate equality when both inputs agree, which proves necessity even for nonlinear competitors. The construction may use infinitely many readers and relays. It preserves the profile alone. It says nothing about the price, physical layout or exposed packets of an original network.

For the [lower bound](../examples/LoomThreshold.lean), if there are at most two histories and any legal code, choose for each offer a legal row distinguishing the pair whenever possible. This selection refines every legal row on that offer. Splicing these rows is sound because predecessor agreement implies agreement in the code from which the sender row came. Mandatory separations persist. A single greatest code answers every individually feasible request. Three histories are therefore necessary for the general representation.

## What can a replacement change?

In a closed comparison the tests are finite sets of extra future names. Inclusion of the two residual profiles is equivalent to matching each legal old code, including its base commitments, by one new code covering its entire service set and the new commitments. This compares what can be planned before publication.

After a peer observes messages, matching service alone may change their meaning. An [open interface](../examples/LoomLink.lean) exposes typed observations indexed by J. Each equation h(C,j) = v must have finite support. Environments are arbitrary predicates on the observation function and the selected set of requests. A component joins an environment when some legal code and some subset of its service satisfy that predicate.

The following comparisons are equivalent.

- Every environment that can join the old component can join the new one.
- Every legal old code has a legal replacement with identical exposed observations and at least its service.
- Every simultaneous finite request list and finite list of prescribed observations attainable on the old component is attainable on the new one.

From the second comparison to the third, use the same replacement for every visible cell. For the reverse direction, pin all observations of the old code and require all its service. Every finite subset succeeds by the third test. Compactness then yields a single witness. To recover the second comparison directly from the first, use an environment requiring the old observations and its complete service set. For a shared link use observations of the actual transmitted cells. For private links omit them. This model tests existential compatibility. It does not quantify over arbitrary interactive schedulers.

## Compilation fragment

[Circuit](../examples/LoomCircuit.lean) specializes the judgments to r public decisions, m offers, n histories and a common b-symbol alphabet. The checker reflects sender legality and all the requested decisions. The placement family must implement the same external contract. Each candidate represents the evidence and offers available there.

[Machine](../examples/LoomMachine.lean) searches all covered placements and all b^(m n) assignments per placement. The allowed predicate restricts the placements and the support of varying rows. The price is a natural number on that same input. A successful search returns a global minimum within these choices. Failure excludes every represented code. A constant row never needs a packet in this model. Any silent row must be constant. The latter statement concerns a fixed code, independent of optimization.

The [table compiler](../examples/LoomTable.lean) removes those constant inputs. For remaining dependencies e₀ through eₖ₋₁ the address is

    b^k u + Σ(j < k) b^j C(eⱼ,x).

The first listed dependency is the least significant digit. Equal addresses force equal local tuples. Equal reachable tuples force equal results. A dense table with n b^k cells therefore suffices, with arbitrary fallback off the image. Each executed instruction performs exactly one counted result lookup, the same operation as direct indexing. Computing the address, acquiring inputs, transporting messages, table space and offline search have separate costs. The proof counts no machine cycles.

This development is a semantic fragment using host-language functions as local expressions. It does not derive sensors or all possible placements from an arbitrary application, certify a parser, or give a general executable synthesis procedure for infinite profiles.
