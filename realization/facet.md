# When may a new action run?

A client wants a particular answer. Some other operations may still be running. Derive the earliest safe point for issuing the action, then derive what a site must remember to recognize that point after a change of plan. Facet is a semantic fragment over [Braid](braid.md) worlds. It is expressed through the Lean constructors below. The surface parser has no new keywords.

## Local source

    world       M  =  (answer : S × A → V, next : S × A → S)
    behavior    L  =  (start : Q, edge ⊆ Q × E × Q, op : E → A, emit : E → V)
    extension      ::= insert b expecting v when g
    receipt     x  ::= ∅ | {t} | x ∪ x
    policy      g  ::= wait x | infer seen | stable p
    module         ::= (M,L,s) | module × module | module + extension

Here + adds one fresh maximal occurrence and × pairs independent state and replies on the same graph and action labels. Each finite prefix has the declared replies in path order. Two paths reaching one configuration must agree on replies for every continuation, including those outside the graph. This defines the contract. A model assigns a representative state to each reachable configuration. It justifies the initial state and each edge up to this future equivalence. [Path](../examples/FacetPath.lean) proves representation in both directions.

## Insertion

Double the configurations with a fired bit. Keep every edge in each copy. At q in the lower copy, g(q) permits a crossing labeled b/v. A true gate stays true along live old edges. There is no deadline for exercising permission. For each live q with representative r(q), require

    answer(r(q), b) = v
    for every edge q —e→ w
      answer(next(r(q), b), op(e)) = emit(e)
      next(next(r(q), b), op(e)) ≈ next(r(w), b)

Call this Good(q). The insertion preserves the contract iff every enabled live row is good. Necessity compares firing before and after each outgoing edge. Sufficiency assigns next(r(q), b) to the upper row. The largest persistent gate on full states tests Good at every reachable successor, including q. The output model supports another insertion. Order of construction can matter. See [Insert](../examples/FacetInsert.lean) and [Wait](../examples/FacetWait.lean).

Let seen(q) contain monotone progress receipts. A request for X waits until X ⊆ seen(q). For each reachable bad q, create a demand T ∖ seen(q). The request is sound iff it intersects every demand. Applied to the receipts actually seen, this is the greatest policy among upward policies on this vocabulary. An empty demand rules out progress. An impossible request can be safe vacuously. A paired module must pass both checks, by [Family](../examples/FacetFamily.lean). [Compile](../examples/FacetCompile.lean) decides exact fixed waits from finite graph and world covers, a model and monotone observations. [Plan](../examples/FacetPlan.lean) minimizes a supplied price over such candidates or reports infeasibility.

## Independent producers

Each site has private finite batches of tokens, an existing report respecting binary union by bitwise OR, and a budget of extra OR bits. A receiver must answer a view for every vector of batches. The view may itself be all possible future tests. Fix one site. Retain an edge (x,t) if inserting t in x leaves its old report unchanged but can change the view with the other sites held fixed. Join two edges by a conflict when either new token occurs in the other earlier batch.

A joint receiver and senders within the given budgets exist iff every site can color its graph with its available bits. One bit reports intersection with the keys of its color. In the converse direction, a changing bit distinguishes an edge's singleton contribution from its earlier batch. Equality on silent single steps suffices because equal-tag batches each extend to their union through steps with unchanged tags. Replace one site at a time to recover the global view. Each context is independently attainable. Correlated inputs or interactive feedback require a different lower bound.

[Frontier](../examples/FacetFrontier.lean), [Color](../examples/FacetColor.lean), [Sites](../examples/FacetSites.lean) and [Meaning](../examples/FacetMeaning.lean) prove this for arbitrary output types, including all insertion queries against later receipts. A finite cover is used for sites. Events, batches and continuation spaces have no fixed size bound. The general result is existential. The receiver need not be computable for an arbitrary Lean observation.

## From admission to an installed receiver

The end-to-end finite result takes an old model, growing receipt observations, a finite cover of candidate operations and expected replies, and a map from independent local reports to world receipts. The map is executable and must implement the declared interpretation. Each priced offer supplies an extra bit budget at each site. The old bit groups are fixed. The payload within each site must merge by OR. All finite batches are legal. No special structure of the client's observation is required.

1. [Select](../examples/FacetSelect.lean) enumerates silent single-token steps. [Market](../examples/FacetMarket.lean) searches all supplements built from token sets. Coloring proves this search complete even against arbitrary senders respecting OR.
2. [Context](../examples/FacetContext.lean) varies other producers' batches. [Planner](../examples/FacetPlanner.lean) compares the local views by testing each action and completion with the finite wait compiler. The theorem `locate` returns infeasibility or a minimum-fee offer under the semantic specification. It quantifies over all implementations in this interface.
3. [Install](../examples/FacetInstall.lean) bakes a page from possible encoded inputs. Equal addresses may have different witnesses. The joint decoder forces their observable results to agree. Unrepresented addresses return none. [Service](../examples/FacetService.lean) builds the actual per-site groups and proves that the installed page never misses a valid input.
4. [Derive](../examples/FacetDerive.lean) gives the final theorem `derive`. On a winning offer the single selected read returns some true iff inserting that action with that reply preserves the entire contract at the requested wait. Both acceptance and rejection take one read. One page is selected per query. A dense implementation can require exponentially many addresses.

The reusable case with changing rule families below has a more economical search. It also supports feeding a stream of old and new packets into one row.

### Running the general compiler

The [two-site driver](../examples/facet-run.lean) holds the graph, inputs and offer menu fixed. Site 0 can provide either resource. Site 1 has two interchangeable local sources of the second resource. Each site's old bit says whether it has supplied anything. An offer prices a pair of additional bit capacities. Only the rule answering the new operation changes.

| Source launch rule | Extra bits at sites 0 and 1 | Fee | Entries per query |
|---|---|---:|---:|
| Either resource | 0 and 0 | 1 | 4 |
| First resource | 1 and 0 | 2 | 8 |
| Both resources | 2 and 0 | 5 | 16 |

For the last rule, a cheaper offer of one bit at each site is infeasible. Site 0 must distinguish both different singletons and their union despite all three sharing the same old bit. Adding capacity at site 1 cannot recover this distinction. The driver computes the wait table, precomputes observation comparisons, searches the offers and checks the emitted receiver for each valid input and later receipt bundle. Run `lean --run examples/facet-run.lean` in Koto with the example modules on LEAN_PATH. The driver exercises the parametric development. Its concrete outputs are regression evidence.

## Correlated inputs and receiver knowledge

A sender may know only its own batch. The receiver can know a context c unavailable at transmission. Supply a relation legal(c,a) over vectors of finite batches, the old observation old(a) and the desired result V(c,a). The observation may aggregate several sites. Neither the legal relation nor the old observation has to preserve unions. The supplemental senders still merge by OR.

Compare a with b when old(a) = old(b) and some c admits both but demands different answers. For each such pair choose an orientation, site i, extra bit h there and token t present on the positive side at i. Record (t, opposite batch) on that bit. The budget works iff a choice exists in which no bit's recorded token occurs in any of its recorded opposite batches, including its own.

A bit reports the union of its chosen token supports. The compatibility condition forces this bit to separate each assigned pair. Conversely take a distinguishing bit of any successful sender. If the positive batch is finite, one singleton lit that bit. A constant high bit cannot distinguish. These choices are compatible by monotonicity. Equal messages therefore determine a unique answer on legal inputs. The theorem permits an arbitrary site type and an arbitrary set of contexts. For two clients chosen after transmission, take the union of their required pairs before allocating bits. Separate feasible allocations can be incompatible. See [Reach](../examples/FacetReach.lean), especially `Reach.allocation`, `sharing` and `architecture`.

Suppose two sites always agree about one receipt, no old report conveys it and the client asks whether it is present. No single-site change between legal inputs can expose a difference. The pair of legal vectors still needs one distinguishing bit. Either site can pay for it. There is no simultaneous componentwise minimum. If the receipt is already determined by the receiver context, the pair disappears and no bit is needed.

[Frame](../examples/FacetFrame.lean) compiles finite contexts, sites and tokens. It enumerates a vector of bits per singleton, then checks pairs only within each legal context and old message. `complete` proves that the search accepts exactly when any OR encoders can serve that contract. `placement` optimizes over a priced menu. `sourceModels` instantiates the result with the world action test. `issued` gives the full contract and one selected read using a page filtered by legal context and old message. A noncomputable reference Boolean occurs only in the specification. The caller supplies the legality predicate and its interpretation. The compiler does not prove this predicate describes a host scheduler.

## Late reports

For a family F, status records which groups a packet hits. A reduced family has no strict containments. Equality of status is then equivalent to agreement on readiness for all future unions. To test a particular group append its complement. This argument requires unrestricted completions. A finite family can first drop proper supersets. The number of reachable vectors need not be exponential, though a private witness per group realizes the entire cube.

An old packet y is available only through status F y. Given known receipts x, each new group D that x misses needs every t in D covered by some old group containing t and contained in D. If this fails, compare the complement of D with the same packet plus t. No decoder can distinguish them. Saving exactly all such t as raw indicators repairs the packet. Alternatively one extra bit can cover several missing pairs (D,t). Its support must include t and lie inside D. For reduced targets this rectangle condition is necessary even if the receiver only predicts final readiness under all future arrivals. [Status](../examples/FacetStatus.lean), [Change](../examples/FacetChange.lean) and [Width](../examples/FacetWidth.lean) give the proofs.

[Bits](../examples/FacetBits.lean) implements admission and translation. [Basis](../examples/FacetBasis.lean) expands each possible bit to the intersection of all target groups able to use it. [Synthesis](../examples/FacetSynthesis.lean) searches this space. With j target groups and h extra bits there are at most 2^(jh) tuples of row selections using the standard layout. The search is complete for reduced targets. This can be expensive.

## Costed execution

[Layout](../examples/FacetLayout.lean) encodes reports. [Stage](../examples/FacetStage.lean) materializes one vector per edition. Row q and wire code r of capacity m select address mq+r. The cell contains both next row and verdict. For any related mixed packet trace the entire verdict sequence agrees with semantic union, and the read count equals trace length. The direct table has exactly the same selected-read count. Pages can differ in size. This metric excludes staging, page selection, addressing, framing, state storage, dispatch, migration and host execution. Only correctly related packets are admitted.

The [root list](../examples/facet-check.lean) uses Koto's audit. All modules depend only on this project and its pinned Lean toolchain.
