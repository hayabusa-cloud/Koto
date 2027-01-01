# What must already be installed?

[Realization](INDEX.md) · [Lean](../Proof/Gybe.lean) · [A known itinerary](pennant.md)

A process learns the next destination from a private reply. Readers must route a marker during the move. Before that reply, which destinations must readers already know how to find? The answer determines whether a bounded number of publications can suffice.

## Source and judgment

This is a semantic fragment. A declaration at a local state supplies a family of possible requests and their residual states. Families may be empty, infinite or recursive.

    u ::= stop | offer { aᵢ ⇒ uᵢ }ᵢ | X
    X = u
    u —a→ v                  a branch of offer, unfolding equations
    H ⊢ u [d,n]              page d suffices with n publications left

The interpretation uses any relation R ⊆ S × A × S. A page is an admissible decoder. H(d,a) means some marker of d serves a. The process observes the selected edge, including the successor, before choosing its response. A reader observes the current page and marker. Page installation at entry is free. Keeping a page costs zero. A single replacement before answering costs one and can install any admissible page. It must also serve the current request. There are no partial updates or remote acknowledgments in this judgment.

Write W for the greatest relation closed under the following test at every outgoing edge u —a→ v.

    H(d,a) ∧ W(v,d,n)
    or
    n = m+1 ∧ ∃ e. H(e,a) ∧ W(v,e,m)

`Wins` is membership in some postfixed relation. It permits speculative replacements on hits. The test quantifies over requests before choosing a page. Swapping these quantifiers requires committing before the process learns the reply.

## Eliminating the installed page

Write Fit(U) when one admissible page covers every label in U. Reachability includes zero steps. Define N by recursion on the budget alone.

    N₀(u)     = { a | u →* x —a→ y }
    Nₙ₊₁(u)   = { a | u →* x —a→ y,  ¬Fit({a} ∪ Nₙ(y)) }
    H ⊢ u [d,n]   iff   Nₙ(u) ⊆ H(d,·)

`exact` proves both directions. To see necessity, take any occurrence responsible for a label in Nₙ₊₁. If the entry page misses that label, a strategy must spend at least once by the time it answers. Its serving page would then cover the label and win at the successor with at most n remaining. This contradicts the failed fit. Replacing early cannot help. The argument uses `follow` and monotonicity in the available budget.

For sufficiency, every inherited requirement at unchanged budget is already present by reachability. Keep every hit. On a miss, `lazy` proves that the budget is positive and a page covering the current label together with the next lower level exists. Any such page works. The least feasible initial budget is the first level that fits, when one exists. On a strongly connected world, `recurrent` proves that any finite uniform allowance is feasible exactly when a static page suffices.

For a finite graph one can scan edges at each level, then propagate the failed labels backwards through the graph. Cycles only require reachability. The fit oracle encapsulates the page representation. With k slots it is a cardinality test on distinct labels. This avoids a game state per possible decoder. It gives no general decision procedure for arbitrary predicates.

## The exact limit condition

Finite-depth tests may choose a different strategy and initial page at every depth. What permits those witnesses to be exchanged for one installation and strategy?

`horizon` proves an equivalence over **all** request worlds. The exchange is valid precisely when every increasing sequence of individually fitting demand sets has a fitting union. The levels may themselves be infinite. Neither side of the game needs finite branching.

* At depth j, intersect the labels available on all pages surviving that depth and satisfying an entrance constraint. These intersections increase with j. If a survivor exists at every depth, each intersection fits. The union then fits by the limit condition. The constraint lets the same argument apply to a page that must also serve the incoming request.
* By induction on publications, each forced label is already forced at a bounded challenge depth, uniformly over candidate pages. A hypothetical paid escape at every depth would give a single page for the forbidden union. `liftPath` carries the refutation back to the start. This proves both the fixed-page test (`finite`) and the free-entry test (`initial`).
* Conversely take any increasing sequence Uᵢ. State i goes only to i+1 and may request any member of Uᵢ or a fixed label from the union. The extra label makes empty early stages traversable. Every bounded horizon fits by choosing a sufficiently late level. A zero-publication solution covers the union. The empty union follows directly from feasibility at level zero.

A failure is easy to see with arbitrary finite lists as pages over the naturals. Every finite prefix of the requests 0,1,2,… fits one list. No finite list suffices forever. A fixed k-slot format behaves differently. Any failed fit already has k+1 distinct witnesses (`crowd`), so `smallPages` and `compactChain` give the limit condition. A bounded-depth refutation can still have infinite branching.

## Separate compilation and its limit

A residual exports which pairs of a carried page and a remaining budget it accepts. `context` proves this interface complete for replacement under arbitrary prefix worlds with irreversible exits into the component. The prefix may itself loop. The preorder preserves every previously winning test. It does not identify arbitrary interactive contexts that can jump back out.

If an installation must precede a private choice of root, `link` requires one page covering the union of all root requirements at that budget. The process learns the root for subsequent decisions. Comparing the minimum budgets of the roots independently loses exactly this requirement.

Finally, `gap` quantifies over every positive k and every alphabet with at least k+1 answers. A countdown of k unconstrained requests has a static page for every completed path. Against the private choices, every initial k-slot page needs allowance k. Each round can request an absent label. This is an unbounded difference in absolute publications, even without loops. It rules out inferring causal cost by maximizing costs obtained from completed paths.
