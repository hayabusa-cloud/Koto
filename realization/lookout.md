# When does an observation determine a least reader?

[Realization laws](INDEX.md) · [Audit](../examples/lookout-check.lean) · [A path of receipts](keel.md)

A reader starts with private information. It may ask for individual facts in any order, adapting to the replies. The source specifies the result it must return. Can a single compiled reader always pay the least possible cost, even if the price of every fact changes before the next invocation?

## The semantic test

Fix an admissible set P of worlds, a reply function a(w,i) and a result f(w). Private information restricts P. It may correlate the fields. A deterministic machine can return a result or issue a query and choose its next state from the answer. Correctness requires a finite run returning f(w) for every w in P. There is no common depth bound.

Write C(w,S) when every admissible world agreeing with w on the finite list S has the same result. Write N(w) for the addresses found in every such certificate. Two conditions decide mathematical existence for an inhabited result type.

1. Every admissible w has some finite certificate.
2. For every finite group B of admissible worlds with differing results, there is an address belonging to every N(w) in B whose replies vary in B.

[synthesize](../examples/LookoutSplit.lean) proves this equivalence in the namespace `Koto.Lookout`. The optimality quantifiers range over each admissible input, every correct deterministic competitor and every nonnegative natural price per address. Repeated requests incur repeated charges. The protocol is fixed before the prices. The construction for arbitrary types uses classical choice.

**Why the intersection?** Every run supplies a certificate by replay. For the converse comparison, take any finite certificate for one input and test its values. Return immediately on success, otherwise run the original reader. Pricing a single address rules out every avoidable request. Unit prices rule out duplicates. Conversely every other correct run includes each of the necessary probes. These are the two directions of [least](../examples/LookoutCost.lean).

**Why a family?** Follow one run until the first query that distinguishes two members. Before it, each member sees exactly the same replies. That query must be necessary throughout the group. Conversely, if the group splits, any such query makes progress. It consumes a fresh member of any finite certificate for the actual input. No search or backtracking over possible orders is necessary.

**Why finite groups suffice.** Suppose an arbitrary group has no split. Keep a pair with different results. Fix one certificate S at the first world. For each address in S varying on the group, keep a world that can dispense with it. Any split of this sample must lie in S and vary on the original group. Its own witness excludes it. [obstruction](../examples/LookoutCore.lean) bounds the sample by |S| + 2 entries. Testing arbitrary finite groups remains a mathematical condition on infinite domains.

With finitely many addresses, a necessary address has a witness agreeing on all the others. In general the witness may depend on the finite list. In [escape](../examples/LookoutCore.lean), a summary bit says that some marker is present. Each possible name also has its own indicator. At the empty world a finite reader must inspect the summary, since a marker can always use a fresh name. Yet all individual indicators together determine the summary.

## A compositional language

[Signal](../examples/LookoutLanguage.lean) has typed constants, bits, parity, products and dependent routing. Its source world is an arbitrary total Boolean assignment. A route returns the guard result and the chosen payload. For every expression a least reader exists, even with repeated names and data-dependent continuation syntax. The proof is structural. The more general laws for correlated private views are in [LookoutLink](../examples/LookoutLink.lean).

| Visible expression | Necessary probes in w |
|---|---|
| A constant | Empty |
| Bit i | i |
| Parity of i and j | Both if distinct, empty if equal |
| Both f and g | N(f,w) ∪ N(g,w) |
| f and then k(f) | N(f,w) ∪ N(k(f(w)),w), also valid when the second set is calculated inside the fiber of f(w) |
| Same view with valid cached addresses H | N(f,w) ∖ H |

The formulas assume the same source and address meanings across the observation. The cache law requires a finite certificate at w. A public tag can make a difference. For three distinct addresses, a hidden selector and its chosen bit always cost two unit reads at optimum. At all-zero and all-one worlds there is no common necessary split. [two, unitOptimal and hidden](../examples/LookoutHide.lean) separate these criteria. Hiding a result calls for a new test.

## Compilation and placement

[inspect](../examples/LookoutTable.lean) searches for a varying address with a separating witness for every candidate. The witnesses range over the original private domain. The current candidates determine only the worlds at which to test necessity and whether replies vary. With a complete finite address list, [decideBest](../examples/LookoutCompiler.lean) decides existence by exploring just one greedy tree. If a subfamily cannot split, follow it through every node where it sees a constant reply. It must reach a rejecting node. A successful check allows every later order that covers the addresses, including changes at intermediate states.

[barrier, migrate and placement](../examples/LookoutPlace.lean) give three uses of the same result.

* A finite set of validated facts protects the answer under all consistent changes exactly when it contains the executed read set.
* A replacement with any sound cache can attain the exact remaining read set. The residual machine need not inherit the original state representation.
* Choose one site from a nonempty finite menu using the sum over a public workload. The selected reader and site minimize that expense against alternative correct code at any fixed site. A repeated sample gives its world greater weight. This comparison prices individual reads additively and excludes migration, queueing, concurrent contention and host work.

The realization is a standalone metatheory and decision procedure. Its proofs use Lean's initial library. The certificate imports the project audit. The general language front end does not automatically translate arbitrary programs to this fragment.
