# Which reports must remain available?

A branch knows its local observations. It must send one of k reports before a request arrives. Different future requests can require different return codes. Which reporting schemes should a compiler keep so that a later requirement can be met whenever any scheme could meet it?

The answer depends on when the scheme becomes binding. During planning, retain exactly the minimal feasible equivalences. Before sending a bid, select **one** equivalence that meets every change still possible. After sending it, the receiver can select a return code for the actual change. The sender has already committed to a partition.

Ridge extends [two-pass composition](grove.md). The [Lean audit](../examples/ridge-check.lean) uses this repository alone.

## Embedded language

The source of a task is a collection of local [terms](../examples/GroveSource.lean). A field names a world observation. A late event denotes an input supplied after the bid. Binding is ordinary substitution into a total continuation. Each participant's term evaluates to the required answer at that participant. A layout merely permutes fields and answers.

    e ::= pure y | field i | event | bind e (λx. e′)
    clause ::= (i,x,y) | clause ∨ clause | false
    require ::= merge clause | atMost i k | use i j f | demand i r g D

The second and third lines describe the intermediate judgments of the Lean embedding. They are mathematical notation. No textual parser extension is required. At cut i, local input x ranges over Xᵢ. A report induces pᵢ(x,y) when it gives the same label to x and y. Distinct labelings of the same classes describe one scheme.

- Each pᵢ is an equivalence. A declared use f from i to j transports pᵢ(x,y) to pⱼ(f x,f y). In a product tree, fixing the other child's input gives one use per sibling value. Include both directions through the parent product.
- A positive clause requires at least one of its equalities. A singleton can express a distinction lost from a retained state. The empty clause is impossible.
- A bound kᵢ requires a map into Fin kᵢ with exactly that kernel. For every list of length kᵢ + 1 emit a clause over all pairs of different positions. A repeated value satisfies that clause by reflexivity. [Width](../examples/RidgeWidth.lean) proves the equivalence on arbitrary carriers. The logical result includes zero capacity. The finite label emitter uses positive capacities.
- A demand names an exterior answer r(q,x), an interior answer g(q,x) and a command type D. A report class S passes when r is constant across S for each q and some encoder e from requests to D satisfies

      x ∈ S  ∧  e(q) = e(q′)   ⇒   g(q,x) = g(q′,x).

  The encoder is shared across S. The local response still has access to x. For several versions, require every version's test on the same S. Each version can use its own encoder when the version is known to the participants handling the reply.

A test is hereditary if every subset of a passing class passes. It has finite character if passing on all finite subsets suffices. Ordinary demands are hereditary. [Finite command menus](../examples/GroveDirected.lean) imply finite character even with infinitely many requests. Every instance of a comparison of two requests uses just two encoder entries.

## Finite refutations on arbitrary carriers

The [rules](../examples/RidgeRules.lean) have a finite conjunction of equalities as their premise and a finite disjunction as their conclusion. The equivalence and use laws each produce one conclusion. A failed finite subset S gives a rule whose premise identifies the elements of S with a common center and whose conclusion is empty. The center need not belong to S. Positive choices, including bounds, have empty premises.

A [refutation](../examples/RidgeRefute.lean) starts with no forced pairs. Fire a rule with an established premise. Continue once per possible conclusion, adding that equality. If there are no conclusions, the branch is closed. Under finite character, an implementation is impossible exactly when a finite tree closes all branches.

For the converse, take any finite list of rules. The current forced pairs constitute a Boolean model if every rule holds. Otherwise fire a violated rule. Without a refutation some child remains open. Recurse on the other rules because the chosen conclusion stays true. This constructs a model for each finite list. [Compactness](../examples/LoomCompact.lean) supplies a single assignment of truth values to all pairs. The presentation theorem makes it a working scheme. The argument uses classical choice and gives no uniform bound on refutation size.

## How much can a late request express?

For each finite forbidden set F of inputs, a public request selects a member of F or selects nobody. The interior returns one bit indicating whether the selection equals x. The exterior is constant. Allow one command per member of F.

If x ranges over a class containing all of F, distinct selections, including silence, give distinct answer vectors. There are too few commands. If some member is absent, merge silence with its command. Thus the test fails exactly when the class contains F. The [representation theorem](../examples/RidgePulse.lean) expresses every hereditary test of finite character as a family of these demands sharing one report. Requiring the empty class to pass excludes empty command alphabets in this presentation.

Taking F to be each edge of a graph recovers proper coloring by report labels. Taking three distinct members allows every pair to pass while all three together fail. These are different uses of the same construction.

## The least reusable collection

Write p ≤ q for inclusion of all merged pairs at every cut. Smaller kernels distinguish more. An implementation is minimal if no strictly smaller working kernel exists.

1. [Existence](../examples/RidgeMinimal.lean). Each working p contains a minimal working kernel. Intersect any nonempty chain of refinements. Equivalences and use implications persist. Class tests persist by heredity. If the intersection misses a required clause, every alternative has disappeared in some chain member. Finiteness of that clause puts all disappearances in one member, a contradiction. The maximal-family argument applies to the pairs removed from p. This result needs no finite character of class tests.
2. [Sufficiency](../examples/RidgeBasis.lean). Whenever a solution passes an additional hereditary requirement, a minimal refinement passes it as well.
3. **Necessity.** Let p be minimal. For every pair separated by p, add the two-member demand above. These probes must share the report. Any solution q surviving them has q ≤ p. Minimality forces q = p. A sound collection preserving feasibility for every such family must contain p. The separating family can be infinite.

The irredundant family is unique up to renaming reports. A compiler that wants one particular extension can search only for that extension. A compiler that explicitly retains all possibilities can face an exponential output.

### A lower bound even for constant answers

The [lower bound](../examples/RidgeLower.lean) applies to arbitrary dependent families of cuts. At cut i, give each of kᵢ symbols a distinct anchor input and add any type Hᵢ of further inputs. The initial program always answers a constant. Assign the anchors their own symbols. Map Hᵢ to the symbols arbitrarily. Every symbol is used. Any strict refinement would require at least one extra symbol. Comparing a hidden input with the anchors recovers its assignment from the kernel.

Consequently every exact family contains an injection from ∏ᵢ (Hᵢ → Fin kᵢ). A single cut with h additional inputs gives at least k^h different kernels. This is a bound on distinct semantic alternatives. It leaves open succinct descriptions, incremental solvers and the cost of deciding one extension.

## Generating reports

[Search](../examples/RidgeSearch.lean) starts with no pairs. Propagate equivalence and uses until closed. A failed class prunes the entire branch. The [capacity agenda](../examples/RidgeEncode.lean) computes representatives by comparing membership rows. If a cut exceeds capacity, take k + 1 distinct current classes and branch on the pairs that could merge. Every step adds a fresh tagged pair. One more than the number of pairs in a finite cover suffices as recursion fuel.

Every emitted solution is legal. Every legal solution contains an emitted one. The [pruning pass](../examples/RidgeBasis.lean) removes strict supersets, leaving precisely the minimal kernels. Lists in different orders can still denote the same kernel. The generated function `number` uses the position of a class row in the representative list. The modulus never changes a reachable index when the bound passes. Equality of generated words is exactly membership in the selected kernel.

A later class test can filter this collection. A new required equality, a smaller budget or an additional use can require fresh search. For example, a new use may keep two source observations equal while requiring their target observations to become equal too. Refining only the target can invalidate that implication. The theorem does not grant independent reconfiguration of endpoints.

## Realization boundary

The two-pass cost law in [Grove](grove.md#cost-contract) applies to the selected tree. An application may precompute one shared private record by grouping equal vectors of actions over all version and command pairs. Direct tables charge one read per direction per non-root vertex and one at the root with packed commands. The count excludes search, indexing, communication and the work of changing sites. A version must be chosen consistently. Surviving children keep their local state.

The result is exact for the embedded report judgment. Deriving all possible cuts from effectful source programs, correlating sibling inputs, discovering arbitrary network shapes and verifying machine execution remain open.
