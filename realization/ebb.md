# Choosing a home from local information

[Realization](INDEX.md) · [Audit](../examples/ebb-check.lean) · [Earlier in-place model](convoy.md)

A sponsor declaration says which old value a new account receives. It says nothing about where the account lives. Suppose there is one result per site, one old row per site and at most one other sender per result. Which homes can a local policy choose?

## Language and observation

Let `A` be any type of names. A point action `V → V × R` changes one value and returns a receipt. A batch `F : (A → V) → A → V` reads all its inputs at one cut. A program fragment consists of arbitrary lists of named point actions on either side of F. It observes the final valuation and every receipt in order at its original name.

[Projection](../examples/EbbSource.lean) compiles both lists into independent per-name rows `(old, left, right)`. The two action results are lists of receipts. First run left, then take the revised value as that name's sample. At each name i run right on F's ith output over the samples. `cut` proves equality with the interleaved source. `erase` gives the exact condition for ignoring the phase of a single call. Moving it across F must preserve both the entire valuation and the receipt for every input. `slide` lifts that condition to a list.

## Which differences need a wire?

For any output f, fix a sender j. Two rows are equivalent when replacing j by either yields the same f in every surrounding valuation. [EbbView.exact](../examples/EbbView.lean) says there is a decoder for a family of independent encoders exactly when each encoder's kernel refines that equivalence. The output has finite support. The world and row alphabets can be infinite. The proof changes finitely many coordinates between indistinguishable worlds and chooses a representative of each reachable view. Arbitrary functions give a classical existence result. Joint outputs intersect the allowed kernels. A constant message works exactly at an inessential coordinate.

[EbbSplit.remote](../examples/EbbSplit.lean) computes the equivalence for a remote row from its sample alone. The converse uses idle contexts that expose the batch answer. For `F u i = u (σ i)` with the result at i and σ i distinct from i, the sponsor must distinguish all samples. Sending the sample suffices. Changing the allowed rows or correlating inputs can change necessity.

## The placement theorem

Let σ be an invertible sponsor map without fixed points. Use arbitrary local actions, at least two values and an inhabited receipt type. [EbbCost.frontier](../examples/EbbCost.lean) proves the equivalence of two descriptions of a home map h.

* It is bijective and each result is determined by the old row there and at most one other old row.
* For some bit b constant on every σ-orbit, h(i) equals σ(i) when b(i) is true and i otherwise.

Both i and σ(i) are essential. Thus h(i) must be one of them. A move followed by a stay collides. A stay followed by a move leaves a hole. The latter argument uses surjectivity and works on infinite orbits. A coherent choice has an explicit inverse. `noLocal` rules out zero peers under these hypotheses. This data bound presumes a fixed decision independent of the hidden data. Relaying, a public data-dependent directory and encoding in arrival times are outside it.

## When must a decision be shared?

In world w, site i observes `see i w` and the application permits a subset of stay and move. Worlds can be correlated. Build the least equivalence on pairs (i,w) containing the following edges.

1. Join (i,w) to (σ(i),w).
2. Join (i,w) to (i,v) if i has equal observations in w and v.

[EbbChoice.synthesis](../examples/EbbChoice.lean) characterizes existence of local functions from observations to actual homes. A component cannot contain both a refusal to stay and a refusal to move. Necessity starts from arbitrary homes and derives orbit agreement using `frontier`. For sufficiency, move exactly the components containing a refusal to stay. `least` proves that every permitted solution makes all those moves. `factor` gives local decoders. On an explicit finite graph, connected components and two flags per component suffice. Lean treats arbitrary types and uses classical choice for this synthesis.

For instance, one member who cannot tell two worlds apart forces the same orientation across its whole orbit in both. If a different member must move in the first and stay in the second, extra information is necessary. `advice` shows that whenever *any* observation interface works, a coherent bit per orbit is sufficient as the replacement interface. Computing or broadcasting it in a particular network has its own costs. The bit is separate from the phase of each credit.
