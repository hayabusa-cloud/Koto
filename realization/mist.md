# What must the mover learn?

[Realization](INDEX.md) · [Visible successors](gybe.md) · [Lean development](../Proof/Mist.lean)

A bidder requests a visit to A. Its private continuation goes to B or C. The mover has two slots and must install A before serving it. If A is absent and only one publication remains, a single replacement must also cover the next visit. Withholding the branch makes that impossible. If A is already installed, the mover can wait until the second request. The question worth asking depends on both placement and remaining credit.

## Source and observation

The following is semantic notation. The executable front end of this fragment is the Lean interface `Forest`, `Recall`, `stamp` and `Policy`.

    world     ::= prefix X { prev : X → Option X, ask : X → A, rank : X → Nat }
    view      ::= baseline o | remember (view, field)
    contract  ::= serve world under view within n using w slots

X contains nonempty finite interaction histories. The parent of a root is none. Each parent has smaller rank. Alphabets, branching and depth may be unbounded. Inputs are exogenous. Publishing a different page cannot change which future requests are possible. A nondeterministic scheduler can be part of the input. It cannot use a chosen page to prune a continuation on which the controller would lose.

An observation is a transcript available **before** deciding how to serve the latest request. Equal transcripts entail equal requests and equal previous transcripts, including the root boundary. This is perfect recall. It permits hidden private continuations and additional observations. A field denotes its remembered transcript. Each field paired with the baseline must independently satisfy recall. `remember` proves closure for any selected family, including an empty or infinite family.

A policy assigns remaining credit and an ordered page of at most w entries to every concrete prefix. Equal observations require equal assignments. A single initial page is free. At each visit the policy may keep the state or spend one credit on an arbitrary page, even speculatively. The resulting page must contain the request. Safety ranges over every prefix, so credit cannot be borrowed from another play.

## A bounded explanation of failure

For **w ≥ 1** slots and **n ≥ 0** replacements, every losing view admits a list of at most

    B(w,n) = (w + 1) (wⁿ − 1)

equalities between observations of concrete histories. Keeping those equalities suffices for failure under *every* other perfect-recall observation on that same forest. The list counts facts. A fact can refer to a long history. The theorem gives no bound on history lengths, total bits or the time needed to find a witness.

The proof has three steps.

1. `liftPath` reconstructs a concrete path backwards from the specified endpoint. Perfect recall supplies the predecessor class. Choosing a representative in advance could lose possible futures. `strategy` proves equivalence with the [page test](gybe.md) on the observation quotient. Its forward implication accepts speculative policies. Its reverse implication builds one driver by choice and evaluates it by recursion on the concrete parent. `uniform` proves equality of its states across indistinguishable histories.
2. `Tree` is a finite derivation over the source alone. At height zero every request qualifies. At the next height, a request a needs w distinct other labels. For each, follow the current history or cross a listed equality and then descend strictly to a qualifying request of that label. A `Block` consists of w+1 distinct initial demands with such derivations. The initial demands can come from anywhere reachable. `refute` proves soundness.
3. `rebase` constructs a converse witness. Pick the actual ancestor of the first rebased child as the new root. Recall ensures that replacing the child by an equivalent endpoint preserves its predecessor observation. Each of the w−1 other children needs at most one equality to this new root. Thus a tree needs E(0) = 0 and E(n+1) ≤ w E(n) + w − 1. Solving gives E(n) ≤ wⁿ − 1. The initial demands share no installation requirement beyond their number. Concatenating their lists proves `obstruction`.

At w = 1 the bound is zero for every n. Even a mover that learns the entire history cannot improve feasibility. At n = 0 the same holds at any width. An empty witness indicates a structural obstruction.

## Synthesis by separating histories

For a baseline o and each source block C within B whose pairs agree under o, generate one clause

    ⋁ { selected(i) | ∃ (x,y) ∈ C, fieldᵢ(x) ≠ fieldᵢ(y) }.

`selection` proves necessity and sufficiency. An empty disjunction is false. Multiple pairs in one clause are alternatives. Requiring a separate sensor for every pair can overcharge. `overlay` gives disjunction on combining two sets of fields. A minimum weighted hitting set therefore yields a least-cost static selection on a finite explicit instance with additive field costs. The result does not assume finite instances or provide a terminating optimizer on arbitrary forests.

`directed` addresses information loss during abstraction. If perfect-recall equivalences are directed by inclusion and their union is a legal equivalence, one policy exists for the union exactly when every approximation has some policy. Any finite failure list would already hold in one approximation. This is a statement about losing distinctions. A limit of growing knowledge raises a different question.

## Independent check

Build `Proof.Audit` with the pinned toolchain. The module imports only `Proof.Gybe`. The [audit](../Proof/Audit.lean) includes the named results. The upper bound, selection rule and policy characterization here are standalone. The converse question about the smallest possible uniform bound can be tested using private streams that announce one value at each request.
