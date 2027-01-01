# A deadline across changing implementations

[Realization](INDEX.md) · [Service](../examples/ServiceHandoff.lean) · [Path criterion](../examples/ServicePath.lean) · [Contextual refinement](../examples/ServiceContext.lean)

Two services can each finish on their own and still run forever together. Suppose a pending action A continues at B in one implementation, and B continues at A in a second. Both final actions pay the same receipt. If the next owner sees only the action, it may always resume the longer of the two matching continuations. The client needs a bound that survives this choice.

## Local program and client

This is a semantic fragment in Lean. The notation below gives the judgments of the fragment. It adds no parser forms. Fix an ambient client obligation, including any parameters that must persist, before assigning service keys.

    Γ | Θ ⊢ s : pending a(s) | Δ ▷ Θ′
      ; χ ; Σ = none ; Μ ; Φ ; Π

Γ supplies a type S of pending states, a required action a, a local continuation relation r and terminal receipts pay. Θ contains the pending client and its permissions. Δ exposes a key k(s) consisting of a(s) and a supplementary symbol. χ charges one activation for a continuation or payment. Σ adds no observations inside an activation. Μ bounds the supplementary alphabet by q and service by h activations. Φ permits a new owner at every cut. Π specifies the allowed receipts at each key. The result Θ′ retains the obligation on a continuation and discharges it on payment.

    k(s) = b    pay(s,o)             k(s) = b    r(s,t)
    ─────────────────────            ────────────────────
      b ──a(s)──▶ paid(o)              b ──a(s)──▶ k(t)

Any matching s may act. The next representative need not be t. There is no owner choice between a step and exposing its next key. A switch consumes no extra activation and cannot occur on its own. A system with owner crashes, repeated refusals or unbounded delay inside one activation needs an additional progress argument.

The following checks have distinct jobs in [ServiceHandoff](../examples/ServiceHandoff.lean).

* `Ready` requires a continuation or a payment at **each** representative. Checking one representative per key could hide a stuck owner.
* `Implements` requires the same receipt equation for every s and o. The contract admits o at k(s) iff s may pay o now or some local successor t admits o at k(t). This is a local check even with shared keys. It excludes hidden disagreements about what an action means.
* `must` requires availability and universal discharge within the remaining budget. At a positive horizon every possible successor must satisfy the smaller horizon. The theorem `total` reduces this to readiness and strict descent along the original edges of a rank on keys in 0,…,h−1. All deadlines here have h positive.

The equation alone permits an unpaid cycle. A rank alone permits a dead end. Together, `sound` and `realize` give both inclusions of the receipt relation. Realization can start at any prescribed representative of the requested key. `bound` includes the activation that pays. `noInfinite` rules out infinite switching with service. Receipt equality alone gives no equality of private work traces.

## Erasing the owner from synthesis

Let L be every nonempty finite path word of the **original** graph, starting anywhere and stopping at any pending state. A word fits a table if one can select a strictly decreasing rank at each position, taken from that action's q columns. Table entries may repeat. The columns are symbols local to an action. The same column on two different actions can have different ranks.

[ServicePath.equivalence](../examples/ServicePath.lean) states that a deadline-preserving sender exists exactly when one table fits all words of L. For the reverse direction, let N(s) be the least horizon that fits every path from s in the chosen table. Some column of a(s) has rank N(s)−1. Otherwise every first choice could be made below that rank and N(s) would not be least. Commit to such a column once for s. Every successor has horizon at most N(s)−1 by prepending s to its paths. This yields a simultaneous sender even for unbounded branching, joins and infinitely many local implementations.

`ServicePath.composition` uses one table for an indexed family of implementations. Each checks only its own unswitched paths. The common table controls all new cross-owner continuations. It characterizes the deadline. Preserving a promised result imposes a second constraint on the very same columns.

## Keeping the promised receipt

Suppose a referee has decided a penalty kick and hands off the action `announce`. One pending state owes “Goal” and another owes “Save.” Both finish in one activation. If the new owner sees only `announce`, either state can take over. [The verdict example](../examples/service-check.lean) proves that exactly two symbols suffice and that increasing the deadline can never make one symbol enough.

For each pending state s, let R(s) be the set of receipts obtainable by running the original implementation from s without switching. In [ServiceReceipts](../examples/ServiceReceipts.lean), `exactReceipts` shows that under readiness and a deadline the local receipt equation holds exactly when each key admits R(s) for every state s that exposes it. The specification of R(s) is independent of the choice of handoff symbols.

Write each local path as a sequence of pairs (action, R). Give each action q columns, each holding a rank and a receipt set. A path fits if it can choose a column at every position with the exact set shown there and strictly decreasing ranks. All the receipt sets for one action share its q columns.

- `synthesis` proves that an installation meeting both obligations exists exactly when every state is ready and one table fits every local path. A path can pick its columns independently. To obtain one assignment per state, redirect each mismatched column to a matching one for that pair. The singleton path guarantees such a column exists. The least-horizon construction then applies without changing any matching choice.
- `composition` lets each implementation check this condition against a common table. The resulting assignment works even when the owner changes after every activation.
- `erase` characterizes when the action alone suffices. Every state must be ready, the action alone must enforce the deadline, and states with the same action must have equal sets R. A one-symbol alphabet conveys no additional information.

The theorem allows arbitrary branching and receipt types. It establishes existence and leaves the computation and comparison of receipt sets to the implementation. The model counts activations and distinguishes final receipts. It makes no claim about elapsed time, host storage or the cost of computing a key.

## What a surrounding program can observe

For the deadline alone, at fixed h and q, a context adds arbitrary action words and can introduce fresh action names. Its observation is whether the combined program **admits some joint installation**. Resynthesis is allowed. It need not reuse an old table. The bounded tests below concern this observation. They do not test agreement of receipts.

Order rows by inclusion of their sets of ranks, ignoring column permutations and repetitions. A row is full if no other row of q entries can strictly enlarge that set. Every covering table can be extended pointwise to a full one. For a component L let F(L) be the full tables covering L.

[ServiceContext.contextual](../examples/ServiceContext.lean) proves that replacing L by M preserves feasibility in every context iff F(L) is included in F(M). The forward test for substituting components uses maximality only after enlarging a joint solution. To see the converse, take a full table covering L and a word of M it misses. An overlong missed word needs no additional constraint. For a word of length at most h, consider each action b in it and every rank t of b. Form a word of length h with b at the position with exactly t actions remaining. Fill other positions with fresh actions named by their remaining length.

A length-h word must use every rank in order. The resulting context forces any solution to include all the selected ranks. Fullness prevents adding an escape rank for the failed word. These tests work with L and fail with M. `distinguish` bounds the family by h·q words even when the component languages are infinite. It does not bound the cost of finding a failed word for an arbitrary presentation of an infinite graph.

## Standalone check

The four service modules depend only on Lean's `Init` and one another. From the repository root, check them in an empty output directory with the pinned toolchain.

```sh
out=$(mktemp -d) || exit 1
for n in ServiceHandoff ServicePath ServiceContext ServiceReceipts
do
    LEAN_PATH="$out" lean -DwarningAsError=true -R examples -o "$out/$n.olean" "examples/$n.lean" || exit 1
done
```

[Standalone acceptance](../validation.md#replay-the-supporting-proofs) also checks the verdict example and audits the named theorems against Koto’s allowed axioms.
