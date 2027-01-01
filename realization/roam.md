# What must a replacement know about earlier moves?

[Realization](INDEX.md) · [Lean proofs](../Proof/Roam.lean) · [One-wave permissions](berth.md) · [Shared storage](travel.md)

Suppose one occupant accepts hosts A and B, another accepts A, B and C, and the third accepts B and C. Both neighboring swaps work at home. After A trades with B, the resident of B can no longer go to C. A memoryless policy must give up at least one of the two choices if every repetition must be safe. A monitor can keep both initial choices and refuse exactly the requests that would violate a resident's permission.

## Language

A is an arbitrary type of positions, M a type of requests. Each label m supplies a map δ(m) from a destination to its previous source. This convention makes a left-to-right word act by composition in written order. An original occupant i has a local permission P(i,j) at shared position j. An empty cell has its own identity.

    program    ::= permit P | program ∧ program | restrict label program
    word       ::= ε | m word
    origin(ε)   = id
    origin(mw)  = δ(m) ∘ origin(w)
    P/u         = (i,j) ↦ P(origin(u)(i), j)
    Home(P)     = ∀i. P(i,i)
    P ⊢ u       ⇔ ∀v prefix of u. Home(P/v)

This is a semantic fragment with a Lean interpretation. The source compiler has no new parser form. Conjunction requires the two programs to accept the same word. Restriction interprets a new alphabet by sending each of its labels through the given map. The empty prefix matters. A contract failing at initial placement accepts nothing.

The language is prefix closed. The cut rule `more` says P admits uv exactly when P admits u and P/u admits v. For arbitrary δ the language can be represented by a binary relation

    V(P)(i,j) ⇔ ∃u. P ⊢ u ∧ origin(u)(j) = i.

## Why a relation suffices

Usually the union of possible locations loses correlations. Here each request uniquely determines its action on positions. A proposed word fixes **every** intermediate placement before permission checks. If every pair in V(P) belongs to Q, each prefix of each P-word passes Q. In the reverse direction any missing pair has a witnessing word rejected by Q. Thus

    L(P) ⊆ L(Q) ⇔ V(P) ⊆ Q ⇔ V(P) ⊆ V(Q).

See `coverage`, `inclusion` and `languages`. It follows that V(P) is the least permission relation admitting all of L(P). It has exactly that language. The interface survives linking and restriction (`link`, `restricted`).

    V(V(P) ∩ V(Q)) = V(P ∩ Q)
    V_{δ∘f}(V_δ(P)) = V_{δ∘f}(P)

The outer normalization can matter because witnesses from the two sides may differ. The theorem supplies no joint placement from a list of individually witnessed pairs. Computing V for arbitrary δ can itself require reachability.

## What travels

Assume every label has a label acting as its two-sided inverse. For a legal history u,

    V(P/u) = V(P)/u.

For the forward inclusion prepend u to a witness. For the reverse inclusion undo u, which visits previously legal placements, then execute the old witness. This is `transport`. The monitor can update the exact summary by permuting rows. No reachability calculation occurs at the change. Even without inverses, `authorize` checks the next label by testing Home on the shifted normalized rows after a legal prefix.

Two successful histories have equal continuation languages exactly when their transported views agree, even across different initial permissions (`future`). Given side information at the receiver, `handoff` characterizes sufficient messages. Among histories with equal side information and equal messages, the transported views must agree. Conversely one may interpret a message by any consistent representative. This is an information criterion. It neither assumes computable representatives nor prices bits on the wire. When the receiver must act uniformly under unresolved uncertainty, `uncertain` intersects the possible transported rows before testing a word.

## When new participants can veto

Let τ(i) classify the original occupant i. A new participant can impose a test F(v,c,j) at every prefix v of the proposed continuation w, including the empty prefix. In addition to the old contract, require

    ∀v prefix of w. ∀j. F(v, τ(origin(uv)(j)), j).

The exact state becomes the pair (V(P)/u, τ ∘ origin(u)). Equal pairs suffice by composition of origin maps. For necessity, the always-true test recovers the old language. A second test accepts only the current class vector of the other deployment. Even the empty continuation now detects any differing class. See `revise`, `contextual` and `revisedHandoff`. This allows arbitrary future filters under the original ceiling. Removing that ceiling can revive discarded offers.

## Effective swap fragment

With decidable address equality take all pairs of positions as labels. A label swaps its two positions. For home-preserving, symmetric P, every allowed pair has a one-swap witness. Therefore V(P) = P, with no transitivity premise (`direct`). After any legal prefix check the two current residents' permissions at the opposite addresses. On success exchange their rows. On refusal keep the same rows. The resulting monitor decides every finite continuation (`online`, `exactMemory`).

Two useful erasure tests follow.

- `stateless` permits dropping **all** history for the plain language exactly when P is an equivalence. The two requests in `conflict` expose each failure of transitivity.
- `omitClasses` permits dropping **only the class vector** for the richer language exactly when equal permission rows imply equal classes. Sufficiency is pointwise. If two equal rows have different classes, exchanging their owners is legal and leaves every row unchanged. The immediate veto distinguishes those histories.

The second test still matters in a complete group where every plain request is legal. One can omit the class vector for constant τ. For distinct owner identities it can be omitted exactly when the original rows distinguish the owners. These are statements about observable distinctions, independent of representation size.

## Checking the fragment

The [module](../Proof/Roam.lean) imports only [Proof.Berth](../Proof/Berth.lean) directly. Run `lake build Proof.Audit` from Koto with the pinned Lean 4.35.0 toolchain. The [audit](../Proof/Audit.lean) requires the named theorems and inspects their axiom dependencies. The export of the 40 results in this module uses propext and Quot.sound. The [workflow](../rules/workflow/proofs.md#selected-kernel-replay) describes independent replay. This establishes the semantic results under the stated hypotheses. An implementation still needs to compute its initial view, transfer custody and implement the observations in its own runtime.
