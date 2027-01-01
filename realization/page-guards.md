# When placement changes the next request

[Realization](INDEX.md) · [Hidden outcomes](mist.md) · [Lean definitions and proofs](../examples/PageGuard.lean)

A requester asks for A. After service, it asks for B if B is on the page and for C otherwise. The source describes both requests. Each response to A enables exactly one of them. Requiring the mover to serve both can rule out a valid implementation.

## Local language

Use the following semantic interface. The author specifies possible histories and tests on the incoming page. The author also decides whether another event must always be available.

    history x   ::= root a | after y ask a       (rank y < rank x)
    probe       ::= present a | absent a
    word        ::= all [probe, …]
    formula     ::= any [word, …]
    event       ::= history x when formula
    response    ::= keep | pay and install page
    page        ::= list of at most w addresses

A forest may have infinitely many events, arbitrary branching and unbounded depth. Each event has finite ancestry. A page is a list so keeping it preserves the exact representation. Guards observe only address membership. A single empty word is true and an empty disjunction is false. `Formula` is executable given decidable equality. The semantic generalization permits an arbitrary set of words.

Let r assign a state (credit, page) to the initial position and each event. Start with n credits and a freely chosen page. A root is live if its guard holds on the initial page. A later event is live if its parent is live and its guard holds on the page left by its parent. The guard cannot refer to its own answer.

At a live event, the resulting page must contain the requested address. Keep the entire state or decrement credit by one and choose a page. Paying is legal even on a hit. A dead event imposes no transition. A source that requires progress must also supply enabled continuations. In the example, a missing B enables the request for C even if serving C would cost a credit.

## Which event tests compose?

A guard is detectable if each page enabling it has some finite set of addresses whose membership answers force it on every agreeing page. The set may depend on the page. `normal` proves equivalence with a union of finite words. `both` and `any` give finite conjunction and arbitrary disjunction. A single guard need not admit a finite test that also decides rejection.

Consider a shared page with no credit. A context can require a, require b if a is present, or require b if the guard fires. `Robust` means that for **every family** of these challenges, feasible placement for every finite subfamily implies feasibility for the family. Each finite subfamily may use its own page.

`necessary` derives detectability from robustness for membership predicates. Suppose an enabled page p lacks a certificate. Require every address in p. For every outside address a require every b when a is present. Also require every b whenever the guard fires. Each finite test has a disabling page agreeing with p at the queried addresses. A joint solution must have exactly p's membership or contain every address. The former fires the guard and also forces all addresses. If all addresses could fit, testing the whole domain would already give a certificate.

The [converse](../examples/PageDecision.lean) follows by looking at failures. If a page fails a challenge, finitely many answers certify the failure. For example, when the guard fires but b is missing, combine its certificate with the negative answer for b. If every page fails some challenge, `cover` finds finitely many challenges that already rule out every page. Thus `robust` proves that detectability is necessary and sufficient for these contexts.

## When can one finite test decide both branches?

In the example a single probe decides between B and C. More generally, at any fixed page width, [`formula`](../examples/PageDecision.lean) proves that **one finite formula decides the guard on every page exactly when both answers have finite certificates**. The certificates can depend on the page, even when the address space is infinite.

The width bound explains why. Start with the empty page and choose a certificate for its answer. Any page that disagrees must contain a new address among the probes. For each such address, require it and repeat on the page containing exactly the required addresses. Each step adds a distinct address, so the search branches finitely and stops within w additions. The resulting certificates cover every page. Keep the words for the positive answer to obtain the formula. In the other direction, the addresses in a finite formula suffice to certify either answer.

For a membership predicate, `branch` gives the same criterion in terms of robustness of the two arms. This is an existence result. Evaluating a supplied formula needs decidable address equality. The proof does not compute a formula from an arbitrary predicate.

Consider instead a request enabled by [nonemptiness](../examples/page-check.lean). Any one hit suffices. At positive width over an infinite address space, every finite list of misses on the empty page also fits a singleton page at an untested address. An implicit “otherwise” would require evidence for emptiness, so this guard alone cannot justify a total finite decision.

## From live histories to a local implementation

`Reachable` requires equal responses at equal observations only for pairs of live events. `implement` proves this equivalent to a total observation table with every credit bounded by n. Choose one live representative per used observation. Give every unused observation the initial state. By induction on rank, agreement at all previously live answers gives the same incoming page wherever needed and hence exactly the same live events (`unchangedLive`). Arbitrary completion cannot bring a dead branch back to life.

With every guard true, `conservative` recovers the existing [Mist policy](../Proof/Mist.lean). These results are standalone Lean examples. The surface syntax above describes the semantics and adds no parser forms.

From the project root with its pinned toolchain, run

```sh
lake build Proof.Audit
lib=.lake/build/lib/lean
for n in PageGuard PageDecision
do
    lake env lean -DwarningAsError=true -R examples -o "$lib/$n.olean" "examples/$n.lean" || exit 1
done
lake env lean -DwarningAsError=true examples/page-check.lean
```
