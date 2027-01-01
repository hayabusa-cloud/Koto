# What evidence lets a role reply again?

[Lean definitions and proofs](../Proof/TraceMail.lean) · [Replies with feedback](cyclic-mail.md) · [Proof map](../correspondence.md)

A player asks to reserve the same berth in two auctions. The second reply has the same shape as the first. A delayed grant can look current. Which answers can a role publish using just its local view and a finite inbox? Requiring every version to make the right choice on an empty network leaves this question open.

## A contract over histories

A position contains the world input, the visible history of owner and answer pairs, and the next owner. The newest entry comes first. An external predicate `openAt` offers the opportunity **before** the answer is chosen. The relation `Step` says which answers are legal. Even an opportunity with no legal answer matters. Otherwise a host could hide a wrong reply by withholding the request. The empty history is legal. Extending it requires an opportunity and a legal answer. Owners and answers may recur.

A sensor at a position and mode supplies a local view and two sets of tokens, L and H, with L ⊆ H. L is guaranteed available for evidence and H bounds everything that might be presented. The receiver sees only the view and a finite list. For any offered set between L and H, any finite list drawn from it can be used, including repetitions, permutations and omissions. Offers may change with the entire history. Model correlations between tokens by refining the modes. The bounds inside **one** mode allow all combinations.

For a law F and a domain V, `Fits` requires two properties at every valid point p.

- Each answer in F(p) has at least one finite enabling list drawn from L(p).
- Every answer enabled by any finite list drawn from H(p) belongs to F(p).

`Exact` means equality of the two finite trace languages for every world, every history-dependent choice of mode and every intermediate offer. By `exact_iff`, it is equivalent to `Fits` restricted to source-reachable, open positions in every mode. Necessity uses equality on the history **and its one-step extension** for each of the two extreme offers. Sufficiency proceeds along the history in each direction. This gives equality of possible traces. It makes no promise about which nondeterministic answer a scheduler will choose.

## Deriving the rule

At p, for each permitted answer y, choose one finite list m from L(p). For every valid q with the same view that forbids y, at least one member of m must be absent from H(q). The same m has to work against all such q. This is `Separate`.

`trace_synthesis` proves necessity and sufficiency. The greatest safe rule, `allow`, admits y just when every valid explanation of the view and list permits y. Any correct decoder's successful list has this property. Enlarging the list only eliminates explanations. Even a rule sensitive to order and multiplicity gains no further implementable contracts here. This semantic construction may quantify over infinitely many worlds. Deciding it or enumerating a plan requires more structure.

When each L(p) has a finite listing, `finite` lets us choose a different distinguishing token against each q. Take the entire listing to obtain one simultaneous witness. Without that premise, let one good point promise all naturals and a bad point qₙ admit every natural except n. All views coincide. Every qₙ is individually distinguishable, yet each finite list is possible at some bad point. `coded` gives the exact finite-listing test after renaming tokens. The chosen token's entire class must be absent from the other upper set.

## Combining decisions and changing versions

`composition` implements the conjunction of two independently realizable step relations using the same sensor and opportunities. A joint history is reachable on each side. Concatenate both enabling lists and apply both monotone rules. This works even if a joint opportunity has no acceptable answer. `switching` also permits selecting a different rule at each history if each rule fits the whole reachable domain. Merely fitting its preferred mode does not justify mixing it with another.

## A held request

An available answer need never become ready if the mode changes with every poll. Fix an answer y and a family Q of modes for the held request. The service assumption is per token. After a threshold specific to token z, every poll that promises z supplies z. Tokens can disappear in modes where they are no longer promised. `Settles` means that eventually **every** poll has some enabling sublist for y. A separate scheduling assumption is needed to act on it.

`service_iff` gives an exact test if a sequence of finite lists eventually contains each token promised anywhere in Q. There must be a **single finite stock** from which each mode in Q has some guaranteed enabling list. Modes may use different lists. Take the largest threshold on the stock to prove sufficiency. For necessity, if every finite stock fails, choose a failing mode for the nth list and supply just its promised tokens from that list. Every fixed token gets service eventually. No poll enables y. Only the token universe needs this exhaustion. The modes can be uncountable.

This is a standalone semantic layer. It adds no surface form, runtime token collector or synthesis pass to the [compiler](../compiler.md).
