# One marker stream for many readers

[Realization](INDEX.md) · [Lean](../Proof/Pennant.lean) · [Paired placement](tether.md) · [Cuts](castoff.md)

Two readers follow the same moving mailbox. One sees the end of each transfer. The other learns only when a group finishes. Can each request be compiled independently without renegotiating old marker values when the readers are linked?

## Language and judgment

This semantic fragment has a fixed ordered stream of visits, a potentially infinite causal order and an arbitrary answer type A. A visit demands one answer, typically the partner's address. Repeated demands may name the same partner.

```
visit a with f i during [start i, stop i)
observe V                         project a down-closed history to V
reader W                          admit observation o at visit i when W o i
link (r ↦ Wᵣ)                     give every reader the same marker stream
publish t                         reveal whether visit t has begun
```

Write `k ⊢ f | W` when a stream p of markers less than k and a reader d exist such that

    W o i  ⇒  d o (p i) = f i.

The itinerary is available when compiling d. The sender sees only the prefix through the present visit when choosing p. A marker identifies an answer in context. It need not identify a visit. An observation includes the identity of its reader. A linked system may specialize each reader's decoder.

## A local rule with a converse

Call [i,j] small if some list of at most k answers covers all its demands. For positive k, keep the following invariant on **every** small interval.

    p i = p j  ⇔  f i = f j

`room` proves that a valid prefix always has an extension. Old occurrences that still constrain the new code form a suffix. Take the earliest such occurrence, retain any previously forced code and otherwise use a free one. `online` proves the invariant and `localPrefix` proves causality. The mathematical selector uses classical choice. For comparable answers, retaining the k most recent distinct answers, reusing their slots and evicting the least recent on a full miss realizes this rule. Any previous answer still in a small interval has fewer than k other distinct intervening answers. This last implementation argument is separate from the Lean selector.

`rigidity` gives the converse for encoders that must support **all streams and all small intervals**, when at least k different answers are available. Suppose two copies of an answer received different codes. Extend the prefix by enough answers to saturate its still-small interval. Causality fixes both old codes. At saturation every answer must have exactly one code, a contradiction. Slot numbers on a fresh miss remain a choice. An offline solution for a single reader need not obey this law.

For example, with two slots, the stream A B A C B has codes 0 1 0 1 0 under least-recent eviction. A reader seeing either A B A or A C can resolve both. A reader with no progress information cannot decode the whole prefix. One release before C suffices, since the two resulting pages contain A B A and C B.

## Why separate compilation works

Each observation must cover at most k answers by the pigeonhole principle. When each fiber of W is convex, the endpoints of every indistinguishable pair span a small interval. The invariant therefore suffices. `universal`, `capacity` and `link` prove that individual feasibility for any family is equivalent to joint feasibility with a single prefix-consistent stream. A new feasible reader can reuse the old encoding without changing a past mark.

Convexity matters. For three distinct answers and two slots, take three readers, each uncertain about just one of the three pairs and otherwise fully informed. Each can decode alone. Together they require three different markers. In the order A B C the fiber {A,C} has a gap.

## Obtaining the intervals from causality

`Serial` requires monotone starts and monotone stops, and excludes a path from each stop to its own start. Different visits may overlap. An observation B consists of exactly the visible events in a down-set. `attainable` eliminates the hidden down-set. B must be locally closed, include visible predecessors of the start and exclude visible successors of the stop. These conditions give convexity.

For i ≤ j write a fence when a visible event e satisfies

    stop i ≼ e ≼ start j.

`blind` proves that a single observation can accompany both visits exactly in the absence of a fence. The reverse direction constructs compatible histories, one per visit. Hence `causalCapacity` needs only the small-interval test on unfenced pairs. These are complete projections at a cut. Missing, delayed or forgotten observations require their own model.

## Paying for progress

On a prefix 0 through n, an obligation (i,j] arises when an observer can see both endpoints and [i,j] is too large. Publishing a threshold t distinguishes i and j precisely for i < t ≤ j. `progress` proves that hitting every obligation is necessary and sufficient even when the competitor can change the code. `cover` chooses the earliest outstanding right endpoint and retains a disjoint obligation for every choice. `packLower` and `frontier` prove optimality by charging each disjoint interval to a different publication in any solution. Counting thresholds measures a specific public channel. It makes no claim about arbitrary messages, metadata already in the payload, or a private branching itinerary.

The full stream and observation family are mathematical inputs. Only the encoder is proved causal here. Building an effective solver for unrestricted observation predicates and projecting unannounced choices remain open.
