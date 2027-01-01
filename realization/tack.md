# Changing dependencies after a post

[Realization index](INDEX.md) · [Earlier receiver changes](weir.md) · [Standalone audit](../examples/tack-check.lean)

A post has already written a word. A new program may assign that cell to a different sender. Two questions now have different answers. Can the new program take over this store? Can both programs run for a while without agreeing on a choice?

## Installation at one cut

Use the [port machine](../examples/RipplePorts.lean) with arbitrary register, site, word and receipt types. Each wave has mutually inverse producer and destination maps. Posts are reliable direct writes. A take consumes its own pending word and returns a receipt. The local program counter determines the set of events that have happened. The canonical wave semantics determines a register at each counter and the words pending at each address.

For a state related to program `p` at cut `L`, [`TackRelay.install`](../examples/TackRelay.lean) characterizes installation of `q` without a write.

* Every predecessor in the **new** graph of an event in `L` belongs to `L`.
* At each site the last completed reaction gives the same current register. Before any reaction, the initial values agree.
* The two images of pending posts as triples of receiver, address and word coincide. The preimages may differ.

The state test alone cannot validate observations already made. `Run.change` separately compares all past event-indexed replies. `erase` handles any finite sequence of changes interleaved with actual steps. For a completed run over a duplicate-free roster, `replay` constructs a fixed final-program execution with the same endpoint and a permutation of the events. The actual reply list equals the map of the final reply function over the **actual** events. The old order can violate a newly introduced dependency. An observer of actual network provenance or wall-clock order would need a different contract.

## How long can agreement wait?

Fix a common store at `L` and a reachable upper cut `U`. Compare [instruction effects](../examples/TackDelta.lean) on the semantic inputs to each instruction. For posts compare destination, address and word. For takes compare address, next register and receipt. Comparing just the receipts misses a transiently wrong inbox. Comparing the programs as functions can distinguish unused arguments.

[`TackSpan.exact`](../examples/TackSpan.lean) characterizes the ability to install after **every** intermediate cut, preserving every reply in the interval. It is equivalent to equality of those effects on `U ∖ L` given initial compatibility. `oneOrder` allows one execution order as a test, observing the full store and reply **at each step**. `mixed` allows either instruction implementation independently in the interval. These conclusions rely on unique stores at a cut and the reflection of successful machine steps into dependencies.

Let `F` contain the past and the instructions with equal effects. Take the union of all downward-closed subsets of `F`. [`TackFront`](../examples/TackFront.lean) proves this is the greatest admissible region. For finite rosters the same region results under either dependency graph, with no fixed bound on future waves. The minimal excluded events must be blocked by every exact implementation that waits before individual instructions. No interior event may be blocked. This is an inclusion bound on a set of gates. Control-message complexity is separate.

The [Boolean recurrence](../examples/TackGate.lean) starts each site at true. For wave `r`, a post passes when the site's previous take passed and this post belongs to `F`. A take passes when its own post, the upstream post and the take's membership test all pass. A gate has passing predecessors and a failed membership test. The recurrence can be streamed with a row of Booleans. Computing the effect oracle, communicating decisions and evaluating the recursion without sharing have separate costs.

## Synthesis across many requested changes

For a binary observation family `f i x y` an old receiver retains `x` and needs the column of `y`. A new receiver retains `y` and needs the row of `x`. A single encoder used for both arguments has a [principal quotient](../examples/TackLaw.lean) by equality of both profiles. Its factor map from any other adequate used alphabet is unique.

Now allow two encoders. A demand `D x y` requires the old encoding of `x` and the new encoding of `y` to coincide. Let `F` be the old profile, `G` the new one and `P` the set of pairs `(F x, G y)` required by demand edges. Let `L` and `R` be the profile images absent from the first and second projections of `P` respectively.

[`TackBand.exact`](../examples/TackBand.lean) and [`TackLink.synthesis`](../examples/TackLink.lean) give necessary and sufficient conditions for arbitrary word types.

1. All neighbors of any fixed old input have the same new profile. Dually all old neighbors of any fixed new input have the same old profile.
2. Distinct pairs in `P` have distinct words. Both `L` and `R` inject into the remaining alphabet. Those two injections can share words.

The first condition is on raw inputs. Two inputs with the same old profile may need different words to satisfy different new profiles. Allocate every forced pair once. For each free input, reuse a pair with the correct projection if one exists, else use a spare word. This proves sufficiency, including empty sets. In the finite case the minimum is **|P| + max(|L|, |R|)** by `upper` and `tight`. The Lean statements use injections. Selecting representatives for unrestricted types uses classical choice.

For `f x y = (x.first, y.second)` the two standalone encoders need only the corresponding projection. If every diagonal reuse is required, the old encoder must be injective on the entire product. `product` and `attained` give a parametric separation. A zero-extra-step change can have a substantial alphabet cost.

## Scope

These results concern successful operations, compatible stores and finite executions. They do not imply termination under an infinite stream of installations, recovery after a lost post, or source-to-host refinement of a concrete backend. The proofs live in the standalone Koto example graph. They add no syntax to the Koto calculus.
