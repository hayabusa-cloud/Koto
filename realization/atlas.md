# From a local observation to a shared protocol

A reader knows the tide and sees a flag. It must recover a heading. The flag alone may mean opposite things on different tides. Write both readings in the local scope. Leave the alphabet, the other readers and the choice of encoding to the linker.

```lean
import AtlasArity
open Koto.Atlas

def judge {H X : Type} (legal : H → Prop) (key : H → X)
    (tide flag heading : H → Bool) : Rule X Bool where
  State := H
  allowed := legal
  key := key
  scope := .see tide (.see flag .done)
  reply := heading
```

This is an embedded Lean language. The ordinary Koto parser has no new keywords. A history supplies the specification of a reply. The deployed reader gets only its observed values and the issued word. The permitted key is the issuer's entire input to this decision. A deployment must justify where all these observations come from.

## Read a requirement backwards

A block B is a set of histories an observer might still confuse. A demand D is a downward closed predicate on blocks. For a value v, write K(v) for the demand that v be constant on the block. Combining obligations takes their conjunction.

```text
(P ⇒ Q)(B)      = ∀ C ⊆ B, P(C) → Q(C)
see v in Q      = K(v) ⇒ Q
see u in see v in Q = (K(u) ∧ K(v)) ⇒ Q
```

The residual is the greatest demand R with R ∧ P entailing Q. When Q accepts the empty block, observation checks Q separately on each fibre of v. The stack law applies to retained observations in the same history. A state change needs an explicit transition.

[AtlasModal](../examples/AtlasModal.lean) also interprets well-founded trees with arbitrary branching. At an answer, choose one value valid throughout the current block. At a step, check every visible outcome on the set of all possible successor histories for it. At a publication, choose one function from keys to words and check the continuation on each resulting fibre. A later branch cannot change that earlier choice. `Tree.adequacy` equates the backward demand with existence of a forward plan using those inputs. General existence uses choice. The finite compiler below performs search.

## Share the publication

Each [rule](../examples/AtlasScope.lean) has its own state type. Its port is the rule identity together with its stack of readings. For each allowed history, export a triple (port i, issuer key x, required answer a). A common encoder e and reader rows d must satisfy

```text
for every exported (i,x,a),  d[i,e[x]] = a.
```

For a word w let B(w) include the keys of all old messages that could still arrive as w, plus every key x with e[x] = w. `Rule.derive` proves the following exact test for a nonempty answer type. Some encoder works iff for every w each local stack determines its own reply among the allowed histories whose keys lie in B(w). `Rule.endpoint` gives the forward reading of those same rows.

Two keys conflict when a port requires different answers for them. This includes a self-conflict if a rule needs information the issuer and reader both lack. [Linking](../examples/AtlasLink.lean) disjoint ports unions the conflicts. One common encoder must separate the union. Never choose a different encoder for each possible future reader.

When each port requires every answer and words and answers share the same finite alphabet, each decoder must be a permutation. A shared key forces a translation between the two ports' answer names. [AtlasCycle](../examples/AtlasCycle.lean) derives the exact alignment condition. If every answer at one root can reach some answer at every port by these overlaps, existence is equivalent to every path back to the same port preserving the answer. Without this reachability hypothesis use the full alignment condition or search.

## When is a small summary exact?

A demand has arity n if success on every subblock of at most n histories implies success on the whole block. A deterministic answer has arity two. Retained observations and conjunction preserve a common arity bound.

Suppose Q has arity n and the nonempty alphabet W contains n distinct symbols. Write S for publishing one W-valued word from u before Q. [`Demand.hide_iff`](../examples/AtlasArity.lean) proves

```text
S has arity n    ↔    S = (K(u) ⇒ Q).
```

On any test of size at most n the issuer can name the observed keys by their positions in that test. Thus all such tests see the full key. They describe the actual publication exactly when a bounded word always suffices wherever revealing the full key would suffice. For every n ≥ 2, requiring the identity on n + 1 distinct keys defeats all tests of size n with an n-symbol alphabet. This is why the linker retains the shared choice until the readers have been combined.

## Change a running protocol

[AtlasLive](../examples/AtlasLive.lean) separates rebuilding the network from reading outstanding messages. In all downstream demand contexts, recompilation may replace a feasible encoder by another preserving every old distinction. Once a word has been issued its literal value is fixed. A replacement must cover the union of old and fresh possibilities per word. Separate acceptance of two traffic sources guarantees acceptance of every mixture exactly for demands closed under binary union.

[AtlasSearch](../examples/AtlasSearch.lean) enumerates assignments only on mentioned keys. It reconstructs a decoder, then checks all induced entries, including repeated and contradictory rows. `Source.menu` covers restricted fresh alphabets while older words remain readable. [AtlasDirect](../examples/AtlasDirect.lean) requires exact coverage of allowed histories, proves the decision procedure against the stack judgment and materializes one writer vector and a row per port. The search can be exponential. Lookup uses an indexed cell once the row is bound.

Run the [standalone proof checks](../validation.md#replay-the-supporting-proofs). The [audit](../examples/atlas-check.lean) names the theorems for this fragment. The results concern the embedded language and its tables. Scheduling, physical delivery, unbounded recursion and proof of a native implementation remain separate obligations.
