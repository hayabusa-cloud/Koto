# Which replies are current?

[Lean](../Proof/OrderMail.lean) · [Repeated replies](trace-mail.md) · [Proof map](../correspondence.md)

A receiver sees replies from the previous installation followed by replies from the current one. The boundary is hidden. A refusal from a sender may be followed by a grant from that very sender. The receiver needs to know which bits it can trust before it publishes.

## Language

A plan declares a subscription predicate, fresh labels and mandatory precedence. A clause `x ≺ y` requires the current reply from x before y can reply. A fresh label is excluded from all stale traffic. In deployment it can be represented by a distinct packet label. Freshness is a transport promise.

For a world w let V(w) be the private view, B(w) the vector of answer bits and L(w,y) the proposed publication law. The world type can itself restrict the combinations of legal inputs, views and bits. The semantics below adds no independence hypothesis.

```text
current B ::= ε | current B · (j,B[j])
old       ::= ε | old · (j,v)                    if j is not fresh
wire B    ::= old · current B
```

Appending a current reply requires a subscribed sender, no earlier current occurrence of that sender and every mandatory predecessor already present. The grammar reads in delivery order. The proof represents the newest reply at the head. An old part can contain any finite sequence of unprotected labels, including unsubscribed ones. No packet of the next installation can overtake this block. No timeout or end of block is observable.

A rule sees only V(w) and the received list. Safety forbids offering any y outside L(w). Service requires, for each permitted pair (w,y), some finite set of subscribed senders whose current arrival suffices to offer y, under every stale prefix and legal order. A feasible plan can supply every finite subscription demand.

## Exact information at a prefix

Close the observed fresh occurrences under two rules.

* If y is known current, each mandatory predecessor of y is current.
* If y is known current, every label with a last occurrence at least as recent as y's is current.

`explanations` proves that the possible bit vectors at a valid observation are precisely the vectors agreeing with the last bits of that closure. For the converse, move the unknown cut forward until only the forced current suffix remains. Closure under recency makes this a suffix. Closure under predecessors keeps it legal. The removed portion has no fresh labels. A single new cut supports all simultaneous changes of unforced bits.

Consequently `permit` may offer y exactly when every world with the same private view and those forced bits allows it. `greatest` compares the rule on realizable inputs. This characterization also handles correlated worlds. With A ≺ B and B fresh, seeing an ordinary A alone proves nothing. When B arrives it certifies the last A retrospectively.

## Service and replacement

Ignore edge orientation for connectivity. Let R be the union of subscribed components touching a fresh label. Then `synthesis` gives the following test on feasible plans.

```text
for every w,y with L(w,y)
  choose a finite S contained in R
  for every u with V(u) = V(w) and B(u)|S = B(w)|S
    require L(u,y)
```

A path to a fresh sender supplies a finite witness. Its edges can be used in either direction once the endpoints arrive. In the converse, schedule all components disjoint from R first. That complete prefix can also be stale. This defeats even a rule that remembers every order and pools evidence across senders. The proof works for infinite alphabets and per-world evidence sizes.

`meet` takes the union of two finite witnesses for conjunction. `migrate` transports any realized law along inclusion of R. For feasible old and new plans this inclusion is also necessary to preserve implementability universally. In `migration_iff` one lost coordinate suffices to distinguish the plans. A fixed application may survive such a loss by depending on fewer coordinates.

These are semantic rules. The universal quantification in `permit` does not give an effective compiler for an arbitrary law. Migration allows resynthesis at a known boundary with a new plan and a conforming backlog. It does not cover an unannounced switch inside the current block.
