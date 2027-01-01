# From local permissions to live placements

[Realization](INDEX.md) · [Lean development](../Proof/Berth.lean) · [Exchange machine](travel.md) · [Client work](slot-mail.md)

A receiver knows which hosts may serve its data. A mover can choose a new host after seeing private information. To install the receiver first, the compiler needs to know exactly which shared addresses it might have to inspect. Some offers can never be used, even though each is locally acceptable.

## Source judgment

Use any address type A. Each occupant has a distinct identity, even while vacant. A rule R relates a source address to permitted new addresses. Staying home is implicit. A budget b counts exchanges with a private register. A permission context can intersect rules and lower the budget.

    offer ::= permit R within b
    link(permit R within b, permit S within u)
         = permit (R ∩ S) within min(b,u)
    request ::= stay | move x to y
    implementation ::= a finite list of disjoint nontrivial cycles

The Lean definitions give a semantic language. These forms are mathematical notation. The command line parser is unchanged.

`Legal R b cs` requires disjoint cycles, a bill at most b and permission for every turn, including the closing edge. Each cycle costs its number of addresses plus one. The observation `Route cs x y` includes standing at x before the move and the destination after the move. For a distinct destination only the latter can witness the request. A client may pause after any exchange. Held tokens have no shared position during the hold.

## A normal form that survives linking

Write K(R,b) for `Core R b`. For distinct x and y,

    K(R,b)(x,y)  iff  R(x,y) and a return walk y → x has length at most b − 2.

The precise test is length + 2 ≤ b, also when b < 2. The diagonal always belongs. Any legal completion contains a return segment. Conversely, erase loops and stop at the first return to x. Close the requested edge with this simple path and leave every other address alone. `exact` and `witness` prove both directions without enumerating addresses, permutations or budgets.

`minimum` lets an independent checker certify exchange optimality for a distinct request. A nonnegative potential v is zero at x and satisfies v(i) ≤ v(j)+1 on every permitted edge. If v(y) equals the return length, every legal completion needs at least v(y)+2 exchanges. The competing machine may use multiple registers and move unrelated addresses. The proof combines a path bound with the lower bound for a completed permutation. Token identities, the endpoint requirement and register exchange as the primitive are essential.

For d ≤ b and d ≤ u, `normalized`, `idem` and `link` give

    Legal(K(R,b),d) = Legal(R,d)
    K(K(R,b),d) = K(R,d)
    K(K(R,b) ∩ K(S,u),d) = K(R ∩ S,d).

Recompute support after intersection. For example, one side allows a → b → c → a, the other a → b → d → a, each with budget four. Both summaries retain a → b. Their intersection supplies no return. A larger budget or newly added edges can revive discarded moves, so widening requires the original offers.

## How little has to be observable?

A context can restrict moves and lower the cap. Its only observation is whether a designated occupant can move anywhere distinct. `contextual` proves two offers at the same cap are interchangeable in all such tests exactly when their normal forms coincide. To distinguish unequal summaries, restrict the outgoing moves of one source to one differing destination. A simple return never departs from that source a second time. The context preserves a witness and exposes the difference with one bit.

## What determines coordination?

`possible` identifies K with the shared occurrences attainable at some prefix. `uniform` shows it is the least fixed probe relation covering every prefix of every legal compiled program. This lower bound assumes no announcement and a requirement to cover every shared occurrence. A waiting client with a location directory would have a different contract.

`Independent` permits each group to choose a different legal program and prefix. Each occupant takes its position from its group's choice. `coordination` proves that distinct occupants can never claim the same shared cell exactly when every K edge stays in one group. The separating experiment moves x to y in one group and leaves y home in the other. Within a group, uniqueness follows from ownership. This criterion concerns the physical layout. Application decisions may still have their own causal dependencies.

The one-change rule refers to the occupant at its current address. Reusing the same physical rule can put an original occupant several steps away. Persistent restrictions on that occupant must cover the reachable addresses over all allowed changes.
