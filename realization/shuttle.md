# What may a sender keep doing during a handoff?

An independent worker has just published its state. Its partner may have taken private actions and may take more before receiving the message. The partner also needs a new capability upon receipt. How much freedom can the sender keep, without waiting to find out what the partner did?

[ShuttleCut](../examples/ShuttleCut.lean) answers this question for the deterministic worlds of [Braid](braid.md). The argument covers unbounded histories and arbitrary state, action and answer types. It checks immediate replies as well as every possible later observation.

## A local language

    M          ::= (answer : S × A → V, next : S × A → S)
    contract   ::= old L, then want N
    command    ::= first a | second b | send d | receive
    execution  ::= ε | command execution

Write s·u for iteration, O(s,u) for the answers in order and s ≈ t for equality of O on every continuation. A language is a set of action words. Promises are prefix closed and allow stopping. A demand name d denotes such a language N. Actions are total. Rejection by the world can be a return value. The separate admission decision says whether the worker can perform the action independently. An admission refusal leaves the state unchanged and contributes no application answer.

    Γ | Θ ⊢ send y ; continue K ; receive ⇓ replies | Δ ▷ Θ′
      ; χ ; Σ ; Μ ; Φ ; Π

Γ carries the world and promises. Θ holds the base and two local views. Δ keeps each private prefix with its owner. Σ preserves both strand orders and send before receipt. Μ gives the current orientation and placement. Φ permits one reliable snapshot outstanding. Π observes the accepted action replies and future behavior. χ counts reads in the staged fragment.

## The send rule

Write D(q,L) for the [greatest independent language](../examples/BraidRights.lean) at q against L. It checks each proposed action b on the sender's own row. For every u in L it requires

    O(q,u)       = O(q·b,u)
    answer(q·u,b) = answer(q,b)
    q·ub          ≈ q·bu.

After acceptance, continue checking at q·b. The peer's actual word stays private.

Let v ∈ D(s,L) be the sender's completed prefix and y = s·v. Split an arbitrary old recipient word as pr ∈ L. Interleave p with v, publish y, then interleave rz with the sender's tail w. Here z ∈ N starts only after publication. Receipt can occur between r and z. The specification requires the old replies from s, the new replies from y·pr, the sender's replies from s along vw and final equivalence to y·wprz.

    Across(s,L,N,v,K)  ⇔  K ⊆ D(y,L N)

Juxtaposition of languages denotes concatenation. To prove necessity take p empty. To prove sufficiency commute v past p in the first shuffle, then prepend p to the second shuffle. This explains why a restriction checked only against N can lose an earlier answer and why old and new permissions require an order. The theorem compares with every prefix-closed sender language, including ones implemented with unbounded private memory. Information from the partner would change the comparison class.

## Change an offer during transfer

[ShuttleAmend](../examples/ShuttleAmend.lean) derives the converse question for a fixed sender language K compatible with L at y.

    K ⊆ D(y,L N)  ⇔  N ⊆ ⋂ { D(y·u,K) | u ∈ L }.

The right side is the largest common demand without learning u. Replacing N by this intersection at K = D(y,L N) preserves the whole grant. After every admitted prefix of K, the two continuations still agree. This is a semantic change law. A protocol still needs to communicate any newly chosen policy that is not already derivable by both parties.

For individualized offers a report must distinguish unequal D(y·u,K). [ShuttleFeedback](../examples/ShuttleFeedback.lean) computes precisely this quotient for finite tests by turning the guard into a reply machine with a rejecting sink. This sink recognizes a language of admitted words. It is separate from retry behavior in the executable protocol. For installation, [ShuttleSignal](../examples/ShuttleSignal.lean) instead requires distinguishing inequivalent sender views. Its converse assumes a decoder exists for full views and the recipient may be idle. Public base and grant are fixed. Neither theorem minimizes average bits or interactive traffic.

## Rolling execution and composition

[ShuttleViews](../examples/ShuttleViews.lean) represents an open pair by a base s, grant L and rows x = s·u, y ≈ s·v with u ∈ L, v ∈ D(s,L). The reference state agrees with y·u. Freeze y as the packet, use K = D(y,L N) and let both workers continue. If the sender reaches r = y·w, delivery installs j ≈ y·u using the recipient's current row x. Since uw and wu agree at y, the result is another open pair with base y, grant K and rows r,j. The sender becomes first. No private word is stored in the machine.

[ShuttleRun](../examples/ShuttleRun.lean) gives the interpreter and proof for any finite command trace, including a last undelivered packet. Sending during travel and receiving with no packet are ignored. [ShuttleInterface](../examples/ShuttleInterface.lean) proves all promised words remain admissible after receipt. The proof concerns safety and availability of the promised moves. It assumes neither eventual scheduling nor eventual delivery.

Independent products with common actions intersect grants. For a downstream world P that reads the current reply of M, [ShuttleLink](../examples/ShuttleLink.lean) proves an exact alternative. Decorate each input with the producer's reply. Check the downstream slide on those streams. Compare downstream endpoints only on streams the producer can emit from its **post-slide** state. This can admit moves an unrestricted test rejects. If every emitted pair gives a state-independent downstream reply, even noncommuting private updates impose no further restriction. Adding a future query about those updates requires rechecking that premise.

## Compilation and placement

[ShuttleCompile](../examples/ShuttleCompile.lean) builds reactive gates from a covered finite world and menu demands. Each outgoing grant is again an S × A Boolean table. Repeating the operation does not accumulate the syntax of past demands. [ShuttleStage](../examples/ShuttleStage.lean) specializes pages at a control state. Each attempted action reads one cell containing its admission, reply and successor, exactly one read as for the direct transition. A valid send or receipt reads one other cell. Ignored control commands cost zero. The equality holds along the entire execution. This model excludes page selection, storage, setup, lookup arithmetic, branches, encoding, communication and hardware cost.

[ShuttleRoute](../examples/ShuttleRoute.lean) separately derives a policy for a finite public arena with a forecast before each allocation. Backward induction computes the least sufficient worst-case budget even among history-dependent policies. Legal destinations, prices and horizon are deployment inputs. The policy does not infer costs from application replies.

The [audit](../examples/shuttle-check.lean) names the checked roots. This is a standalone semantic fragment. Arbitrary message graphs, failures, checks on actual transport implementations and end-to-end progress remain open.
