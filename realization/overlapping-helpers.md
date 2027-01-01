# Which delayed writes may survive a change?

[Realization](INDEX.md) · [Recovery](cut-evidence.md) · [Lean checks](../examples/overlap-check.lean)

An exchange at an address can become ready long before it reaches the destination. A client may change the payload, another helper may finish the same exchange, or a layout change may give the slot to a different address. Which earlier observations remain usable? The answers below concern a local conditional write. They require no common clock or global sequence number.

## Language

    effect e at a after P admitting V
    left | right
    issue t b a w
    carry s t b a w
    occupy t b a w

This is a mathematical syntax. The Lean structures take predicates as inputs. Events and their precedence constraints compose by union and transitive closure. Well-formedness requires a strict order. The cut of completed events is an ideal, a downward closed subset. Completing e adds it to the cut. Every declared predecessor must be present and e must be absent. V specifies admissible values at each version of a. The local version is the restriction of the cut to that address. Equality of versions identifies progress at a, even when other addresses change.

The second group of declarations describes the physical installation. At control state t a write can freeze an operand w for logical field a on port b. A carry declaration says that this specific operand can remain outstanding during a change from s to t. Occupancy declares a word that may appear at a physical port. An assignment of field tags augments the comparison with the logical destination's tag. A constant assignment consumes no field bits. A local version tag can already be part of w.

## Deriving the read interface

[OverlapOrder](../examples/OverlapOrder.lean) considers any predicate on a granted projection of the cut. For it to decide readiness at e on **every** ideal the grant must include e and be cofinal in its strict past. Every predecessor must lie at or below a granted predecessor. To see necessity compare the past of e with that same past extended by e, then with that past minus the upper cone of a missed predecessor. These are valid cuts with conflicting answers and equal views if the corresponding requirement fails.

The sufficient predicate asks for all granted predecessors and the absence of e. Each positive fact may come from a separate subset of the current cut. The absence test is fresh. If immediate predecessors are cofinal, the least set of readable locations consists of their locations and the destination. This condition matters for infinite orders. The criterion ranges over ideals that may be unreachable by a finite run. It is an information bound and need not yield a terminating query on infinite input.

Linking two edge systems requires just the incoming edges of each side at the event, tested for coverage in the **linked** order, plus the event itself. The last edge of every path discharges all earlier dependencies. Checking grants in isolation could miss new dependencies or require a grant that the other side makes redundant.

## Where a conditional update suffices

[OverlapCommit](../examples/OverlapCommit.lean) proves that each address is totally ordered precisely when different enabled events never target the same address at any ideal. Incomparable events witness necessity at the union of their strict pasts. Concurrent successes at distinct fields form a diamond on cuts. No claim about arbitrary nonlocal payload functions follows from this diamond.

After readiness, a field's local version stays unchanged exactly until the event is present. [OverlapTags](../examples/OverlapTags.lean) joins different versions when one can be delayed to the other and they admit a common payload. A tag works for some exact version detector iff it separates those pairs. The same constraint is necessary and sufficient for equality on a held tag and payload to exclude stale versions. Matching the original payload is still necessary. Returning to that payload within a version is allowed. When collisions are exactly equality of a class on distinct versions, every class must inject into the alphabet and those injections suffice.

## A complete interface for changing placement

[OverlapRoute](../examples/OverlapRoute.lean) defines two sets over (port, field, operand) at every control state.

- `May` starts with issues and propagates forward over carry edges. It is the least invariant closed under every contributor's introductions and transitions.
- `Bad` starts at a different occupant that can match both word and field tag. It propagates backward over exactly those transitions that can carry this operand.

Equality works at every delivery iff the field tags separate each reachable pair of different fields at one port with a common word. Equivalently, no issued operand is bad. For two overlapping components, safety of their union is equivalent to existence of **one** interface closed under both sets of instructions and accepted by both sets of live occupants. Each contributor can check that interface locally. Checking each with its own least invariant loses paths alternating between them.

At entry t to an internally safe continuation, the greatest subset of an old inventory F safe to admit is **F minus Bad(t)**. Every excluded member has a finite bad path. The whole retained subset is safe at once. For two internally safe continuations with fixed tags, equality of Bad at their entries is equivalent to agreement on safety for *all* incoming inventories. One singleton distinguishes any disagreement. This is completeness for this observation, including all physical operands that an extension might supply.

Carry and occupancy are independent possibilities at the indicated control state. If histories correlate them, refine the state to express the correlation. With an overapproximation, safety transfers and rejection may be conservative. Excluding an operand requires an actual drain, revocation or other implementation of that exclusion. Reliable transfer of state and progress of migration remain separate obligations.
