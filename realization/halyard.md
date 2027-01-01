# How many slots can be live at once?

[Realization](INDEX.md) · [Proof](../Proof/Halyard.lean) · [Word masks](parallax.md)

A local resource contract names a post event and a family of discharge events for each request. One request is live at a cut if the post is present and at least one duty is absent. A completed local write may therefore still occupy storage while the peer owes evidence. Give a new occurrence a fresh identity whenever a name is reused.

## Simultaneous occupancy

Events have positive enabling predicates on sets of past events. Firing adds a fresh event. Only finite reachable histories count. No bounds on the event or request types are required.

For a finite list of requests choose a common set of forbidden events meeting the duties of every request. Check each post separately for a history avoiding the entire forbidden set. [`joint`](../Proof/Halyard.lean) proves that such a choice exists exactly when some single reachable state holds all those requests live. For sufficiency merge the histories, skipping duplicates. Positivity preserves the later permissions. For necessity forbid the complement of the witness cut. Using different forbidden sets for different requests would invalidate the merge.

`capacity` quantifies this test over duplicate-free lists. It characterizes a uniform slot bound even for an unbounded supply of occurrence names. Searching the forbidden sets can still be expensive.

## Why an interference graph loses information

`Spectrum.arbitrary` takes any downward closed predicate F on sets of natural numbers containing the empty set. It builds a positive event system whose jointly live finite families are precisely the members of F on finite supports. Post i tests F on all names through i whose discharge is still absent. This is positive because further discharge only shrinks that set. The greatest post index reached bounds the live set. To realize a desired finite family, waive the other duties through its last name before posting the selected requests. This construction permits early waiver.

For ordinary post-before-release protocols the separate `Spectrum.strict` construction still gives an unbounded gap. Take F to mean covered by two names. Sweep through any target pair, retiring temporary requests on the way. `pairs` permits every pair, `twoSlots` bounds every reachable cut, and `fixed` forces any safe time-independent address assignment to be injective. Thus static interference and maximum simultaneous occupancy can diverge arbitrarily far.

## Online target

`Word.Valid` requires distinct live addresses and an exact complement bitmap. Stale table entries for inactive names are unconstrained. `room` proves that an admitted fresh post always has a free bit, including after importing an arbitrary valid assignment. `necessary` gives the converse capacity bound for every valid assignment.

| Authorized input | Direct operations | Charge |
|---|---|---|
| Fresh post fitting the bound | Zero test, trailing-zero count, shift, complement, AND, index write | 6 |
| Retirement justified by final discharge | Index read, shift, OR | 3 |

`specialize` gives successful execution and the direct sum of charges for any admitted trace. `pinned` preserves a continuously live address across every unrelated reallocation. The caller must establish freshness, the bound, nonduplicated retirement and the meaning of discharge. Indexing and an adequate word width are target assumptions. The model counts these word operations only. It does not establish a machine-code bound or verify a transport.

The module imports only Koto proofs. Run `lake build Proof.Audit` in this checkout. Client-specific lowering and generated code are outside Koto.
