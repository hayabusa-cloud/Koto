# What can a participant forget?

Four tables have voted. The referee is about to read the first vote. Each region runs two tables and can publish one report. A host wants to choose a revision **after** collecting the reports. What does each region need to keep?

The [regional lobby](../examples/lobby/README.md#what-can-the-regions-forget) has two requests. The original referee requires all four tables. One revision always postpones. The other starts play as soon as each region has at least one ready table. The host can switch only when the new referee preserves the current interaction.

| Local votes | Postponement alone | Either request |
|---|---:|---:|
| No, no | 0 | 0 |
| No, yes | 0 | 1 |
| Yes, no | 0 | 1 |
| Yes, yes | 1 | 2 |

These are the labels compiled from the three referee images. With postponement alone, the region only needs to report unanimity. With both requests, a partner with one ready table distinguishes zero from one. A unanimous partner distinguishes one from two. Reversing the order of the two local votes changes neither answer.

The [progress test](role-branches.md) reasons about different cuts of one linked execution whose participant words are fixed. Here even the values of the committed messages vary. Two rooms can have identical progress at every participant and require opposite installation decisions.

[When silence is enough](#when-is-silence-enough) · [Repeated changes](#repeated-changes) · [Queue changes](#which-queue-changes-depend-on-the-votes) · [Report contract](#the-report-contract) · [Changing partners](#generating-code-and-changing-partners) · [Installing the decision](#installing-the-decision)

## Which votes can reach the referee?

Suppose the last table has one invitation for two players. Either player can attend. They cannot both attend, so their table will vote no. In this room postponement always preserves the result. Treating the two choices independently would invent a unanimous round and force the host to ask for information it already has.

The [producer proof](../examples/lobby/testdata/views/Producers.lean) reads the sends offered by the player programs, feeds the two values to each table and reads its vote. The host supplies the joint rule for choosing programs. To see why that suffices, fix the local actions up to the hold. Keep each peer and direction, and keep each local step. Erase message values. One legal order must fit the queues with their given initial lengths.

For any new assignment of values, replay each participant's own word. On every route $a \to b$ require the following equality of **ordered lists**, where $Q$ and $Q'$ are the initial and final queues.

$$
Q_{ab} \mathbin{+\!+} \mathsf{sent}_{ab}
= \mathsf{received}_{ab} \mathbin{+\!+} Q'_{ab}.
$$

These checks are necessary and sufficient. To reconstruct the run, take the next local action of each scheduled actor. The order guarantees space for each write and data for each read. The equality guarantees the right value at every read, including data already in flight. If two runs start in the same room and reach the same local counts, commuting independent turns gives the same room and local words. This also covers a hold in the middle of play. [Reconstruction and uniqueness](../examples/port-support.lean)

Consequently the possible rooms are exactly the images of the allowed assignments under the local calculation. The lobby checks one order of 20 turns for all 256 rosters. Changing a peer, skipping a receive or starting with a different queue length requires checking the schedule again.

## When is silence enough?

An empty fourth table never sends an installation report. A full table may send one arbitrarily late. Both can explain the same silence, but only the empty table can stay silent forever. This asymmetry determines which information the other sites must supply.

Fix a request and a finite set of possible rooms. In room $x$, let $t(x)$ be the reports already received, $e(x)$ the complete optional evidence and $f(x)$ the required decision. Write $a \preceq b$ when $a$ can be extended to $b$. The observer sees a growing sequence of evidence that eventually reaches $e(x)$ and stays there. Every such sequence is possible. There is no deadline or end marker.

A safe observer can answer in every room if and only if

$$
t(x) = t(y) \;\land\; e(x) \preceq e(y)
\quad\Longrightarrow\quad f(x) = f(y).
$$

Why compare complete observations in **one direction**? A host that sees all of $x$ must eventually answer. In $y$ the host could see the very same history until after that answer. Two different votes that both arrive eventually can share a long silent prefix without creating this problem.

The [proof](../examples/optional-reports.lean) also gives the earliest safe decision. At evidence $a$ keep every room $y$ with the observed reports and $a \preceq e(y)$. Give the common verdict as soon as those rooms agree. Every remaining room can reproduce the whole history so far. A reader with a clock and memory has no earlier safe answer. The condition above ensures agreement by the time all evidence has arrived, even when the observer cannot tell that it has arrived.

To reuse the [report rules](../Proof/ReportKernel.lean), take each comparable pair as one test. The same mandatory reports on both sides must give the same decision. Only the proof sees the pair. The installer receives the compiled reports and the actual evidence. [Related work](../refs/reports.md#deciding-with-partial-evidence)

### The price of a registration fact

In the [lobby](../examples/lobby/README.md#who-can-stay-silent), the west sends the usual summary. Table three knows its vote and may have the registration record for table four. The compiler tests possible reports against both revisions before either is requested. For every pair of symbols the compiler keeps apart, some legal rosters need opposite decisions and one delivery can imitate the other. [Report synthesis](../examples/lobby/testdata/views/Invitations.lean)

The installer reads a pair of Booleans. A constant pair is the earliest verdict. A differing pair means table four has a sender and the installer must obtain its vote. The Go `tempo` residual selects one Boolean on delivery. Enumerating rooms, comparing the referees and searching for reports happen before play.

The 4,096 cases use two one-byte reports per decision. With local registration, table three consults the record 1,536 times and the installer needs 322 extra replies. With only the third vote, a registrar able to answer even for unused invitations would have to supply 437 replies, 92 of them for empty tables. The comparison counts replies needed on demand. It excludes request traffic, framing and latency. At a uniform cost per reply, the 1,536 reads must cost less than 115 replies in total to reduce that cost. A remote lookup for each read would defeat the saving.

The registration record and the held votes must refer to the same fixed roster. The game still uses all thirteen endpoints and all twenty-four messages. Availability requires eventual delivery of a needed reply. Permanent loss of its owner is outside this model.

## Order and participation

A spectator colocated with the referee can inspect committed receives. A poll that would block contributes no evidence. The spectator sees no roster, program counter, timeout or signal that the stream has ended. Its answer is final. The game must still close the sessions and release its ballots.

For a fixed schedule, each voter is required or optional. Every optional subset may be present and every present voter can answer either way. Unanimity requires every scheduled voter to be present and ready. A missing voter prevents a start.

**Which order works?** An optional final vote makes the problem impossible. If all other votes are positive, the shorter complete history is also a prefix of a successful round. Otherwise each required vote ends a block of zero or more optional votes. Let `L` be the largest block size. A nonempty schedule needs exactly `L + 1` waiting states. Publication ends observation. The count excludes terminal answers and the static description of the schedule.

- Count positive optional votes since the last required vote. At a required vote check the planned count and reset. Reject any no or short count. Accept at the successful final check.
- On a successful trace, consider the cuts before, within and after one block of optional votes. A required vote ahead can still be negative. All these cuts must be waiting. If two used the same state, deleting the intervening voters would lead to the same answer for a round that must fail.

If the two voter lists can be interleaved while preserving their individual orders, a budget of `k + 1` states works exactly when `g ≤ h × k` for `g` optional and `h > 0` required voters. The [construction](../examples/participation.lean) fills the later blocks first. A compiler must separately justify the new order against the application contract.

**What does one receive disclose?** Suppose each committed vote produces one symbol chosen from its static slot and its Boolean. With any optional voter, two symbols cannot suffice. Changing just one vote in the successful round must change that slot's symbol. Then each remaining slot can produce either symbol. A shorter roster can imitate the start of the successful trace.

Three symbols suffice. Distinguish a negative, an ordinary positive and a final required positive. Count ordinary positives modulo `g + 1`. On the final positive, compare with the residue of the planned count. The deficit is at most `g`, so the residues agree exactly when no vote is missing. This uses `g + 1` waiting states. It attains both minima together when all optional positions form one block. For separated blocks the two constructions give different tradeoffs.

**Can both minima be attained together?** Consider two optional voters and two required voters. Two waiting states force the order optional, required, optional, required. Three symbols suffice with a third waiting state. Keeping just two states requires a fourth symbol to distinguish an intermediate check from a final check.

The [general result](../examples/participation.lean) covers every full placement, `g = h × k` with `h ≥ 2` and `k > 0`. With only `k + 1` states every block must have size `k`. The final block visits every waiting state on the successful path. The remaining optional votes could disappear from any of those states. Both symbols used by the final required voter must therefore end observation from every state.

Three symbols leave just one for all earlier positive votes. Deleting an optional vote in an earlier block leaves a prefix of the successful word. The observer is still waiting. From each waiting state, some suffix of the final block leads to success. Supplying that suffix would let an incomplete roster start. Four symbols suffice by separating negative, optional positive, intermediate required positive and final required positive.

In the [lobby](../examples/lobby/README.md#why-read-table-four-before-table-three), the single optional table gives a two-state controller over three symbols. Two label entries per table and a two-by-three transition table suffice. The host labels the receive, looks up the transition and stops observing on a verdict. It keeps neither the history nor a search procedure in the observer. The comparison concerns logical state and table lookups. The host still binds the ports, keeps the session state and supplies trustworthy evidence for this round. It makes no timing or allocation guarantee.

[Evidence from compiled roles](../correspondence.md#linked-execution-and-kernel-judgments) · [Related work](../refs/reports.md#orders-and-observers)

### Two waiting states and three symbols

A state bound and a symbol bound can each be attainable while their combination is impossible. For a schedule of distinct voters with at least two optional positions, the [joint test](../examples/lobby/testdata/views/Order.lean) is exact. **Every optional position must have an odd number of scheduled successors, at least three.** Count before registration, including successors that may turn out to be absent.

To see where parity comes from, follow the round in which everyone votes yes. At each cut one state must give the right answer on every legal suffix. Call it the current state. Skipping an optional vote leaves the preceding state responsible for rejecting every continuation. The two states must differ since an all-yes continuation can still win. The next optional slot needs the other state to continue on a yes. Some required read in between must clear the rejection obligation.

At that read a no must reject from both states. A yes must advance the current state and reject from the other. Two optional positions force switches in both directions somewhere along the winning path. The one remaining symbol must therefore switch from the other state and accept from the current one. Up to renaming, these facts determine the entire table.

| Waiting state | Reject | Check | Advance |
|---|---|---|---|
| A | Reject | Go to B | Accept |
| B | Reject | Reject | Go to A |

All nonterminal steps on a winning path alternate. Immediately after an optional vote, the winning state must be A. From B the only way to continue would accept from A in the case of an omission. The next step from A must check, so the final accepting read is still at least two steps beyond that check. This gives the odd lower bound of three.

The converse gives the compiler a fixed encoding. Start in A for odd lengths and B for even lengths. Emit Reject for a no. For a yes, emit Advance at the last slot or when an odd number of slots follow it, and Check otherwise. If a vote disappears, the next slot is required and rejects the wrong state. The [six-table round](../examples/lobby/README.md#what-does-one-extra-ordering-rule-cost) uses this table with A encoded as one.

**Deriving a schedule.** Keep the required and optional lists in order. Each precedence between them gives a bound on the number of required slots following an optional slot. Suppose `n` required slots remain, `k` optional slots follow the current one, and the allowed range is `[l,u]`. Choose the largest `r ≤ min(n,u)` with `r + k` odd. Reject if there is no such `r`, if `r < l` or if `r + k < 3`. Otherwise leave the last `r` required slots for the remaining list. Any alternative leaves at most that many. Extra required slots can always be placed before the next optional vote. By induction a failure excludes every legal interleaving at this budget.

With no cross-chain edges the last optional slot needs three required successors. Each earlier optional slot needs at least one additional required successor to maintain parity. For `g ≥ 2` optional voters, `h ≥ g + 2` required voters are necessary and sufficient. [Construction and failure proof](../examples/lobby/testdata/views/Precedence.lean) · [Related work](../refs/reports.md#precedence-and-disclosure)

The host can precompute the port labels, initial bit and six transitions. The observer never counts votes or reads a clock. The three symbols are local disclosures of existing Boolean traffic. The bound says nothing about bytes on a transport, physical object size or the cost of gathering a roster before play.

### Changing the order during play

A controller that decides a round correctly can still forget something needed by its replacement. For the [six-table game](../examples/lobby/README.md#can-the-referee-change-order-during-a-round), let the host change only the order of the remaining receives. The observer sees its old state, an optional signal from the host and future symbols. A published verdict stands. Both the new alphabet and the new transition table are fixed across switch points.

**At a known point**, compute the states that the old and new observers would reach if all scheduled votes so far were present and positive. A waiting state equal to the old one maps to the new one. Any other waiting state can reject. To see why, append a full positive suffix. If a losing prefix had reached the winning state, the original machine would answer incorrectly on that suffix. The proof uses independent votes and omissions. The two constants replace a log of the past.

**When the point is hidden**, several obligations can reach the same old state. For each candidate target state, work back from the answer through every possible suffix. A no or an omitted slot rules out success. An omission consumes no letter. At each switch point keep the obligations for just the prefixes reaching the old state. A table entry must satisfy their intersection across every point with the same signal. The [compiler](../examples/lobby/testdata/views/Switch.lean) finds such an entry or proves that none exists for the given machines.

For the change from `516234` to `512364`, every exact two-state three-symbol source returns to its initial state after two yes votes. Can the target choose a better ternary encoding? The last optional yes and the two possible final votes force three distinct letters. Of the nine transitions on three waiting states, five are forced up to renaming. Each of the four free entries has five possible results, including the terminal answers. None of the 625 tables supports the new order and its four-slot suffix from the same entry, even with arbitrary static labels for the other votes.

**Four waiting states suffice** with the same alphabet size and no signal. Carry the old bit into state 0 or 1. A no rejects. An ordinary yes follows `0 → 1 → 2 → 3 → 2` and then alternates. A yes from table one or four takes state 1 to 2, accepts from 3 and rejects otherwise. In the lobby example the remaining sequences are `1234` and `2364`. The first rejects immediately from state 0. The second visits 1, 2 and 3 before accepting. The compiler checks every other allowed continuation as well.

The [lobby derivation](../examples/lobby/testdata/views/LiveOrder.lean) tests which points can share the initial point's signal and checks both resulting groups in full. A single bit distinguishes the point after table one from both earlier points. With the modular counter this partition is exact. The host selects a row once. One lookup by old state yields the new state, including a previously published answer. No vote needs an extra message. The host still knows the roster and owns the queues. The cost bound covers the transfer lookup and disclosed information. It excludes route installation, storage layout and transport costs. [Related work](../refs/reports.md#live-updates)

## Repeated changes

A transfer has to leave its successor able to transfer again. Consider a graph in which each vertex runs one of the following observers, each with three symbols. A vertex can start the round. Each directed edge allows a change at any of the three boundaries above. The owner may request any finite sequence, including changes with no intervening vote. A transfer sees the old state or verdict. Permission to see the scheduled position can depend on both the directed edge and the old state. The transfer has no other memory. The owner still knows which peers to route.

| Observer | Receive order | Waiting states |
|---|---|---:|
| A, bit | `516234` | 2 |
| B, four-state counter | `512364` | 4 |
| C, modular counter | `512364` | 3 |

**Which transfers need a signal?** Two rules are necessary and sufficient, even when several vertices run the same observer.

1. Allow the signal in **state 1** on each edge from C to A or B.
2. Every directed path from A to C must have an edge leaving A or B that allows the signal in **state 0**.

Granting permission in all other states cannot replace either requirement. The compiler needs just one bit where permission is required. It tells the installer whether table one has been read.

At C, a yes from five in a full room and a yes from one after skipping five both leave residue 1. In the second room let both guests be absent. Neither A nor B has an entry that handles both continuations and still rejects a dissent at two in the full room. This forces the first rule.

For the second rule, consider a switch before any read. The target must still accept a unanimous full room and reject one with a dissent at two. Together those tests force its initial state. Now let A see two opening yes votes in a full room. Its bit returns to zero. If the next change cannot ask the question at zero, it must install the same state as before any read. This argument repeats along the path. Arriving at C in state zero after two votes loses a winning round. Even `A → B → C` fails, although each edge alone can work without a signal.

Mark the edges with the permissions above. Put all vertices reachable from A along unmarked edges on the left. This puts all C vertices on the right. After two positive votes a B on the left may hold 0 or 2. A B on the right must hold 2. An unmarked edge cannot take the ambiguous state across this partition. The [row compiler](../examples/lobby/testdata/views/RepeatRows.lean) chooses one valid entry for every old state and visible signal, checking every compatible position. Its invariant is closed under both a read and a change. In particular, the check includes states that a B running from the start could never reach at that position.

Charge a nonnegative fee for each permitted pair of edge and state. Pay for the mandatory exits at state 1 and a minimum directed cut from all A sites to all C sites at state 0. These charges are disjoint. The [reference search](../examples/lobby/testdata/views/SignalCut.lean) enumerates the two sides for each B at compile time.

The [lobby](../examples/lobby/testdata/views/OrderTables.lean) has all six directed changes. Three permissions are fixed, on `A → C`, `C → A` and `C → B`. Choose the cheaper of `A → B` and `B → C` for the fourth.

| Old observer | Entries per outgoing edge | State that can use an extra entry |
|---|---:|---:|
| A | 4 | 0 |
| B | 6 | 0 |
| C | 5 | 1 |

Each edge stores one target per old state, including both final verdicts. A marked edge appends one alternative. The host uses the old index except when the row has an alternative, the old state matches the last column and table one has been read. Then it indexes the last entry. Both placements use **30 base entries and four alternatives**, with one indexed read per switch.

The lower bound counts distinct permissions. The entry count assumes this direct layout. It says nothing about packed sizes, cumulative traffic or time spent changing routes.

[Installed executions](../examples/lobby/testdata/views/OrderRoom.lean) · [Related work](../refs/reports.md#signal-placement)

## Which queue changes depend on the votes?

If the matching local actions extend **through every participant's return**, the same progress reports authorize exactly the same queue widths. This works even when the two games have different answers. Take a full queue. A wider queue could let its sender act sooner. To detect that difference, allow an extra slot and match the send in the other room. A returning execution is still available after enlargement. This lets the proof check blocked sends as well as the queue lengths already seen.

Stopping alone is insufficient. In the checked counterexample one queue holds the same first message in both rooms. The sender has a second message in one room and awaits another participant in the other. Increasing the width from one to two changes only the first room's behavior.

In the lobby, the [same width policy](../examples/lobby/testdata/views/Producers.lean) works across all 256 rosters with the original referee. Each room keeps its own values. If a run stops after [authorized changes](../Proof/LiveInstallation.lean), every role has returned the original result, closed its session and released its buffer. The queues are empty. Changing the referee itself still depends on what the players chose.

### When the local actions differ

Two receivers can have different programs and still admit exactly the same changes. To compare them, take the checked [receiver schedules](../Proof/ResizeReports.lean) for each room. For each route try changing only its width. Record the last progress vector at which the change would be unsafe. A smaller width can lose queued data. A larger width can unblock a send. One extra slot tests every increase.

A report rules out the change exactly when all its counts are at or below that recorded vector. A missing vector means the change is always allowed. If both rooms use a public ceiling for reports, cap each recorded count at the ceiling. Then the two tables agree **if and only if** every proposed layout gets the same decision for every report in range. A difference produces a witness by trying at most the two recorded vectors for the differing entry. [Executable comparison](../examples/resize-equivalence.lean)

For example, a sender sends once and closes. A receiver takes the message and closes. Adding a buffer release after that changes the receiver's local steps but leaves all width decisions unchanged. Move the release before the receive and report two steps at the sender and one at the receiver. The message may still be queued. The original order lets the host retire the queue at that point. The new order requires a slot. If the receiver can report only zero so far, the two orders again give identical decisions.

### When both rooms can produce the report

A host that samples all counts at one reachable cut learns something from their combination. A sender that has filled its only slot cannot have sent again unless a receiver has moved. Comparing the counts against separate ceilings loses this information.

For a candidate unsafe row, run one room up to the indicated limits, stopping when no role can take another step within them. Koto proves that this gives the greatest reachable report below the row. Starting below the entry counts yields no report. Repeat with the other room and alternate until the vector stops changing or one room has no candidate. Every strict change decreases the sum of the counts. Every common report below the original row stays below the new one.

Replace each unsafe row by that greatest shared report, omitting empty entries. Equal tables now mean a single decision can serve both rooms, even if each accepts reports that the other cannot produce. A difference identifies one width and one reachable report that require opposite answers. To share a tag across more versions, check every pair. [Ballot example](../examples/lobby/README.md#sharing-a-queue-guard-across-versions)

For a group that passes this check, `decoder` prepares a guard per room and proposal. It recognizes a report by projecting the vector onto that room's reachable cuts. The vector stays fixed exactly when the room can produce it. Approval requires a matching room whose guard accepts. A report outside the whole group is refused.

If approval must persist as counts rise, check each room’s positive decisions against every compatible continuation of the other room. When both directions pass, combining the two sets of unsafe rows gives one increasing guard. This lets the host skip recognition and just compare counts. The searches for this guard belong to preparation.

The distinction matters even when both versions send the same messages in the same order. In `RoundTrip.separation` the player sends twice, then receives twice. The moderator does the reverse. Only the positions of two local buffer releases change on each side.

| Player and moderator counts | What has happened | Can the outgoing queue be retired? |
| --- | --- | --- |
| `(2, 2)` in the first version | Both messages have been sent and consumed. | Yes |
| `(4, 2)` in the second version | Two player steps were releases. The second message is still queued. | No |

The two versions agree on every snapshot they share. A host can therefore give exact answers without a version tag. But a rule that keeps every approval as counts increase would also approve the second row. These rows come from different executions. Neither execution reverses an approval on its own.

### Collecting counts during play

A late snapshot describes one past state. Counts sampled separately can describe a state the room has never visited. The [collection model](../examples/lobby/testdata/resize/Collect.lean) uses a single legal execution for all the reads. Each role can supply an independently aged count. The host may then refresh groups in order. Each group reads its selected roles together, leaving the other counts unchanged. A silent role supplies zero as a lower bound. The order is the order of sampling at the roles.

Let $D$ be the reports this procedure can produce, and $c(u)$ the committed counts at a reachable state $u$. For the checked finite rooms, the exact test is

$ \text{some execution ending at } u \text{ reports } x \quad\Longleftrightarrow\quad x \in D \;\land\; x \le c(u). $

Consequently the ordinary width rule still works for every admitted report. The collection procedure changes which reports to compare when combining versions.

To compute the greatest report under a bound, work backward. For independent reads, each reporting role can supply any count from its initial count through its last step. For a group read, find the greatest snapshot under the bounds on just the refreshed roles. Solve for the preceding report under both that snapshot and the original bound, then replace the selected counts. If either search fails, no report fits. To end at a particular compatible state, take the componentwise minimum of the witness snapshot and the final counts. That earlier cut is reachable, retains the required readings and can extend to the chosen final state.

### Which roles need to report?

Fix the proposed capacities. For each version, take the greatest realizable report under each receiver's last unsafe row. Then hide counts. Hiding them first can erase the evidence that a row was impossible in that version.

A single increasing guard can use the remaining counts exactly when no approved report lies below a refused one on the visible roles. For each projected refusal, ask each version for its greatest full report below the visible bounds, leaving the hidden roles unrestricted. If that report is approved, the pair rules out every increasing guard. Otherwise every smaller candidate is refused as well.

The host can also choose the reporting roles before it knows the requested widths. For a lane with $k$ slots, check the same choice for widths $0$ through $k+1$ while keeping the other lanes fixed. All larger widths have the same effect on blocked sends. A joint request passes exactly when each of its lane changes passes in isolation. Conjunction preserves monotonicity, so these individual checks cover every future width vector for this installation.

The compiler excludes the resulting downward closed sets with threshold tests on the visible roles. It preserves the answer and the order of comparisons of the direct short-circuit test. The [ballot](../examples/lobby/README.md#can-the-host-skip-the-player-report) uses this to omit a read entirely. With a single remaining sender, two counts can share a message exactly when every proposed width gets the same answer. This leaves three possible messages in the ballot, even though the moderator has five possible counts.

The cost statement covers the lowered threshold guard. The host supplies truthful counts from one installation, enforces any remaining sampling order and retains custody of live resources until settlement.

## The report contract

Fix a set $W$ of possible histories at an exclusive hold. At history $w$, site $i$ sees $x_i(w)$ and the installer knows $c(w)$. The latter can include a request that the publishers never learn. A set $A(w)$ specifies which decisions the installer may return. To require an exact answer, use a singleton. Allowing an installer to refuse every change would define a different problem.

Each site sends a deterministic function of its own observation once. Write $R_i(a,b)$ when two inputs yield the same message. The relations are equivalences. The installer can implement the contract exactly when

$$
\forall w\in W,\ \exists d,\ \forall v\in W,\quad
  c(v)=c(w)\ \land\ \bigl(\forall i,\ R_i(x_i(v),x_i(w))\bigr)
  \ \Longrightarrow\ d\in A(v).
$$

One decision must work for the entire set of indistinguishable histories. For example, suppose a site can be placed on any of three workers, except the one excluded by the history. Every pair of histories admits a placement. The three together have none in common.

We compare reports by **local information**. A finer report distinguishes every pair that a coarser report distinguishes, possibly more. A least report is sufficient and can be recovered site by site from every sufficient report. Its labels are unique up to renaming on the image. An already retained report $K$ restricts the search to refinements of $K$. For a fresh design, let $K$ identify all inputs at each site.

The comparison covers the declared local alphabets. Remove unusable symbols first if only reachable symbols should count. Sites can share the same carrier with site-specific interpretations. There is no feedback, interaction between publishers or probabilistic error. [Reports and decoders](../Proof/ReportKernel.lean)

## A test for one contract

At one site, try identifying exactly two local inputs $a,b$, leaving all other distinctions visible everywhere. Keep the pair if $K$ allows the merge and the resulting reports satisfy the formula above. Call the resulting family of relations $M$.

**A least report exists exactly when each $M_i$ is an equivalence and $M$ itself works.** Every pair merged by a sufficient protocol passes its individual test, since disclosing more cannot invalidate a decision. Conversely every passing pair is merged by some sufficient protocol, namely its test protocol. A least report must merge all of them together. If the tests pass jointly, sending the resulting classes achieves this bound. The [finite procedure](../Proof/ReportSearch.lean) checks both conditions without enumerating all partitions.

The conditions are independent. If two publishers see the same hidden bit, either can omit its bit when the other sends it. Omitting both fails. In another example the installer knows whether a value is 2 and wants to know whether it is 0. A supplemental message for 2 can share the symbol of either 0 or 1. Merging both pairs would confuse 0 and 1. Retaining the known bit in the comparison resolves this ambiguity.

Two requests on the same observations and public context compose by intersection of their least relations when both exist. The resulting report can answer either request or both. If only the old labels survive, the installer must instead check the old relations directly. An infeasible distinction cannot be recovered by recompiling a decoder.

## One test per observable tuple

Suppose the sites are finite in number and histories are identified by their public context and local observations together. Consider every deterministic function of these tuples, with any result type. A separate least report may be chosen for each function.

It suffices to test the yes/no questions **“Is the current tuple $w$?”** for each allowed $w$. They all have least reports if and only if the following two conditions hold.

1. **Complete a line.** Fix the public context and all sites but one. Within a class of the retained report, if two different values of this site are possible, every value of that class must be possible.
2. **Move toward a destination.** For any two different tuples with the same public context and retained reports, at least one differing site can take its final value in the first tuple while the other sites stay fixed. The resulting tuple must be allowed.

For necessity, recognizing $w$ can force a distinction at one site only through a change at that site alone, starting at $w$. A missing third value on a varying line could be merged with either present value but never both. A destination with no first move could be confused with $w$ by merging each differing pair independently.

For sufficiency, equate two values within an old class if the requested answer agrees on every allowed comparison changing only those values. The first condition makes this relation transitive. An intermediate value is available on any line witnessing a proposed disagreement. The second condition lets us move between indistinguishable tuples one differing site at a time. Each move preserves the answer. The number of differences decreases, so this proves agreement across the whole class. [Characterization and finite check](../Proof/ReportSpace.lean) · [Connections to prior work](../refs/reports.md)

For the lobby, the two installation answers can be yes/yes, yes/no or no/yes. Imagine storing each answer at a separate site. Every function of this three-point set has a least report. Restrict to rooms where both regions have a ready table and the yes/yes corner disappears. Either remaining bit determines the other. A least report for telling the two rooms apart no longer exists. Restricting the possible inputs can make the least design disappear even as the decision gets easier.

## Generating code and changing partners

For two independent regions let $f(c,a,b)$ be the answer for request $c$ and local inputs $a,b$. Group left inputs by equality of the entire response $f(-,a,-)$ and right inputs by $f(-,-,b)$. Number the distinct rows, then compute an answer for every request and pair of labels using one representative from each class. Replacing the representatives one at a time proves correctness. A differing entry witnesses why a pair of rows cannot share a label.

[The compiler](../Proof/ReportTable.lean) emits two arrays of labels and a decision array. Its execution theorem gives one indexed read at each site and a lookup indexed by request and the two labels. The direct table implementation uses exactly these accesses. All endpoint comparisons and representative searches occur before execution. The model charges no work for proofs. It does not bound compilation space, machine latency, table packing or transport overhead.

Can a central record $h(a,b)$ be split into the two regional labels after discarding the votes? This is possible exactly when

$$
 h(a,b)=h(x,y)\quad\Longrightarrow\quad
 \forall c,z,\ f(c,a,z)=f(c,x,z)\ \land\ f(c,z,b)=f(c,z,y).
$$

The new partner $z$ matters. Suppose neither table on the right is ready. Both changes preserve the original result whether zero or two tables on the left are ready. After pairing the left region with a unanimous right region, postponement distinguishes those histories. Storing the two verdicts gives only three possible records. Supporting every new partner requires **nine** cases, attained by the pair of three-valued reports. This is a bound on retained information, independent of the numbering or storage format.

## Installing the decision

The [executable proof](../examples/lobby/testdata/views/reports.lean) builds $f$ by comparing the original referee and candidate on all future port experiments under the queued votes. It verifies the image files, derives the arrays and checks the simpler game rule independently. Two facts make the information bound apply to the game itself.

1. Every combination of table votes occurs in a legal room. Start with empty queues and one slot per route. For each desired vote, give both players the corresponding ready or away program. These are witnesses inside the full family of allowed rosters.
2. A refusal has a witness in the room. The referee can consume the four committed heads without taking another step at any peer. Its next send would carry a different value under the rejected revision. No choice of queue sizes can hide this change while preserving every prefix.

Consequently the reports are least even for an installer required to decide only whether these reachable rooms preserve their observations. For arbitrary peers and queue tails at the same held entry, replacement and resizing are safe exactly when the lookup passes and the original capacity conditions hold. Every reachable occupancy must fit, and a route that can block a sender cannot grow. [Placement theorem](../Proof/RolePlacement.lean)

Run `sh examples/lobby/views.sh` with the session toolchain. This is a standalone Lean compilation example. The CLI links a concrete room for its wiring. The harness fixes the two regions, their input alphabets, the possible revisions and the hold. It supplies authentic local votes from the same round and exclusive custody of the referee port. No summary transfers a live endpoint or permits replay of an old vote in a different round. The test uses in-process sessions. Moving physical I/O, tolerating owner loss and guaranteeing delivery remain host obligations.

If the host can regroup tables for a future round, the allowed exchanges determine [what its earlier reports must retain](exchanges.md).
