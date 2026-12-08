# When can another lane release a buffer?

A send can publish its result while the host still holds its buffer. Suppose the sender's script admits request `q`, reports its result, requests cancellation, receives an intermediate completion, then receives the terminal completion. A second lane can release the buffer after the fifth event. It can do so while the sender continues with unrelated work. A terminal completion for another generation of the same token leaves the original obligation outstanding. [Request ledger and event meanings](lifetime.md) · [Worked schedules](../examples/retirement.lean)

## Exact composition

Start each lane with an empty ledger and a fixed finite word of events. Assign every full request key, including its generation, to one lane for all its events. A resource identity represents one lifetime with one irreversible retirement, assigned to one lane. Reuse of its physical storage needs a fresh modeled identity or a separate recycling model. All lanes use the same function giving the complete set of loans for each admitted key. A candidate global schedule preserves each lane's word in order.

For a resource $r$ and a lane $b$, let $W_b$ be its word and $B_{b,r}$ the keys admitted anywhere in that word which borrow $r$. Define the required prefix length

$$
d_b(r) = \min\{k \mid 0 \le k \le |W_b|,\;
  \forall q \in B_{b,r},\; \mathrm{cqe}(q,\mathrm{false}) \in \mathrm{take}(k,W_b)\}.
$$

An empty borrower set gives zero. An absent required terminal makes the cut undefined. Let $p_b$ count the events of lane $b$ strictly before the candidate release. **The original ledger accepts the schedule exactly when it accepts every projected local word and every release satisfies $p_b \ge d_b(r)$ for each foreign lane, with all those cuts defined.** The release owner has already checked its own borrowers. [Order characterization](../Proof/Retirement.lean) · [Projection, least prefix and composition theorems](../Proof/ReleaseCuts.lean)

The proof uses both lifetime guards. At release, an admitted borrower stays live until its keyed terminal. After retirement, a new admission borrowing that resource fails. Together these guards explain why the entire local word determines the obligation, including a borrower which has yet to start. Conversely, the required terminals, local key freshness and local event order reconstruct an actual run of the existing ledger. An open request can survive the end of the word if its resource is never retired.

The closed book is essential. At the same empty foreign prefix, a lane may finish immediately or may later admit a borrower and deliver its terminal. Both continuations are individually legal. An exact gate must allow immediate release in the first and withhold it in the second. Lean proves that a decision based only on the observed foreign prefix cannot satisfy both requirements. An online producer could instead supply a trustworthy closure promise. [Unsealed-prefix impossibility](../Proof/ReleaseCuts.lean)

## Compiled checks and cost

`compileRelease` takes the local words and a roster covering their participants. On a distinct roster it emits one pair `(lane, required prefix)` per positive foreign cut. A missing terminal produces `none`. An empty table authorizes the release with zero foreign counter reads. Once local acceptance and projection have been established, `releaseReady` checks the table using just the supplied counters. [Executable compilation and correspondence](../Proof/ReleasePlan.lean)

For each passing vector of independently supplied counts, the direct comparator reads exactly the listed lanes once. A deterministic adaptive test that is correct on all componentwise smaller vectors must read each of them on that same input. Otherwise changing an unread positive coordinate to zero preserves the whole probe path but changes the required answer. This is an exact read count in the single-counter observation model. Wire messages, correlated counters, cached joint attestations, and processor instructions have different costs. [Adaptive lower bound and matching comparator](../Proof/ReleaseCost.lean)

When one lane’s progress certifies another lane’s terminal, the [causal observation model](causality.md) derives the shortest sufficient probe list at a given passing cut.

## Outstanding checks at a handoff

Given an acknowledged prefix count $a_b$ in each lane, `remainingRelease` replaces each bound by $\max(0,d_b(r)-a_b)$ and drops satisfied rows. Evaluating the remaining table on subsequent counts gives the same decision as evaluating the original on their sum. Two successive acknowledgments produce exactly the same table as one acknowledgment of their combined counts. The word, loan inventory and owner assignment stay fixed. A moving checker needs trustworthy prefix evidence, the outcome of checks already performed, and separate custody for outstanding host requests. [Residual decision and composition laws](../Proof/ReleasePlan.lean) · [Live transitions](contract.md#live-transitions)

## Schedule existence

For finite, individually accepted words, give each event occurrence a vertex and order adjacent events in each lane. For each positive foreign row `(b,k)`, add an edge from occurrence $k$ of lane $b$, counting from one, to the release. An undefined cut rules out a complete schedule. With defined cuts, the valid schedules are precisely the linear extensions of this graph by the composition theorem. Repeatedly taking a vertex with no outstanding predecessor constructs one. If a nonempty remainder has no such vertex, following predecessors in that finite remainder reveals a cycle. This graph argument is a mathematical corollary. The example compares its ready-first construction with exhaustive scheduling.

Two lanes can each admit a loan of the other's buffer, release their own buffer, then receive their own terminal. Both tables have a finite bound of three, yet none of the 20 interleavings runs. Moving one terminal before its own lane's release admits three schedules. With two lenders, the example derives bounds of three and two. Counts of four and one have the same total as three and two and still leave the second loan outstanding. [Executable fixtures](../examples/retirement.lean)

Run `lake build` and `lake env lean --run examples/retirement.lean` from the repository root. The example compares the direct ledger and compiled gates on every interleaving, checks decisions across every prefix handoff, and validates each constructed witness. Pass `--words` to export the local words, loan books and individual decisions as JSON Lines. The correspondence to physical completions depends on the operation-specific host contract. [Primary sources](../refs/release-order.md)
