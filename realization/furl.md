# Which queue can I read?

[Realization laws](INDEX.md) · [Audit](../examples/furl-check.lean) · [Protocol changes](mast.md)

A receiver needs one result now. Several sends may already have happened. It must be able to choose a readable queue **before** looking at its first word. This order of observation makes buffer choice and word coding separate obligations.

## Local language

A contract gives a family of histories `h` with ordered occurrences `i`. At an occurrence the sender sees `S(h,i)`, the receiver sees `R(h,i)` before reading, and the application asks for `O(h,i)`. These are arbitrary types. Hidden placements and policies can be separate histories with equal observations.

The sender chooses a queue and a word from S. The receiver chooses a set of queues from R. Any nonempty member can supply its front word. One read commits the result determined by R, the queue and the word. There is no inspection of an unchosen packet, stash, timeout branch or priority rule. Recursion advances the receiver observation. The stream is infinite, and every finite prefix has a semantics.

[Flow](../examples/FurlFlow.lean) records two causal facts about each earlier i and later j.

* I(i,j) means issuing j requires issuing i.
* D(i,j) means issuing j requires consuming i.

D implies I. Both propagate through later issues, and consuming a prefix entails every preceding consumption. A cut consists of the sent set and the next unconsumed index. [Event semantics](../examples/FurlEvent.lean) identifies the legal finite cuts with the reachable ones. [Network projection](../examples/FurlCause.lean) obtains I and D from closure under dependencies, including hidden work. This requires serial takes, each following its own send, and no earlier take forcing a future send. The last condition allows a drained residual. A counterexample lifts back to a global closed cut. Finite causal cones with a decreasing dependency rank give actual schedules.

## Synthesize the wait and the decoder

Write p and x for candidate sender functions applied to S. The least wait set at r contains every p(h,i) with R(h,i) = r. Apply two tests.

1. For each i < j in h, if p(h,j) is in that set at R(h,i), require D(i,j) or both I(i,j) and p(h,i) = p(h,j).
2. Whenever two occurrences agree on R, p and x, they must agree on O.

[The compiler characterization](../examples/FurlCompiler.lean) makes these tests necessary and sufficient for those sender functions. The first test compares **across histories**. A watch required in one deployment also admits a word in another with the same receiver observation. The second test makes the decoder a function on reachable inputs. Its general existence proof uses choice. The block compiler below is explicit.

Why must the first test hold? Start just before i with empty queues. If D fails, issue the causal predecessors of j and j itself, taking nothing. If i was optional, omit it. A watched wrong queue now has a head, possibly an even earlier word on that queue. If i is required on the same queue, its word protects the later one. [FurlObstruction](../examples/FurlObstruction.lean) constructs the bad physical prefix. The argument allows enough queue space for the witness.

## One ordered writer and a turn

Take a results per occurrence, numbered from zero. Exactly the first r are ordinary, with 0 < r < a. Other results are turns. All streams are allowed. A turn requires consumption of all earlier results. A later ordinary issue requires earlier ordinary issues, and can pass the last outstanding turn. Formally D(i,j) holds when a turn occurs in (i,j]. I(i,j) holds when D does or i is ordinary. Decisions and words are learned together.

For k + 1 queues and d wire values, [FurlCompiler.exact](../examples/FurlCompiler.lean) proves

    a causal implementation exists   iff   r ≤ d   and   a ≤ k · d.

The sender can use the entire result prefix through the current index. The receiver can use the entire strict prefix. Either can distinguish the position. No memory bound is imposed.

* **One queue is unavailable.** A turn at zero followed by an ordinary issue admits overtaking. The second queue must be outside the initial wait set. All a initial results must fit into the remaining queue and word pairs.
* **The ordinary alphabet must fit one word.** Restrict to ordinary histories. If at some prefix two different queues are possible, extend along one. The other was watched and cannot ever be used later on that branch. Its use would expose a wrong queue at this very prefix. Repeating this argument strictly shrinks a finite cover of future queues. Eventually one prefix must put all its r ordinary alternatives on one queue. [FurlBound.fixed](../examples/FurlBound.lean) gives this argument without assuming a finite controller.
* **Construction.** Divide the result by d. The remainder is the wire word. Quotient zero uses the active one of two queues, and positive quotients use shared queues. Listen to every queue except the inactive one. Toggle after each turn. Ordinary results all have quotient zero. Until the next turn forces consumption, a later ordinary result either follows an earlier ordinary word in its FIFO or hides from a receiver awaiting a turn. [FurlPack](../examples/FurlPack.lean) proves safety and decoding.

## When is the controller forced?

Suppose both decisions can accompany every payload and the entire receiver control is one bit, initially false, updated from the decoded pair. Consider a turn followed by any nonempty run of ordinary results. Every ordinary queue in that run must be invisible in the state at the turn. Thus every such read uses the opposite state. Starting with one or two turns reaches both cases. [FurlNormal](../examples/FurlNormal.lean) forces a toggle on turns and identity on ordinary results, even with arbitrary emission strategies.

If the payload is sent unchanged, the decoder also uses just that bit and the chosen queue and word. At most three queues leave exactly one private ordinary queue for each state and one shared turn queue. For each fixed word the ordinary cases need the two private queues, and the turn must remain distinguishable in both states. [FurlOnly.rigid](../examples/FurlOnly.lean) recovers both the watch sets and every emitted queue up to one global renaming. The raw-word hypothesis applies to this uniqueness result. The alphabet bound allows recoding.

## Execution, change and cost

[Queues](../examples/FurlQueue.lean) contain only words. Increasing indices occur in a proof of representation. [FurlRun.exact](../examples/FurlRun.lean) preserves and reflects the entire labelled schedule for unbounded FIFOs. For a finite target, a missing next send always has an empty destination, and a sent next item always enables a read. With positive capacities, every maximal prefix inside a horizon n ends drained, having performed exactly n writes and n reads in total, and no prefix has more than 2n actions. [Cost](../examples/FurlCost.lean) counts successful actions, excluding polls, control messages, storage, retries and host work. [Infinite progress](../examples/FurlFair.lean) requires weak fairness for logical issues and reads and monotone cuts.

[Live rebinding](../examples/FurlLive.lean) retains a cut and the physical FIFOs. Reuse is exact for the representation when the cut is legal for the new dependencies and the two interpretations give equal ordered lists of words per queue. Positions can change meaning. A safe new projection then admits exactly its prescribed continuation schedules. To use this rule for application replacement, separately relate the observed prefix and the new source continuation. The theorem concerns residual queues. The following linking rule covers finite network schedules. Failures, recovery and reclamation remain outside the model.

## Linking bounded queues

Let one event in the host program participate in several streams. Each stream has a boundary in the same event graph, a protected routing and a positive capacity per FIFO. Distinct sends of a stream have distinct event names. Build the following additional edges for every issue j on a queue of capacity b.

* For i < j, if at least b occurrences in [i,j) use this queue, add an edge from receipt i to issue j.

The latest such i suffices by serial receipt order. No particular interleaving is fixed. At a source-ready issue, every earlier send on that same queue has happened and no later one can have happened. If a credit is missing, all b witnesses are pending. Conversely, a full queue supplies b distinct positions. The least such position witnesses a missing credit. [FurlSpace.physical](../examples/FurlSpace.lean) relates the pending test to the actual FIFO length. [FurlProduct.compile](../examples/FurlProduct.lean) preserves and reflects schedules in the augmented graph.

For closed initial and target cuts with a finite difference, completion is possible precisely when each nonempty subset of unfinished target events contains one whose predecessors are outside that subset. A failing subset blocks itself. In a successful run consider the first event in any proposed subset. Conversely, remove an enabled event and repeat. This criterion gives a stronger conclusion than existence. Every permitted prefix inside the target can finish, with the same total action count.

[FurlLift.joint](../examples/FurlLift.lean) produces **one** completing schedule for an arbitrary family of streams, after an arbitrary legal prefix. Erasing unrelated events from that same list realizes each stream's FIFO trace and its final representation. The hypotheses identify occurrences with host events, supply represented initial queues and compatible endpoint cuts, and require the graph test. The common schedule theorem is conditional on this model of the host. It does not infer missing host dependencies from executable code or solve an unbounded changing network.
