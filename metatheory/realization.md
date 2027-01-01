# What information does a worker need?

Consider a server that sends a banner, waits for a reply and either plays another turn or closes the session. The [role](../examples/execution/round.koto) has a finite table of instructions. After the last byte of a banner has left the machine, an old submission can still be replayed. The current instruction can tell the server what to do next. Only the I/O owner can tell whether it has already accepted that request.

Koto checks these two decisions separately. The result follows from a more general question. Given a source program, what must each participant observe and remember to implement exactly its allowed behavior?

## A deterministic implementation

Fix the events visible to the application. A **cut** is any reachable state after a finite history of visible events, including a state reached by further silent reductions. An event is available at a cut if the program can take it after zero or more silent reductions. A history is admitted if it has a cut. Write $L$ for the admitted histories and $L_u = \{w \mid uw \in L\}$ for the continuations of $u$.

A deterministic implementation has a partial transition function on a state space $Y$. An undefined transition refuses the event. Matching histories alone could conceal a source that silently commits to one of two incompatible choices. [Koto’s simulation](../Proof/Observation.lean) requires agreement on the next available events at every related state and bounds the silent work between them.

[`realizable_iff`](../Proof/Realizability.lean) gives necessary and sufficient conditions for an implementation with silent bound $k$.

1. From every cut, every uninterrupted sequence of silent reductions has length at most $k$.
2. All cuts after the same visible history offer the same next events.
3. The states in $Y$ can name every distinct $L_u$ for $u \in L$.

For necessity, a deterministic worker reaches a single state after $u$. Every source cut after $u$ must agree with that state. For sufficiency, let the state denote $L_u$. Taking $e$ moves to $L_{ue}$. The rank at a cut is the longest silent sequence still possible there. Every silent step lowers that rank. This is an existence proof. The languages may be infinite. The finite search below works directly on transitions.

### What may an optimized worker hide?

Consider `bind (pure true) (λx. pure true)`. Before substitution the evaluator reports `computing`. Afterward it reports `returned true`. No I/O event separates the two answers. A deterministic worker that erases this step reaches just one state on that history. It cannot answer both ways, regardless of how much memory it has.

The [stepwise evaluator](../Proof/RecursiveKernel.lean) exposes each instruction. An [optimized worker](../Proof/KernelInspection.lean) exposes the source result, request, suspension or offered action at a **stable point**, where no internal instruction is enabled. It also reports an invalid stable state. The clock and the I/O owner's ledger stay readable throughout. All saves, resumes, polls and owner events remain visible. In particular, a blocked poll and a later release are separate events.

The distinction follows from a local test. Model a successful read as a question that leaves the state unchanged. In a machine where internal work is deterministic and commutes with each concurrently enabled command, any two cuts after the same history differ only by internal steps. [`uniform_iff`](../Proof/Inspection.lean) proves that the second condition above holds exactly when every successful question just before a hidden step can succeed again after finitely many internal steps from its successor. For a bounded worker, a test can wait until the stable point. If a question demands an exact answer at every instruction, that answer must stay constant across every erased step.

For Koto, an owner event can overtake internal evaluation. The two orders lead to the same node. This makes a [direct implementation](../Proof/KernelWorker.lean) possible. Normalize the initial node, execute one visible command and normalize its successor. With bound $k$, each normalization takes at most $k$ internal steps. The worker stores one ordinary node. The proof relates the source to that node by the remaining silent distance. It covers every finite prefix and every infinite stream of visible events. It assumes no service deadline.

### How much work crosses a return?

Suppose a computation takes $i$ internal steps to return a value. Substitution takes one more. The continuation can take another $j$ internal steps before the next event. The [exact rule for a bind](../Proof/KernelBindRank.lean) checks three conditions.

1. The first computation satisfies the bound $k$ from every reachable cut.
2. Each continuation, started with its actual returned value, clock and owner state, satisfies the same bound.
3. Each uninterrupted run across that return satisfies $i + 1 + j \le k$.

The third check pairs work on the same execution. It never adds the longest runs of unrelated branches. A visible event starts a new interval. These conditions suffice for the direct worker, and every deterministic implementation under this simulation requires them. [A family of pure programs](../Proof/KernelDelay.lean) needs exactly one step per bind. A well-typed recursive call can run forever without an event, so typing alone cannot supply a finite bound.

### Can a few calls establish the bound?

Suppose a host supplies a total predicate on natural numbers. A [typed branch](../examples/indices.lean) returns zero on either path. The false path returns immediately after the branch. The true path executes one extra bind. Two steps suffice for every input. One suffices exactly when the predicate is false on every allowed input.

Consider a checker that learns about this predicate only by calling it. Every finite accepting run on the constantly false predicate must query every allowed input. Otherwise a predicate true only on a missed input gives exactly the same replies, even if each query depends on the previous answers. The checker would accept a false bound. This rules out certifying the tighter bound by calls alone on an unbounded domain. Inspecting the definition or supplying a proof gives the checker more information.

A proved upper bound admits the same worker at any larger budget. A tighter budget needs additional evidence. In the [executable example](../examples/indices.lean), `HostBound.admitFinite` accepts a budget of two or more without calling the predicate. For a smaller budget it checks every entry in the supplied list until one fails. The theorem `finite_iff` requires that the list describe exactly the allowed inputs. For example, if only input 2 takes the long path, a one-step budget works on inputs 0 and 1. Adding input 2 invalidates that budget.

## Dividing the work

Give each site $i$ a state space $Y_i$ and a projection $p_i$ of each event. A projection may hide fields or hide the entire event. A hidden event leaves that site unchanged. All sites seeing an event must agree to it, and each computes its own successor from its own state and projected input.

[`distributed_iff`](../Proof/Decomposition.lean) retains the first two conditions and replaces the third with a test on local state assignments. Assign each admitted history $u$ a name $c_i(u)$ at each site.

- A site that cannot see $e$ keeps its name across $u \to ue$.
- Each allowed extension observed at $i$ requires the edge $c_i(u) \xrightarrow{p_i(e)} c_i(ue)$. Equal local states and equal local inputs must lead to equal local successors.
- For each forbidden extension of an admitted history, some observing site must lack the required edge.

These edges suffice to build the local tables. Every implementation using the same names must contain them. The minimality claim fixes the names. It leaves the choice of state spaces and assignments open.

When local storage is unrestricted, a site can remember its entire projected history. [`histories_iff`](../Proof/Decomposition.lean) then requires every forbidden extension to be distinguishable somewhere. If every observing site has seen the same local prefix and next input in some permitted run, no site can veto the event. A protocol can resolve such a conflict by communicating a distinction that the participants otherwise lack.

## Computing the tables

For finite inhabited state spaces and alphabets, [`Architecture.synthesize`](../Proof/ObserverSearch.lean) builds one candidate set of local tables at a time. For that candidate, start with every triple of source state, joint target state and rank between zero and $k$. Remove triples that fail a simulation obligation against the current set. Each pass either removes at least one triple or establishes that the relation is stable.

The stable relation is a simulation and contains every ranked simulation for those tables. Koto computes it once per candidate and tests the initial states against it in order. As soon as a pair survives at some rank, the search returns the tables and the initial state.

Two theorems describe the result. `synthesize_eq` guarantees exactly the same first solution as enumerating the entire product of tables and initial states. `synthesize_iff` rules out every implementation with the specified projections, state spaces and rank bound if the search fails. This includes implementations presented as deterministic relations. An early solution avoids generating later tables. An unsuccessful search can still require exponentially many candidates.

### One prize per round

Suppose each player’s claim is visible to some sites. A site observes that a claim happened, without learning the player’s name. All sites see the end of a round. Each event requires agreement from all its observers. No other messages pass between sites.

| Rule | Necessary and sufficient observations |
|---|---|
| At most one claim per round | Every two claims share an observer, including two attempts by the same player. |
| Exactly one claim before a round may end | Some site observes every possible claim. |

With overlapping observations, a site that saw the first claim can veto a second one. If no site sees every claim, each site could have missed a winner. Each must then agree to end what looks locally like an empty round. Together they would allow a round to end with no winner.

The [local compiler](../Proof/RoundObservation.lean) tests these conditions. A single bit of state per site suffices on success. On failure even unbounded local memory cannot implement the rule under these observations. The theorem concerns permission to end a round. A player can still choose never to claim.

### When one message suffices

Suppose three sites each watch a different pair of players. Every two claims share a watcher, so a second claim can always be refused. No site can decide on its own whether anyone won. At close, let one site tell a second site whether it saw a claim. The second site can now decide by combining the two bits.

For a mandatory winner, [`coordinate`](../Proof/RoundCoordination.lean) first looks for a site that can decide alone. Failing that, it searches for a sender and a judge among the existing sites. The compiler succeeds exactly when both conditions hold.

1. Each pair of claims shares a watcher. Closing the round is too late to prevent a second winner.
2. At most two sites together watch every player. Otherwise the judge can miss a win that the sender also missed.

This bound allows arbitrary local memory and arbitrary message alphabets. Without a universal watcher, `two_values` proves that a fixed acknowledgement cannot suffice. At every reset the sender must distinguish an empty round from a win the judge cannot see. One Boolean does that without naming a player.

The [executable example](../examples/execution/Observers.lean) runs two rounds. A claim sends no extra message. Each close attempt on a selected edge sends one bit, even on refusal. A refused attempt leaves all sites unchanged. A successful close resets them together. The Lean model assumes a shared close attempt, truthful delivery of its bit and joint commitment. It does not model delayed or duplicated packets. The placement and the bit refer to this fixed route and decision point.

## A recurring role

[One kernel program](../Proof/RoleProgram.lean) contains all checked entries, both continuations of every receive and the exit path. At the end of a turn a guarded call can start the same nonempty session word with the same resources. Reentry must expose the first action of that word. The program is fixed before any reply arrives.

For a checked role with a matching slot schema, [`exact_iff`](../Proof/RoleKernel.lean) equates a kernel execution with successful table dispatch and owner replay ending in the same host state. The table performs one dispatch per poll. Acceptance and refusal agree even if a completion arrives between reductions. A checked change of worker is visible and retains the owner. [`infinite`](../Proof/RoleKernel.lean) covers infinite streams of these observations, including repeated changes.

The [first turn](../Proof/RoleBudget.lean) determines the least bound on consecutive internal reductions. Startup costs one. A committed send, close or release takes one substitution. A committed receive also tests the bit. If a successor immediately calls a state, add one for that call. Take the maximum over both replies and every position in the first turn. If a branch recurs, every subsequent turn follows the same nonempty sequence of directions. Its peak cannot exceed the first turn’s peak. If no branch recurs, only the first turn runs.

[`budget_lower`](../Proof/RoleMinimum.lean) witnesses the bound by committed paths, so extra storage cannot lower it. For a matching slot schema and any loan map, `budget_iff` and `live_budget_iff` attain it at a fixed layout and across checked cursor changes. [`worker_budget_iff`](../Proof/RoleWorker.lean) obtains the same threshold on executable kernel nodes with results visible at stable points and clock and owner readable throughout. Each claim concerns the role offered all its permitted inputs.

At a fixed layout, [`distributed`](../Proof/RoleSeparation.lean) constructs two sites. Control sees the proposed operation, commitment and reply bit. The owner sees physical events and committed releases. A release can succeed only when both permit it. A failed attempt leaves the obligation in place.

[Stateful synchronization](../Proof/Synchronization.lean) combines two simulations. A router can take either side’s event, synchronize both or take its own visible step. It cannot inspect the participants’ silent work. The sum of the bounds suffices. For corresponding goals, the ability to reach a goal from every observed prefix transfers in both directions. Eventual delivery still depends on the environment and scheduler.

The [exact composition law](../examples/execution/Broadcast.lean) uses a local profile $P_S(h,i)$. It holds when some execution with visible history $h$ can take another $i$ internal steps. For a router starting in $c$, write $c \vdash h \mapsto (a,b)$ when it can project $h$ to the two local histories, allowing either side to stay idle.

$$
P_{S \parallel T}(h,n) \iff
\exists a,b,i,j.\quad c \vdash h \mapsto (a,b)
\land P_S(a,i) \land P_T(b,j) \land n=i+j.
$$

Projection splits a joint execution. In the reverse direction, interleave the local work before each routed event and append both pending sequences. A router-only event need not drain either sequence. Given ranked implementations and deterministic joint dispatch, the same implementation and starting state admit a bound $k$ exactly when every such sum is at most $k$. Two independent maxima may require incompatible decisions.

The converse characterizes what a local summary must retain. Take two ranked endpoints with deterministic workers over the same visible alphabet. By [`same_budgets_iff`](../examples/execution/Broadcast.lean), their profiles agree exactly when every ranked partner and every router with deterministic dispatch on both sides admit the same budgets. To distinguish one entry $P(h,i)$, choose a common upper bound $L$. A router offers only the events of $h$, then signals a partner that needs $L+1$ internal steps. A ceiling of $L+i$ fails exactly when the endpoint admits $h$ with at least $i$ steps pending. At $i=0$ the same test distinguishes refusal from success. This is equivalence for budget checks under the chosen visible labels.

[`Residual.lookup`](../examples/execution/Residual.lean) computes one profile entry for the executable kernel given a proved bound. Try the next event first. If it is unavailable, take one internal step and try again. When both can occur, the [commuting square](../Proof/KernelInspection.lean) allows the visible event to go first. Every cut for the supplied history is reachable by taking internal steps from the one node the scan returns. Counting those steps yields the maximum remaining work. A rejected history returns `none`. The [replay example](../examples/execution/README.md#how-much-work-can-a-turn-hide) uses this analysis in Lean. It adds no instructions to the generated worker. For the normalized command evaluators, `same_lookup_iff` equates contextual budget equivalence with equality of `lookup` on **all** histories. Any single disagreement gives a distinguishing context. Checking a sample of histories cannot establish that universal equality.

## The cost of exact freshness

Suppose $n$ distinct identities are each eligible to borrow from the initial inventory. Issue and settle any subset, one request at a time, without polling the endpoint. Every resulting owner has zero live loans. Asking to admit identity $q$ again distinguishes any two subsets that differ at $q$.

[The owner memory theorems](../Proof/RoleMemory.lean) separate three requirements.

- `issued_iff` and `admission_iff` identify the issued set at every cut, including worker changes. When the resources are available, a request is admissible exactly when its identity is absent.
- `identity_visible` rules out any projection that makes two eligible admission identities indistinguishable at every site.
- `owner_bound` requires at least $2^n$ distinguishable owner states under the two-site projection. Giving control more storage cannot reduce this bound. With infinitely many eligible identities, `no_finite_worker` excludes even a single finite worker implementing the whole contract.

The finite bound counts states, equivalent to at least $n$ bits for those subsets. It does not require a particular data structure. It assumes the environment can propose any eligible identity again. A contract that only accepts a prescribed sequence of fresh keys has different continuations.

The [live Go owner](../custody/admission.go) checks the complete pair before calling the provider. Settlement removes a loan and preserves the issued set. The [native example](../examples/framed/README.md#two-rounds-share-one-frame-slot) exercises the distinction with a single reusable slot. These checks consume owner storage. The dispatch count concerns the compiled control table alone.
