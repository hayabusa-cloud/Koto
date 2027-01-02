# What can a peer or an I/O owner observe?

A player sends a vote and receives the same bit in reply. Two versions of the endpoint agree on every vote. They differ in how they release the two buffers used during the exchange.

| After a `false` vote | [Branching version](../examples/joins/vote.koto) | [Fixed order](../examples/joins/echo.koto) |
| --- | --- | --- |
| Reply to the player | `false` | `false` |
| Release order | `right`, then `left` | `left`, then `right` |
| First release while `left` is on loan | Can succeed | Must wait |

The player sees the same messages. The I/O owner can distinguish the two programs from a single successful release, even if the report omits the buffer name. [Replay the vote](branching.md#when-the-release-order-matters) or [derive the distinguishing test](#how-much-must-the-owner-reveal).

## Equality after closing

[FiniteTheory](../Proof/FiniteTheory.lean) studies finite endpoints after their input bindings have been supplied. A `Branch.Program` returns a value, performs an action and continues, or branches on a Boolean read. When both branches run the same code, the endpoint can discard the bit. It still owes the player a read.

```text
receive(p, p) = seq(recv Bool, p)
```

This is the only equation in `Branch.Theory.Law` beyond equivalence and congruence. Three results explain why it suffices for this language.

- `complete` identifies derivability with equality of normalized trees. `all_models` identifies it with equality in every algebra that respects the equation. The normalized trees themselves supply a separating algebra. `Law.bind` allows a continuation to depend on the returned value.
- `closed_full` compares two named endpoints after successful specialization. The left endpoint has a typing derivation and a matching environment. Initial holdings are distinct and no input holding has already been retired. Equality then agrees exactly with matching all permitted histories, including the final offer or return, residual ownership and loan ledger.
- `visible_iff` retains the reply sequence and final offer or return. The host may settle every outstanding key and supply either Boolean. Under these assumptions hiding owner events and the final inventory preserves the same equality. For unequal programs, `test` chooses a path to a differing offer or return. `test_length` bounds the number of replies by the first program’s depth. `separate` realizes that path with successful replies after any necessary drain.

A restricted environment changes what a test can establish. Consider every typed implementation that starts without holdings, reads `n` bits, closes and returns a Boolean. `Inputs.represent` gives each one a decision tree. `Inputs.covers_iff` proves that a suite of successful complete input words distinguishes all inequivalent implementations **exactly when it includes every length-`n` word**. Omit one word and the constant-false program agrees on the suite with the program that recognizes just that word. This holds for every `n`, including zero. A particular pair may need only one short test.

## From a peer exchange to two executions

[EndpointPair](../Proof/EndpointPair.lean) checks the two session types at entry and exit, before encoding a unit payload as a placeholder bit. An exit may leave a live session. For checked endpoints with dual cuts and disjoint holdings, `Branch.Pair.exchange` gives a joint exchange and one permitted execution for each initially idle owner with fresh holdings. Projecting the actual polls gives dual message sequences. A release stays in the owner’s history and contributes no message. `prefixes` preserves disjoint holdings at any two local prefixes, even when their lengths differ.

A tester can do less than a general peer. In [PeerTests](../Proof/PeerTests.lean), a tester sends constants, discards every input, and returns unit. It sees the exchanged messages and the tested endpoint’s return value. It never reads a program counter or inspects the next offer.

For two typed endpoints with the same initial state and result judgment, the following tests agree.

1. Every exchange of the first endpoint with a straight-line tester is possible with the second.
2. Every typed peer at the dual cuts has exactly the same joint exchanges and results with both endpoints.
3. After projecting away local releases, the two endpoint trees satisfy the equation theory above.

`Branch.Pair.all_peers` and `peer_projection` prove this equivalence. If the projection differs, `experiment` gives one tester and two permitted pairs of poll histories from the same initial conditions with different messages or local results. The tester can stop at the dual **live** cut. A peer required to finish a larger protocol has different obligations. See [SessionPeer](../Proof/SessionPeer.lean).

With no initial holdings, `peer_iff` recovers the original equation theory. With holdings, `private_order` generalizes the voting example. Reversing two releases before any continuation that needs no resources leaves every peer exchange unchanged. The projection describes what a peer can observe. Generated code must still perform the releases.

## How much must the owner reveal?

[OwnerTests](../Proof/OwnerTests.lean) gives the owner a different interface. A trial records a prefix of successful polls and may test the return value. Communication actions keep their data. Each release reports success with its resource name hidden. A trial can stop at any point.

One outstanding request suffices. Before a trial, the owner can lend it either no resource or one selected initial holding. The loan stays fixed throughout that trial. The choice may vary between trials. For a common typed judgment with distinct initial holdings, `Branch.OwnerTest.owner_iff` proves that inclusion of the possible trials already implies the full equation theory, and conversely. `admitted` and `replay_iff` connect the initial request and the observations to permitted execution steps.

For two checked programs, `Branch.OwnerTest.distinguish` constructs a trial before either runs. It follows the common actions to their [first difference](../Proof/FiniteTheory.lean). If both programs would release a different handle there, the trial keeps the second program’s handle on loan from the start. Otherwise it needs no borrowed handle.

`distinguish_none` proves that the search returns no trial exactly when the programs are equal under `Law`. For a common typed judgment and distinct initial holdings, `distinguish_sound` proves that the selected loan is eligible, the first program can realize the trial, and the second cannot. The trial uses at most as many successful polls as the first program’s maximum action depth.

The [checked vote](../examples/joins/ReleaseOrder.lean) takes three successful polls. Receive `false`, send `false`, then release one unnamed buffer while `left` remains on loan. The two programs have identical peer behavior, yet only the branching version can produce this prefix. With neither buffer on loan, both release orders pass exactly the same trials. `sharp` proves this lower bound without drawing any conclusion from a timeout.

## Reduction and extensions

[FiniteReduction](../Proof/FiniteReduction.lean) separates the reduction argument from endpoint tests. In the pure polymorphic core, `RecursiveFunctions.Finite.fundamental` reaches a related value or an exposed recursive application in finitely many steps. In the annotated computation language, `SourceEntry.Finite.after_closing` takes a well-formed definition table, a derivation, a typed closing substitution and a bound on charged expansions along **every reachable path**. It reaches a typed return or the first exposed signal, where interaction may be required.

Ordinary reduction decreases a structural measure between charged steps. A branch uses the larger arm. A one-shot clause pays once for the captured stack. A method or handler expansion needs a charge when its static allowance fails to pay for its body. Given an origin for every charged step, `site_bound` converts a bound of `N` per site at `m` sites to `m * N`. The origin assumption matters. `Cycle.no_exit` exhibits a well-typed definition table in which a handler’s return clause reinstalls the same handler forever without calling a recursive function.

[ContractComposition](../Proof/ContractComposition.lean) separates three interfaces.

| Interface | What the check preserves |
| --- | --- |
| Additional finitary rules | `Extension.conservative_iff` characterizes conservativity by an invariant closed under the rules and exact on embedded facts. For endpoint equations, `admissible` reduces the check to preservation of normal equality by each rule. `keep_read` rules out erasing a read. |
| Failure and progress | `Composition.control` keeps both progress reports when abstracting failures. `inconsistent_merge` shows why a merge must respect payload equivalence. `lost_progress` distinguishes two retries that leave the same cursor and control. |
| Independent owners | `Composition.factor` projects an interleaving to both replays. `independent` preserves separation. `no_mint` and `forged` exclude an invented holding. |

These results have distinct domains. The [finite kernel properties](../metatheory/properties.md#3--completeness-boundary) additionally require a source origin for recursion, the full syntax and equations, a principal scheme for each admitted derivation and a correspondence between permitted contexts and tests. A bound on named expansions alone does not produce that correspondence.

## Recurring service and polling cost

[PollingService](../Proof/PollingService.lean) treats an infinite stream of accepted reports for one service. Each cursor must be valid and each transition permitted. If a commit occurs after every cut, `Role.ServiceChange.Stream.infinite` proves that a complete reply finishes after every cut. If every suffix commits within `r + 1` polls, `recurring` bounds the wait for a finished reply by `(inputWidth + replyWidth) * (r + 1)` polls. With strictly increasing scheduler ticks and a gap of at most `g` per poll, `deadline` multiplies that bound by `g`. A stream can report continuing progress forever without a commit, as `no_response` demonstrates.

Cost is measured on the same accepted history. An additive price can select a single operation and reply, so equality for every price implies equality of the individual counts.

- `Polling.cost` compares direct branch evaluation with the installed table, including retries, payloads, control and reported progress. The table dispatches once per reply.
- [`Port.Cost.equal`](../Proof/PortCost.lean) compares a ranked port using the full data vector with its checked packed layout. The port price sees the fetched operation and the port reply. Both runs share moves and owner events.

Both accounts charge for issued identities at the cut, including settled requests. A bounded worker can rely on a growing owner history. Neither operation counts nor the [native method comparison](../examples/framed/README.md) establish equal elapsed time, total memory use or kernel cost.
