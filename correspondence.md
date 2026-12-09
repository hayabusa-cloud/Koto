# Checked Fragment and Correspondence

The finite models below state what Koto proves about source terms, endpoints and host operations. Each model identifies its assumptions and corresponding Lean declarations. To check them, build `Proof.Audit` with the pinned Lean toolchain. [Proof validation](rules/workflow/proofs.md)

## Recursive functions and type erasure

The recursive-function fragment includes Unit, unrestricted variables, pure arrows, impredicative type abstraction and application, and recursive functions. A type abstraction encloses a value. The operational terms erase parameter annotations and the choice of type argument. The typing derivation retains those types, checks each instantiation and scopes type and term variables separately. Each recursive name has its function's own type. [Recursive functions](Proof/RecursiveFunctions.lean)

Every typing rule in this fragment preserves related value substitutions.
The relation measures how many ordinary and recursive calls a returning
source run takes. At a type variable the client may supply any
downward-closed relation on values. At a function type the client may
apply the functions to related values. This covers recursive calls and
instantiation at a polymorphic type. [Fundamental theorem](Proof/PureRelation.lean)

For closed values of type `∀α. α → α`, one application to Unit characterizes
replacement in every typed pure client that returns Unit. For a provider
of type `Unit → ∀α. α → α`, a client can also observe the cost of obtaining
the callback. A replacement preserves every finite return at equal or
lower cost exactly when it matches both acquisition and subsequent use.
For certified terminating utilities these observations give two natural
numbers, setup and per-call cost. Equality of both characterizes exact
cost preservation after type erasure. [Value test](Proof/CallbackClients.lean) ·
[Provider test](Proof/CallbackFactory.lean) · [Certificate and example](examples/pure.md#reusing-a-callback)

Every step in this fragment preserves the type. Closed programs are values or can step. Steps are deterministic. A recursive function can take its own step forever. Koto substitutes the recursive closure and argument simultaneously on application. Unconditional fixed-point unfolding can place a computation where a type abstraction requires a value, even in a closed term of type Bool. [Counterexample](Proof/RecursiveSubstitution.lean) · [Source reduction](reduction.md#iii1--β-reduction-and-structural-substitution)

Erasure removes the type abstraction and application nodes themselves. `cost_exact` characterizes both directions of finite execution at exactly the same number of ordinary and recursive calls. `returns_exact` also recovers the corresponding source value. A zero-cost type step strictly decreases source syntax size, ruling out an infinite sequence of invisible steps before a target call. Machine allocation, latency, effects, linear arguments and source-to-host compilation require separate correspondence. [Erasure proofs](Proof/RecursionErasure.lean)

### Physical issuer and permission delivery

For each supported Go submission entry, the checker reconstructs the branches that reach the protected slice. Lean proves the unique minimal issued-permission routes and characterizes exactly which same-call contexts can distinguish two delivered-permission predicates. Source and portable-IR trace replay check the physical issuer's actual delivery history, installation, refusal and admission against the ordinary lifetime ledger. The host binds the selected source file, the immutable entry and key, genuine delivery, the native operation and its retained backing. [Go fragment and assumptions](realization/admission.md#deriving-routes-from-a-go-issuer) · [Issuer execution](Proof/IssuerExecution.lean)

For a host that attaches persistent exclusions to every possible physical user, Koto derives a minimum set of observations from the selected Go issuers and the declared layout. Its finite interface composes across independently authored entries. Once the releaser holds the chosen exclusions, the lifetime step remains safe through process deaths and delayed transfers. Completeness of the deployed entry inventory and correspondence between retained references and physical loans are host premises. [Derivation and boundaries](realization/admission.md#reuse-after-the-issuer-exits) · [Runnable example](examples/execution/README.md#choosing-exclusions)

### Owned arguments and pure utility specialization

For an admitted utility that finishes symbolic evaluation, the native
target emits its remaining callbacks in source order. Decoding the
positional instructions gives the derived role word, including every
repeated call. Binding each distinct role once is sufficient for every
host interpretation. A Boolean host can distinguish the removal of
any required binding. A host that returns its call history separates
any two different words. For WebAssembly, an independent decoder reads the
import table, export and instructions from the emitted bytes. It recovers
the derived role word using the source binding order. Inserting a
well-formed custom section at a section boundary preserves the reader's
result for the remaining sections. Before the function section, an
omitted import section and an explicit zero import count give the same
decoder result, even if the remaining bytes are malformed. Two successful
projections have identical bytes exactly when their import counts and
ordered slots agree. Renaming roles preserves the bytes exactly when it
keeps distinct invoked roles distinct. The host supplies the corresponding
callbacks. Native engines and text backends retain their implementation
premises. [Layout and minimality](Proof/UtilityTarget.lean) ·
[Byte decoding and renaming](Proof/UtilityBytes.lean) ·
[Native calling convention](examples/pure.md#native-calls)

For an existing unary WebAssembly module, each invoked import has to
name one callback throughout the call sequence. Koto infers the least
binding table whose entries satisfy the checked source word. Every
valid assignment agrees with that table on its filled entries, and
every such extension is valid at the same arity. The observation is
the ordered sequence of named calls. If two distinct
callback names are available and one module must serve every word of
length `k`, its `k` calls must use distinct imports. A module calling
`k` distinct imports attains the bound. [Principal binding and import bound](Proof/UtilityBinding.lean)

The mixed checker admits one fixed elaboration across unrestricted, affine and linear type instantiations. A pure function must use an owned argument exactly once outside reusable closures. An open body may retain other owners. When two supplied names refer to the same owner, their combined demand in that body decides admissibility. Every reduction preserves the type and the precise usage of each free owner. Erasing type abstractions also preserves those usages. Abstract owned inputs are value variables in this fragment. Explicit resource operations and effectful bind have their own semantics. [Checker](Proof/PolymorphicUsage.lean) · [Direct substitution](Proof/UsageCut.lean) · [Preservation](Proof/UsagePreservation.lean)

Suppose each free input has an opaque type. Substituting arbitrary values preserves and reflects finite execution with the same call count. If a run returns at an opaque type, the result selects one source input. Every owned position already has the usage of that selector before evaluation. A term demanding two distinct owners cannot return such a value, even when the concrete inputs coincide. A checked example realizes this case with recursion. [Input theorem](Proof/SymbolicReduction.lean) · [Examples](Proof/UsageExamples.lean)

For a closed utility of type `∀α. α → α`, a finite run on one fresh variable certifies the result and call count for every supplied value. The source evaluator finds a certificate at some finite allowance exactly when an application of that admitted utility returns. The target expression reads the existing input in zero calls. This specialization preserves the returned value and records the exact improvement in the abstract call metric. Its use requires an observer that permits eliminating the calls. [Source and target theorem](Proof/ParametricIdentity.lean) · [Executable certificate](Proof/PureCode.lean) · [CLI and format](examples/pure.md)

An open pure body may import any finite number of reusable roles of type `α → α` around one owned opaque input. Its next external request is mechanically determined by strict evaluation. The caller resumes with the actual answer at each step. A finite prefix records the work already performed and each role whose answer has been assumed. A request at the end of the prefix can be reached even if it never answers. A complete trace lowers to nested ordinary applications with the same finite returns and exactly the local call count removed, including on the erased target for closed typed installations. Role renaming and aliasing commute with derivation. [Discovery](Proof/RoleDiscovery.lean) · [Issued requests and target theorem](Proof/RoleLowering.lean) · [Source, output and replay](examples/pure.md#callable-roles)

At a cut in a complete symbolic trace, the old callbacks consume the prefix and hand its actual result to the new callbacks. Agreement on values and costs of finite calls to the roles in the remaining suffix suffices to preserve every finite return and its total cost. The cut can follow any number of local steps or answered requests. Prefix observation also distinguishes a program that calls once and loops silently from one that calls again after every local recursive step. [Host replacement](Proof/RoleReplacement.lean) · [Recursive witnesses](Proof/RoleExamples.lean)


## Live endpoint layout replacement

At a fixed graph address, any two represented finite source continuations are equal. Across two graphs, the pending programs can differ. `eligible_iff` characterizes a relocation by a single committed word reaching both addresses and agreement on the next offer or return after every future reply word. For every actual old prefix reaching that address, `original_source` recovers an execution of the original surface source through the revised suffix, with the same replies and resource/session state. The driver retains the host and outstanding requests. In the finite model with unrestricted Boolean replies and independently deliverable terminal reports, `physical_iff` characterizes agreement on all physical prefixes from a typed state with distinct owners and no retired owned input. The executable certificate reads both images on replay. [Endpoint behavior](Proof/EndpointBehavior.lean) · [Table and domain proof](Proof/BehavioralRelocation.lean) · [Usage](realization/endpoint-ir.md#resume-in-another-layout)

Two represented sites agree on all future replies exactly when their current offers or returns agree and each common successor agrees. The table builder checks this condition and records the first eligible destinations below the pair. Reusing these answers yields the same rows as searching every common history in reply order, including when a shared continuation splits across addresses. [Local agreement criterion](Proof/BehavioralRelocation.lean) · [Ordered table theorem](Proof/RelocationSearch.lean)

A deterministic, serialized operation on recoverable state can be checked against a reference that remembers every first answer. Two- and three-delivery checks characterize arbitrary finite retries for all admitted starting states. The criterion composes across operation families and supplies the original Boolean to a relocated surface receive. Atomic physical publication, stable keys and recovery of the stored representation are host obligations. [Criterion and scope](realization/contract.md#retrying-from-durable-state)

When a successor gets a different host view, every pair of reachable rows with the same available inputs must owe the same answer. For an exhaustive finite table the checkpoint checker either returns two conflicting rows or supplies a decoder. At a committed Boolean receive, the decoded answer connects the old prefix and any valid new suffix to one original source execution. Physical request ownership remains a host premise. [Checkpoint proof](Proof/Checkpoint.lean) · [Host transition contract](realization/contract.md#live-transitions)

## Lexical resource bindings

The binding model distinguishes source names from resource identities. It covers Unit, owned handles, pairs, nested pattern binding and explicit release. For every successful evaluation, each token's input multiplicity equals its multiplicities in the result, residual and release history combined. Checking scope at a binding's exit ensures that every residual name belongs to the input row. Token conservation alone can leave the caller with an inaccessible name. Returning the handle explicitly preserves its identity and the caller's independent frame. [Binding proofs](Proof/LexicalOwnership.lean) · [Lexical ownership](refs/ownership.md)

The executable checker infers the residual from just the input names and kinds. Every admission executes for every matching assignment of physical handles, with exactly the inferred residual shape. Conversely, every lexical execution passes the checker. For admitted inputs, removing every scope-exit check preserves and reflects the exact result, residual and release history. This establishes erasure for this binding fragment. Allocation, suspension and handler execution have separate judgments. [Checker and erasure](Proof/LexicalOwnership.lean)

For a bind returning a Boolean, capture-avoiding substitution preserves the result type and exact input and residual resource rows through nested binds and branches. With one owned handle `fd`, the well-typed body `pure fd` opens to `pure fd`. Using it as the body of an ordinary unrestricted function would make the intermediate application untypable under every input row. The theorem covers Boolean parameters and Unit, Boolean or handle results. [Bind substitution](Proof/BindCut.lean) · [Source step](reduction.md#iii2--monad-laws)

For finite endpoints returning Unit or a Boolean, opening a body at each return preserves typing exactly when the bodies selected by reachable leaves type-check at the promised residual state. A completed execution splits into the exact host events before and after that return, including waits and terminal reports. The represented control graph reaches the selected body in exactly the prefix's polls. [Endpoint cuts](Proof/HandlerCut.lean)

The same module proves a converse for live changes. Fix a prefix, its starting state and the host loan contract. Two bodies give the same observations after every finite event history exactly when they agree at each physically reachable return of that prefix, with the actual value, session, owners and loan ledger at that point. Observations include the next offered action or returned value and the current resource, session and loan states. The model assumes a common custodian and event alphabet. [Replacement criterion](Proof/HandlerCut.lean)

A neutral operation with a Boolean reply can save code that must close a session. For the checked finite clause form, admission requires a legal disposition at each reachable decision as well as a well-typed endpoint after substitution. Resuming the saved close and discarding it before independently issuing the identical close yield the same endpoint tree. Only the first clause satisfies the source obligation. This result covers one operation, empty captured owner rows and one finite session. General handler capture, recursive sessions and physical cross-host migration remain open. [Capture and clause proof](Proof/HandlerCut.lean)

A well-founded tree may ask the same operation again after resuming. Dispatch at the first matching operation uniquely determines the emitted tree and the conditions for using each saved continuation. A deep handler answers subsequent matching questions in the resumed code. A shallow handler leaves them to its caller. For a fixed handler, admission factors into a condition on the initial state and the emitted tree's condition on the result. A clause that immediately resumes needs only the latter. For early exit, even a close followed by an operation with no possible reply has a visible first action. Inferring the saved transition by its returned states is exact when all reachable questions can answer. The admission predicate checks every reply to a forwarded question. Choosing a particular reply later requires the obligations of its branch. [Handler proofs](Proof/EffectHandler.lean)

For a closed result at a well-formed endpoint with fresh initial resources, a replacement is admitted and preserves all physical prefixes precisely when its source passes the one-shot check and its endpoint has the same normal form as the installed endpoint. The two endpoints share the loan ledger and the host can supply every legal reply. [Replacement criterion](Proof/EffectHandler.lean)

For two finite endpoints, inspect the current offer or return after each
possible reply word up to the smaller of their maximum remaining action
depths. Agreement decides equivalence in this host model. The bound
counts successful polls. At every positive depth there are typed
endpoints that first disagree there. [Finite-depth adequacy](Proof/ObservationDepth.lean)

Two well-formed input environments for the same finite source context
give the same specialized tree for every typed role if they agree on
each visible Boolean binding. Unit has one value. An allowed difference
at any Boolean name is observable under one fixed contract. A role
branches on that name, sends the selected bit, closes and returns Unit.
This gives an exact criterion under future typed uses and preserves
host execution with the existing loan ledger. [Open-environment theorem](examples/environment.lean)

A consumer tested with related inputs must pass at every lower proof
index combined with every persistent extension there. A Boolean sender
exhibits the need for the combination. Its first offer separates two
abstractly related inputs only after both the index and the evidence
change. Lean checks the example and the greatest stable predicate that
implies an arbitrary local test. The recursive source checker also
distinguishes typing the identity under an abstract input type from
typing its concrete instance. Applying its returned callback to Unit
separates a two-call return from a loop. [Consumer and source tests](examples/indices.lean)

At a typed cut, the source rule derives the continuation under a fresh answer. The finite Lean model retains a body after every operation, even when its answer type is empty. With such an operation, a handler that stops before a pure return passes, and one that abandons a close fails. The two original computations have equal operation trees once their formal answers have been replaced by functions on closed values. The extractor therefore checks the open clause exits before producing an endpoint. The emitted graph agrees with ordinary handler evaluation on all admitted programs. [Capture rule](typing.md#ii1--core) · [Separation and exact extraction](Proof/OpenHandler.lean)

The open model covers finite frames, pure value expressions, Boolean branches, physical actions, forwarding, and immediate stop or resume clauses with a suffix. It requires both symbolic branches of a discarded context to be safe. Its Boolean summary decides ordinary discard. The action operands are functions of the value environment, and the extracted graph supplies the concrete endpoint and resource checks. The full source rule also needs a proof of its exact symbolic transformers for arbitrary higher-order frames, recursion and terminal abort. [Proofs](Proof/OpenHandler.lean) · [Referee example](examples/lobby/README.md#handling-each-ballot)

A pending operation with an empty answer type can retain a session close.
The finite open-frame example exhibits the operation and proves that no
exit is enabled without an authorized disposition. An empty saved tail
admits ordinary discard. In this model, the observations of one use
agree exactly when all supplied replies yield the same observation, the
ordinary discard decisions agree, and the same named exits are allowed.
The full `LR-SVIEW` rule also has to relate result values, ownership,
world transitions and exceptional terminal observations.
[Open-frame example](examples/suspension.lean) · [Logical relation](metatheory/logical-relations.md#suspensions)

### Discard after installing another handler

A worker receives the same ballot under two callbacks. Both currently permit ordinary discard. One callback can request a second opinion in review mode. A new handler can attach a session close to that request. Koto checks both branches of the open continuation before permitting discard, even when the current room is in ordinary mode. [Ballot example](examples/lobby/referee/pending.lean)

For finite open frames, a compulsory action, receive or failed guard prevents ordinary discard under every stack of binds and immediate one-shot handlers. Otherwise record the set of operation words on symbolic paths to return. Keep repeated operations within a word. A test on the installed stack pulls back to a test on those words, for both deep and shallow handlers. The calculation also applies to operations with an empty answer type. [Stack theorem](Proof/HandlerObservation.lean)

When each operation admits a supplied answer and labels have decidable equality, the report is also necessary for all such stacks in an extensible effect row. A sequence of shallow handlers reads a candidate word and a fresh end marker. A match makes a close visible. [Separating stacks](Proof/HandlerTests.lean)

When some requests have an empty answer type, keep every answerable request and only the first occurrence of each unanswerable one on a path. For example, `withdraw, review, withdraw` and `withdraw, review` give the same ordinary-discard decision under every stack, including a deep handler that checks its stopped suffix. For a single path the resulting word is exact. Given the answer classification and a representative reply for each answerable label, `distinguish` constructs a typed client for two different words. A branching replacement is equivalent to that single path exactly when it permits ordinary discard and every alternative has the same normalized word. [Contraction](Proof/HandlerContraction.lean) · [Comparison and clients](Proof/HandlerQueries.lean)

Two branching programs can agree even when their sets of normalized words differ. Suppose one branch withdraws and another requests a review. Adding a review to the saved suffix of a withdrawal can introduce a third path. A stack that accepts the original withdrawal and the review together must also accept that third path. The withdrawal has no answer, so resuming the common pending ballot also produces the same interaction tree for both versions. [Branch law](Proof/HandlerPaths.lean) · [Checked ballot](examples/lobby/referee/withdrawal.lean)

When deleting a single unanswerable label leaves the same public request sequence on every return path, the ordinary-discard report is exact for branching sources. The public sequence supplies one reply per occurrence. Keep one bit for normal return and one for a first withdrawal in each gap. A compulsory source has the all-zero report. Every differing report has a distinguishing installation, and every bit pattern occurs. For a sequence of length `n`, a one-way report chosen before the next handler is known needs `2^(n+2)` possible messages. An edit to an unplayed branch can change the report while leaving the selected interaction tree identical. [Exact report](Proof/ScheduledHandlers.lean) · [Source example](examples/lobby/referee/withdrawal.lean)

The reports compose across source branches and successive stages. A normally returning prefix admits positions from the suffix. The gap after the last prefix request is also the gap before the first suffix request. Mask operations take their union. A compulsory suffix makes the composite ineligible for ordinary discard. For a receipt that fits in one word, the compiled position test reads that word and checks zero and the selected bit. [Sequential composition](Proof/ScheduledSequence.lean) · [Native comparison](examples/lobby/withdrawal_receipt_test.go)

Branches may also ask different questions. With one unanswerable withdrawal, a discardable source reports every prefix at which a first withdrawal occurs. For each complete route of answerable requests it also reports the furthest any alternative on that route gets before its first withdrawal. A normal return passes the final gap. An absent route has its own value. Two such reports agree exactly when every finite installation agrees on ordinary discard. Each answerable occurrence admits a reply, labels have decidable equality, and the test row admits one fresh marker. A compulsory source forms a single separate case. [Exactness and executable comparison](Proof/WithdrawalRoutes.lean)

A withdrawal prefix and a route can be witnessed by different branches. Once a stack permits a withdrawal after a prefix and permits another branch that passes that prefix, it also permits the withdrawal followed by that branch’s remaining requests. A typed observer can insist on reaching the prefix first and then match the rest of a particular route. This gives an exact rule for combining independently summarized choices and successive stages. [Shared-prefix law](Proof/WithdrawalCoverage.lean) · [Distinguishing observers](Proof/HandlerRouteTests.lean) · [Composition](Proof/WithdrawalCompose.lean) · [Two-route ballot](examples/lobby/referee/routes.lean)

For several withdrawal reasons, generate one test for the first occurrence of each distinct reason on a proposed path and one for reaching its end. To pass an answerable request, the matcher supplies a reply of its declared type. On first seeing a withdrawal, record a test for that label at the current position. The remaining matchers ignore that label wherever it occurs. Each test must match an existing alternative. Different alternatives may supply the witnesses. For a source that permits ordinary discard, this condition is necessary and sufficient for adding the path while preserving every admitted stack’s discard decision. The comparison handles compulsory work at entry and returns an installable handler whenever two sources disagree. It composes under choice and sequencing. [Typed tests](Proof/HandlerPathTest.lean) · [Comparison and composition](Proof/MixedWithdrawal.lean)

A path with `k` distinct withdrawal reasons needs at most `k+1` witnesses. This is tight when each reason and the final review are offered on separate paths. If two authors choose their offers independently and send before seeing the other’s choices, each needs `k+1` fixed-width bits in this family. The receiving worker may use that evidence to update its discard decision. Resumption still uses the original saved code and its owned resources. [Evidence and message bounds](Proof/WithdrawalWitnesses.lean) · [Multiplayer ballot](examples/lobby/referee/mixed.lean)

Finding the smallest set of old branches that justifies one edit can encode Set Cover. Order distinct withdrawal reasons and represent each set by the subsequence of its members. Give the ballot a common empty return. Adding the full ordered path preserves ordinary discard exactly when the selected sets cover all the reasons. The same budget counts chosen sets and old branches. [Source construction and proof](Proof/WithdrawalSetCover.lean)

At a common pending operation, matching all one-use tests also requires the same resumed interaction tree for every supplied reply and the same permitted named exits. The comparison observes an ordinary stop by checking its endpoint image. A successful stop preserves the entering resources and session. The full world-indexed relation additionally tracks physical custody and the observations of a terminal exit. [Pending-client theorem](Proof/PendingClients.lean)

### A callback that may keep asking

Two referees can have the same set of returning paths and still need different handlers. One waits silently. The other asks for a review and then waits. A shallow handler that stops on the first review can return to a caller that owes a session close. Binding a close directly after the silent callback leaves it pending. [Typed prefix and return tests](Proof/CallbackLanguages.lean)

For a unit-valued callback, suppose each request has a supplied typed reply, labels have decidable equality and the observer can introduce a fresh end marker. If intrinsic discard is permitted, agreement under every finite one-shot stack is exactly agreement on two sets of operation words. One records the prefixes the callback can reach. The other records where it can return. Returning words alone suffice exactly when every nonempty reachable prefix extends to some returning word. A single path may keep running forever. A callback with compulsory work still requires that work to be accounted for. [Cut semantics](Proof/CallbackCuts.lean) · [Exact criterion](Proof/CallbackLanguages.lean)

For finite deterministic request graphs, `Graph.compare` checks the reachable pairs of states. A difference identifies a word and which boundary to observe. `Graph.witness` constructs the typed handler that makes that difference visible. The check agrees with applying the installed stack at every finite unfolding. These results concern ordinary discard. Resuming a saved computation and transferring custody require their own evidence. [Graph comparison](Proof/CallbackGraphSearch.lean) · [Unfolding theorem](Proof/CallbackUnfolding.lean) · [Recurring multiplayer reviews](examples/lobby/README.md#recurring-reviews)

For a one-way replacement, a pending request can be justified by the same old prefix or by a returning extension in the new graph. `Graph.pendingGap` finds an unfinished word outside both cases. This condition is exact for deductions using only prefix closure, the old cuts and the new returns. `Graph.literalDifference` checks which request or return the receiver can distinguish with the supplied replies. A pending witness needs replies only before its last request. `observeCut?` constructs its typed handler. With a reply for every label the search decides preservation for every finite installation, including on permanently pending graphs. [Pending coverage and typed witnesses](Proof/CallbackReplacement.lean)

A deep receiver may answer a review and promise to close an endpoint when the resumed code exits. A later stop can bring the close due while the producer still waits. `ResumedClose.difference` reports the review and stop labels, a failing request sequence, and its pending or returned boundary. The supplied reply lets `ResumedClose.stack` rebuild the typed handler. For a fixed review and a distinct stop, three distinguishable states suffice to track whether any close is due. An empty search result means every receiver in this family that allowed discard before the edit still allows it afterward. [Receiver, graph search and exactness proofs](Proof/CallbackExit.lean) · [Saved ballot example](examples/lobby/referee/cycle.lean)

With shallow handlers, a reviewer can forward every withdrawal, answer the first vote, and observe a second vote before the ballot returns. For finite callback graphs, `ShallowGraph.difference` decides whether a replacement preserves ordinary discard under every finite shallow stack. To use a successful comparison, show that each request lacking a supplied reply has an empty reply type on each new cut absent from the old graph. A reported difference always reconstructs a typed receiver. Its final observation can be a reachable request or an actual return. Different old branches may witness different observations of the same new cut. [Source criterion](Proof/ShallowCuts.lean) · [Graph decision](Proof/ShallowGraph.lean)

A receiver can answer the first several reviews quietly and promise a close on each subsequent resumption. Fix the review, a supplied reply and an optional stopping request. The graph's report is the greatest number of reviews before a later stop or a normal return, or `unbounded` if every count is possible. A replacement preserves ordinary discard for all these receivers exactly when its report is at most the old report. With `N` state entries, a finite report is strictly below `N`. `ReviewDepth.difference` checks all supported reviews and stops and returns a typed receiver and a failing cut. [Installed receiver](Proof/ReviewDepth.lean) · [Capacity and comparison](Proof/ReviewComparison.lean)

A callback used inside a larger room can also return into the next voting stage. For the same selected review, reply and optional stop, `ReviewContext.report` records the first review count at which an internal stop becomes impossible. If that count exists, the report also records the first impossible count for normal return. Zero means the exit is unreachable. If stops can follow arbitrarily many reviews, the surrounding caller cannot distinguish the return counts. Two reports agree exactly when the installed receiver gives the same discard decisions under every choice and sequence of callbacks with coherent prefixes. A rejected replacement supplies a caller and a quiet-reply count that distinguish the two versions. [Source composition](Proof/ReviewContinuation.lean) · [Report and separating caller](Proof/ReviewInterface.lean)

### Session order across a handler

A saved stack acts on an open computation. Joining two stacks gives the same computation as applying the inner stack and then the outer one. The outer handler can still see where each unanswered operation occurs. For finite open frames, extraction succeeds exactly when the source obligations hold and the dispatcher produces the requested endpoint. The lobby referee uses this result to compose two ballot policies with the release of the ballot. [Saved-stack interpretation and extraction](Proof/SavedStack.lean) · [Referee](examples/lobby/referee/handler.lean)

Suppose a handler performs a fixed sequence of peer actions before resuming exactly once at the captured protocol state. When can those actions be accounted for *after* the saved computation? For a deterministic protocol, follow that sequence once. If every visited state enables only the prescribed next action, every legal finite tail admits a suffix with the same observed actions and final state. An empty prefix always qualifies. For a nonempty forced sequence, returning to the captured state makes the cycle repeat. The prefix rotates as the tail advances, and any work after resumption follows it. In a protocol that must alternate left and right, moving `LR` past one `L` leaves `RL`. If another action is enabled, the first such choice gives a shortest distinguishing tail. Its length is at most the length of the handler's sequence, and protocols attain that bound at every positive length. [Handler execution and final state](Proof/HandlerProtocol.lean) · [Decision procedure and sharp bound](Proof/ProtocolOrbit.lean)

The check compares labels for equality and tries candidate actions at the current state. One enabled alternative settles the question. To continue past a state, the caller must justify that its prescribed action is the only enabled one. An exhaustive list of outgoing labels supplies that evidence automatically. A protocol may also supply it directly. For example, when every natural-number payload is allowed, the single candidate `1` refutes moving a send of `0` past every tail. When the protocol admits only `0`, its transition rule proves the step is forced. The observation here is the sequence of successful peer actions. [Local evidence and unbounded payload examples](Proof/ProtocolOrbit.lean)

For example, `advance` implements the session `μX.(end ⊕ (X ⊕ X))`. The handler's right then left returns to the root. The peer could instead see a left immediately, which selects the exit. That single action distinguishes the two orderings.

```lean
import Proof.ProtocolOrbit
open Koto.HandlerProtocol

example : deviation advance (fun _ => [.left, .right, .close]) .root [.right, .left] =
    some [.left] := by decide
```

### Which conversations can a typed peer observe?

A bind passes its first computation’s answer to its continuation. Recording
only possible prefix words and possible answers loses the association between
them. When the allowed continuations can distinguish each answer by a final
label, those separate sets suffice for every continuation exactly when every
possible prefix can return every reachable answer. For an echo, observing a
left request already determines the answer. Its reply must also be left.
[Bind and observation theorems](Proof/SessionTrace.lean)

Given a finite binary protocol, a desired successful word and a declared
exit, `SessionPeer.peer` either builds the complementary participant or
proves that the word has no such peer. At an output it chooses the prescribed
value. At an input it builds the prescribed continuation and checks that its
other branch can reach the same exit. Two local programs agree against every
typed peer exactly when they agree on words and returned values for which
this construction succeeds. At a closed exit every local path has a peer.
At a live exit, even two programs with a common working peer can differ on
a path that no typed peer can exercise. [Construction and both directions](Proof/SessionPeer.lean)

For a role that selects left and closes, synthesis produces a peer that can
accept either label and closes in both arms.

```lean
import Proof.SessionPeer
open Koto.SessionTrace Koto.SessionPeer

def choice := Protocol.node .send .label .endp .endp

example : (peer (some choice) none [.output .label true, .close]).code =
    some (.input .label (.close (.ret ())) (.close (.ret ()))) := by decide
```

The theorems cover finite, deterministic participants with Boolean payloads,
binary labels and logical close. A Boolean message in the source session
type has the same residual type for either payload. A binary choice may
give its arms different residuals. The tests observe committed words and
the program’s returned value. The operation-tree embedding represents
labels as questions answered by the peer. The portable referee uses the
existing Boolean send and receive instructions. A live replacement that uses this result must
also establish how the running endpoints, pending calls and owned resources
reach the declared cut. [Live endpoint replacement](#live-endpoint-layout-replacement)

The referee demonstration extracts both a handler-defined role and a
synthesized peer to portable IR. For all four ballot pairs, specializing the
direct peer source gives exactly the extracted endpoint program. The same
control graph implements both. Peer search runs during derivation and adds
no host action. The referee’s buffer release follows the four messages and
close.
Asynchronous delivery, productive recursion and physical ownership have
their own proof obligations. [Referee and peer](examples/lobby/README.md#handling-each-ballot)

### When may another component continue on the session?

A peer required to stop at a live cut can miss a difference that matters
when the application continues. In the checked counterexample two local
programs agree with every such peer, including one that interacts
successfully with both. Appending the same closing continuation exposes a
path on which they return different Booleans. [Live counterexample](Proof/SessionComposition.lean)

For finite normalized behaviors, one continuation characterizes substitution
under **all** typed continuations, including those that leave another live
endpoint. It completes the residual protocol and returns the incoming
answer. Run it against every closing peer and compare the committed word
and final value. This is equivalent to equality of the two normalized trees.
With decidable equality on returned values, a structural comparison decides
the substitution test. Given a differing local word and answer,
`SessionPeer.experiment` builds a closing peer that exposes the difference.
[Criterion and executable experiment](Proof/SessionComposition.lean)

The application observes the returned answer separately from the wire.
If its contract hides values or reports only message types, the necessity
direction needs an observation argument for that contract.

The proof uses the fact that a communication in a finite protocol descends
to a strict subprotocol. Starting at the entry, the first visit to the
declared residual recovers the original prefix. The suffix returns the
original answer, and its actions are already prescribed by the residual.
The referee’s cut after two ballots is an example.
[Referee cut](examples/lobby/referee/handler.lean) · [Recurrent protocol states](Proof/ProtocolOrbit.lean)

Consider a protocol in which each ballot lets the local role start another
round or close. In the same two-round conversation, a component can return
before the first ballot or after the first decision. A peer that starts
with a different ballot distinguishes the programs. Here the first visit
to the ballot state cannot locate the cut. One closing continuation still
characterizes substitution for all finite local components at that state.
Its path through the first input arm at every branch takes a fixed number
of steps and returns the incoming answer. That depth identifies the original
return nodes in the completed behavior tree. A peer can exercise any finite
path by sending its ballots in order. The example checks both executions and
the universal substitution criterion in Lean. [Repeated ballot rounds](examples/lobby/rounds.lean)

### Ordered release and worker handoff

For Unit, handles, products, lexical pattern binding and ordered release, one execution on distinct symbolic inputs gives the returned value, caller-visible residual and ordered release operands at every physical assignment. On a schema with distinct input names, comparing the returned value and the ordered releases decides equality of all three observations. Given unique physical handles, filtering the caller’s input row to remove the returned and released handles reconstructs the residual, including its names and order. `compile_bind` composes independently compiled bodies. The flat endpoint issues exactly one instruction per source release. At every prefix of a coupled execution, each live keyed loan still has physical backing. Resource-valued `let` in the finite frontend checks this ownership judgment on every syntactic arm and erases the local binding. The endpoint return vocabulary is Unit or Bool. [Ownership compiler](Proof/OwnershipPlan.lean) · [Named elaboration](Proof/OwnedSurface.lean) · [Runnable example](examples/execution/README.md#moving-an-owned-buffer)

A host can distinguish every two different release orders by polling with at most one selected handle on loan. It counts successful polls until a release would retire the loaned handle or the endpoint returns. The count is the handle’s position in the word, or the word length if it never occurs. Checking the returned value and these counts decides ground equivalence on a fixed input schema with distinct names. [Loan experiments](Proof/LoanObservation.lean)

At a reachable cut of a finite endpoint, each outstanding key needs precisely the set of borrowed handles that can be its first release on some remaining path. Installing the checked table preserves every future coupled trace, including fresh admissions. Conversely, independently terminating the other requests makes every difference in those sets observable through successful polls. Appending a continuation contributes its first releases exactly when some earlier path can return with the chosen key still live. The table describes release decisions with fixed source state, issued keys, physical correlation and independently schedulable terminals. [Loan frontier and relocation](Proof/LoanFrontier.lean) · [Checked report](realization/execution.md#release-decisions-after-a-handoff)

For a surviving custodian, erasing grants, refused proposals and retries with spent tickets projects each accepted schedule to the original physical execution. Every finite physical execution admits such a schedule. A fresh grant recovers the reached endpoint with its projected loan table, including admissions since the previous grant. At the same nonterminal source state, agreement on the ticket and the first-release sets is necessary and sufficient for the same packet and physical-event observations under independently deliverable terminals. The surviving host must serialize poll effects with their recorded state. [Observational equivalence](Proof/CutoverEquivalence.lean) · [Worker schedules](Proof/Cutover.lean) · [Execution contract](realization/execution.md#worker-retries-at-a-surviving-custodian)

## Protocol operations and host observations

Quoting a total requirement produces an atom whose function tests the original
requirement at its argument. The closed requirement fragment has a total
Boolean interpretation for each well-typed value, including short-circuit
combinations and pullbacks between different ambient types. Lean checks that
the quoted atom has the required type and returns that same decision at every
input. The lobby compares the non-nil Go adapter's decisions with actual
ballot sends and releases before and after close. [Source reduction](reduction.md#iii11--coeffects-comonads-and-commands) · [Proof](Proof/RequirementQuote.lean) · [Go observations](examples/lobby/wire/requirement_test.go)

For a local guard with an owned focus, a borrowed `check` reads its policy.
The substitution proof covers a single bound guard, a return that moves it,
and inspection sequences that choose the next expression from each answer.
It preserves the entire sequence of Booleans or named reports and the returned
guard. Literal substitution is typable in this fragment exactly when the body
has no borrow of the replaced name. [Four guard forms and proof](Proof/GuardRead.lean)

A source join of two failure reports uses the payload algebra selected by its policy. For related executions, the outcome join preserves the value relation exactly when the payload merges preserve it and the two policies give related results for `wouldBlock` joined with `errMore`. For a representation change these conditions are equivalent to preservation of every finite batch. A lawful merge on closed `Unit → Unit` values can violate them and turn a one-call return into divergence. These statements cover the join primitive and its call-by-value counterexample. The full fundamental theorem also needs the other source rules. [Checked join theorems](Proof/OutcomeJoin.lean) · [Policy rules](metatheory/sessions-outcomes.md#viii22--payload-join-and-source-witness)

The protocol proofs relate two signed, fixed-width HTTP/2 window operations to integer transitions. Debit preserves the window on failure and on a zero-byte success, including negative initial credit. Splitting a successful nonnegative debit preserves its final credit. The proofs also establish the per-byte WebSocket masking rule, involution and chunk composition at the correct frame offset. For QUIC, they establish the smallest legal integer width and the exact rejection threshold. A separate receiver proof recovers the value and declared width from the bytes. A short input consumes nothing, and a complete field gives the same result with any suffix. For a length-prefixed payload, the field proof also bounds conversion to Go `int` and establishes the payload's offset, length, capacity and consumed count. [Protocol proofs](Proof/ProtocolOperations.lean) · [Checked Go operations](refs/protocols.md#supported-go-operations)

For a buffered QUIC integer, two decoder calls per buffer decide agreement on all future suffixes. At an unrestricted pending cut, a successor with no prior bytes needs exactly 55 fixed bits. A shared table of reachable pending prefixes reduces this to one possible message per entry. If a continuation also sees the unread bytes, it can distinguish any two different buffers. These results use the value and count from the checked decoder on stable input. [Receiver substitution and checkpoint](refs/protocols.md#moving-a-partly-read-quic-integer)

A ballot reader can also use the stream owner's acknowledged offset after a worker exits. Lean proves that a single end receipt with nine possible values recovers the remaining byte count at every cut, including both sides of final consumption. The Go example implements that encoding. Its caller keeps the receipt with the field, records the vote before final consumption and tracks each successful advance. [Proof and usage](refs/protocols.md#retrying-the-last-ballot-read)

The `quic-vote` certificate connects the two-span Go reader to the three receipt methods. On stable borrowed spans it proves the exact result, including the remaining input, and the number of evaluated payload indices. The two-load bound covers credited grants. Losing an unpublished terminal vote costs one load for each independently publishable attempt. The receipt calls can use the current offset modulo nine. For an owner that supplies only a ring slot, the general proof derives the exact number of receipt values and an arithmetic decoder from the ring capacity and the possible distances. The checked Go methods implement the modulo-nine case. [Source check](refs/protocols.md#retrying-the-last-ballot-read) · [Ring decoder](refs/protocols.md#recovering-from-a-ring-slot)

For an open WebSocket text message, the source reader translates the Go UTF-8 loop and the parsed frame’s two capacity comparisons. `frame_projection` composes the unsigned credit arithmetic and the decoder across arbitrary admitted data, Ping and Pong frames. The result preserves the residual grammar, remaining capacity and successful message-end decision. `completion_iff` and `publication_iff` characterize what a successor must retain for a decision or for delivery of the entire payload. Header decoding, unmasking before delivery, callback behavior and tunnel operations are assumptions of this projection. [Receiver proof](Proof/WebSocketReceiver.lean) · [Observations and use](realization/network.md#continuing-an-open-text-message)

The iox model preserves the projected byte count, the precedence of would-block when both semantic predicates hold, and the original identity for an ordinary failure. Predicate answers represent the Go calls when reached. The natural-number progress carrier admits exactly the nonnegative signed counts. Lifetime, release and commitment require additional host evidence. [Observation proofs](Proof/HostObservation.lean)

The stream host refinement connects Linux completion flag bit 1 to the published token and generation, terminal route removal and retirement call in `urex.StreamBackend`. For a correlated live key, the calls induce a completion step in the loan ledger. Supplying the control-reference implementation also certifies when a finished physical context returns to its custodian. Its exact incoming count and saved identity are observable through future control completions. [Source files and replay](refs/lifetimes.md#stream-completion-refinement) · [Custody theorem](Proof/ControlCustody.lean)

For delayed completion delivery, `CompletionBatch.dispatch_exact` derives the least set of old bindings for a given schedule. `direct_exact` decides when lookup in the current table alone works for all assignments with that order of reads and writes. If the observer needs the full identity and `d` unread tokens have `g` independent possible owners each, every correct report distinguishes all `g^d` assignments. The trace checker reconstructs full keys from a serialized history of admissions and raw captures. Once captured, a receipt keeps its original association through any legal suffix until its single delivery. [Proofs](Proof/CompletionBatch.lean) · [Capture replay and premises](realization/execution.md#copied-completion-batches)

For a participant observing permission to release its next resource, `CapturedRelease.release_enabled` characterizes the existing ledger step after a chosen subset of terminal receipts has been delivered. `all_release_queries` identifies when two sets of borrowers yield indistinguishable answers. The theorem assumes distinct live keys, faithful terminal receipts and independently deliverable terminals, with any preceding intermediate notices accounted for. It concerns the fixed loans in this window. [Release and composition proofs](Proof/CapturedRelease.lean)

Given the original borrowers' demand at the decision, `CapturedRelease.Admissions.decoder_iff` characterizes exactly what a report covering additional borrowers must distinguish. The witness holds physical tokens and admissions fixed and varies which requests borrow the resource. Each delivery subset used by its lower bound is executable on the capture machine. The conclusions concern a common cut of the two borrower inventories. Establishing that cut across independent physical custodians remains a host obligation. [Report and witness](Proof/CapturedAdmissions.lean)

## Linked execution and kernel judgments

The [finite link model](realization/linking.md) checks a joint history for
independently authored endpoint sources. `Link.compose_iff` equates a joint
execution with its legal per-role replays. `Link.source_return` recovers the
original source execution. `Link.follow_cost` counts logical wire slots.
For a complete linked run, `Link.prefix_iff` characterizes every possible
commitment prefix by its projections. `Link.replacement_iff` characterizes
when changing one role preserves those prefixes and every final result with
the other roles fixed. [Schedule model](Proof/LinkSchedule.lean)
For a partial wiring, the certificate reconstructs send and receive slots
from those same initial sessions and peer vectors. It exhibits a matching
that respects every hint. `Wiring.forced` proves every compatible matching
agrees with the resolved peer at each end. [Wiring model](Proof/Wiring.lean)

For a queued role change, the linker certifies that every interleaving reaching
the supplied commit counts has the same role histories and queue contents.
It checks both compiled addresses against the focus role's actual past. The
remaining comparison uses only the disclosed sender prefixes. On acceptance
every future bounded-room schedule preserves all queue contents and observed
roles. The independent reader binds the manifests, cut and source files to
that decision. Capturing the live deployment and transferring host custody
are premises. [Linker command and proof scope](realization/linking.md#replacing-a-role-when-some-inputs-are-already-queued)

A progress report can establish that another role enqueued a required
message. For each disclosure, the certificate produces alternatives from
reachable bounded executions. At a held receiver, satisfying the clauses
is necessary and sufficient to guarantee the requested queue prefixes at
every cut compatible with the reports. A rejected combination admits a
reachable cut missing one prefix. [Local limits](Proof/ObserverSchedule.lean) · [Exact report criterion](Proof/Disclosure.lean)

For completed native histories, `CallHistory.readRooms_iff` accounts for
every room in the parsed file. Success requires the observed peer calls,
resource releases and returns to replay at the source and each occurrence
to admit a common commitment time. The host supplies faithful entry and
return marks on a shared order within each room. [File reader and theorem](Proof/CallHistory.lean)

With a bounded FIFO per directed route, a send and its receive are separate
observable turns. A complete reference fixes the exact queued values at
every reachable set of local positions. The cut test checks which positions
can occur together. The replacement theorem characterizes simultaneous
changes of endpoints and capacities that preserve all finite prefixes and
states at rest. The linker supplies executions for the least uniform
capacity or for every minimal allocation of directed slots. Lean checks a
complete run at each reported allocation and a stalled run for each required
capacity increase. It proves that these checks decide completion for every
assignment of natural queue sizes. Host timing, unsuccessful polls, byte framing and kernel
completion are outside these observations. [Buffered delivery](realization/linking.md#buffered-delivery)
· [Schedule proofs](Proof/BufferedSchedule.lean)

`QueuedReplacement.indistinguishable_iff` decides open-role replacement
from partial knowledge of the incoming FIFO words. The returned witness
names the ports and values that distinguish the candidates. At unchanged
capacities, `transfer` preserves the exact queued values and every role's
observed action or return, peer offer, ownership and session state after
each committed prefix. `futures` preserves all subsequent schedules,
including at a deadlock. These results apply without a completing room
execution. The host supplies the current queues.
[Replacement from queued inputs](realization/linking.md#replacing-a-role-when-some-inputs-are-already-queued)

`Collection.full_snapshot` proves that collecting prefixes one sender
at a time reaches the same decision as inspecting the whole finite
snapshot. `entry_cost` counts exactly the fresh FIFO entries disclosed
along the way. A refusal carries a distinguishing history still possible
at the actual cut. [Report collection](Proof/ReportCollection.lean)

For finitely many published incoming words, `Contexts.contextual_iff`
characterizes the check by agreement in every bounded room with legal,
initially fitting queues and independently well-typed test peers. The
construction reaches different views on the same schedule. Each peer
can close its session. The theorem starts at the supplied cut and
observes the endpoint's source state. Reachability from a prescribed
global protocol and observation solely through wire messages require
additional arguments. [Testing contexts](Proof/QueuedContexts.lean)

With the installed roles fixed, the linker also checks changes from an
actual running cut. It replays the ordered messages at the cut, then
delays each receiver in turn to measure incoming queue depths and find
sends held at full queues. `Resize.all_resizes` proves that the reported
bounds admit exactly the assignments that fit the pending values and
preserve all remaining commitment prefixes and stopped states. The old
execution may end in deadlock. [Live queue sizes](realization/linking.md#resizing-the-queues-of-a-running-room)
· [Checked theorem](Proof/ResizeCheck.lean)

For a room with fixed participants, the linker can also emit a table for
choosing a width from reports collected at different times. Each row is
sized by the greatest reachable queue depth. `Reports.one_width` proves
that testing a requested width accepts exactly the changes safe for every
compatible execution. `LiveRun.preserves` permits a different report for
each changed lane and committed turns between changes. The ballot example
also checks that turns avoiding a held lane preserve its ordered contents
while a worker replaces its storage. [Capacity monitor](Proof/CapacityMonitor.lean)
· [Live installation](Proof/LiveInstallation.lean) · [Disjoint turns](examples/lobby/testdata/ballots/transfer.lean)

The [custody model](Proof/Ownership.lean) represents claims as a list so that
two identical claims in the same frame remain distinguishable occurrences.
`Ownership.owner_count` proves the prefix invariant from unique initial
claims across suspension, resume, offer, acceptance, retry and release.
An acquisition needs a token absent from the live claims. Mapping a reused
physical handle to a fresh generation is a host obligation.
[Request loan lifetimes](realization/lifetime.md) have their own model.

[Constructor inference](Proof/Principal.lean) proves that the synthesized
scheme describes exactly the ground types admitted by the declarative rules
for Unit, Boolean, pairs and injections. [Ground progress](Proof/Ground.lean)
proves progress for paths projecting typed input resources after substitution
and exhibits an open projection that cannot step. Extending these proofs to
all the kernel's effects, sessions, recursion and runner controls is open.

The first mechanization covers a finite sequencing fragment, `F_seq`. It
contains closed `Unit`/`Bool` values, qualified resource-release operations,
and send/receive/close at one finite session. It uses the installed toolchain
pinned by [lean-toolchain](lean-toolchain), with no external dependencies.

## Source Fragment

For [portable endpoint images](realization/endpoint-ir.md), `Branch.matchCode_iff`
checks that the supplied graph represents the specialized source at address zero.
`EndpointImage.covers_iff` characterizes coverage of every serialized address
by the finite source paths. The graph recovered from Go must equal the supplied
graph, including successor addresses. The independent Lean reader checks the
on-disk instructions and source bytes against the proved definitions. Encoding
the textual witness as a Lean surface term still relies on Koto's frontend.
[Image checker](Proof/EndpointImage.lean)

```text
v ::= () | true | false
τ ::= Unit | Bool
S ::= end | !τ.S | ?τ.S
e ::= pure v | then a e
a ::= perform fd::Close(x) | perform buf::BufFree(x)
    | send[τ] v | recv[τ] | close
```

The initial `Θ` is a finite row of distinct named `R[Fd]` and `R[BufReg]`
authorities. `Γ` is empty, `Σ` contains at most one role, and `Δ` contains the
qualified operations appearing in `e`. Receives discard their unrestricted
payload through `then`. There is no resource acquisition, delegation, branch,
recursion, arbitrary handler, or parallel execution in this fragment.

`χ` is the unit requirement. `Μ` supplies abstract action-attempt evidence,
without a physical host interpretation. `Π` preserves the four control cases.
`Φ` contains local safety obligations and optional bounded-response premises.
The original completion result assumes a finite sequence of successful
actions. The polling extension below adds a conditional attempt bound;
neither result supplies scheduler fairness or a physical deadline.

## Encoding

| Lean declaration | Specification correspondence |
|------------------|------------------------------|
| `Ty`, `Value` | Closed Unit/Bool value fragment |
| `Resource`, `State.owned`, `State.WF` | Named linear authorities in `Θ`; distinct identity includes kind and name |
| `Session`, `State.session` | Finite local session; `none` means the role is absent, distinct from `some end` |
| `Action.Valid.release` | `fd::Close` / `buf::BufFree` consuming flow in [effect signatures](syntax/effects.md) |
| `Action.Valid.send`, `.recv`, `.close` | T-SEND, T-RECV, T-CLOSE in [typing](typing.md) |
| `Program`, `Typed` | T-PURE and finite T-THEN composition with exact residual ownership/session state |
| `Action.advance`, `infer`, `check` | Executable action/program checking; `check` also rejects duplicate initial authority |
| `Control`, `Observation` | `Obs[Nat,Nat] = Nat × Ctrl[Nat]`; progress and control remain independent |
| `Step`, `Run` | Abstract action-boundary transitions and their finite traces |
| `Program.then`, `State.frame` | Meta-level sequential composition and disjoint resource framing |
| `Flat`, `lower`, `Flat.raise` | Ordered action list with unrestricted final value and exact reconstruction |
| `Machine`, `MachineStep`, `MachineRun` | Program-counter execution and its view as the unconsumed source suffix |

The action boundary includes argument consumption and the operation's declared
resource flow. It does not identify `State.owned` with the intermediate
post-argument row used by `opStep`. Lean checks the explicit fragment
relations in the table. A mechanized embedding into the full calculus
remains a separate proof obligation.

Only a witnessed `Action.Valid` commitment removes an action and updates its
frontiers. `wouldBlock`, live `errMore`, and recoverable `fail(e)` attempts in
this model retain the action, resources, and session. Their progress payload
may differ. This is an admitted noncommitting fragment, not a classification
of every host error or partial operation. An action's `ok` does not mean the
whole program or session has terminated.

## Checked Theorems

Declarations below are in namespace `Koto.Sequence` in
[Preservation.lean](Proof/Preservation.lean), over [Core.lean](Proof/Core.lean).

| Declaration | Conclusion |
|-------------|------------|
| `Action.advance_iff` | `advance a s = some s'` iff the declarative action contract holds |
| `check_iff` | `check p s = some out` iff `s.WF` and `Typed p s out` |
| `Step.preserves_typing`, `checked_run_preserves` | Every admitted step/run retains the original result type and final resource/session obligations |
| `Run.preserves_wf`, `Run.no_mint`, `no_double_release` | Ownership stays distinct, cannot grow, and a released authority cannot be released again |
| `Step.noncommitting` | Waiting, live progress, and recoverable failure preserve the complete pending configuration |
| `successful_completion` | A typed finite program admits a successful trace with exactly one commitment per action |
| `Session.dual_involutive` | Finite duality is involutive |
| `control_does_not_determine_progress` | Each control value admits observations with distinct progress values |

`successful_completion` is existential. It supplies a possible all-successful
trace; it does not show that every environment or schedule completes. The
model allows indefinite noncommitting attempts.

The [composition](Proof/Composition.lean) and [lowering](Proof/Lowering.lean)
modules add these checked results:

| Declaration | Conclusion |
|-------------|------------|
| `Typed.then`, `checked_then`, `Program.then_assoc` | Typed sequential composition with exact intermediate residual state; associativity |
| `Typed.frame`, `checked_frame` | Extra resource authority is preserved; checked framing requires distinct combined initial ownership |
| `raise_lower`, `lower_raise` | Source terms and flat programs reconstruct exactly |
| `lowering_cost`, `lowering_size` | Additive static action cost and instruction count are preserved |
| `MachineStep.source_step`, `source_machine_step` | Every machine step has a matching source step and conversely |
| `MachineRun.source_run`, `source_machine_run` | Finite traces correspond in both directions with identical observations |
| `checked_machine_preserves` | A checked source retains its type and residual obligations through every admitted machine run |

The converse is relative to a matching machine view; it does not identify a
suffix with a unique whole program or program-counter position. Static action
cost excludes host retries and physical execution costs. No fairness, timing,
or infinite-trace correspondence theorem is claimed.

The [compiler](compiler.md) implements a textual frontend, direct concrete-host
Go emission, whole-function target recognition, actual host signature checking,
and per-program Lean certificates. Parsing, encoding, target recognition, and
Go/host execution remain in the declared trust boundary. These components are
tested implementations, not mechanized Go semantics or a full compiler proof.
Compiler/checker allocations occur only during development-time processing.

## Request Lifetime Extension

[Lifetime.lean](Proof/Lifetime.lean) adds a separate finite host ledger using
the existing resource carrier. It proves executable-checker correspondence,
well-formedness and live-loan safety over traces, persistence without terminal
completion, and necessity of each borrower's terminal event before retirement.
Cancellation requests and cancellation-control completions cannot discharge a
distinct target's loan. State merging requires explicit cross-ledger safety.

For fixed finite event words with a common loan inventory, the [release composition theorem](realization/retirement.md) characterizes every accepted interleaving by local acceptance and the foreign terminal prefixes at release. The compiled table attains the least number of independent counter reads on every passing input and can be transferred after an acknowledged prefix.

For separately enforced occurrence prerequisites, the [causal checker](realization/causality.md) preserves the ledger decision at every consistent pre-release cut. Its finite selector attains the least number of single-counter reads at the proposed passing cut. The reuse theorem checks an installed fast path against changed prerequisites and bounds for the same table and counter meanings. Coherent capture and enforcement of prerequisites are host obligations.

The [lifetime correspondence](realization/lifetime.md) fixes event meanings,
urex source mapping, physical correlation premises, and remaining obligations.
This model does not extend the frontend grammar or establish a concrete host
simulation. Its operation and resource identities must be faithfully supplied
by an adapter; kernel behavior and completeness of the loan inventory remain
outside the mechanized result.

## Coupled Execution Extension

[Execution.lean](Proof/Execution.lean) connects the source configuration and
host ledger. Admissions require current source authority; successful source
release requires loan clearance. Host events stutter the source, and all
noncommitting polls preserve both states. Projection theorems recover source
and lifetime runs. Combined preservation retains typing, well-formedness,
loan safety, and source ownership for every live loan. A further theorem
constructs a corresponding flat machine run with identical observations.

The [trace command](realization/execution.md) checks supplied events and an
exact proposed final state using that model. Capture completeness, physical
identities, operation-specific terminality, and host refinement remain premises.
This connects the two mechanized models without proving the Go/kernel bridge.

## Conditional Polling Extension

[Progress.lean](Proof/Progress.lean) adds an executable per-action noncommit
budget over the same observation list. A decreasing potential bounds every
admitted prefix by `actions × (limit + 1)`. Reaching that bound implies source
completion, and arbitrarily long admitted polling runs are impossible.
Prefix composition carries remaining credit; lowering and coupled execution
inherit the same bound. A separate theorem bounds any observation charge
under an explicit per-poll ceiling.

At a worker change, the checked schedule determines the remaining credit.
A finite policy over packet costs fits every modeled continuation of a pending
action exactly when its maximum wait count from the chosen state fits that
credit. Returning eliminates further source polls. The trace command reads the
proposed entry and edges and reports that maximum. Every finite maximum has
a witness in the packet model. An unbounded result admits a finite window
exceeding each proposed allowance. On rejection, the certificate follows
the displayed edges in order. A closed walk with a positive charge can be
repeated at the same endpoint and loans for every repetition count.
[Finite policy](Proof/RetryPolicy.lean) · [Ticketed execution](Proof/CutoverProgress.lean) · [Policy-file reader](Proof/RetryRequest.lean) · [Counterexample correspondence](Proof/RetryWitness.lean)

The [polling contract](realization/progress.md) gives exact theorem names,
premises, and trace fields. The trace tool submits its counts, remaining
credit, and natural-number bounds to Lean. This checks a supplied finite
prefix, not future host compliance. Scheduling, elapsed time, physical loan
capture, and Go execution remain separate correspondence obligations.

## Simultaneous endpoint arguments

A binary join supplies both incoming vectors in their predecessor scope.
For admitted vectors, `align_iff_moves` characterizes exactly when both edges
assign the same source owners to the same parameter names in declaration
order. The compiler then binds the owners once and selects each scalar
value. It checks the guard and every operand, including an unused Unit
argument on an untaken edge. [Reference elaborator](Proof/JoinArguments.lean) · [Selection rule](Proof/JoinSelection.lean)

For arbitrary nested joins, `JoinSoundness.elaboration` proves that the
reference and compact ownership elaborators have the same admission domain.
Every pair of resulting programs has the same all-arm typing result,
including its residual session and owners, and specializes to the same
endpoint for every modeled scalar valuation. `original_contract` applies
this theorem to a compact certificate. `all_authored_paths` additionally
recovers an ownership derivation and an ordered physical release sequence
for every route of the original source. These results concern the finite
endpoint syntax after parsing. [Whole-program proof](Proof/JoinSoundness.lean) · [Ownership paths](Proof/OwnedSurface.lean)

For an injective reassignment of the starting inventory, a typed endpoint
retains its exact return contract precisely when the set of surviving owners
is invariant. Filtering the caller's declaration order recovers their original
order. For a fixed closed continuation, two assignments give the same future
offers and returns precisely when they agree on each reachable release operand.
For example, two orders for releasing both buffers have the same empty exit
ledger. Their first release distinguishes them at a live cut.
[Derivation transport and both criteria](Proof/OwnerRenaming.lean)

For wide images the certificate checks every lexical ownership route, projects
the admitted ordinary program, then compares it with the submitted instruction
at each reachable address. An in-graph predecessor of lower rank witnesses
reachability for each nonentry address, including in reordered images.
[Indexed graph admission](Proof/GraphAdmission.lean) · [Exhaustive lexical checks](Proof/PathAdmission.lean)

At an existing direct address, `Block.reuse_iff` characterizes when a second
instantiation of the same residual shape can use that address. All its sent
and returned scalar values and all its physical release operands must agree.
[Layout theorem](Proof/JoinArguments.lean) · [Executable example](examples/joins/vote.koto)

## Acceptance and Remaining Scope

The [received-value extension](realization/branching.md), `F_branch`, adds
source typing, conservative sequencing embedding, graph checking, finite
machine/source correspondence and exact returned-value evidence in
[Branch.lean](Proof/Branch.lean). Its theorem map and separate assumptions are
documented there. [BranchLaws.lean](Proof/BranchLaws.lean) supplies finite
composition, resource framing, both directions of execution correspondence and
conditional polling bounds. [BranchMachine.lean](Proof/BranchMachine.lean)
checks exact graph execution positions. [BranchExecution.lean](Proof/BranchExecution.lean)
couples the same receive replies to the shared lifetime ledger and proves
joint preservation and terminal-release necessity.

[Conservativity.lean](Proof/Conservativity.lean) connects the two fragments:
sequencing embedding is injective, preserves composition and action depth,
and commutes with the coupled single-step and finite-report executors.
Both accepted and rejected reports retain their meaning, including exact
source residuals and the lifetime ledger. The
[branching theorem map](realization/branching.md#control-graph-and-proofs)
states the correspondence and its scope.

[Surface.lean](Proof/Surface.lean) adds independent semantics for immutable named
values, pure local definitions and Boolean conditionals. The [specialization contract](realization/specialization.md)
connects those semantics to the finite tree and graph, including noncommitting
environments and exact returned values. Every new branching certificate checks
the proposed specialization. [SurfaceTyping.lean](Proof/SurfaceTyping.lean)
checks all source arms, Boolean operands, immutable binding types and name
freshness, including unused definitions. Its typing theorem constructs a specialization and
proves that every related tree preserves the source contract. Parsing and
direct source encoding remain separate trust premises. The [shared receive proof](Proof/SharedReceive.lean)
establishes that lexical agreement preserves the exact closed program and that
checking its compact representation reaches precisely the same image addresses.

The [library entrypoint](Proof.lean) imports every accepted module. The
separate [audit target](Proof/Audit.lean) checks every imported project
theorem, including private and generated declarations, on the pinned toolchain.
Its permitted transitive axioms are
`{propext, Classical.choice, Quot.sound}`; no project axiom or `sorryAx` is
permitted. [Proof acceptance](rules/workflow/proofs.md) governs the gate.

A fresh copy containing only this repository's files, without build caches,
passed the pinned build and audit. Disposable rejection probes confirmed that
the gate rejects a private theorem using `sorryAx`, a transitive foreign axiom,
an unused project axiom, a missing required theorem, and replacement of a
required theorem by a definition. These are validation cases for the gate;
they are not part of the accepted proof library.

Eleven central sequencing theorem roots and their dependencies also passed the default
Lean kernel, Lean paranoid, lean4lean, nanoda, con-leche, and con-ron using the
pinned toolchain. The [replay recipe](rules/workflow/proofs.md#selected-kernel-replay)
fixes that selection. This is additional kernel evidence, not independent
validation that the statements capture the intended systems behavior. That
selected external replay predates the lifetime and coupled execution extensions; those modules are
covered by the pinned Lean build and whole-library axiom audit.

Full-calculus soundness, mechanized frontend/Go/host refinement, physical
resource-retirement refinement, protocol conformance, real-time bounds, and general
physical cost preservation remain separate obligations. No runtime package
is certified by this fragment.
