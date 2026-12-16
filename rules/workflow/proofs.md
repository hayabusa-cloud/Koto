# Lean Proofs

Koto owns its Lean proof project. Keep every source module, project file, dependency declaration, specification correspondence, and acceptance check inside this repository.

## Current Status

The finite sequencing and branching fragments have executable checkers, composition and preservation proofs, coupled lifetime models, conditional polling bounds, and a transitive axiom audit. [Correspondence](../../correspondence.md) fixes the accepted scope. The full [property sheet](../../metatheory/properties.md) remains a collection of specification obligations.

## Project Layout

| Path | Purpose |
|------|---------|
| [Retirement histories](../../Proof/PortReceiptReplay.lean), [joint demands](../../Proof/PortCapacity.lean), [region updates](../../Proof/PortRegions.lean), [online tables](../../Proof/PortMonitor.lean), [repeated events](../../Proof/PortBatch.lean) and [decoder reuse](../../Proof/PortTransfer.lean) | Exact survival after any admitted continuation, including ambiguous retirements, and coverage of the original decoder rows |
| [Report extension](../../Proof/PortExtension.lean), [groups](../../Proof/PortGroups.lean), [ambiguous survivors](../../Proof/PortSurvivor.lean), [disjoint sums](../../Proof/PortPacking.lean), [component splits](../../Proof/PortComponents.lean) and [recovery](../../Proof/PortRecovery.lean) | Every successful switch agrees with replay. Fixed reads suffice for all cuts and are necessary for grouped changes. For component schedules the available disjoint sums and covering bounds characterize success independently of row order. |
| [Finite protocol storage](../../Proof/PortStorage.lean) and [client rendering](../../Proof/PortTarget.lean) | Peak simultaneous input ranks, exact replay of direct replies and agreement of offer fields after moves, retries and commits |
| [Recurring roles](../../Proof/Role.lean), [composition](../../Proof/RoleNetwork.lean), [replacement](../../Proof/RoleChange.lean) | Session shape, invariant restoration, offer preservation for every finite prefix, repeatable schedules and the exact set of safe resume addresses |
| [Local changes](../../Proof/RoleLive.lean) during a [linked series](../../Proof/RoleNetwork.lean) | Every member can change between polls while retaining the original offers and the transfers of the projected schedule |
| [Recurring queues](../../Proof/RoleFIFO.lean) and [capacity changes](../../Proof/RoleResize.lean) | Exact feasibility at every positive horizon, bit delivery, committed poll count and an exact test for a fixed resize with a full future turn |
| [Exact role state](../../Proof/RoleHistory.lean) | Tagged relocation, preservation of both source runs and an address-by-address lower bound on memory |
| `Proof/RecursiveFunctions.lean`, `Proof/RecursiveSubstitution.lean` | Open value substitution, polymorphic type safety, deterministic recursion and a counterexample to unconditional fixed-point unfolding |
| `Proof/HandlerCut.lean` | Value-dependent endpoint substitution, exact replacement on reachable physical states and affine session capture |
| `Proof/EffectHandler.lean` | Deep and shallow dispatch on well-founded operation trees, early exit obligations and exact replacement of a closed endpoint |
| `Proof/HandlerObservation.lean`, `Proof/HandlerTests.lean`, `Proof/PendingClients.lean` | Ordinary discard and one-use observations under replacement stacks, separating clients and the empty-answer boundary |
| `Proof/HandlerContraction.lean`, `Proof/HandlerPaths.lean`, `Proof/HandlerQueries.lean` | Removing later unanswerable requests, constructing a separating client for single paths, and absorbing a branch after withdrawal |
| [Scheduled handlers](../../Proof/ScheduledHandlers.lean), [sequential composition](../../Proof/ScheduledSequence.lean) | Typed position tests, exact one-way report size and composition of independently compiled branch and sequence receipts |
| `Proof/OpenHandler.lean` | Open frame substitution, one-shot clause exits, forwarding, erasure and checked endpoint extraction for immediate handlers |
| `Proof/SavedStack.lean` | Composition of typed saved stacks, dispatcher correspondence and extraction with source obligations |
| `Proof/HandlerProtocol.lean`, `Proof/ProtocolOrbit.lean` | Peer action order across a one-shot resume, exact decision on a deterministic protocol and shortest distinguishing tails |
| `Proof/SessionTrace.lean`, `Proof/SessionPeer.lean` | Return-sensitive bind, typed peer synthesis and the exact observations available at closed and live finite binary cuts |
| [Global sessions](../../Proof/GlobalSession.lean) | Projection from global formation, passive choices, local guards, binary duality and progress for finite Boolean peers |
| `Proof/SessionComposition.lean` | Recovering a live cut from the word, a closing continuation sufficient for all component tests, and a synthesized distinguishing peer |
| `Proof/EndpointBehavior.lean`, `Proof/BehavioralRelocation.lean`, `Proof/ObservationDepth.lean` | Finite endpoint behavior, the tight test depth for host equivalence, and the exact common-path domain of cross-image relocation |
| `Proof/RecursionErasure.lean` | Exact call counts and returned values under type erasure in both directions |
| [PureRelation](../../Proof/PureRelation.lean) and [CallbackClients](../../Proof/CallbackClients.lean) | Relational substitution for all unrestricted recursive System F typing rules and a necessary and sufficient single-call test for reusable polymorphic values |
| [CallbackFactory](../../Proof/CallbackFactory.lean) and [UtilityProfile](../../Proof/UtilityProfile.lean) | Acquisition and invocation cost in every typed pure client, with a source-bound profile for every admitted utility |
| `Proof/PolymorphicUsage.lean`, `Proof/UsageCut.lean`, `Proof/UsagePreservation.lean` | Mixed usage across type instantiations, exact joint demand at substitution and preservation at each source step |
| `Proof/SymbolicReduction.lean`, `Proof/ParametricIdentity.lean` | Bidirectional evaluation on opaque inputs, ownership of the returned input and exact call cost |
| `Proof/SymbolicEvaluator.lean`, `Proof/PureCode.lean`, `Proof/PureImage.lean`, `Proof/UsageExamples.lean` | Executable finite certificates, recovery of every fixed elaboration, checked direct expression and recursion and alias witnesses |
| `Proof/HostObservation.lean`, `Proof/ProtocolOperations.lean` | iox classification and progress, HTTP/2 credit, WebSocket masking, QUIC integer width selection, decoding and borrowed byte fields |
| `Proof/QUICPrefix.lean` | Substitution tests for a buffered QUIC integer, unread-suffix observations, and optimal checkpoints for unrestricted and application-specific inputs |
| [Proof/QUICVote.lean](../../Proof/QUICVote.lean) | Exact ballot observation, work across credited grants, and the least work for attempts that lose the unpublished vote |
| [Proof/CursorReceipt.lean](../../Proof/CursorReceipt.lean) | Exact message count, periodicity and the owner observations sufficient for an optimal field-end receipt |
| [Proof/RingCursor.lean](../../Proof/RingCursor.lean) | Ring-slot bound, arithmetic encoder and decoder, and the auxiliary owner state required to retain an optimal end alphabet |
| `Proof/WebSocketText.lean`, `Proof/WebSocketResidual.lean`, `Proof/WebSocketReceiver.lean` | RFC text grammar, scan cost, fixed-width frame admission and exact recovery for completion or payload publication |
| `Proof/StreamRetirement.lean` | Linux CQE flags, completion operands, callback order and refinement into the loan ledger |
| `Proof/LexicalOwnership.lean` | Residual inference and realization for nested bindings, token conservation and exact erasure of lexical exit checks |
| `Proof/OwnershipPlan.lean`, `Proof/OwnedSurface.lean` | Compositional symbolic ownership, residual reconstruction, exact release cost and checked erasure of named moves |
| `Proof/LoanObservation.lean` | Ground equivalence through returned handles and successful-poll counts with at most one input on loan |
| `Proof/LoanFrontier.lean` | Necessary and sufficient per-request release information at a finite endpoint cut, composition, installation and layout relocation |
| `Proof/RetryPolicy.lean`, `Proof/RetryEntry.lean`, `Proof/CutoverProgress.lean`, `Proof/RetryRequest.lean`, `Proof/RetryWitness.lean` | Exact retry bounds, the local test for adding handoffs, and policy-file decisions with checked finite paths or repeatable positive cycles |
| `Proof/EndpointTarget.lean`, `Proof/EndpointRender.lean` | Graph-to-table position correspondence and emission of the five host-driven targets |
| `Proof/EndpointReplacement.lean` | Unique continuation at a live address, same offers, bidirectional returns, same-reply prefix transport and joint loan-ledger histories |
| `Proof/RelocationTable.lean` | Complete enumeration of common committed routes, exact domain of certified addresses and source execution across any selected row |
| `Proof/Ownership.lean`, `Proof/Ground.lean`, `Proof/Principal.lean` | Prefix custody, grounded projection progress and exact constructor schemes |
| [Withdrawal routes](../../Proof/WithdrawalRoutes.lean), [composition](../../Proof/WithdrawalCompose.lean) | Exact discard comparison for finite mixed schedules with one unanswerable request, and separate composition across choice and sequencing |
| [Mixed withdrawals](../../Proof/MixedWithdrawal.lean), [typed tests](../../Proof/HandlerPathTest.lean), [witnesses](../../Proof/WithdrawalWitnesses.lean), [Set Cover](../../Proof/WithdrawalSetCover.lean) | Exact comparison for finite mixed replies, executable counterexamples, tight evidence and publication bounds, and the cost of selecting the smallest set of witnesses |
| [Callback cuts](../../Proof/CallbackCuts.lean), [separating tests](../../Proof/CallbackLanguages.lean), [recognizer](../../Proof/HandlerRecognizer.lean), [graph comparison](../../Proof/CallbackGraphSearch.lean), [unfoldings](../../Proof/CallbackUnfolding.lean) | Ordinary discard on unfinished and returning words, finite installation on recurring requests, and executable comparison for answerable request graphs. [Replacement](../../Proof/CallbackReplacement.lean) checks shared pending paths and constructs literal observers from the replies they use. |
| `Proof/Link.lean` | Joint run equivalence, local source returns, wire costs and independent reordering |
| [Discovery](../../Proof/Discovery.lean) | Least protected sets, exact composition, reduction to one representative per kind, generation replay and interleaving of checked pairs |
| [Barriers](../../Proof/DiscoveryBarrier.lean) and [batch replay](../../Proof/DiscoveryHandoff.lean) | Two extremal rosters, disjoint alternative assignments, minimum participation in fixed waits and preservation across every permitted prefix |
| `Proof/LinkSchedule.lean` | All legal commitment prefixes, final results across schedules, and exact replay for replacing one role with its peers fixed |
| `Proof/ConcurrentRun.lean`, `Proof/BufferedLink.lean`, `Proof/BufferedSchedule.lean` | Independent enqueues and dequeues, per-role replay, queue contents and final results across schedules |
| `Proof/QueuedReplacement.lean`, `Proof/QueuedReports.lean`, `Proof/ReportCollection.lean` | Open-role substitution in bounded rooms, exact FIFO prefix requirements, and terminating collection with checked disclosure costs |
| `Proof/Disclosure.lean` | Exact conditions for progress reported by other roles to establish a sender's commitment at a held receiver |
| `Proof/RoleGuard.lean`, `Proof/RolePublishers.lean`, `Proof/RolePlacement.lean` | Exact open replacement condition, existence of finite certificates, minimum current counts, direct comparison traces and simultaneous changes of roles and slots |
| `Proof/LeastCut.lean`, `Proof/RoleFormula.lean`, `Proof/RoleComparison.lean`, `Proof/RoleBranches.lean`, `Proof/RolePairs.lean` | Least compatible FIFO cuts, uniform choice, exact comparison under lower reports, ordered test traces and tight branch size for independent pairs |
| `Proof/ReportKernel.lean`, `Proof/ReportSearch.lean`, `Proof/ReportSpace.lean`, `Proof/ReportTable.lean` | Least independent reports, decision procedures for a request and for all future functions, split recovery and direct table reads |
| `Proof/ReportExchange.lean`, `Proof/ReportMenus.lean` | Exact tests for repeated exchanges, direct selection and the least reports for a family of choices |
| `Proof/QueuedContexts.lean` | Typed finite test peers, bounded FIFO schedules and contextual completeness at an installation cut |
| `Proof/QueueWord.lean`, `Proof/BufferedCut.lean`, `Proof/BufferCapacity.lean`, `Proof/BufferedCheck.lean` | Reachable positions, live role and queue replacement, and the least uniform capacity of a returning room |
| `Proof/BufferPlacement.lean` | What must change at a deadlock, every minimal allocation of message slots, and feasibility under any monotone cost |
| `Proof/Wiring.lean` | Every compatible complete slot matching selects the certified peer identities |
| `Proof/Core.lean` | Shared encoding of one named core fragment |
| `Proof/Preservation.lean` | Substantive preservation theorems for that fragment |
| `Proof/Composition.lean` | Sequential composition, resource framing, and run concatenation |
| `Proof/Lowering.lean` | Flat lowering, bidirectional trace correspondence, and logical action cost |
| `Proof/Examples.lean` | Accepted programs, rejection cases, and noncommitting observations |
| `Proof/Lifetime.lean` | Executable loan ledger, trace safety, and terminal-event necessity |
| `Proof/ControlCustody.lean` | Control references, exact physical hand-back and distinguishable parked states |
| `Proof/LoanAuthority.lean`, `Proof/AdmissionProtocol.lean`, `Proof/AdmissionEvidence.lean`, `Proof/AdmissionChange.lean` | Guard reuse across live edits, release from independent permission reports, physical lifetime refinement, reachable counterexamples and the reporting bound |
| `Proof/Issuer.lean`, `Proof/IssuerExecution.lean` | Exact borrowing routes from delivered-grant tests, their composition boundary, and physical replay for a selected Go issuer |
| `Proof/Exclusion.lean`, `Proof/ExclusionInterface.lean`, `Proof/ExclusionExecution.lean` | Exact range observations, minimum adaptive worst-case cost, separately compiled interfaces and retained reservations through process death |
| `Proof/ExclusionAcquisition.lean` | Exact feasibility and minimum worst-case probes across serial range orders, including arbitrary partial acquisitions |
| `Proof/Retirement.lean` | Exact order characterization of existing finite ledger runs |
| `Proof/ReleaseCuts.lean` | Owner projections, necessary and sufficient foreign prefixes and unsealed-prefix impossibility |
| `Proof/ReleasePlan.lean` | Sparse table compilation, independent counter support and residual checks across handoff |
| `Proof/ReleaseCost.lean` | Matching lower and upper bounds on adaptive reads per passing release |
| `Proof/CausalCut.lean`, `Proof/CausalSchedule.lean` | Least causal prefix evidence and exact reachability of bounded consistent cuts given a complete schedule |
| `Proof/CausalRelease.lean`, `Proof/CausalChoice.lean` | Exact adaptive certificates, shortest offline selection, original ledger correspondence, and least stale authorization after a prerequisite change |
| `Proof/CausalCover.lean`, `Proof/CausalExample.lean` | Set-cover encoding and impossibility of a single pointwise-optimal checker on a three-lane graph |
| `Proof/Execution.lean` | Coupled source/loan preservation, exact trace checking, and lowering correspondence |
| `Proof/Progress.lean` | Polling budgets, prefix composition, conditional completion, and charge bounds |
| `Proof/Branch.lean` | Finite receive decisions, conservative sequencing embedding, graph correspondence and exact return semantics |
| `Proof/EndpointImage.lean` | Coverage of serialized graph addresses and independent replay of the image file |
| `Proof/Surface.lean` | Named source semantics, checked specialization, finite execution and exact source returns |
| `Proof/SurfaceTyping.lean` | All-arm source admission, specialization existence and preservation of source typing |
| `Proof/SharedReceive.lean` | Lexical agreement, exact compact specialization, graph matching and address coverage |
| `Proof/BranchLaws.lean` | Finite branch composition/framing, bidirectional execution and conditional polling bounds |
| `Proof/BranchMachine.lean` | Executable graph replay and exact position correspondence |
| `Proof/BranchExecution.lean` | Coupled branching/lifetime execution, joint safety and terminal-release necessity |
| `Proof/Conservativity.lean` | Sequencing embedding preserves composition, depth and exact coupled execution acceptance and rejection |
| `Proof/Audit.lean` | Required theorem entrypoints and transitive axiom audit |
| `Proof.lean` | Library entrypoint importing every accepted proof module |
| `correspondence.md` | Specification clauses, Lean declarations, assumptions, and limits |
| `lean-toolchain` | Exact compiler version |
| `lakefile.toml` | Repository-local library and build targets |
| `lake-manifest.json` | Pinned dependency resolution |

Add modules only for substantive claims. Keep necessary lemmas with their proofs and share the fragment encoding.

## Commands

Run [full standalone acceptance](../../validation.md#full-acceptance) from the repository root to check Lean inputs, audit the whole library and verify saved artifacts. The time budget in this example applies to all validation subprocesses together.

```bash
GOWORK=off go run ./cmd/koto-validate -timeout 2h
```

To build just the Lean library and its audit, install the toolchain in [lean-toolchain](../../lean-toolchain) and run the following command.

```bash
lake build
```

The default targets build the mathematical library and its separate audit, with warnings treated as errors. A clean copy must exclude `.lake/` and `.beam/` before this command is used for fresh acceptance. The audit requires named theorem entrypoints, checks every imported project theorem (including private/generated declarations), and rejects project-local axioms and unapproved transitive axioms.

To run the Go tests separately, use the command below. Here `-timeout` applies to each package’s test binary. The suite creates fresh standalone proof inputs and tests certificate rejection and the whole-library audit. The rejection cases include private `sorryAx`, foreign axioms, unused local axioms, missing required declarations and required theorems replaced by definitions.

```bash
GOWORK=off KOTO_REQUIRE_LEAN=1 go test -race -count=1 -timeout 2h ./...
```

Without `KOTO_REQUIRE_LEAN=1`, Lean-dependent tests explicitly skip when the pinned toolchain is unavailable. Skips do not establish proof acceptance.

## Selected Kernel Replay

On a host supporting Lake's `bubblewrap` sandbox, export the central mathematical roots and their dependencies, then replay with the bundled external checkers:

```bash
lake build
lake env leanexport Proof -- \
  Koto.Sequence.check_iff \
  Koto.Sequence.checked_run_preserves \
  Koto.Sequence.no_double_release \
  Koto.Sequence.successful_completion \
  Koto.Sequence.checked_then \
  Koto.Sequence.checked_frame \
  Koto.Sequence.raise_lower \
  Koto.Sequence.lower_raise \
  Koto.Sequence.lowering_cost \
  Koto.Sequence.source_machine_run \
  Koto.Sequence.checked_machine_preserves > /tmp/koto-proof.export
lake check --from-export /tmp/koto-proof.export --paranoid
```

Keep the sandbox enabled. This checks the specified export, not the entirety of the audit/elaborator implementation or an independently trusted challenge. The separate default build still audits every project theorem. An export from changed sources must be regenerated. See the [validation references](../../refs/proofs.md).

## Independence

- Use the pinned Lean toolchain and its bundled libraries by default.
- Keep all Koto proof modules and validation commands repository-local. Do not depend on parent or sibling source trees, cross-repository symlinks, path overrides, or another project's tools and build caches.
- Declare and pin any explicitly approved additional dependency in the project files; no undeclared ambient dependency may be needed.
- Validate from a clean copy containing only Koto's required sources and project files, with the declared toolchain available and without inherited build artifacts.
- Document commands only after their targets exist. Adding this policy does not create a build target or discharge a proof obligation.

## Acceptance

A checked claim requires a reviewed statement, explicit correspondence to the local specification, a successful pinned build, and a transitive axiom audit. Reject `sorryAx` and undeclared axioms. The default allowlist is `{propext, Classical.choice, Quot.sound}`; any extension requires an explicit conditional claim and review.

The audit must cover all accepted library modules, including private and compiler-generated theorem declarations, and fail when a required theorem is missing or replaced by a non-theorem.

Record the fragment, premises, toolchain, dependencies, and remaining obligations in the correspondence document. Preserve the distinction between checked models and proved implementation refinement. Do not infer full-calculus soundness, compiler correctness, liveness, or performance from a narrower result.
