# Lean Proofs

Koto owns its Lean proof project. Keep every source module, project file, dependency declaration, specification correspondence, and acceptance check inside this repository.

## Current Status

The finite sequencing and branching fragments have executable checkers, composition and preservation proofs, coupled lifetime models, conditional polling bounds, and a transitive axiom audit. [Correspondence](../../correspondence.md) fixes the accepted scope. The full [property sheet](../../metatheory/properties.md) remains a collection of specification obligations.

## Project Layout

Use this map to find a proof by subject. The [library entry point](../../Proof.lean) lists the imports, and the [correspondence guide](../../correspondence.md) states the assumptions behind the results. To check a build, go to [commands](#commands).

[Build and audit](#build-and-audit) · [Source and lowering](#source-and-lowering) · [Values and ownership](#values-and-ownership) · [Handlers and sessions](#handlers-and-sessions) · [Linked programs](#linked-programs) · [Changes during play](#changes-during-play) · [Requests and release](#requests-and-release) · [Host operations](#host-operations)

### Build and audit

| Source | Purpose |
| --- | --- |
| [`Proof.lean`](../../Proof.lean) | Library entrypoint importing every accepted proof module |
| [`Proof/Audit.lean`](../../Proof/Audit.lean) | Required theorem entrypoints and transitive axiom audit |
| [`Proof/ReplayJSON.lean`](../../Proof/ReplayJSON.lean) | Unique names and exact lookup of decoded fields during independent replay |
| [`correspondence.md`](../../correspondence.md) | Specification clauses, Lean declarations, assumptions, and limits |
| [`lean-toolchain`](../../lean-toolchain) | Exact compiler version |
| [`lakefile.toml`](../../lakefile.toml) | Repository-local library and build targets |
| [`lake-manifest.json`](../../lake-manifest.json) | Pinned dependency resolution |

### Source and lowering

| Source | Purpose |
| --- | --- |
| [`Proof/Core.lean`](../../Proof/Core.lean) | Shared encoding of one named core fragment |
| [`Proof/Preservation.lean`](../../Proof/Preservation.lean) | Substantive preservation theorems for that fragment |
| [`Proof/Composition.lean`](../../Proof/Composition.lean) | Sequential composition, resource framing, and run concatenation |
| [`Proof/Lowering.lean`](../../Proof/Lowering.lean) | Flat lowering, bidirectional trace correspondence, and logical action cost |
| [`Proof/Examples.lean`](../../Proof/Examples.lean) | Accepted programs, rejection cases, and noncommitting observations |
| [`Proof/Branch.lean`](../../Proof/Branch.lean) | Finite receive decisions, conservative sequencing embedding, graph correspondence and exact return semantics |
| [`Proof/EndpointImage.lean`](../../Proof/EndpointImage.lean) | Coverage of serialized graph addresses and independent replay of the image file |
| [`Proof/GraphMinimum.lean`](../../Proof/GraphMinimum.lean) | Minimum row count among equivalent finite endpoints, total relocation between them, and conditions for reversing and composing moves at one cut |
| [`Proof/LiveRevision.lean`](../../Proof/LiveRevision.lean) | Composition of partial resume tables, agreement across revision schedules, interpreter replay with live loans and exact dispatch counts on the installed arrays |
| [`Proof/Surface.lean`](../../Proof/Surface.lean) | Named source semantics, checked specialization, finite execution and exact source returns |
| [`Proof/SurfaceTyping.lean`](../../Proof/SurfaceTyping.lean) | All-arm source admission, specialization existence and preservation of source typing |
| [`Proof/SurfaceExecution.lean`](../../Proof/SurfaceExecution.lean) | Named actions, exact return values and owner histories across worker and driver changes |
| [SurfaceContext](../../Proof/SurfaceContext.lean) and [SurfaceRecovery](../../Proof/SurfaceRecovery.lean) | Source preservation, progress, minimal scalar contexts and exact recovery across consecutive trace segments |
| [SurfaceEdit](../../Proof/SurfaceEdit.lean) | Local edit admission, reuse of the installed cursor and the values needed to decide all edits |
| [EditWitness](../../Proof/EditWitness.lean), [SurfaceProposal](../../Proof/SurfaceProposal.lean) | A shortest common history that distinguishes two continuations, counting polls and host events, and its correspondence to named source observations |
| [`Proof/Delimited.lean`](../../Proof/Delimited.lean) | Fixed-answer control, one-shot use, safe discard, bounded return stacks and agreement with graph runs |
| [`Proof/ClosedContinuation.lean`](../../Proof/ClosedContinuation.lean) | Typed keys for live scalar values and reuse of specialized receive continuations |
| [`Proof/SharedReceive.lean`](../../Proof/SharedReceive.lean) | Lexical agreement, exact compact specialization, graph matching and address coverage |
| [`Proof/BranchLaws.lean`](../../Proof/BranchLaws.lean) | Finite branch composition/framing, bidirectional execution and conditional polling bounds |
| [`Proof/BranchMachine.lean`](../../Proof/BranchMachine.lean) | Executable graph replay and exact position correspondence |
| [`Proof/BranchExecution.lean`](../../Proof/BranchExecution.lean) | Coupled branching/lifetime execution, joint safety and terminal-release necessity |
| [`Proof/Conservativity.lean`](../../Proof/Conservativity.lean) | Sequencing embedding preserves composition, depth and exact coupled execution acceptance and rejection |
| [`Proof/FiniteReduction.lean`](../../Proof/FiniteReduction.lean) | Reduction after closing, per-site bounds and a cycling handler |
| [`Proof/FiniteTheory.lean`](../../Proof/FiniteTheory.lean) | Endpoint equations, separating reply sequences and exact input coverage |
| [`Proof/EndpointPair.lean`](../../Proof/EndpointPair.lean) | Dual session cuts, paired owner histories and disjoint holdings at arbitrary prefixes |
| [`Proof/PeerTests.lean`](../../Proof/PeerTests.lean) | Complete straight-line peer tests and the exact loss of release order |
| [`Proof/OwnerTests.lean`](../../Proof/OwnerTests.lean) | Compute a distinguishing test with at most one loan and a poll bound given by the first endpoint’s depth. [Vote example](../../examples/joins/ReleaseOrder.lean) |
| [`Proof/ContractComposition.lean`](../../Proof/ContractComposition.lean) | Conservative rule extensions, observation products and independent owner replays |
| [`Proof/PollingService.lean`](../../Proof/PollingService.lean) | Installed table dispatch counts, recurring replies and conditional time bounds |
| [`Proof/PortCost.lean`](../../Proof/PortCost.lean) | Poll counts and issued identities for full and packed ranked ports |
| [`Proof/EndpointTarget.lean`](../../Proof/EndpointTarget.lean), [`Proof/EndpointRender.lean`](../../Proof/EndpointRender.lean) | Graph-to-table position correspondence and emission of the five host-driven targets |
| [EndpointMemory](../../Proof/EndpointMemory.lean) | Read back decimal and binary rows from generated bytes, replay finite replies and recover named source returns |
| [EndpointABI](../../Proof/EndpointABI.lean), [EndpointText](../../Proof/EndpointText.lean), [EndpointWasm](../../Proof/EndpointWasm.lean) | Results and ordered reads of both exports for every counter and flag word in the generated fragments |
| [EndpointDriver](../../Proof/EndpointDriver.lean), [EndpointHost](../../Proof/EndpointHost.lean) | Finite source runs and exact read counts, joint admission with the owner, replacement across targets and recurring role prefixes |
| [`Proof/EndpointReplacement.lean`](../../Proof/EndpointReplacement.lean) | Unique continuation at a live address, same offers, bidirectional returns, same-reply prefix transport and joint loan-ledger histories |
| [`Proof/RelocationTable.lean`](../../Proof/RelocationTable.lean) | Complete enumeration of common committed routes, exact domain of certified addresses and source execution across any selected row |

### Values and ownership

| Source | Purpose |
| --- | --- |
| [RunnerBoundary](../../Proof/RunnerBoundary.lean), [ResourceFrame](../../Proof/ResourceFrame.lean) and [Argument](../../Proof/Argument.lean) | Evaluate a resource-bearing input, retain its caller's frame and derive exactly how many observation slots it needs on return |
| [Independent](../../Proof/Independent.lean) and [Service](../../Proof/Service.lean) | Compatibility and exact execution of local histories, order independence and tight service bounds |
| [KernelSites](../../Proof/KernelSites.lean) and [PhysicalCut](../../Proof/PhysicalCut.lean) | Separate worker and owner execution, progress at a common cut and the observations required for safe retirement |
| [KernelRelation](../../Proof/KernelRelation.lean) and [KernelAdequacy](../../Proof/KernelAdequacy.lean) | Representation changes through open terms, captured work, handlers and recursive definitions, including the limit imposed by arbitrary tests |
| [KernelJoint](../../Proof/KernelJoint.lean), [KernelSort](../../Proof/KernelSort.lean) and [KernelProjection](../../Proof/KernelProjection.lean) | Type pairs of open programs and recover both ordinary judgments |
| [KernelJointStack](../../Proof/KernelJointStack.lean) and [KernelJointInspect](../../Proof/KernelJointInspect.lean) | Recover the type of a captured stack or the next computation from the actual inspector |
| [KernelJointRun](../../Proof/KernelJointRun.lean) and [KernelFundamental](../../Proof/KernelFundamental.lean) | Derive contextual agreement, progress and worker replacement with a common owner |
| [KernelClients](../../Proof/KernelClients.lean) | Check changes to method tables locally and compare every ordinary caller through repeated changes |
| [KernelCache](../../Proof/KernelCache.lean) and [KernelCorrespondence](../../Proof/KernelCorrespondence.lean) | Derive the table behind each cached instruction, then relate the typed source to the moving worker and independent owner |
| [KernelReplacement](../../Proof/KernelReplacement.lean) | Characterize all callers and switches by testing changed methods in the original recursive environment |
| [KernelExperiments](../../Proof/KernelExperiments.lean) and [KernelInterception](../../Proof/KernelInterception.lean) | Preserve and reflect indexed observations under independent method choices and layout changes. Check the role of enclosing handlers |
| [KernelUniform](../../Proof/KernelUniform.lean) and [KernelDispatch](../../Proof/KernelDispatch.lean) | Recover ordinary typing and uniform representations, then separate private and public Boolean encodings |
| [OpenEvaluation](../../Proof/OpenEvaluation.lean) | Simultaneous substitution at execution, bounded type instantiation and exact worker costs under late inputs |
| [CallbackBudget](../../Proof/CallbackBudget.lean) and [BudgetImage](../../Proof/BudgetImage.lean) | Decide a finite allowance for every closed input and replay the result against an annotated utility |
| [KernelView](../../Proof/KernelView.lean) | Derive value equivalence from permitted operations and characterize it by typed clients |
| [KernelImage](../../Proof/KernelImage.lean) and [KernelConversion](../../Proof/KernelConversion.lean) | Transport sorts, guarded definitions and code through a representation relation |
| [KernelErasure](../../Proof/KernelErasure.lean) | Reuse a representation after linking and discard unobserved information at active and suspended cuts |
| [KernelLayout](../../Proof/KernelLayout.lean) and [KernelMigration](../../Proof/KernelMigration.lean) | Derive target types from a value encoding and replace cached workers across independent owner histories |
| [KernelFusion](../../Proof/KernelFusion.lean) | Fuse successive layout changes between commands and bound the number of conversions |
| [RecursiveRelation](../../Proof/RecursiveRelation.lean), [RecursiveBodies](../../Proof/RecursiveBodies.lean) and [RecursiveReturn](../../Proof/RecursiveReturn.lean) | Local dependencies, greatest admissible relations, nested substitution and same-index conversion |
| [RecursiveObservation](../../Proof/RecursiveObservation.lean) and [RecursiveKernel](../../Proof/RecursiveKernel.lean) | Finite command tests, uniqueness and a silent evaluator cycle |
| [KernelBind](../../Proof/KernelBind.lean) and [KernelReturns](../../Proof/KernelReturns.lean) | Exact continuation tests at reachable returns and separation after a blocked poll |
| [KernelSilent](../../Proof/KernelSilent.lean), [Inspection](../../Proof/Inspection.lean) and [KernelInspection](../../Proof/KernelInspection.lean) | Owner events during evaluation, recovery of read-only tests and the limit of immediate observation |
| [NormalizedWorker](../../Proof/NormalizedWorker.lean) and [KernelWorker](../../Proof/KernelWorker.lean) | A bounded normalizer and dispatcher with a simulation on ordinary kernel nodes |
| [KernelBindRank](../../Proof/KernelBindRank.lean) and [KernelDelay](../../Proof/KernelDelay.lean) | Exact bounds across a return, arbitrary finite ranks and unbounded recursion |
| [KernelEntry](../../Proof/KernelEntry.lean) and [KernelStartup](../../Proof/KernelStartup.lean) | Supply evaluated arguments or run preparation, then enter an open body and recover its obligations through changes of layout |
| [KernelSchedule](../../Proof/KernelSchedule.lean) | Compare finite I/O histories and owner state at each pause, resume across repeated worker changes and bound the remaining source steps at a return |
| [KernelInstallation](../../Proof/KernelInstallation.lean) | Derive the table from source acceptance and prove agreement with the live worker on I/O, settlement and returned values |
| [KernelArtifact](../../Proof/KernelArtifact.lean) | Run decoded drivers across partial address maps and relate their returns and owner histories to the named source |
| [ReleaseSlots](../../Proof/ReleaseSlots.lean) | Derive the exact slot kinds needed by the guarded driver across all checked worker changes from one complete symbolic path |
| [`Proof/RecursiveFunctions.lean`](../../Proof/RecursiveFunctions.lean), [`Proof/RecursiveSubstitution.lean`](../../Proof/RecursiveSubstitution.lean) | Open value substitution, polymorphic type safety, deterministic recursion and a counterexample to unconditional fixed-point unfolding |
| [`Proof/Ownership.lean`](../../Proof/Ownership.lean), [`Proof/Ground.lean`](../../Proof/Ground.lean), [`Proof/Principal.lean`](../../Proof/Principal.lean) | Prefix custody, grounded projection progress and exact constructor schemes |
| [`Proof/LexicalOwnership.lean`](../../Proof/LexicalOwnership.lean) | Residual inference and realization for nested bindings, token conservation and exact erasure of lexical exit checks |
| [OwnedContext](../../Proof/OwnedContext.lean) and [CloseCut](../../Proof/CloseCut.lean) | Guarded substitution under binds and handlers, exact custody at each prefix and the session obligation saved on either side of a close |
| [SourceArgument](../../Proof/SourceArgument.lean), [SourceBody](../../Proof/SourceBody.lean), [SourceControl](../../Proof/SourceControl.lean) | Lexical transfer, annotated body checking and coverage of handlers, resets and policies |
| [SourceSubstitution](../../Proof/SourceSubstitution.lean), [SourceFrame](../../Proof/SourceFrame.lean), [SourceFraming](../../Proof/SourceFraming.lean) | Open substitution, saved answer holes and the same caller frame through recursive definitions |
| [SourceReduction](../../Proof/SourceReduction.lean), [SourceExecution](../../Proof/SourceExecution.lean), [SourceMachine](../../Proof/SourceMachine.lean) | Direct source progress and preservation, inspection in both directions and exact finite source histories |
| [SourceStep](../../Proof/SourceStep.lean), [SourceEntry](../../Proof/SourceEntry.lean), [SourceSoundness](../../Proof/SourceSoundness.lean) | Compatible closure, derived entry and the named caller’s resources at each prefix |
| [SourceRelation](../../Proof/SourceRelation.lean), [SourceCoherence](../../Proof/SourceCoherence.lean) | Comparison under related representations, uniqueness of entry and agreement on refusals and replies |
| [SourceExamples](../../Proof/SourceExamples.lean), [SourceSelection](../../Proof/SourceSelection.lean) | Stop and retry on either side of close, and a type choice that changes a Boolean result |
| [SourceType](../../Proof/SourceType.lean), [SourceGuard](../../Proof/SourceGuard.lean), [SourceMode](../../Proof/SourceMode.lean), [SourceFormation](../../Proof/SourceFormation.lean) | Formation, guarding, least recursive usage and substitution under binders |
| [SourceErasure](../../Proof/SourceErasure.lean), [SourceExposure](../../Proof/SourceExposure.lean), [SourceBound](../../Proof/SourceBound.lean) | Call shapes, conversion at the outer constructor and named membership evidence |
| [SourceSyntax](../../Proof/SourceSyntax.lean), [SourceFunction](../../Proof/SourceFunction.lean), [SourceValueSub](../../Proof/SourceValueSub.lean), [SourceInversion](../../Proof/SourceInversion.lean) | Annotated pure syntax, specialization, value substitution and inversion at a call |
| [SourcePreservation](../../Proof/SourcePreservation.lean), [SourceFunctionSoundness](../../Proof/SourceFunctionSoundness.lean), [SourceClosing](../../Proof/SourceClosing.lean) | Preservation, progress, exact demand, call counts and relational closing substitutions |
| [SourceArguments](../../Proof/SourceArguments.lean), [SourceInvocation](../../Proof/SourceInvocation.lean) | Typed projections of ordinary values, entry in a saved context and delivery to the runner |
| [SourceOpaque](../../Proof/SourceOpaque.lean), [SourceOrigin](../../Proof/SourceOrigin.lean), [SourceTransfer](../../Proof/SourceTransfer.lean) | Open reduction with opaque handles, selection of the returned owner and preservation of the caller |
| [SourceCalls](../../Proof/SourceCalls.lean), [SourceDelivery](../../Proof/SourceDelivery.lean) | Rejected bounds, divergent calls, distinct descriptors and both placements of a session close |
| [`Proof/OwnershipPlan.lean`](../../Proof/OwnershipPlan.lean), [`Proof/OwnedSurface.lean`](../../Proof/OwnedSurface.lean) | Compositional symbolic ownership, residual reconstruction, exact release cost and checked erasure of named moves |
| [`Proof/RecursionErasure.lean`](../../Proof/RecursionErasure.lean) | Exact call counts and returned values under type erasure in both directions |
| [PureRelation](../../Proof/PureRelation.lean) and [CallbackClients](../../Proof/CallbackClients.lean) | Relational substitution for all unrestricted recursive System F typing rules and a necessary and sufficient single-call test for reusable polymorphic values |
| [CallbackFactory](../../Proof/CallbackFactory.lean) and [UtilityProfile](../../Proof/UtilityProfile.lean) | Acquisition and invocation cost in every typed pure client, with a source-bound profile for every admitted utility |
| [`Proof/PolymorphicUsage.lean`](../../Proof/PolymorphicUsage.lean), [`Proof/UsageCut.lean`](../../Proof/UsageCut.lean), [`Proof/UsagePreservation.lean`](../../Proof/UsagePreservation.lean) | Mixed usage across type instantiations, exact joint demand at substitution and preservation at each source step |
| [`Proof/SymbolicReduction.lean`](../../Proof/SymbolicReduction.lean), [`Proof/ParametricIdentity.lean`](../../Proof/ParametricIdentity.lean) | Bidirectional evaluation on opaque inputs, ownership of the returned input and exact call cost |
| [`Proof/SymbolicEvaluator.lean`](../../Proof/SymbolicEvaluator.lean), [`Proof/PureCode.lean`](../../Proof/PureCode.lean), [`Proof/PureImage.lean`](../../Proof/PureImage.lean), [`Proof/UsageExamples.lean`](../../Proof/UsageExamples.lean) | Executable finite certificates, recovery of every fixed elaboration, checked direct expression and recursion and alias witnesses |

### Handlers and sessions

| Source | Purpose |
| --- | --- |
| [KernelSource](../../Proof/KernelSource.lean), [KernelSubstitution](../../Proof/KernelSubstitution.lean), [KernelCapture](../../Proof/KernelCapture.lean) and [KernelReduction](../../Proof/KernelReduction.lean) | Open effect sites, saved continuations, ordinary reduction, progress and preservation |
| [KernelInspect](../../Proof/KernelInspect.lean), [KernelRunner](../../Proof/KernelRunner.lean), [KernelTrace](../../Proof/KernelTrace.lean) and [KernelExecute](../../Proof/KernelExecute.lean) | Executable decisions and their agreement with the transition rules throughout a schedule |
| [KernelHost](../../Proof/KernelHost.lean), [KernelFrame](../../Proof/KernelFrame.lean), [KernelPolicy](../../Proof/KernelPolicy.lean) and [KernelBounds](../../Proof/KernelBounds.lean) | Physical loans, caller resources, control policies and bounded specialization |
| [Installed](../../Proof/Installed.lean), [StagedExecution](../../Proof/StagedExecution.lean), [KernelCompile](../../Proof/KernelCompile.lean) and [KernelRefinement](../../Proof/KernelRefinement.lean) | Project a source residual to a numeric table and reconstruct its execution through checked replacements |
| [`Proof/HandlerCut.lean`](../../Proof/HandlerCut.lean) | Value-dependent endpoint substitution, exact replacement on reachable physical states and affine session capture |
| [`Proof/EffectHandler.lean`](../../Proof/EffectHandler.lean) | Deep and shallow dispatch on well-founded operation trees, early exit obligations and exact replacement of a closed endpoint |
| [`Proof/HandlerObservation.lean`](../../Proof/HandlerObservation.lean), [`Proof/HandlerTests.lean`](../../Proof/HandlerTests.lean), [`Proof/PendingClients.lean`](../../Proof/PendingClients.lean) | Ordinary discard and one-use observations under replacement stacks, separating clients and the empty-answer boundary |
| [`Proof/HandlerContraction.lean`](../../Proof/HandlerContraction.lean), [`Proof/HandlerPaths.lean`](../../Proof/HandlerPaths.lean), [`Proof/HandlerQueries.lean`](../../Proof/HandlerQueries.lean) | Removing later unanswerable requests, constructing a separating client for single paths, and absorbing a branch after withdrawal |
| [Scheduled handlers](../../Proof/ScheduledHandlers.lean), [sequential composition](../../Proof/ScheduledSequence.lean) | Typed position tests, exact one-way report size and composition of independently compiled branch and sequence receipts |
| [`Proof/OpenHandler.lean`](../../Proof/OpenHandler.lean) | Open frame substitution, one-shot clause exits, forwarding, erasure and checked endpoint extraction for immediate handlers |
| [`Proof/SavedStack.lean`](../../Proof/SavedStack.lean) | Composition of typed saved stacks, dispatcher correspondence and extraction with source obligations |
| [`Proof/HandlerProtocol.lean`](../../Proof/HandlerProtocol.lean), [`Proof/ProtocolOrbit.lean`](../../Proof/ProtocolOrbit.lean) | Peer action order across a one-shot resume, exact decision on a deterministic protocol and shortest distinguishing tails |
| [`Proof/SessionTrace.lean`](../../Proof/SessionTrace.lean), [`Proof/SessionPeer.lean`](../../Proof/SessionPeer.lean) | Return-sensitive bind, typed peer synthesis and the exact observations available at closed and live finite binary cuts |
| [Global sessions](../../Proof/GlobalSession.lean) | Projection from global formation, passive choices, local guards, binary duality and progress for finite Boolean peers |
| [`Proof/SessionComposition.lean`](../../Proof/SessionComposition.lean) | Recovering a live cut from the word, a closing continuation sufficient for all component tests, and a synthesized distinguishing peer |
| [`Proof/EndpointBehavior.lean`](../../Proof/EndpointBehavior.lean), [`Proof/BehavioralRelocation.lean`](../../Proof/BehavioralRelocation.lean), [`Proof/ObservationDepth.lean`](../../Proof/ObservationDepth.lean) | Finite endpoint behavior, the tight test depth for host equivalence, and the exact common-path domain of cross-image relocation |
| [Withdrawal routes](../../Proof/WithdrawalRoutes.lean), [composition](../../Proof/WithdrawalCompose.lean) | Exact discard comparison for finite mixed schedules with one unanswerable request, and separate composition across choice and sequencing |
| [Mixed withdrawals](../../Proof/MixedWithdrawal.lean), [typed tests](../../Proof/HandlerPathTest.lean), [witnesses](../../Proof/WithdrawalWitnesses.lean), [Set Cover](../../Proof/WithdrawalSetCover.lean) | Exact comparison for finite mixed replies, executable counterexamples, tight evidence and publication bounds, and the cost of selecting the smallest set of witnesses |
| [Callback cuts](../../Proof/CallbackCuts.lean), [separating tests](../../Proof/CallbackLanguages.lean), [recognizer](../../Proof/HandlerRecognizer.lean), [graph comparison](../../Proof/CallbackGraphSearch.lean), [unfoldings](../../Proof/CallbackUnfolding.lean) | Ordinary discard on unfinished and returning words, finite installation on recurring requests, and executable comparison for answerable request graphs. [Replacement](../../Proof/CallbackReplacement.lean) checks shared pending paths and constructs literal observers from the replies they use. |

### Linked programs

| Source | Purpose |
| --- | --- |
| [Recorded host calls](../../Proof/CallHistory.lean) and [joint intervals](../../Proof/CallWindow.lean) | Preserve calls across every prefix, locate the first invalid poll, check completed calls against the linked source and identify both local calls at the first timing gap |
| [Finite protocol storage](../../Proof/PortStorage.lean) and [client rendering](../../Proof/PortTarget.lean) | Peak simultaneous input ranks, exact replay of direct replies and agreement of offer fields after moves, retries and commits |
| [Service entry](../../Proof/PortEntry.lean) and [live buffers](../../Proof/PortFrames.lean) | Distinct addressed transfers, preservation of initial words, custody through completion and exact peak occupancy of the generated cell bank |
| [Protocol progress](../../Proof/PortProgress.lean) | One returning run characterizes recovery at every local cut, with exact event counts and a continuation through the projected host calls |
| [Linked continuations](../../Proof/PortContinuation.lean) | Causal closure of aligned histories admits a schedule with the prescribed messages, residual credits and original participant results |
| [Joint execution](../../Proof/PortMatchHistory.lean) | Causal closure characterizes the aligned histories of one run. Static dispatch realizes each interval with one call per commit or retry |
| [Recovery cost](../../Proof/PortRecoveryRun.lean) | Exact remaining event budget, agreement of shortest runs on final cursors and projection of every prefix to the direct register machine |
| [Linked exchanges](../../Proof/PortExchange.lean) | Agreement of both participant projections with the graph edge number, uniqueness per role and the [guard](../../Proof/PortTarget.lean) before rank validation |
| [Retirement histories](../../Proof/PortReceiptReplay.lean), [joint demands](../../Proof/PortCapacity.lean), [region updates](../../Proof/PortRegions.lean), [online tables](../../Proof/PortMonitor.lean), [repeated events](../../Proof/PortBatch.lean) and [decoder reuse](../../Proof/PortTransfer.lean) | Exact survival after any admitted continuation, including ambiguous retirements, and coverage of the original decoder rows |
| [Report extension](../../Proof/PortExtension.lean), [groups](../../Proof/PortGroups.lean), [ambiguous survivors](../../Proof/PortSurvivor.lean), [disjoint sums](../../Proof/PortPacking.lean), [component splits](../../Proof/PortComponents.lean) and [recovery](../../Proof/PortRecovery.lean) | Every successful switch agrees with replay. Fixed reads suffice for all cuts and are necessary for grouped changes. For component schedules the available disjoint sums and covering bounds characterize success independently of row order. |
| [Recurring roles](../../Proof/Role.lean), [composition](../../Proof/RoleNetwork.lean), [replacement](../../Proof/RoleChange.lean) | Session shape, invariant restoration, offer preservation for every finite prefix, repeatable schedules and the exact set of safe resume addresses |
| [RoleSites](../../Proof/RoleSites.lean) | One accepted cut for every compatible ordering, including dispatch cost and worker changes |
| [Role execution](../../Proof/RoleExecution.lean) and [recording reader](../../Proof/RoleRecording.lean) | Source, table and owner agreement across turns, release permission after terminal deliveries and replay of the recorded inputs |
| [Observation](../../Proof/Observation.lean), [history](../../Proof/History.lean), [realizability](../../Proof/Realizability.lean), [synchronization](../../Proof/Synchronization.lean) and [decomposition](../../Proof/Decomposition.lean) | Exact deterministic implementation, composition and local memory requirements |
| [Observer search](../../Proof/ObserverSearch.lean) and [round rules](../../Proof/RoundObservation.lean) | Greatest ranked simulation, complete finite synthesis and a one-bit implementation for each observer of a shared prize |
| [Coordinated close](../../Proof/RoundCoordination.lean) | When a fixed message can decide a mandatory round, what it must distinguish and how a refusal preserves the round |
| [Program](../../Proof/RoleProgram.lean), [alignment](../../Proof/RoleAlignment.lean), [cursor](../../Proof/RoleCursor.lean), [simulation](../../Proof/RoleSimulation.lean) and [kernel](../../Proof/RoleKernel.lean) | Guarded recurrence, finite and infinite observations and live changes |
| [Separation](../../Proof/RoleSeparation.lean) and [memory](../../Proof/RoleMemory.lean) | Finite control, exact owner history and identity visibility |
| [Role projections](../../Proof/RoleProjection.lean) | Exact comparison of a locally checked prefix with a rendezvous or FIFO schedule using committed length and incoming bits |
| [Joint histories](../../Proof/RoleCut.lean) and [recorded roles](../../Proof/RoleComposition.lean) | Existence and refusal for independently recorded prefixes, least uniform bit capacity, exact remaining queues and local execution through cleanup |
| [Frame receipts](../../Proof/RoleReceipts.lean) | Reconstruction of admissions and terminals from calls and cumulative block counts for a dedicated slot, conservation of physical blocks and exact release permission |
| [Loan inference](../../Proof/LoanInference.lean) | Existence of a fixed table for overlapping requests, possible and required assignments, and installed release permission at every measured cut |
| [Pure reductions](../../Proof/RoleReduction.lean) | Equality on all arguments by checking the inputs each output reads, and exact conditions for preserving its expansion bound under every substitution |
| [Service contracts](../../Proof/RoleContract.lean) | Finite law checking and reuse of client proofs for services started under the same contract |
| [Live service changes](../../Proof/ServiceChange.lean) | Exact domain of transfers that preserve a partial request or decided reply, and contract histories for every finite sequence of polls and replacements |
| [Local changes](../../Proof/RoleLive.lean) during a [linked series](../../Proof/RoleNetwork.lean) | Every member can change between polls while retaining the original offers and the transfers of the projected schedule |
| [Recurring queues](../../Proof/RoleFIFO.lean) and [capacity changes](../../Proof/RoleResize.lean) | Exact feasibility at every positive horizon, bit delivery, committed poll count and an exact test for a fixed resize with a full future turn |
| [First turn](../../Proof/RoleBudget.lean), [least bound](../../Proof/RoleMinimum.lean), [kernel worker](../../Proof/RoleWorker.lean) | Exact consecutive reduction count for a checked role, including live replacement and stable result observations |
| [Recurring address sharing](../../Proof/RoleCompact.lean) | Poll histories, exact equivalence and a lower bound on the number of address values for a given set of host observations |
| [Exact role state](../../Proof/RoleHistory.lean) | Tagged relocation, preservation of both source runs and an address-by-address lower bound on memory |
| [`Proof/Link.lean`](../../Proof/Link.lean) | Joint run equivalence, local source returns, wire costs and independent reordering |
| [`Proof/Wiring.lean`](../../Proof/Wiring.lean) | Every compatible complete slot matching selects the certified peer identities |
| [Discovery](../../Proof/Discovery.lean) | Least protected sets, exact composition, reduction to one representative per kind, generation replay and interleaving of checked pairs |
| [Barriers](../../Proof/DiscoveryBarrier.lean) and [batch replay](../../Proof/DiscoveryHandoff.lean) | Two extremal rosters, disjoint alternative assignments, minimum participation in fixed waits and preservation across every permitted prefix |
| [`Proof/LinkSchedule.lean`](../../Proof/LinkSchedule.lean) | All legal commitment prefixes, final results across schedules, and exact replay for replacing one role with its peers fixed |
| [`Proof/ConcurrentRun.lean`](../../Proof/ConcurrentRun.lean), [`Proof/BufferedLink.lean`](../../Proof/BufferedLink.lean), [`Proof/BufferedSchedule.lean`](../../Proof/BufferedSchedule.lean) | Independent enqueues and dequeues, per-role replay, queue contents and final results across schedules |
| [`Proof/QueuedContexts.lean`](../../Proof/QueuedContexts.lean) | Typed finite test peers, bounded FIFO schedules and contextual completeness at an installation cut |
| [`Proof/QueueWord.lean`](../../Proof/QueueWord.lean), [`Proof/BufferedCut.lean`](../../Proof/BufferedCut.lean), [`Proof/BufferCapacity.lean`](../../Proof/BufferCapacity.lean), [`Proof/BufferedCheck.lean`](../../Proof/BufferedCheck.lean) | Reachable positions, live role and queue replacement, and the least uniform capacity of a returning room |
| [`Proof/BufferPlacement.lean`](../../Proof/BufferPlacement.lean) | What must change at a deadlock, every minimal allocation of message slots, and feasibility under any monotone cost |

### Changes during play

| Source | Purpose |
| --- | --- |
| [`Proof/Repair.lean`](../../Proof/Repair.lean), [`Proof/RepairCode.lean`](../../Proof/RepairCode.lean) | [Packet requirements](../../realization/repair.md), supply contexts, representation by mandatory facts and exact branch traces |
| [`Proof/Splice.lean`](../../Proof/Splice.lean) | [Instruction boundaries](../../realization/splice.md), partial step equivalence, conserved actions, indexed reads and ownership across repeated moves |
| [`Proof/Sundial.lean`](../../Proof/Sundial.lean) | [Deadline evidence](../../realization/sundial.md), changing cutoffs, fragment transfer and direct execution |
| [`Proof/Mist.lean`](../../Proof/Mist.lean) | [Hidden outcomes](../../realization/mist.md), observation policies, bounded rejection, field selection and directed limits. |
| [`Proof/Gybe.lean`](../../Proof/Gybe.lean) | [Private requests](../../realization/gybe.md), publication bounds, context and the exact limit condition. |
| [`Proof/Pennant.lean`](../../Proof/Pennant.lean) | [One marker stream](../../realization/pennant.md), observation windows, linking, rigidity and optimal public progress |
| [`Proof/Tether.lean`](../../Proof/Tether.lean) | [Two probes](../../realization/tether.md), inverse criterion, matching with arbitrary menus and exact marker density |
| [`Proof/Castoff.lean`](../../Proof/Castoff.lean) | [Exposure](../../realization/castoff.md), least dependencies, cut projection and private activation |
| [`Proof/Roam.lean`](../../Proof/Roam.lean) | [Moving permissions](../../realization/roam.md), exact monitor state and class-dependent vetoes |
| [`Proof/Berth.lean`](../../Proof/Berth.lean) | [Local permissions](../../realization/berth.md), contextual equivalence, least probe scope and independent placement |
| [`Proof/Travel.lean`](../../Proof/Travel.lean) | [Live stores](../../realization/travel.md), exact exchange costs, prefix coverage and client refinement |
| [`Proof/ChainStorage.lean`](../../Proof/ChainStorage.lean) | [Static allocation](../../realization/chain-mail.md), independent address choices and rigidity |
| [`Proof/SplitWork.lean`](../../Proof/SplitWork.lean) | [Residual work](../../realization/slot-mail.md), policy changes, composition and exact finite traces |
| [`Proof/OrderMail.lean`](../../Proof/OrderMail.lean) | [FIFO replies](../../realization/order-mail.md), closure, service and universal migration |
| [`Proof/TraceMail.lean`](../../Proof/TraceMail.lean) | [Repeated replies](../../realization/trace-mail.md), positive evidence, trace equality, composition and service |
| [`Proof/CyclicMail.lean`](../../Proof/CyclicMail.lean) | [Replies with feedback](../../realization/cyclic-mail.md), suppression, synthesis and arbitrary mixtures |
| [`Proof/DecisionMail.lean`](../../Proof/DecisionMail.lean) | [Ranked replies](../../realization/decision-mail.md), finite evidence, ordered replay, synthesis and conditional progress |
| [`Proof/Tiller.lean`](../../Proof/Tiller.lean) | [Overlapping permits](../../realization/tiller.md), private vote collection, replacement and word compilation |
| [`Proof/Vane.lean`](../../Proof/Vane.lean) | [Withdrawal](../../realization/vane.md), future observations, route changes and exposure masks |
| [`Proof/Halyard.lean`](../../Proof/Halyard.lean) | [Simultaneous loans](../../realization/halyard.md), sharp slot bounds, fixed assignment and online word operations |
| [`Proof/Pelorus.lean`](../../Proof/Pelorus.lean) | [Closed filters](../../realization/pelorus.md), minimum conditional masks and direct word costs |
| [`Proof/Parallax.lean`](../../Proof/Parallax.lean) | [Readiness](../../realization/parallax.md), residual distinctions, shortest completions and exact word costs |
| [`Proof/Canopy.lean`](../../Proof/Canopy.lean) | [In-place selection](../../realization/canopy.md), direct writes, current tickets and eventual installation |
| [`Proof/Spindle.lean`](../../Proof/Spindle.lean) | [Slot dependencies](../../realization/spindle.md), local encodings, capture, erasure and block compilation |
| [`Proof/Trestle.lean`](../../Proof/Trestle.lean) | [Snapshot transfers](../../realization/trestle.md), visibility, retirement and exact register execution |
| [`Proof/Mooring.lean`](../../Proof/Mooring.lean) | [Admission masks and untagged data](../../realization/mooring.md), staged row selection, resumed execution and exact operations |
| [`Proof/Ferry.lean`](../../Proof/Ferry.lean) | [Typed mask programs](../../realization/ferry.md), flat table addressing, postfix lowering and exact execution traces |
| [`Proof/Wake.lean`](../../Proof/Wake.lean) | [Partial evidence](../../realization/wake.md), residual equivalence, exact publication, direct traces and lifetime |
| [`Proof/Horizon.lean`](../../Proof/Horizon.lean) | [Persistent streams](../../realization/horizon.md), fusion, exact loads, adaptive lower bound and lifetime |
| [`Proof/Transit.lean`](../../Proof/Transit.lean) | [Delayed conversion](../../realization/current.md), host projection, resumption and payload requests |
| [`Proof/Weave.lean`](../../Proof/Weave.lean) | [Independent endpoints](../../realization/weave.md), exact execution, rejection, replacement and per-endpoint reads |
| [`Proof/QueuedReplacement.lean`](../../Proof/QueuedReplacement.lean), [`Proof/QueuedReports.lean`](../../Proof/QueuedReports.lean), [`Proof/ReportCollection.lean`](../../Proof/ReportCollection.lean) | Open-role substitution in bounded rooms, exact FIFO prefix requirements, and terminating collection with checked disclosure costs |
| [`Proof/Disclosure.lean`](../../Proof/Disclosure.lean) | Exact conditions for progress reported by other roles to establish a sender's commitment at a held receiver |
| [`Proof/RoleGuard.lean`](../../Proof/RoleGuard.lean), [`Proof/RolePublishers.lean`](../../Proof/RolePublishers.lean), [`Proof/RolePlacement.lean`](../../Proof/RolePlacement.lean) | Exact open replacement condition, existence of finite certificates, minimum current counts, direct comparison traces and simultaneous changes of roles and slots |
| [`Proof/LeastCut.lean`](../../Proof/LeastCut.lean), [`Proof/RoleFormula.lean`](../../Proof/RoleFormula.lean), [`Proof/RoleComparison.lean`](../../Proof/RoleComparison.lean), [`Proof/RoleBranches.lean`](../../Proof/RoleBranches.lean), [`Proof/RolePairs.lean`](../../Proof/RolePairs.lean) | Least compatible FIFO cuts, uniform choice, exact comparison under lower reports, ordered test traces and tight branch size for independent pairs |
| [`Proof/ReportKernel.lean`](../../Proof/ReportKernel.lean), [`Proof/ReportSearch.lean`](../../Proof/ReportSearch.lean), [`Proof/ReportSpace.lean`](../../Proof/ReportSpace.lean), [`Proof/ReportTable.lean`](../../Proof/ReportTable.lean) | Least independent reports, decision procedures for a request and for all future functions, split recovery and direct table reads |
| [`Proof/ReportExchange.lean`](../../Proof/ReportExchange.lean), [`Proof/ReportMenus.lean`](../../Proof/ReportMenus.lean) | Exact tests for repeated exchanges, direct selection and the least reports for a family of choices |

### Requests and release

| Source | Purpose |
| --- | --- |
| [`Proof/LoanObservation.lean`](../../Proof/LoanObservation.lean) | Ground equivalence through returned handles and successful-poll counts with at most one input on loan |
| [`Proof/LoanFrontier.lean`](../../Proof/LoanFrontier.lean) | Necessary and sufficient per-request release information at a finite endpoint cut, composition, installation and layout relocation |
| [`Proof/RetryPolicy.lean`](../../Proof/RetryPolicy.lean), [`Proof/RetryEntry.lean`](../../Proof/RetryEntry.lean), [`Proof/CutoverProgress.lean`](../../Proof/CutoverProgress.lean), [`Proof/RetryRequest.lean`](../../Proof/RetryRequest.lean), [`Proof/RetryWitness.lean`](../../Proof/RetryWitness.lean) | Exact retry bounds, the local test for adding handoffs, and policy-file decisions with checked finite paths or repeatable positive cycles |
| [`Proof/Lifetime.lean`](../../Proof/Lifetime.lean) | Executable loan ledger, trace safety, and terminal-event necessity |
| [`Proof/ControlCustody.lean`](../../Proof/ControlCustody.lean) | Control references, exact physical hand-back and distinguishable parked states |
| [`Proof/LoanAuthority.lean`](../../Proof/LoanAuthority.lean), [`Proof/AdmissionProtocol.lean`](../../Proof/AdmissionProtocol.lean), [`Proof/AdmissionEvidence.lean`](../../Proof/AdmissionEvidence.lean), [`Proof/AdmissionChange.lean`](../../Proof/AdmissionChange.lean) | Guard reuse across live edits, release from independent permission reports, physical lifetime refinement, reachable counterexamples and the reporting bound |
| [`Proof/Issuer.lean`](../../Proof/Issuer.lean), [`Proof/IssuerExecution.lean`](../../Proof/IssuerExecution.lean) | Exact borrowing routes from delivered-grant tests, their composition boundary, and physical replay for a selected Go issuer |
| [`Proof/Exclusion.lean`](../../Proof/Exclusion.lean), [`Proof/ExclusionInterface.lean`](../../Proof/ExclusionInterface.lean), [`Proof/ExclusionExecution.lean`](../../Proof/ExclusionExecution.lean) | Exact range observations, minimum adaptive worst-case cost, separately compiled interfaces and retained reservations through process death |
| [`Proof/ExclusionAcquisition.lean`](../../Proof/ExclusionAcquisition.lean) | Exact feasibility and minimum worst-case probes across serial range orders, including arbitrary partial acquisitions |
| [`Proof/Retirement.lean`](../../Proof/Retirement.lean) | Exact order characterization of existing finite ledger runs |
| [`Proof/ReleaseCuts.lean`](../../Proof/ReleaseCuts.lean) | Owner projections, necessary and sufficient foreign prefixes and unsealed-prefix impossibility |
| [`Proof/ReleasePlan.lean`](../../Proof/ReleasePlan.lean) | Sparse table compilation, independent counter support and residual checks across handoff |
| [`Proof/ReleaseCost.lean`](../../Proof/ReleaseCost.lean) | Matching lower and upper bounds on adaptive reads per passing release |
| [`Proof/CausalCut.lean`](../../Proof/CausalCut.lean), [`Proof/CausalSchedule.lean`](../../Proof/CausalSchedule.lean) | Least causal prefix evidence and exact reachability of bounded consistent cuts given a complete schedule |
| [`Proof/CausalRelease.lean`](../../Proof/CausalRelease.lean), [`Proof/CausalChoice.lean`](../../Proof/CausalChoice.lean) | Exact adaptive certificates, shortest offline selection, original ledger correspondence, and least stale authorization after a prerequisite change |
| [`Proof/CausalCover.lean`](../../Proof/CausalCover.lean), [`Proof/CausalExample.lean`](../../Proof/CausalExample.lean) | Set-cover encoding and impossibility of a single pointwise-optimal checker on a three-lane graph |
| [`Proof/Execution.lean`](../../Proof/Execution.lean) | Coupled source/loan preservation, exact trace checking, and lowering correspondence |
| [`Proof/Progress.lean`](../../Proof/Progress.lean) | Polling budgets, prefix composition, conditional completion, and charge bounds |

### Host operations

| Source | Purpose |
| --- | --- |
| [`Proof/HostObservation.lean`](../../Proof/HostObservation.lean), [`Proof/ProtocolOperations.lean`](../../Proof/ProtocolOperations.lean) | iox classification and progress, HTTP/2 credit, WebSocket masking, QUIC integer width selection, decoding and borrowed byte fields |
| [`Proof/QUICPrefix.lean`](../../Proof/QUICPrefix.lean) | Substitution tests for a buffered QUIC integer, unread-suffix observations, and optimal checkpoints for unrestricted and application-specific inputs |
| [Proof/QUICVote.lean](../../Proof/QUICVote.lean) | Exact ballot observation, work across credited grants, and the least work for attempts that lose the unpublished vote |
| [Proof/CursorReceipt.lean](../../Proof/CursorReceipt.lean) | Exact message count, periodicity and the owner observations sufficient for an optimal field-end receipt |
| [Proof/RingCursor.lean](../../Proof/RingCursor.lean) | Ring-slot bound, arithmetic encoder and decoder, and the auxiliary owner state required to retain an optimal end alphabet |
| [`Proof/WebSocketText.lean`](../../Proof/WebSocketText.lean), [`Proof/WebSocketResidual.lean`](../../Proof/WebSocketResidual.lean), [`Proof/WebSocketReceiver.lean`](../../Proof/WebSocketReceiver.lean) | RFC text grammar, scan cost, fixed-width frame admission and exact recovery for completion or payload publication |
| [`Proof/StreamRetirement.lean`](../../Proof/StreamRetirement.lean) | Linux CQE flags, completion operands, callback order and refinement into the loan ledger |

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
