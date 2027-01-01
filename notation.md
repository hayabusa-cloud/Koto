# Koto Notation

Use these tables to read the [kernel judgment](kernel.md) and its rules. The [grammar](syntax.md) defines which expressions belong to the language.

## Reading a judgment

Every symbol has a declared sort and level. A compact judgment expands to the full judgment `J_K` or to one of its defined projections. For example, in `Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'`, the two resource rows show what the role owns before and after evaluating `e`. The other parts of the judgment must be recoverable from the enclosing rule. Rule identifiers are stable.

The sections below define typing and reduction notation, composition, branch joins, endpoint control, resource and session transitions, and the obligations retained by a suspension. They also specify binding, precedence and abbreviation expansion. The companion tables define handler and runner notation, closing substitutions, endpoint observations, operational equivalence, and target mappings. Auxiliary forms expand before typing. A session action gets its annotation from its typing derivation. Each new operator needs a definition in the existing planes that preserves their distinctions. [Abbreviations and session actions](syntax.md#i13--sugar)

## 0  Levels

```text
Level_K =
  Object_K
  ⊎ Meta_K
  ⊎ Proof_K
  ⊎ Realization_K
  ⊎ Target_K
  ⊎ Prose_K
```

A symbol that contributes to semantics belongs to one of the first five levels. Give its sort, level, and expansion. `Prose_K` covers headings, labels, explanations, and reports of results. A rule or definition supplies the semantics that the prose describes.

## 1  Core Symbol Ledger

| Symbol | Sort | Level | Reading |
|--------|------|-------|---------|
| `Γ` | context row | Meta_K | unrestricted value assumptions |
| `Δ` | effect row | Meta_K | visible operation demand and handler coverage |
| `Θ, Θ'` | linear resource row | Meta_K | owned authorities before and after the term |
| `χ` | modal/coeffect row | Meta_K | ambient requirements, observations, worlds, and Kripke evidence |
| `Σ` | session frontier | Meta_K | role-local protocol state |
| `Σ₀⇒Σ₁` | session-frontier transformer | Meta_K | checked protocol state before and after a term; singleton `Σ` is current or identity |
| `Μ, μ, μ'` | runner-memory witness | Realization_K | finite materialization evidence for one run |
| `Φ` | proof-obligation row | Proof_K | temporal, fairness, preservation, adequacy, and liveness obligations |
| `Obs[P,E]` | observation carrier | Meta_K | endpoint-facing payload/control product |
| `Π` | endpoint policy | Meta_K | explicit control merge and quotient policy |
| `Planes_K` | canonical plane set | Meta_K | `{Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π}` and no other kernel plane |
| `Λ_K(Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π)` | ordered partition classifier | Meta_K | meta-level record `⟨Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π⟩` for the displayed judgment |
| `K_core` | calculus core | Proof_K | conservative source kernel |
| `F_fin` | fragment predicate | Proof_K | finite first-order guarded linear fragment |
| `J_K` | full judgment name | Meta_K | complete Koto judgment |
| `sourceProjection(J_K)` | typing judgment | Meta_K | exact source-typing projection of `J_K` |
| `D_K` | derivation | Proof_K | declarative `J_K` derivation |
| `Term_K`, `Type_K`, `Derivation_K`, `FixSite_K`, `ReductionPath_K`, `RecursiveUsePath_K` | finite-fragment meta-sorts | Meta_K | source terms and types, derivation trees, occurrence-tagged fixed points, source reduction paths, and recursive-use derivation paths |
| `subderivations`, `runtimePayloadTypes`, `contractedTypes`, `fixSites`, `successors_K`, `reductionPaths_K`, `unfoldCount`, `recursiveUsePaths`, `guardTypes`, `stepIndexValues` | finite-fragment projections | Meta_K | structural projections used by the exact `F_fin` witness |
| `codeBearing_K`, `firstOrder`, `finitelyBranching`, `guardCarrier_fin`, `guardedOnlyThrough_fin`, `recursionBound` | finite-fragment predicates | Proof_K | first-order payload, finite branching, admitted guard, and static recursion-bound obligations defined in [`notation/meta.md`](notation/meta.md) |
| `R_out` | runner evidence carrier | Realization_K | proof-only runner-temporal evidence |
| `q_out` | quotient map | Meta_K | projection from runner evidence to endpoint control |
| `Ctrl_sem` | control subset | Meta_K | `{wouldBlock,errMore}`, the semantic-policy decision domain |
| `P_io` | semantic I/O policy | Meta_K | explicit `Op × Ctrl_sem → PolicyAction × Effect` target-policy witness |
| `SemanticPolicy`; `ReturnPolicy`, `YieldPolicy`, `YieldOnWriteWB` | semantic I/O policy sort and witnesses | Meta_K | `Op × Ctrl_sem` policy family, distinct from endpoint policy `Π` |
| `action(P_io,op,o)`, `yield(P_io,op)`, `isWriteOp(op)`, `isReadOp(op)` | semantic-policy projections and predicates | Meta_K | action/effect selection and finite operation classes for `P_io` |
| `Return`, `Retry`; `Gosched`, `noEffect`; `CopyRead`, `CopyWrite`, `CopyWriterTo`, `CopyReaderFrom`, `TeeReaderRead`, `TeeReaderSideWrite`, `TeeWriterPrimaryWrite`, `TeeWriterTeeWrite` | semantic-policy literals | Meta_K | `SemanticPolicy` witnesses; never source constructors |
| `η` | reduction environment | Meta_K | explicit carrier tuple for environment-indexed reduction |
| `𝔈, 𝔈_d^op, 𝔈_s^op, 𝔈_cl` | evaluation contexts | Meta_K | source, operation-indexed handler-delimited, and source closing-instance contexts; `𝔈_cl` is never a runner frame |
| `γ,γ'`; `closing_K(γ;Γ\|Θ)`; `γ₁ ~_{ζ,w}^{Γ\|Θ} γ₂`; `e[ζ;γ]` | closing substitution, closing predicate, context-indexed relational environment, and relational closing instance | Meta_K / Proof_K | `e[ζ;γ]` applies `relationTypeSubst(ζ)` before the term substitution `γ`; paired environments preserve domains, types, roles, relational environment, and exact ownership |
| `O` | operation footprint | Meta_K | finite set of operation labels handled by a handler |
| `Ξ`; `u,u_body`; `𝒬` | formation notation | Meta_K | erased context, usage classes, and quantified type; `𝒬≠Q` |
| `F`; `F_val,F_row` | constructor metavariables | Meta_K | constraint family and exact constructor domains; no uniform usage law |
| `form_{Ξ,Γ}` | formation predicate | Meta_K | source type formation under the explicit erased and unrestricted contexts |
| `ambientForm_{Ξ,Γ}` | formation predicate | Meta_K | formed unrestricted ambient-context type |
| `borrowχ(x:τ,Θ)` | contextual-borrow predicate | Meta_K | nonescaping read-only observation preserving `Θ` |
| `Σ_name` | effect-signature alias | Meta_K | named operation family elaborating to a finite `Δ` row; never the session frontier `Σ` |
| `opStep(op,v,Θ,Θ')` | resource transition | Meta_K | declared operation resource transition |
| `bindResult(Γ,Θ,x:τ)` | binding elaborator | Meta_K | puts unrestricted results in `Γ` and resource results in `Θ` |
| `branchJoinΘ` | branch residual join | Meta_K | exact linear residual agreement for alternatives |
| `branchJoinΣ` | session residual join | Meta_K | exact role-local frontier agreement for alternatives |
| `handlerJoinΘ` | handler residual join | Meta_K | exact linear residual agreement for return and operation clauses |
| `sessionStep(Σ,r,a,Σ')` | session side condition | Meta_K | visible role-local session frontier transition |
| `sessionCtrl(r,a)` | session realization control | Realization_K | endpoint-control classification for one attempted session action |
| `sessionTransformer(Σ₀,Σ₁,sourceProjection(J_K))` | session-transformer well-formedness | Proof_K | the exact source judgment has a derivation carrying `Σ₀⇒Σ₁` |
| `θ`; `id_Θ`; `θ₁;θ₂` | resource proof index, identity, and sequential composition | Proof_K | checked resource transformer and composition through one exact resource frontier |
| `ψ`; `id_Σ`; `ψ₁;ψ₂` | session proof index, identity, and sequential composition | Proof_K | checked session transformer and composition through one exact session frontier |
| `perform^ψ`; `ExprEffect^ψ`; `BindFrame^ψ` | proof-indexed administrative forms | Meta_K | admitted only from a checked session derivation and lowered only through the checked session IR |
| `ExprReturnPolicy_{τ_e}`, `ExprYieldPolicy_{τ_e}`, `ExprBackoffPolicy_{τ_e}` | Expr constructors | Object_K | unique first-order images of the three named source policy computations |
| `Suspend^ψ`; `pending^ψ` | suspension carriers | Realization_K | affine suspension and contextual view retaining the action proof index |
| `head_μ(S)` | guarded session head | Meta_K | unique head constructor after finite guarded unfolding |
| `cap(k), frameCap(φ\|hd\|pd), stackCap(σ), sessCap(k\|φ\|pd), stackSessCap(σ), suspCap(s), actionSessCap(s), suspSessCap(s)` | continuation and suspension ledgers | Meta_K | resource/session transformers for stored control |
| `σ₁++σ₂` | stored-stack concatenation | Meta_K | finite concatenation of two mixed continuation/effect-delimiter stacks; defined structurally in §5 |
| `everyContinuationFrameAccounts(frameCap,sessCap)` | continuation-frame law | Proof_K | A frame records the resource and session transitions in its [typing derivation](metatheory/properties.md#continuation-frames). |
| `everyHandlerDelimiterAccounts` | handler-delimiter law | Proof_K | A delimiter preserves the resource row and interprets its [open body](metatheory/properties.md#handler-delimiters). |
| `everyPolicyDelimiterAccounts(frameCap,sessCap)` | policy-delimiter laws | Proof_K | The delimiter preserves resources and the session. The [policy laws](metatheory/properties.md#policy-delimiters) specify what its body may stop or resume. |
| `everyStoredStackAccounts(stackCap,stackSessCap)` | saved-stack laws | Proof_K | Resource transitions compose at matching rows. The [session transition](metatheory/properties.md#saved-stacks) comes from the interpreted stack at its fresh formal answer. |
| `everySuspensionAccounts(suspCap,actionSessCap,suspSessCap)` | suspension law | Proof_K | A suspension accounts for the pending action and the code that follows it. The same law applies to its [pending view](metatheory/properties.md#suspended-operations). |
| `SessionDisposition_K`, `RoleDispositionProof_K`, `TerminalSessionDispositionProof_K`, `RoleDispositionWitness_K`, `TerminalSessionDispositionWitness_K`; `SessionAbortWitness`, `sessionAbort`, `terminalSessionDisposition`, `sessionTerminalAt`, `discardAdmissible` | terminal disposition sorts, records, and predicates | Meta_K / Proof_K | explicit per-role exceptional exit, aggregate session disposition, absent-or-end role test, session-abort witness, and ordinary discard |
| `AbortLoweringProof_K`, `AbortLoweringWitness_{Ω,𝓗}`, `abortAdapter_Ω`, `abortImage_Ω`, `abortWitness_{Ω,𝓗}` | target abort-lowering record and projections | Meta_K / Proof_K | manifest-indexed concrete realization of one named terminal disposition and failure |
| `resume`, `discard`, `discard_d`, `consumed`, `releaseFrames` | suspension operations | Realization_K | mutually exclusive affine suspension exits and frame-storage disposition |
| `⊗_Σ,⊗_Μ,⊗_Φ,⊗_R,⊗_run,⊗_Obs^Π`; `SessPair_K` | composition | Meta_K / Proof_K / Realization_K | sorted operators and proof record; [`metatheory/properties.md`](metatheory/properties.md#5--composability) §5 |
| `runner_memory_independent,runner_evidence_independent,temporal_obligations_compatible` | composition predicates | Proof_K | domains of the sorted tensors |
| `Σ[r↦S]` | session update | Meta_K | endpoint `r` has local frontier `S` |
| `ops(h), dom(h)` | handler projections | Meta_K | handled operation set and declared handler domain |
| `param(op), result(op)` | operation projections | Meta_K | operation input and result sorts declared by `Δ` |
| `deepStep(h), deepFix(h,m)` | guarded handler equations | Meta_K | shallow-step transformer and recursive characterization of source `handle m with h`; never object syntax |
| `residualEffectsNamed(Δ₁,Δ₂)` | residual-effect compatibility | Proof_K | well-formed, union-compatible rows with unique label signatures |
| `sideConditions(Δ₁,Δ₂,Φ,Π)` | cut side conditions | Proof_K | named context and scheduler evidence preserving effect order and admitting only `Φ`/`Π`-certified interleavings |
| `resetDelimited(𝔈), capturedRowReset(Γ,r,𝔈,τ,R)` | delimited-control capture | Proof_K / Meta_K | nearest reset and least latent row at the declared environment, role, input, and answer types |
| `κ[C], reinstall(κ[C],h_s)` | saved context at a typed cut | administrative value / Meta_K | one affine claim on the open frames, optionally extended by a shallow delimiter |
| `k_σ, reflected(k_σ), observed(k_σ)` | runner views of the saved stack | Realization_K | one claim moved into its expression, source, or observation interface |
| `ReturnPolicy_{τ_e}, YieldPolicy_{τ_e}, BackoffPolicy_{τ_e}` | policy computations | Object_K | named `Eff[PolicyFrontier[τ,τ_e]]` forms with dedicated rules |
| `PolicyCtx[-]` | policy context | Meta_K | one-hole context over exactly the three named source policy forms |
| `returnAfterRollback, writeAll_{P_io}, copyEngine_{P_io}` | derived Kleisli computations | Object_K | rollback and policy-indexed recursive engines elaborating through `E-FIX` |
| `buf_Ω, read_Ω, write_Ω, seekCurrent_Ω` | checked copy adapters | Target_K | buffer and current-relative host I/O adapters with explicit result contracts |
| `seekCap_Ω, copyRollbackSemantic_Ω, copyEngine_{P_io,Ω}` | checked copy witnesses | Target_K | host capability, rollback predicate, and target copy engine |
| `copyRollbackRequired_Ω, fastPathCorresponds_Ω` | copy proof predicates | Proof_K | rollback and conditional fast-path obligations |
| `M, τ_M, elab(M)` | message-schema notation | Meta_K | finite named field schema, its elaborated source type, and the schema-to-type elaboration; `M` is not object syntax |
| `LayoutWitness_Ω(M), WireRep_Ω(τ)` | wire-layout witnesses | Proof_K | message layout and source wire representation under `Ω` |
| `decodeCheckedView_Ω, decodeGuardedView_Ω` | checked target adapters | Target_K | select a produced view or return the original carrier without losing focused authority |
| `z_Ω[τ]` | target placeholder | Target_K | target-language zero placeholder at `τ`; never a source value and usable only in an ignored branch |
| `Empty_Ω, emptyWitness_Ω` | checked empty target | Target_K / Proof_K | target-profile empty type and proof that no target value, including a null placeholder, inhabits it |
| `targetable_Ω`; `types,resourceKinds,shadowKinds,conditionalMappings,witness_Ω` | target admission | Proof_K | finite `D_K` obligations; [`realization/compilation.md`](realization/compilation.md) §VI |
| `sessionArgIR_Ω, emitSessionOp_Ω`; `checkedSessionErase_{Ω,𝓗}` | indexed session target maps and erasure proof | Target_K / Proof_K | exact derivation/source-image session argument, operation emission, explicit manifest, and proof-index erasure boundary |
| `auxElab_Ω, resumeWitness_Ω` | auxiliary-carrier admission | Target_K / Proof_K | target-to-source map and typed `kont.Resumed` witness |
| `recursiveRep_Ω(μα.τ)` | recursive-type target witness | Target_K / Proof_K | named regular target type with checked fold/unfold adapters under `Ω` |
| `resourceInstantiable_Ω,shadowable_Ω`; `instResource_Ω,instShadow_Ω` | target domains/maps | Proof_K / Target_K | partial on source kinds; total on declared `Ω` domains |
| `ι` | checked engine invocation | Meta_K | concrete invocation of a selected endpoint engine or checked target-profile instance |
| `selectedReturn` | endpoint-selection predicate | Meta_K | selected concrete engine observation before any retry or later policy-dominant return |
| `dual(S), proj(G,r), roles(G)` | session meta-functions | Meta_K | local duality, endpoint projection, and global-role support |
| `Frame[τ,σ]` | Expr frame sort | Meta_K | defunctionalized continuation frame from `τ` to `σ` |
| `Handler[τ,σ]` | handler sort | Meta_K | deep handler from `Eff[τ]` to `Eff[σ]` or Expr analogue |
| `ShallowHandler[τ,σ]` | handler sort | Meta_K | one-step handler from `Eff[τ]` to `Eff[σ]` |
| `OpF, HandlerF, DispatcherF, BackendF` | constraint-family constructors | Meta_K | source families compiled to checked host F-bounded constraints |
| `frontier, indexedFrontier` | realization carriers | Realization_K | finite done/suspend frontier witnesses |
| `MachineAnswer_K`; `Value(v)` | Expr-machine terminal-answer sort and value constructor | Realization_K | terminal result of the Expr machine; the other constructor is the already-ledgered affine `Suspend^ψ(op,v,k)` carrier |
| `World_K`, `w`; `worldIndex`, `runtimePart`, `dropIndex` | logical-relation world sort and projections | Meta_K | step credit, runtime planes, and the total predecessor projection saturated at index zero |
| `WorldPredicate_K`, `Proposition_K`, `Later_K`, `▷P`, `indexDownwardClosed`, `kripkeMonotone`, `downwardClosed` | proposition-level later modality | Meta_K / Proof_K | admissible world predicates are index-downward-closed and Kripke-monotone; delay is true at index zero and evaluates at the predecessor otherwise |
| `BindingName_K`, `WorldFamily_K`, `ownership`, `RelFrame_K`; `MatchedVisibleStep_K`, `WorldStep_K(a,w,w')` | relational-environment frame and matched world transition | Meta_K / Proof_K | exact disjoint ownership for linear bindings and one named corresponding source, endpoint, or runner step with a one-credit decrease |
| `currentContext` | frontier projection | Realization_K | ambient context carried by a realization frontier |
| `closed_frontier` | session-local frontier witness | Meta_K | closed session endpoint evidence, not endpoint control |
| `τ, σ, τ_a, τ_b, τ_c, τ_e, τ_r, α, R` | value types | Object_K | source and mnemonic carriers; `τ_e` differs from failure set `E` |
| `A, B, C, D, E, H, O, R` inside host constructors | target type parameters | Target_K | mapped to declared source value types before source typing |
| `C` | computation type | Object_K | `Eff[τ]`, `Cont[R,τ]`, or `Expr[τ]` |
| `T` | source type | Object_K | value or computation type, `T ::= τ \| C` |
| `⊥` | empty type / undefined result | Object_K or Meta_K | source empty value type in type position; undefined result of a declared partial meta-function otherwise |
| `e, m, n, k` | terms/computations | Object_K | source computations and continuations |
| `v` | value | Object_K | source value |
| `ξ` | expression representation | Object_K | defunctionalized Expr-world term |
| `HandlerDelimiter_K` | machine-frame sort | Realization_K | typed deep/shallow generic-handler delimiter |
| `PolicyDelimiter_K` | machine-frame sort | Realization_K | typed return/yield/backoff policy delimiter |
| `EffectDelimiter_K`; `wrapPolicy`, `splitHandler`, `splitPolicy`, `noEffectDelimiter` | machine-stack sort and projections | Realization_K / Meta_K | disjoint handler/policy delimiter union, its Expr wrapper, and nearest-boundary searches |
| `frameDeriv(D,sf)`, `plugDeriv(D,σ)` | saved-frame interpretation | Meta_K | apply a stored frame's typing rule or a stack of such rules to the open derivation `D` |
| `policyBoundarySess`, `policyInputType` | policy projections | Meta_K | output-frontier identity at installation and derivation-indexed input type |
| `r,p,q` | roles | Meta_K | endpoint or participant labels |
| `S` | session type | Object_K | local endpoint protocol |
| `G` | global type | Object_K | multiparty protocol |
| `κ` | resource kind | Object_K | resource index for `R[κ]` and `Shadow[κ]` |
| `E` | failure payload set | Meta_K | domain of `fail(e)` payloads |
| `P` | progress carrier / precondition | Meta_K or Proof_K | progress carrier inside `Obs[P,E]`; precondition only inside `{P}_r e {Q}_Π` |
| `Q` | postcondition | Proof_K | derived verification postcondition inside `{P}_r e {Q}_Π` |
| `0_P, ⊕_P` | progress-monoid operations | Meta_K | identity and composition declared by the selected progress carrier `P` |
| `obs,obs_i`; `π_P,π_ctrl` | observations/projections | Meta_K | indexed elements and projections of `Obs[P,E]` |
| `nf_K` | normal-form predicate | Proof_K | source normal form or explicit frontier predicate |
| `nf_E, nf_F` | normalization operators | Meta_K | canonical Expr and defunctionalized-frame normalization |
| `ReifyDomain_K, ExprDomain_K`; `⇓_stage` | typed staging domains and finite construction evidence | Proof_K | admitted source staging requests and completed Expr representations; typing alone does not imply finite reification |
| `Control_E`, `a_E` | Expr-typed machine control | Realization_K | a completed Expr representation or a source expression still computing one; defined in [`realization/runner.md`](realization/runner.md) |
| `ContTest_K`, `ContTestRel_K` | delimited-context tests | Proof_K | typed source contexts and their related-return test for the fixed-answer continuation relation in [`metatheory/logical-relations.md`](metatheory/logical-relations.md) |
| `canonical` | normal-form predicate | Proof_K | witness that an Expr or frame already equals its declared normal form |
| `frontier_K` | frontier predicate | Proof_K | visible unhandled effect, runner, resumption, or control boundary |
| `sourceBoundary` | observation-boundary predicate | Proof_K | value, pure return, or explicit `frontier_K` reached by source reduction |
| `WF_K, admissible_K, sound_K, complete_K, conservative_K, consistent_K` | proof predicates | Proof_K | well-formedness, extension admission, soundness, scoped completeness, conservativity, and consistency; exact expansions are in [`kernel.md`](kernel.md) and [`metatheory/properties.md`](metatheory/properties.md) |
| `ownerOccurrences(C,t)` | ownership count | Proof_K | independently usable occurrence of token `t` in each active value, suspended frame or pending transfer in configuration `C` |
| `algorithmicDerive(e,Γ,Θ,Σ₀,r) ⇓ (S,D)` | algorithmic typing | Meta_K | principal scheme for the result type, effects, residual authority and session output, with derivation schematic in its admissible instances |
| `admissibleExtensions` | extension class | Meta_K | exact set `{X \| admissible_K(X)}` used by `conservative_K` |
| `canonicalLevel(Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π)` | partition predicate | Proof_K | exact `Λ_K` partition, separation, independence, explicitness, and non-collapse expansion in [`kernel.md`](kernel.md) |
| `noCollapse(Δ,Θ,χ,Μ,Σ,Φ,Obs,Π)`; `noCollapse(c₁,c₂,c₃)` | overloaded proof predicates | Proof_K | canonical-plane and endpoint-control non-collapse expansions in [`notation/meta.md`](notation/meta.md) |
| `rightUnitAdmissible` | equivalence predicate | Proof_K | named continuation/context and plane-preservation premises for monadic right unit |
| `ruleName, sameCanonicalRule, stableRuleIdentifiers_K` | rule-identifier notation | Proof_K | global name projection, canonical equality, and identifier uniqueness |
| `preserves, planeRoute, declares, noHidden` | admission predicates | Proof_K | extension obligations; `planeRoute(X)` is finite, nonempty, and contained in `Planes_K` |
| `ctrl, localObs, cqeCtrl` | observation projections | Meta_K | endpoint and runner-control projections into `Obs[P,E]` or `Ctrl[E]`; `ctrl=π_ctrl` on `Obs[P,E]` |
| `endpointCtrlRewrite(c,c')` | endpoint-preservation claim | Proof_K | a claimed control rewrite from `c` to `c'` that preserves endpoint observations; never an object-language match or constructor |
| `successorTerminalOkEvidence`, `successorLiveFrontierEvidence` | successor evidence predicates | Proof_K | named evidence permitting an endpoint-preserving rewrite to terminal `ok` or live `errMore` |
| `e ⇓_{Obs[P,E]}^{r,Π} o` | endpoint-observation production | Proof_K | closed source use `e` reduces to a source boundary producing observation `o` at role `r` under policy `Π` |
| `≈_P, ≈_Π, ≈_Obs^Π, ≈ciu` | operational equivalences | Meta_K / Proof_K | progress, control, observation, and CIU equivalence; not logical relations |
| `TypeVariable_K`, `RelationBinding_K`, `ζ`; `relAdmissible`, `WFRelationEnv_K`; `reflEnv`, `symEnv`, `transEnv` | logical-relation environment and predicates | Meta_K / Proof_K | source type-variable names, homogeneous typed world relations, well-formed environments, and the exact hypotheses for reflexivity, symmetry, and transitivity |
| `relationTypeSubst`, `relationUse`; `InstVal_K`, `InstComp_K` | relational carrier projections | Meta_K | the closed source-type substitution, induced usage, and instantiated value/computation carriers of a relation environment |
| `baseRel_K`, `interfaceRel_K`, `sourceRel_K`, `laterRel_K` | source relation schemas | Meta_K | target-independent relational interpretations fixed by source carriers and their constructor/eliminator laws, plus pointwise lifting of `Later_K` to relations |
| `targetIndependentSourceFormation` | source-formation predicate | Proof_K | the source carrier is formed without selecting or consulting a target profile |
| `postWorlds`; `valueRelationExhaustive`, `computationRelationExhaustive` | logical-relation closure helpers | Meta_K / Proof_K | reachable paired-return worlds and exact domains for the value and computation interpretations |
| `allFormedValueTypes`, `allFormedComputationTypes` | formed-type carriers | Meta_K | exact value- and computation-type domains induced by the source formation judgments |
| `BaseRelCarrier_K`, `InterfaceRelCarrier_K`, `sourceRelatorLaws_K` | primitive relation closure | Meta_K / Proof_K | exact primitive-carrier domains and the equivalence-preservation laws required by relational closure |
| `persistentExtension`, `persistentTemporalEvidenceExtension`, `pendingObligations` | Kripke-future helpers | Meta_K / Proof_K | persistent-only world refinement with an unchanged pending-obligation frontier |
| `support(v)⊆w` | logical support predicate | Proof_K | the exact ownership/session support of `v` is present in world `w` |
| `fair(Φ,r,κ)`, `enabled(r,κ)`, `canceled(r,κ)`, `finalized(r,κ)`; `□`, `◇` | temporal predicates and modalities | Proof_K | explicit fairness obligation, persistent-state predicates, and always/eventually modalities over `Φ`; none changes endpoint control by definition |

## 2  Object Syntax Notation

### Types

```text
τ,σ ::= Unit | Bool | Int | Bytes | Addr | Duration | HostError
      | τ → σ | τ ⇒[Δ] T | τ ⊸[Δ] T | τ × σ | τ + σ
      | ∀α.τ | ∀α <: F[α].τ | μα.τ | α
      | Outcome[τ] | View[τ,σ] | Req[τ] | ReqExpr[τ]
      | World[τ] | StepIndex | Preorder[τ] | Transition[τ]
      | Forcing[τ] | ForcingExpr[τ] | Relation[τ,σ]
      | IndexedView[τ,σ] | Rule[τ] | RuleExpr[τ]
      | Report
      | Checked[τ,σ] | CheckedExpr[τ,σ]
      | Guarded[τ,σ] | GuardedExpr[τ,σ]
      | SuspensionView[τ,σ;Δ] | IndexedSuspensionView[τ,σ;Δ]
      | Frontier[τ,σ;Δ] | IndexedFrontier[τ,σ;Δ]
      | PolicyFrontier[τ,σ] | Resumed[τ] | Reader | Writer | Seeker
      | Op | PolicyAction | Effect | Shadow[κ] | R[κ] | ⊥

C ::= Eff[τ] | Cont[R,τ] | Expr[τ]

κ ::= Fd | Sock | Ring | EventFd | TimerFd | BufReg | IoVecReg | CQEBuf
    | Token[κ] | SQE[κ]
```

`Outcome[τ]`, `Op`, `PolicyAction`, and `Effect` are surface carriers. They do not create source planes. `R[κ]` is linear and belongs to `Θ`; `Shadow[κ]` is observation-only and may be copied.

Constraint-family notation:

```text
K ::= OpF[α,τ] | HandlerF[α,τ] | DispatcherF[α] | BackendF[α]
    | Ambient | Focus

Γ ⊢ σ ⊧ F
```

`OpF`, `HandlerF`, `DispatcherF`, `BackendF`, `Ambient`, and `Focus` are family constraints for elaboration and target mapping. They do not form a new Koto plane and do not define subtyping beyond the declared family satisfaction judgment.

Message schemas are meta-level layout declarations, not source constructors:

```text
M = [(f_i : τ_i)]_{i∈I}
τ_M = elab(M) = τ₁ × ... × τ_n
elab([]) = Unit
```

Field names and order remain available to `LayoutWitness_Ω(M)`; source typing sees only `τ_M`. A document must not introduce `module`, `message`, or `protocol` declarations as undeclared Koto object syntax.

### Sessions and Effects

```text
S ::= !τ.S | ?τ.S | S₁ ⊕ S₂ | S₁ & S₂ | end | μα.S | α

G ::= p → q : τ . G
    | p → q : {l₁ : G₁, l₂ : G₂}
    | μα.G | α | end

Δ ::= ε | Δ, op : τ ⇝ σ | ρ
```

`!` and `?` bind tighter than `;`; `⊕` and `&` bind weaker than prefix send and receive. Recursive binders are modulo α-equivalence. Substitution is capture-avoiding. Surface n-ary labeled choices elaborate to the binary core before projection.

### Terms

```text
e ::= x | λx:τ.e | e e | (e,e) | π₁ e | π₂ e
    | inl e | inr e | case e {inl x → e₁ ; inr y → e₂}
    | let x = e₁ in e₂ | fix(λf.λx:σ.e)
    | pure v | bind m (λx.e) | map m f | then m n
    | perform op(v) | handle e with h | handleShallow e with h_s
    | shift(λk.e) | reset e | reify e | reflect e
    | send[τ] v | recv[τ] | close
```

`fix` constructs an unrestricted recursive function. To run a recursive computation, give the function a `Unit` argument and call it with `()`, as in `(fix (λself. λ_:Unit. m)) ()`. Its body `m` can call `self ()` again. The guarded handler equation `deepFix` belongs to the metatheory.

The grammar above lists the core forms. The rules below also cover operations for observing context, checking conditions, reporting results, and reaching a runner boundary. These are terms. Each elaborates using the existing components of the judgment. [Complete term grammar](syntax.md)

```text
e_coχ ::= observe(c,v) | extract v | duplicate v | extend v f
        | reqTrue[τ_c] | reqFalse[τ_c] | reqAtom[τ_c](p)
        | reqAll(χ₁,…,χₙ) | reqAny(χ₁,…,χₙ) | reqNot χ
        | need(c,r) | needExpr(c,χ) | pullback(f,r) | exprPullback(f,χ)
        | reflectReq χ | quoteReq r
        | force(leq,r) | forceExpr(leq,χ) | transition(c,c')
        | checkTransition(leq,t) | checkInvariantTransition(leq,r,t)
        | relate(leq,p) | later rel | observeIndexed(c,n,v)
        | require(ℓ,r) | requireExpr(ℓ,χ)
        | checkRule(c,rule) | checkRuleExpr(c,rule)
        | guardReq(r,v) | guardReqExpr(χ,v)
        | guardRule(rule,v) | guardRuleExpr(rule,v)
        | check(x,c) | intoView(x,c)
        | reportOK n | reportErr(ℓ,n)
        | mapChecked(x,f) | mapCheckedExpr(x,f)
        | mapGuarded(x,f) | mapGuardedExpr(x,f)
        | stepObserve(c,ξ) | stepObserveIndexed(c,n,ξ)
        | resumeTo(leq,s,x,c') | checkCompletedRelation(s,v,rel)
```

Every `e_coχ` form elaborates through `χ`, `Μ`, or `Φ` as declared by the [coeffect realization](realization/coeffects.md), [typing rules](typing.md), [coeffect typing](typing/coeffects.md) and [reduction rules](reduction.md). None adds a source plane or endpoint-control constructor.

## 3  Judgment Notation

Canonical full judgment:

```text
J_K =
  Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
    ; χ ; Σ ; Μ ; Φ ; Π
```

Compact `Σ` expands to checked `Σ₀⇒Σ₁`: state-changing rules show both frontiers; a singleton denotes the current or identity frontier.

Exact source typing projection:

```text
sourceProjection(
  Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
    ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π)
= Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
```

Realization judgment:

```text
μ ; c ⊢_Μ stepObserve(c, ξ) ⇓ frontier ; μ'
```

### Reading a step

| Notation | Meaning |
|---|---|
| `e ↦ e'` or `e ↦_η e'` | The source term takes one step. The subscript names its reduction environment. |
| `e ↦* e'` | The source term reaches `e'` in zero or more steps. |
| `ξ ↦_Expr ξ'` | An Expr term takes one step. |
| `⟨a_E,σ⟩ ⇒ ⟨a_E',σ'⟩` or `⟨a_E,σ⟩ ⇒* ⟨a_E',σ'⟩` | The Expr machine updates its control and stack in one step or in zero or more steps, respectively. |
| `⟨a_E,σ⟩ ⇓ a` | The Expr machine reaches a terminal answer `a ∈ MachineAnswer_K`. |
| `μ ; c ⊢_Μ s ⇓ r ; μ'` | The runner realizes `s` in context `c`, produces `r`, and leaves memory `μ'`. |
| `J_K[e] ↦K J_K[e']` | The term steps and its successor satisfies the preservation conditions of the kernel rule. |

`𝔈[e]` fills the hole in evaluation context `𝔈` with `e`. The conditions for using rule `R` are `side(R)`. A source normal form, `nf_K(e)`, is a value, a returned computation, or an explicit boundary `frontier_K(e)`. For example, `pure true` is a normal form because the computation has returned `true`. [Source normal forms](reduction.md#iii0--reduction-meta-notation)

```text
pureReturn(e) iff ∃v. e=pure v
```

### Reading a typing rule

The full judgment and its source projection are displayed above. The following judgments occur in their premises.

| Judgment | Meaning |
|---|---|
| `Γ ⊢ τ type`, `Γ ⊢ C comp` | A value type or computation type is well formed in `Γ`. |
| `Γ ⊢ S session`, `Γ ⊢ G global`, `Γ ⊢ κ kind` | The context admits a local session, a global choreography, or a resource kind, respectively. |
| `Γ ⊢ h : Handler[τ,σ] handles O \| Δ`, `Γ ⊢ h_s : ShallowHandler[τ,σ] handles O \| Δ` | The deep or shallow handler handles the operations in `O`. The judgment records its input and output types and its effect row. |
| `Γ ⊢ φ : Frame[τ,σ] \| Δ` | The Expr frame takes a value of type `τ` to a computation with result type `σ` under `Δ`. |
| `Γ ⊢ σ ⊧ F` | The type `σ` satisfies the named family `F`. |
| `un(τ)`, `aff(τ)`, `lin(τ)` | The value type is unrestricted, affine, or linear, respectively. |
| `usageWellFormed(Θ, linear ∨ affine)` | Every binding in `Θ` is linear or affine. |
| `Θ₁ ⊗ Θ₂` | Combine two resource rows with disjoint domains. |
| `Δ₁ ⊔ Δ₂`, also written `Δ₁ ∪ Δ₂` | Combine the effect rows, retaining their residual effects. |
| `bindResult(Γ,Θ,x:τ) ⇓ Γ_x \| Θ_x` | Binding the result to `x` produces the indicated unrestricted and resource contexts. |
| `opStep(op,v,Θ,Θ')` | The signature of `op` specifies how applying it to `v` changes the resource row. |
| `branchJoinΘ({Θᵢ},Θ)`, `handlerJoinΘ({Θ_i},Θ)` | Every branch or handler clause leaves the same resource bindings, up to reordering. |
| `branchJoinΣ({Σᵢ},Σ)` | All branches agree on the session state of each role after guarded unfolding. |
| `sessionStep(Σ,r,a,Σ')`, `sessionCtrl(r,a)` | The first judgment gives the local transition for action `a` at role `r`. The second expression gives the observed control. Only `ok` advances the session. |
| `sessionTransformer(Σ₀,Σ₁,sourceProjection(J_K))` | This particular source judgment takes the session from `Σ₀` to `Σ₁`. |
| `head_μ(S)` | Unfold the guarded recursive session a finite number of times to expose its head. |

### Reading a suspended operation

| Notation | What it records |
|---|---|
| `cap(k)=Θᵢ⇒Θₒ`, `frameCap(φ)=Θᵢ⇒Θₒ`, `stackCap(σ)=Θᵢ⇒Θₒ` | The input and output resource rows of a resumption, a frame, or a saved stack. |
| `sessCap(k\|φ\|pd)=Σᵢ⇒Σₒ`, `stackSessCap(σ)=Σᵢ⇒Σₒ` | Session transition of a resumption, ordinary frame or policy installation. The second expression gives the transition of the entire interpreted stack. |
| `suspCap(s)=Θᵢ⇒Θₒ` | The resource transition for the whole suspension. |
| `actionSessCap(s)=ψ`, `suspSessCap(s)=Σᵢ⇒Σₒ` | The first records the pending action's session transition. The second also includes the transition of the saved continuation. |
| `discardAdmissible(s)` | Ordinary discard requires an identity resource transition for the suspension and identity session transitions for both the action and the saved continuation. |
| `sessionAbort(d;Σ,Θ,Φ,Π;Θ')` | A named disposition `d` justifies terminating the session and accounts for the resources left in `Θ'`. |

### Comparing two terms

| Notation | Meaning |
|---|---|
| `e₁ ≡ e₂` | The terms are equal in the equational theory. |
| `e₁ ≈ctx e₂` | The terms are contextually equivalent for observations in `Obs[P,E]`. |
| `γ₁ ~_{ζ,w}^{Γ\|Θ} γ₂` | The two closing substitutions are related for contexts `Γ` and `Θ`, relation environment `ζ`, and world `w`. |
| `ζ(α)=(u,σ_α,R_α)` | At type variable `α`, the environment supplies a usage class, a source type, and a relation between two values of that type. |
| `(v₁,v₂) ∈ ⟦τ⟧ᵛ_{ζ,w}`, `(e₁,e₂) ∈ ⟦Eff[τ]⟧ᶜ_{ζ,w}` | The values or computations are related at their type in world `w` under `ζ`. |
| `p₁ ≈_P p₂`, `o₁ ≈_Obs^Π o₂` | The first compares progress using the declared operational equivalence. The second compares endpoint observations using the progress and policy quotients. |
| `e₁ ≈ciu e₂` | Under every admissible closing substitution and source evaluation context, each observation of either term has an equivalent observation of the other. |

Derived verification:

```text
{P}_r e {Q}_Π  ≜  verification_projection(J_K, Obs[P,E], Π)
```

Derived forms must expand to `J_K` or its local projection. An omitted `@ r`, `χ`, `Σ`, `Μ`, `Φ`, `Obs`, or `Π` must be unchanged, a declared unit, or explicitly supplied by the enclosing theorem.

## 4  Endpoint-Control Notation

```text
Obs[P,E] = P × Ctrl[E]
Ctrl[E] = {ok, wouldBlock, errMore} ∪ {fail(e) | e ∈ E}
```

| Notation | How to read it |
|---|---|
| `c₁ ⊑_Π c₂` | The control results are ordered as specified by `Π`. |
| `u₁ ⊔_cf^Π u₂` | Join two results after projecting away failure payloads, in `Ctrl_cf`. |
| `c₁ ⊔ₒ^Π c₂` | Join two results in `Ctrl[E]`, preserving their payload information as the declared policy specifies. |
| `merge_cf^Π` | The policy's choice of result when `wouldBlock` and `errMore` meet in `Ctrl_cf`. |
| `terminalCtrl(r,c,ρ,Π,Φ)` | Evidence `ρ` establishes that control result `c` is terminal for role `r` under `Π` and `Φ`. |
| `terminalPolicy(r,e,Π,Φ)` | The policy treats failure `e` as terminal at role `r`. |
| `recoverableFailure(r,e,Π,Φ)` | The policy treats failure `e` as nonterminal and role `r` is still active. |

The progress carrier `P` declares how to compare two progress observations. When it declares no coarser equivalence, `p₁ ≈_P p₂` means `p₁ = p₂`. Two endpoint observations agree exactly when their progress and their control each agree under the corresponding relation. This definition uses operational observations independently of membership in the logical relation.

```text
o₁ ≈_Obs^Π o₂ iff
  o₁,o₂ ∈ Obs[P,E]
  ∧ π_P(o₁) ≈_P π_P(o₂)
  ∧ π_ctrl(o₁) ≈_Π π_ctrl(o₂)
```

No notation may introduce `timeout`, `cancelled`, `closed`, or `finalized` as a top-level `Ctrl[E]` constructor. Such host events are represented through `fail(e)`, `R_out`, `Φ`, `Obs`, and `Π` with explicit quotient evidence.

## 5  Resource and Runner Notation

Resource and session transitions each have their own identity and compose in sequence.

```text
θ : Θ₀⇒Θ₁          id_Θ : Θ⇒Θ
ψ : Σ₀⇒Σ₁          id_Σ : Σ⇒Σ

θ₁:Θ₀⇒Θ₁ ∧ θ₂:Θ₁⇒Θ₂ ⇒ (θ₁;θ₂):Θ₀⇒Θ₂
ψ₁:Σ₀⇒Σ₁ ∧ ψ₂:Σ₁⇒Σ₂ ⇒ (ψ₁;ψ₂):Σ₀⇒Σ₂

id_Θ;θ=θ=θ;id_Θ
id_Σ;ψ=ψ=ψ;id_Σ
θ₁:Θ₀⇒Θ₁ ∧ θ₂:Θ₁⇒Θ₂ ∧ θ₃:Θ₂⇒Θ₃
  ⇒ (θ₁;θ₂);θ₃=θ₁;(θ₂;θ₃):Θ₀⇒Θ₃
ψ₁:Σ₀⇒Σ₁ ∧ ψ₂:Σ₁⇒Σ₂ ∧ ψ₃:Σ₂⇒Σ₃
  ⇒ (ψ₁;ψ₂);ψ₃=ψ₁;(ψ₂;ψ₃):Σ₀⇒Σ₃
```

`id_Θ` and `id_Σ` are identity families at the resource or session frontier fixed by the enclosing derivation. Cross-plane composition is undefined; equality between a resource transformer and a session transformer is not meaningful.

Stored-stack concatenation is a meta-level structural operator over the exact mixed stack sort used by the trampoline:

```text
σ₁,σ₂ ∈ (φ_k ⊎ EffectDelimiter_K)*
  ⇒ σ₁++σ₂ ∈ (φ_k ⊎ EffectDelimiter_K)*
[]++σ=σ
(sf::σ₁)++σ₂=sf::(σ₁++σ₂)
```

`P-STACK-APPEND` composes the resource transitions and applies the outer stack's typing rules to the open derivation produced by the inner stack. [Concatenation law](metatheory/properties.md#saved-stacks)

Resource rows:

```text
Θ ::= ε | Θ, x:τ_use
τ_use ::= τ where lin(τ) ∨ aff(τ)
Θ₁ ⊗ Θ₂ defined iff domains_disjoint(Θ₁,Θ₂)
consume(x:τ_use) : Θ,x:τ_use → Θ
return(x:τ_use)  : Θ → Θ,x:τ_use
release(x:τ_use) : Θ,x:τ_use → Θ

un(τ) iff use(τ)=U
aff(τ) iff use(τ)=A
lin(τ) iff use(τ)=L
lin(R[κ])
aff(τ⊸[Δ]T)

ambientForm_{Ξ,Γ}(τ_c) iff form_{Ξ,Γ}(τ_c) ∧ un(τ_c)
borrowχ(x:τ,Θ) ⇒ x:τ∈Θ ∧ Θ_after=Θ_before

bindResult(Γ,Θ,x:τ) ⇓ Γ,x:τ | Θ      iff un(τ)
bindResult(Γ,Θ,x:τ) ⇓ Γ | Θ⊗x:τ      iff lin(τ) ∨ aff(τ)

branchJoinΘ({Θᵢ},Θ) iff every Θᵢ = Θ modulo exchange.
branchJoinΣ({Σᵢ},Σ) iff every Σᵢ = Σ role by role after guarded unfolding.
handlerJoinΘ({Θ_i},Θ) iff branchJoinΘ({Θ_i},Θ).
```

A contextual observer may inspect the borrowed `x` within its scope. Storing, returning, duplicating, resuming, discarding, or consuming `x` would exceed the borrow. The observer must also prevent `x` from escaping by any other route.

`residualEffectsNamed(Δ₁,Δ₂)` requires the row union to exist and every retained operation label to have a single declared parameter and result signature. The [typing notation](#reading-a-typing-rule) gives the conditions for the operation and branch transitions.

Runner evidence:

```text
R_out = runnerTemporalEvidence(readOnly(Θ), Μ, Φ, Π)
q_out : R_out → Ctrl[E]
D_run : μ ; c ⊢_Μ stepObserve(c,ξ) ⇓ f ; μ'
D_route : routedFrontier(f,readOnly(Θ),Φ,Π)
routeEvidence(D_run,D_route) : R_out
ρ ⊗_R ρ' defined iff runner_evidence_independent(ρ,ρ')

completed(c) : SuspensionView[τ_c,τ_a;Δ]
pending(op,obs,k) : SuspensionView[τ_c,τ_a;Δ]
  abbreviates pending^id_Σ(op,obs,k)
pending^ψ(op,obs,k) : SuspensionView[τ_c,τ_a;Δ]
  when op∈dom(Δ), obs:View[τ_c,param(op)],
       ψ:Σ₀⇒Σ₁,
       k:(result(op)×τ_c) ⊸[Δ] Frontier[τ_c,τ_a;Δ]
frontier(done(v,s_c))       completed Expr step
frontier(suspend(s_p))      suspended Expr step
indexedFrontier(n,f)        step-indexed frontier
currentContext(f)           context carried by f
closed_frontier(end)        closed session evidence

opStep(op,v,Θ₀,Θ₁) ∧ cap(k)=Θ₁⇒Θ₂
  ⇒ suspCap(Suspend^ψ(op,v,k))=Θ₀⇒Θ₂
suspCap(pending^ψ(op,observe(c,v),k))=
  suspCap(Suspend^ψ(op,v,k))
actionSessCap(Suspend^ψ(op,v,k))=ψ
actionSessCap(pending^ψ(op,obs,k))=ψ
suspSessCap(Suspend^ψ(op,v,k))=ψ;sessCap(k)
suspSessCap(pending^ψ(op,obs,k))=ψ;sessCap(k)
discardAdmissible(s) iff
  suspCap(s)=id_Θ
  ∧ ∃ψ,op,p,k.
      (s=Suspend^ψ(op,p,k) ∨ s=pending^ψ(op,p,k))
      ∧ ψ=id_Σ
      ∧ sessCap(k)=id_Σ
```

`readOnly(Θ)` never transfers authority. `D_route` names `f`'s `Φ`/`Π` obligations; neither `f` nor `closed_frontier(end)` is in `Ctrl[E]`. `pending^ψ` retains the `suspCap`, `actionSessCap`, and `suspSessCap` ledgers of the suspension from which it is observed. The abbreviation `pending` is valid only for an identity session action. Ordinary discard requires both the action proof and the stored tail to be identities; equality of their composition alone is not sufficient.

## 6  Binding, Scope, and Precedence

Binding:

```text
λx:τ.e, Λα.v, μα.e, μα.S, μα.G, bind m (λx.e), case e {...}
```

All binders are capture-avoiding and modulo α-equivalence. Type substitution, term substitution, session unfolding, and global-type projection preserve binding scope. In equations over a bind body `k = λx. e`, the meta-level instance `k v` denotes `e[v/x]`. Opening a stored bind or unwind body uses the same substitution. The function operand of `map` forms a source application under its typing rule.

If a premise binds local resource names `B`, its residual `Θₒ` can be exposed to the caller only if `B ∩ dom(Θₒ) = ∅`. Each branch closes its own scope before joining. This condition is checked on the outgoing row. Erasing a still-live entry would lose its obligation. A value returned at type `R[κ]` carries its token to a caller that can give it a fresh name.

Precedence from tightest to weakest:

```text
application / type application
projection πᵢ
prefix session forms !τ.S and ?τ.S
product ×
sum +
function →
effect-row extension Δ, op : τ ⇝ σ
bind / then sequencing
choice ⊕ and &
source outcome join ⊔ₒ
judgment turnstile ⊢ and resource transition ▷
full-judgment separators ;
```

When precedence could be ambiguous, use parentheses. In formal rule displays, prefer explicit parentheses over relying on this table.

## 7  Abbreviation Expansion

| Short form | Full form | When to use it |
|---|---|---|
| `Γ ⊢ e : τ` | `Γ \| ε ⊢ e @ r₀ : τ \| ε ▷ ε` | The role is `r₀`, the effect row is empty, and the term starts and ends with empty resource rows. |
| `Γ \| Θ ⊢ e : T \| Δ ▷ Θ'` | `Γ \| Θ ⊢ e @ r : T \| Δ ▷ Θ'` | The surrounding derivation fixes the role `r`. |
| `Γ \| Θ ⊢ e @ r : C` | `Γ \| Θ ⊢ e @ r : C \| ε ▷ Θ` | The computation has an empty effect row and leaves the input resource row intact. |
| `Obs` | `Obs[P,E]` | The theorem fixes the progress carrier `P` and failure payload set `E`. |
| `complete_K` | `complete_K(F_fin)` | The finite fragment is the default. Name the fragment for any other claim. |
| `; Σ ;` | `; (Σ₀⇒Σ₁) ;` or `; (Σ⇒Σ) ;` | The derivation names both frontiers. Use the identity form only when the derivation establishes the identity transition. |

If an admission test, theorem, or closure condition makes a claim about a component of the judgment, write that component in full.

## 8  Rule-Display Schema

Inference rules use this canonical shape:

```text
premise₁
...
premiseₙ
sideCondition₁ ∧ ... ∧ sideConditionₘ
───────────────────────────────────────────────  (RULE-NAME)
conclusion
```

Rule and production names share one namespace. Two occurrences of the same identifier must refer to the same canonical rule (`stableRuleIdentifiers_K`). `VT-*` names value-type productions, `T-*` names typing rules, and `P-*` names property or proof rules.

For a theorem, state its premises and the conclusion they entail. Use `iff` when the claim runs in both directions. A theorem cited by name needs a corresponding obligation in `Φ` or in the [property sheet](metatheory/properties.md). The following forms express non-derivability or rejection.

```text
notDerivable(A → B)
A ↛ B
reject(claim)
```

`A ↛ B` means that the implication from `A` to `B` cannot be derived.

## 9  Companion Meta-Notation

The [companion notation](notation/meta.md) defines symbols for signatures, handlers, sessions, proof obligations, runner observations and equivalence.

## 10  Target and Admission Companion

The [target notation](notation/target.md) defines target mappings and the conditions for admitting a new abbreviation.
