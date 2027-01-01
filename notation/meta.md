# Koto Companion Meta-Notation

These symbols supplement the [notation tables](../notation.md).

## How to read the tables

These tables give the meaning of symbols used in handler admission, middleware, resource and session transformers, captured continuations and residual effects. They also define the runner lifecycle, terminal session dispositions and the evidence required to implement an abort.

For a proof, use the entries for finite fragments, closing substitutions, step-indexed worlds, relational environments, endpoint observations and equivalence in closing contexts (CIU). The tables distinguish rule labels from predicates with a truth condition. Each operator has a definition in the existing kernel planes.

## 9  Companion Meta-Notation

### Signature and Handler Families

Named signatures such as `Σ_iox`, `Σ_fd`, `Σ_io`, or `Σ_sess` are effect-signature aliases:

```text
Σ_name = {op_i : τ_i ⇝ σ_i}_{i∈I}
Σ_name ⊆ Δ
```

They elaborate to visible operation rows in `Δ`. In `Σ_name`, the subscripted identifier is a signature-family name; bare `Σ` remains the session frontier. Signature-family notation cannot be used by session rules unless translated by `sessionStep`.

For a handler `h`, `dom(h)` is its declared domain. The finite set `ops(h)`, also written `O(h)`, contains the operations it handles. The effect row `Δ` gives each operation its argument type `param(op)` and result type `result(op)`.

```text
handled(h,op) iff op ∈ ops(h)
resourceNeutral(op) iff
  resourceFlow(op)=identity
  ∧ no R[κ] occurs in param(op) or result(op)
ioxControlOp(op) iff
  ∃τ_a. op=iox::WouldBlock[τ_a] ∨ op=iox::More[τ_a]
```

For a generic handler derivation `D`, `genericHandlerOps(D)` is the set of operations discharged by the handler. Both source and staged handlers use the following restriction.

```text
genericHandlerRule(D) iff
  ruleName(D)∈{T-HANDLE,T-HANDLE-S,T-EXPR-HANDLE,T-EXPR-HANDLE-S}
generic_handlers_exclude(SessionOps,ioxControlOp) iff
  ∀D,op. genericHandlerRule(D) ∧ op∈genericHandlerOps(D)
    ⇒ op∉SessionOps ∧ ¬ioxControlOp(op)
```

`policyClauses(P)` gives the clauses of the named `iox` policy `P`. At an ordinary operation occurrence, `C` is the evaluation context selected by nearest-handler decomposition. The administrative value `κ[C]` carries its open derivation. Its latent row is the row of that derivation under a fresh answer. The result type and the resource and session transformers come from the same derivation. `reinstall(κ[C],h_s)` moves those frames under one additional shallow delimiter as defined by `DEEP-FIX-EQ`. [Typing a capture](../typing.md#ii1--core)

In the handler rules, `cuts(D_m,h)` indexes the possible typed operation occurrences and their innermost contexts under the input derivation. `cuts` at a reflected expression uses its staged frame derivation. `Dᵢ(C,B)` is a proof schema for the clause at one such occurrence with resumption result `B`. Its expansion is given with the [handler judgments](../typing.md#ii3--effects). At a reset, the following definition selects the least effect row that types the captured code at the specified answer type.

```text
resetDelimited(𝔈) iff
  ¬∃𝔈₁,𝔈₂. 𝔈=𝔈₁[reset 𝔈₂]
capturedRowReset(Γ,r,𝔈,τ,R)=Δ_k iff
  resetDelimited(𝔈)
  ∧ ∃a,Γ_a,Θ_a. a fresh
      ∧ bindResult(Γ,·,a:τ) ⇓ Γ_a | Θ_a
      ∧ Γ_a | Θ_a ⊢ reset 𝔈[pure a] @ r : Eff[R] | Δ_k ▷ ·
  ∧ ∀Δ'.
      (∃a,Γ_a,Θ_a. a fresh
        ∧ bindResult(Γ,·,a:τ) ⇓ Γ_a | Θ_a
        ∧ Γ_a | Θ_a ⊢ reset 𝔈[pure a] @ r : Eff[R] | Δ' ▷ ·)
      ⇒ Δ_k⊆Δ'
handlerExit(k,Θ,Θ') iff
  (k∉dom(Θ) ∧ Θ'=Θ)
  ∨ ∃τ_k. k:τ_k∈Θ ∧ aff(τ_k) ∧ Θ'=Θ\{k:τ_k}

HandlerDelimiter_K ::= DeepDelimiter_D(h) | ShallowDelimiter_D(h_s)
PolicyDelimiter_K ::=
    ReturnPolicyDelimiter_D[τ_e]
  | YieldPolicyDelimiter_D[τ_e](y)
  | BackoffPolicyDelimiter_D[τ_e](b)
EffectDelimiter_K ::= HandlerDelimiter_K ⊎ PolicyDelimiter_K

PolicyCtx[-] ::= ReturnPolicy_{τ_e}(-)
              | YieldPolicy_{τ_e}(y,-)
              | BackoffPolicy_{τ_e}(b,-)

policyBoundarySess(D)=id_{out(transformer(D))}
  where LIFT-POLICY(D) records transformer(D):Σ₀⇒Σ₁
policyInputType(D)=τ iff
  ∃Γ,τ_e,Δ,ψ,ξ.
    D : Γ ⊢ ξ : Expr[PolicyFrontier[τ,τ_e]] | Δ ; ψ
    ∧ ruleName(D)∈{T-EXPR-POLICY-RETURN,
                   T-EXPR-POLICY-YIELD,
                   T-EXPR-POLICY-BACKOFF}
wrapPolicy(ReturnPolicyDelimiter_D[τ_e],ξ)=ExprReturnPolicy_{τ_e}(ξ)
wrapPolicy(YieldPolicyDelimiter_D[τ_e](y),ξ)=ExprYieldPolicy_{τ_e}(y,ξ)
wrapPolicy(BackoffPolicyDelimiter_D[τ_e](b),ξ)=ExprBackoffPolicy_{τ_e}(b,ξ)
ops(DeepDelimiter_D(h))=ops(h)
ops(ShallowDelimiter_D(h_s))=ops(h_s)
ops(ReturnPolicyDelimiter_D[τ_e])
  = {iox::WouldBlock[policyInputType(D)],
     iox::More[policyInputType(D)]}
ops(YieldPolicyDelimiter_D[τ_e](y))
  = {iox::WouldBlock[policyInputType(D)],
     iox::More[policyInputType(D)]}
ops(BackoffPolicyDelimiter_D[τ_e](b))
  = {iox::WouldBlock[policyInputType(D)],
     iox::More[policyInputType(D)]}
splitHandler(op,σ)=(σ_i,hd,σ_o) iff
  σ=σ_i++hd::σ_o ∧ hd∈HandlerDelimiter_K ∧ op∈ops(hd)
  ∧ ∀hd'∈σ_i∩HandlerDelimiter_K. op∉ops(hd')
splitPolicy(op,σ)=(σ_i,pd,σ_o) iff
  σ=σ_i++pd::σ_o ∧ pd∈PolicyDelimiter_K ∧ op∈ops(pd)
  ∧ ∀pd'∈σ_i∩PolicyDelimiter_K. op∉ops(pd')
noEffectDelimiter(op,σ) iff
  splitHandler(op,σ)=⊥ ∧ splitPolicy(op,σ)=⊥
```

The guarded equation `deepFix(h,m)` in [reduction](../reduction.md) characterizes a deep handler in terms of shallow steps.

```text
handle m with h ≅ deepFix(h,m)
```

`deepFix` is `Meta_K`. It characterizes the source form `handle`; it cannot be bound in `Γ`, appear in source grammar, or be emitted as a target term.

These are `Meta_K` projections over handlers and effect rows. They cannot create handler coverage, consume `Θ`, or discharge `Φ`; the relevant typing or admission rule must state that separately.

`genericHandlerOps(D)` is `ops(h)` or `ops(h_s)`. `resourceNeutral`, `ioxControlOp`, `genericHandlerRule`, `generic_handlers_exclude`, and `handlerExit` are `Proof_K` predicates. `HandlerDelimiter_K`, `PolicyDelimiter_K`, and their disjoint union `EffectDelimiter_K` are `Realization_K` stack-frame sorts. `policyBoundarySess`, `policyInputType`, `wrapPolicy`, `splitHandler`, `splitPolicy`, and `noEffectDelimiter` are proof-relevant `Meta_K` projections. `frameDeriv(D,sf)` and `plugDeriv(D,σ)` are partial `Meta_K` operations on staged typing derivations, defined by the [runner's frame cases](../realization/runner.md). A policy delimiter is session-neutral at the output frontier of its derivation; the staged body and captured continuation frames retain the derivation's actual session transformer. Delimiters are not object syntax. Every generic handler footprint excludes both `SessionOps` and `ioxControlOp`; indexed session rules and dedicated policy rules retain those boundaries. Because the two delimiter families have disjoint operation domains, `splitHandler` and `splitPolicy` cannot both be defined for one well-typed operation frontier. `resetDelimited` is `Proof_K`; `capturedRowReset` is the partial `Meta_K` projection selecting the least visible effect row of the nearest-reset context at the declared environment, role, input type, and answer type. `bindResult` routes a resource-bearing input through `Θ`; no computation or linear value is inserted into unrestricted `Γ`. It neither captures a runner effect nor hides a residual operation.

### Middleware Notation

```text
Middleware = Handler → Handler
MiddlewareIdentity : Middleware
MiddlewareIdentity(h) = h
(m₁ ∘_L m₂)(h) = m₁(m₂(h))

AffineMiddleware =
  {m∈Middleware | ∀event,next. callsNext(m,event,next)≤1
                  ∧ noEscape(next,m,event)}
HostOnlyMiddleware = Middleware \ AffineMiddleware
MultiCallMiddleware =
  {m∈HostOnlyMiddleware | ∃event,next. callsNext(m,event,next)>1}
```

`Middleware`, `MiddlewareIdentity`, `AffineMiddleware`, `HostOnlyMiddleware`, and `MultiCallMiddleware` are `Meta_K` sorts or values. `∘_L` is ordered `Meta_K` endomorphism composition. `callsNext`, `noEscape`, `commuteMW`, `wrap`, `lift_Ω`, and `mk_E` are the `Proof_K`, `Meta_K`, or `Target_K` operators expanded by the [middleware rules](../realization/middleware.md). None is source syntax.

### Metatheory Law Operators

```text
elaborate : SurfaceInput_K ⇀ CanonicalArtifact_K
dispatch  : Dispatcher_K × Focus_K ⇀ Handler_K
step      : RuntimeState_K ⇀ RuntimeObservation_K
next      : RuntimeState_K ⇀ RuntimeObservation_K
Θ(t), Θ'(t) : RuntimeObservation_K → ResourceRow_K
```

Write `release(t,x:R[κ])` when `t` consumes `x` in one declared authority transition. The notation `scopeOpen(a) ▷ scopeClose(a,x)` means that `x` closes the scope token opened by `a`.

`SurfaceInput_K`, `CanonicalArtifact_K`, `Dispatcher_K`, `Focus_K`, `Handler_K`, `RuntimeState_K`, `RuntimeObservation_K`, and `ResourceRow_K` are meta-sorts, never source types. `elaborate` and `dispatch` are `Meta_K` partial functions. `step`, `next`, their resource-row projections, and scope events are `Realization_K`. The [logical relations](../metatheory/logical-relations.md) state their determinism and authority laws.

### Session Meta-Functions

```text
dual(S)          local dual endpoint type
proj(G,r)        endpoint projection of global type G at role r
roles(G)         finite set of roles in G
merge(S₁,S₂)     projection merge for uninvolved choice branches
compatible(S,T)  declared dual/projection compatibility
Σ @ r = S        lookup of role r in session frontier Σ
Σ[r↦S]           role-local session update
Σ₀⇒Σ₁            checked frontier transformer for one term
id_Σ : Σ⇒Σ       identity frontier transformer
in(id_Σ)=out(id_Σ)=Σ
transformer(D)  proof-relevant `Σ₀⇒Σ₁` projection of derivation D
sessionTransformer(Σ₀,Σ₁,Γ|Θ⊢e@r:T|Δ▷Θ') iff
  ∃D. D derives Γ|Θ⊢e@r:T|Δ▷Θ'
      ∧ transformer(D):Σ₀⇒Σ₁
action(D)       qualified session action and payload projected from D
elabΣ : Derivation_K × Term_K ⇀ Term_K
elabΣ_D(a) ≜ elabΣ(D,a)
level(elabΣ)=Meta_K
actionΣ(op,v,ψ) ⇀ a where op∈SessionOps\{sess::Offer},
  v:param(op), ψ:Σ₀⇒Σ₁,
  and a∈{send,recv,close,select_l,select_r}
level(actionΣ)=Meta_K
in(ψ), out(ψ)   input and output session frontiers of proof witness ψ
SessionTrace_K = νX. 1 + SessionAction_K × X
TraceLanguage_K = ℘(SessionTrace_K)
R_r(D,γ,ω; u,a,ω')  finite returning observation with its answer and successor
I_r(D,γ,ω; z)        productive infinite observation
trace_r(D,γ,ω) : TraceLanguage_K
project(u),project(z)  project payloads to types, preserving actions and labels
u·v, u·z              prepend a finite word to a finite or infinite word
E_tr : Meta_K trace-language expression
F_tr : TraceLanguage_K → TraceLanguage_K
traceGuarded(F_tr) : Proof_K
gfix : (TraceLanguage_K → TraceLanguage_K) ⇀ TraceLanguage_K
dualAct : SessionAction_K → SessionAction_K
dualTrace : SessionTrace_K → SessionTrace_K
dualLanguage(L,L') iff L'={dualTrace(t) | t∈L}
frontierDual(Σ,r,Σ',r') dual or jointly absent role-local frontiers
compatibleTransformer_{r,r'}(D,D')  dual frontiers and compatible residual behaviors
dualTransformer_{r,r'}(D,D')        dual frontiers and exact projected languages
ψ₁:Σ₀⇒Σ₁ ∧ ψ₂:Σ₁⇒Σ₂
  ⇒ (ψ₁;ψ₂):Σ₀⇒Σ₂
id_Σ;ψ=ψ=ψ;id_Σ
ψ₁:Σ₀⇒Σ₁ ∧ ψ₂:Σ₁⇒Σ₂ ∧ ψ₃:Σ₂⇒Σ₃
  ⇒ (ψ₁;ψ₂);ψ₃=ψ₁;(ψ₂;ψ₃):Σ₀⇒Σ₃

actionΣ(op,v,ψ)=a iff
  ∃D. D derives a∈{send,recv,close,select_l,select_r}
      ∧ action(D)=(op,v)
      ∧ transformer(D)=ψ
  ∧ ∀a',D'.
      (D' derives a'∈{send,recv,close,select_l,select_r}
       ∧ action(D')=(op,v)
       ∧ transformer(D')=ψ)
      ⇒ a'=a
```

`SessionAction_K`, `SessionTrace_K`, and `TraceLanguage_K` are `Meta_K` proof views. `actionΣ` is the partial `Meta_K` inverse of proof-relevant session elaboration for non-Offer actions; it is defined only when every derivation with the displayed operation, payload, and transformer reconstructs the same source action. `dualAct`, `dualTrace`, `trace_r`, `project` and `gfix` are `Meta_K` functions. `E_tr` ranges over positive language expressions and `F_tr` denotes the induced language function. `traceGuarded`, `R_r`, `I_r`, `dualLanguage`, `frontierDual`, `peerCompatible`, `compatibleTransformer` and `dualTransformer` are proof predicates. The closing assignment γ and world ω instantiate the derivation with its existing kernel assumptions. `sessionTransformer` remains judgment-indexed. Composition requires matching intermediate frontiers and passes the first computation’s actual result and successor world to its continuation. [Session observations and pairing](../metatheory/sessions-outcomes.md#vii3--session-transformer-lift)

### Finite-Fragment Notation

The completeness fragment is indexed by derivation evidence rather than by an undeclared property of a prose-described term. Its structural projections are:

```text
Term_K, Type_K, Derivation_K, FixSite_K,
ReductionPath_K, RecursiveUsePath_K : Meta_K

subderivations : Derivation_K → finite ℘(Derivation_K)
runtimePayloadTypes,contractedTypes : Derivation_K → ℘(Type_K)
fixSites : Term_K → finite ℘(FixSite_K)
successors_K : Term_K → ℘(Term_K)
reductionPaths_K : Term_K → ℘(ReductionPath_K)
unfoldCount : ReductionPath_K × FixSite_K → ℕ∪{∞}
recursiveUsePaths : Derivation_K → finite ℘(RecursiveUsePath_K)
guardTypes : RecursiveUsePath_K → ℘(Type_K)
stepIndexValues : RecursiveUsePath_K × Type_K → finite ℘(ℕ)

reductionPaths_K(e) =
  {π | π is a finite or infinite sequence
       ∧ π₀=e
       ∧ ∀i with πᵢ₊₁ defined. πᵢ↦πᵢ₊₁}

recursiveUsePaths(D) =
  {p | p is a path in the finite derivation tree of D
       from a rule typing an occurrence-tagged `fix(λf.λx:σ.e_f)`
       to a subderivation typing one recursive occurrence of f in e_f}

subderivations(D) = the finite node set of the derivation tree rooted at D

runtimePayloadTypes(D) =
  {τ | ∃D'∈subderivations(D).
       D' types τ at a runtime data position of a value constructor,
       `pure`, an operation parameter or result, a session message,
       an endpoint-observation payload, or a terminal result}

contractedTypes(D) =
  {τ | ∃D'∈subderivations(D),x.
       D' uses Γ-contraction on x:τ}

fixSites(e) = the finite set of occurrence-tagged `fix` forms in e
successors_K(e) = {e' | e↦e'}
unfoldCount(π,f) = the number, possibly ∞, of `β-FIX` steps at f along π

guardTypes(p) =
  {X | p crosses a rule whose explicit χ premise uses X as the guard
       for the recursive-use subderivation}
stepIndexValues(p,X) =
  {n∈ℕ | p contains an explicit StepIndex witness n for guard carrier X}
```

The first-order boundary forbids mobile or replicated code carriers while retaining statically bound λ, handler, and continuation syntax:

```text
codeBearing_K(T) iff
  T contains a type subexpression generated by
    τ₁→τ₂ | τ₁⇒[Δ]T₂ | τ₁⊸[Δ]T₂
  | ∀α.τ | ∀α<:F[α].τ
  | Cont[R,τ] | Expr[τ]
  | ReqExpr[τ] | ForcingExpr[τ] | RuleExpr[τ]
  | CheckedExpr[τ,σ] | GuardedExpr[τ,σ]
  | SuspensionView[τ,σ;Δ] | IndexedSuspensionView[τ,σ;Δ]
  | Frontier[τ,σ;Δ] | IndexedFrontier[τ,σ;Δ]
  | Resumed[τ]

firstOrder(D) iff
  ∀τ∈runtimePayloadTypes(D)∪contractedTypes(D). ¬codeBearing_K(τ)
```

Thus a higher-order form may occur only as statically bound calculus syntax; it cannot be returned, stored in runtime data, transmitted by an operation or session action, exposed as an endpoint payload, or duplicated by Γ-contraction.

The finite branching, guard, and recursion witnesses are exact:

```text
finitelyBranching(e) iff
  ∀u. e↦*u ⇒ finite(successors_K(u))

guardCarrier_fin(p,N,SuspensionView[τ_c,τ_a;Δ]) iff true

guardCarrier_fin(p,N,IndexedSuspensionView[τ_c,τ_a;Δ]) iff
  ∅≠stepIndexValues(p,IndexedSuspensionView[τ_c,τ_a;Δ])
  ∧ ∀n∈stepIndexValues(p,IndexedSuspensionView[τ_c,τ_a;Δ]). n≤N

X∉{SuspensionView[τ_c,τ_a;Δ],
    IndexedSuspensionView[τ_c,τ_a;Δ]}
  ⇒ ¬guardCarrier_fin(p,N,X)

guardedOnlyThrough_fin(D,N) iff
  ∀p∈recursiveUsePaths(D).
    ∃X∈guardTypes(p). guardCarrier_fin(p,N,X)

recursionBound(e,N) iff
  N∈ℕ
  ∧ ∀π∈reductionPaths_K(e),f∈fixSites(e). unfoldCount(π,f)≤N
```

`recursiveUsePaths(D)=∅` makes `guardedOnlyThrough_fin` vacuously true. The dynamic bound remains mandatory, so an admitted suspension guard cannot restore unbounded recursion.

```text
level(Term_K,Type_K,Derivation_K,FixSite_K,
      ReductionPath_K,RecursiveUsePath_K)=Meta_K
level(subderivations,runtimePayloadTypes,contractedTypes,
      fixSites,successors_K,reductionPaths_K,unfoldCount,
      recursiveUsePaths,guardTypes,stepIndexValues)=Meta_K
level(codeBearing_K,firstOrder,finitelyBranching,guardCarrier_fin,
      guardedOnlyThrough_fin,recursionBound)=Proof_K
```

### Proof and Admission Predicates

```text
Val_K : Type_K → ℘(Term_K)
level(Val_K)=Meta_K
level(OutcomeJoinCarrier_Π[E],OutcomeJoinWitness_Π[τ_e],
      payloadJoin(Π,E))=Proof_K
level(⊔ₒ : Outcome[τ_e]×Outcome[τ_e]→Outcome[τ_e])=Object_K
level(π_cf,⊑_Π,⊔_cf^Π,merge_cf^Π,⊔ₒ^Π,liftMerge_{Π,E},
      lub_⊑Π,strictPayload_Π)=Meta_K
terminalCtrl : Role×Ctrl[E]×R_out×Π×Φ→Bool
r,p,q : Role
level(Role)=Meta_K
terminalPolicy : Role×E×Π×Φ→Bool
recoverableFailure : Role×E×Π×Φ→Bool
completedFrontierEvidence : R_out×Π×Φ→Bool
SessionDisposition_K, RoleDispositionProof_K,
TerminalSessionDispositionProof_K, AbortLoweringProof_K : Meta_K
RoleDispositionProof_K =
  ⟨dispObligation : SessionDisposition_K,
   dispRole : Role,
   dispInput : S,
   dispOutput : S⊎{absent},
   dispUseCount : ℕ⟩
TerminalSessionDispositionProof_K =
  ⟨roleProofs : Role ⇀ RoleDispositionProof_K,
   terminalOutput : Σ⟩
AbortLoweringProof_K =
  Target_K × Target_K × TargetTypingDerivation_K
sessionAuthority : RoleDispositionProof_K → Σ
sessionAuthority(δ) = {dispRole(δ) ↦ dispInput(δ)}
abortAdapter_Ω : SessionDisposition_K × Target_K ⇀ Target_K
abortImage_Ω :
  TargetTypingDerivation_K ⇀ (SessionDisposition_K × Target_K)
RoleDispositionWitness_K :
  SessionDisposition_K×Role×S → ℘(RoleDispositionProof_K)
TerminalSessionDispositionWitness_K :
  SessionDisposition_K×Σ → ℘(TerminalSessionDispositionProof_K)
terminalSessionDisposition : SessionDisposition_K×Σ → Bool
sessionTerminalAt : Role×Σ → Bool
SessionAbortWitness :
  SessionDisposition_K×Σ×ResourceRow_K×Φ×Π×ResourceRow_K → ℘(R_out)
sessionAbort :
  SessionDisposition_K×Σ×ResourceRow_K×Φ×Π×ResourceRow_K → Bool
AbortLoweringWitness :
  TargetProfile_K×HostManifest_K×SessionDisposition_K×Target_K
  → ℘(AbortLoweringProof_K)
abortWitness :
  TargetProfile_K×HostManifest_K×SessionDisposition_K×Target_K → Bool
level(terminalCtrl,terminalPolicy,recoverableFailure,
      completedFrontierEvidence,successorAuthority)=Proof_K
level(SessionDisposition_K,RoleDispositionProof_K,
      TerminalSessionDispositionProof_K,AbortLoweringProof_K,
      RoleDispositionWitness_K,TerminalSessionDispositionWitness_K,
      SessionAbortWitness,AbortLoweringWitness,
      dispObligation,dispRole,dispInput,dispOutput,
      dispUseCount,roleProofs,terminalOutput,sessionAuthority,
      abortAdapter_Ω,abortImage_Ω)=Meta_K
level(terminalSessionDisposition,sessionTerminalAt,
      sessionAbort,abortWitness)=Proof_K
adminTyped(a°,T,Δ,Θ',ψ) : Bool
noRawSessionPerform(a°) : Bool
level(adminTyped,noRawSessionPerform)=Proof_K
level(side,modalFootprint,temporalFootprint)=Meta_K
level(sessionSide,modalSide,temporalSide)=Proof_K
level(capturedRowReset)=Meta_K
level(resetDelimited,sessionTransformer,residualEffectsNamed)=Proof_K
level(sideConditions)=Proof_K
RuleLabel_K = {ℓ∈Bytes | |ℓ|>0}
level(RuleLabel_K)=Meta_K
reportPass : Report → Bool
level(reportPass)=Meta_K

residualEffectsNamed(Δ₁,Δ₂) iff
  row(Δ₁) ∧ row(Δ₂) ∧ Δ₁⊔Δ₂↓
  ∧ ∀op∈dom(Δ₁)∪dom(Δ₂).
      ∃!τ,σ. op:τ⇝σ∈(Δ₁⊔Δ₂)
```

When a cut joins two computations, `sideConditions(Δ₁,Δ₂,Φ,Π)` requires explicit assumptions about the cut, its context, and its scheduler. They must preserve effect order and allow only interleavings permitted by `Φ` and `Π`. [Bind cut](../metatheory/properties.md#1--structural-soundness)

`WF_K(J_K)` means that the full kernel judgment is well formed. For example, the session transformer must agree with the source judgment, and `ok`, `wouldBlock`, and `errMore` must denote distinct outcomes. The [definition of well-formedness](../metatheory/properties.md#0--property-carrier) gives the conditions on every component.

`admissible_K(X)` is the admission test for a conservative extension. `VerificationEvidence(E)` records the artifact and specification checked. `admissibleEvidence_K(E)` asks whether that evidence supports the claim within its stated scope.

When checking succeeds, it returns a principal scheme `S` and a derivation `D`. Each admissible ground substitution `θ` instantiates both to the same output tuple `(T, Δ, Θ', Σ₁)`.

```text
algorithmicDerive(e,Γ,Θ,Σ₀,r) ⇓ (S,D)
level(algorithmicDerive)=Meta_K
Planes_K = {Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π}
level(Planes_K,canonicalPlanes)=Meta_K
level(planeRoute,metaOrDerived,admittedExtension,noExtraKernelPlane)=Proof_K
```

| Notation | How to read it |
|---|---|
| `canonicalPlanes(J_K,Obs)`, `noExtraKernelPlane` | The first names the components of the judgment and observation. The second requires them to be exactly `Planes_K`. A name marked `metaOrDerived(x)` belongs to the metalanguage or is defined from existing notation. |
| `admittedExtension(X)`, `planeRoute(X)` | An admitted extension identifies the existing components it uses, with `∅ ≠ planeRoute(X) ⊆ Planes_K`. |
| `preserves(…)`, `proves(…)` | Read the first as a requirement to carry the stated property through a change. The second requires a proof of the claim. |
| `pairwiseDisjoint(Δ,Θ,χ,Μ)`, `policyIndependent(Π,Σ,Φ)` | Effects, ownership, context, and runner memory have distinct roles. The control policy is independent of the session and temporal assumptions. |
| `noHidden(…)`, `notDerivable(A)` | Each assumption or operation named in `noHidden` must be explicit. `notDerivable(A)` says that the calculus has no derivation of `A`. |
| `total(f)` | `f` is defined on every input in its declared domain. |

```text
usageWellFormed(Θ, linear ∨ affine) iff
  ∀x:τ∈Θ. lin(τ) ∨ aff(τ)
level(usageWellFormed)=Proof_K

noCollapse(c₁,c₂,c₃) iff
  ∃E. {c₁,c₂,c₃} ⊆ Ctrl[E]
  ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃

noCollapse(Δ,Θ,χ,Μ,Σ,Φ,Obs,Π) iff
  pairwiseDisjoint(Δ,Θ,χ,Μ)
  ∧ policyIndependent(Π,Σ,Φ)
  ∧ ∀P,E. Obs[P,E] = P × Ctrl[E]
  ∧ noCollapse(ok,wouldBlock,errMore)
  ∧ ∀E. notDerivable(uniform(Ctrl[E] → R_out)
                           without named route evidence)
  ∧ notDerivable(R_out → Θ as source ownership)

level(noCollapse)=Proof_K

χ⊢monotone(leq,r)
  iff ∀c,c'. preorderHolds(leq,c,c') ∧ need(c,r) ⇒ need(c',r)
χ⊢monotone(leq,q)
  iff ∀c,c'. preorderHolds(leq,c,c') ∧ needExpr(c,q) ⇒ needExpr(c',q)
χ⊢kripkeStepLaw(leq,p)
  iff (∀c,c',n,v. preorderHolds(leq,c,c') ∧ p(c,n,v) ⇒ p(c',n,v))
      ∧ (∀c,n,m,v. n≤m ∧ p(c,m,v) ⇒ p(c,n,v))
```

To reassociate binds, `assocAdmissible(m,f,g,χ,Φ)` requires the stated premises about the bind, its context, and the scheduler. To replace `bind m pure` with `m`, `rightUnitAdmissible(m)` requires a proof that context-dependent control can neither inspect nor redirect the trailing `pure`. Both expressions must expose the same effects, resources, context, session state, runner memory, temporal obligations, endpoint observations, and control policy (`Δ, Θ, χ, Σ, Μ, Φ, Obs, Π`). [Bind equations](../reduction.md#iii2--monad-laws)

```text
adminTyped(a°,T,Δ,Θ',ψ) iff
  ∃D,Γ,Θ,r,Σ₀,Σ₁,a.
    D : Γ|Θ⊢a@r:T|Δ▷Θ' ; ψ:Σ₀⇒Σ₁
    ∧ elabΣ_D(a) ↦ a°
noRawSessionPerform(a°) iff
  ∃T,Δ,Θ',ψ. adminTyped(a°,T,Δ,Θ',ψ)

completedFrontierEvidence(ρ,Π,Φ) iff
  ∃D_run,D_route,v,c,ξ,μ,μ',Θ,Μ.
    D_run : μ ; c ⊢_Μ stepObserve(c,ξ)
              ⇓ done(v,completed(c)) ; μ'
    ∧ D_route :
        routedFrontier(done(v,completed(c)),readOnly(Θ),Φ,Π)
    ∧ ρ=routeEvidence(D_run,D_route)

terminalCtrl(r,ok,ρ,Π,Φ) iff
  q_out(ρ)=ok ∧ completedFrontierEvidence(ρ,Π,Φ)
terminalCtrl(r,fail(e),ρ,Π,Φ) iff
  q_out(ρ)=fail(e) ∧ terminalPolicy(r,e,Π,Φ)
¬terminalCtrl(r,wouldBlock,ρ,Π,Φ)
¬terminalCtrl(r,errMore,ρ,Π,Φ)
recoverableFailure(r,e,Π,Φ) iff
  ¬terminalPolicy(r,e,Π,Φ) ∧ ¬terminal(r)

RoleDispositionWitness_K(d,r,S) =
  {δ∈RoleDispositionProof_K |
    dispObligation(δ)=d
    ∧ dispRole(δ)=r
    ∧ dispInput(δ)=S
    ∧ dispOutput(δ)=absent
    ∧ dispUseCount(δ)=1}

TerminalSessionDispositionWitness_K(d,Σ) =
  {δ∈TerminalSessionDispositionProof_K |
    dom(roleProofs(δ))=dom(Σ)
    ∧ ∀r∈dom(Σ).
        roleProofs(δ)(r)∈RoleDispositionWitness_K(d,r,Σ(r))
    ∧ ∀r≠r'∈dom(Σ).
        sessionAuthority(roleProofs(δ)(r))
          ∩ sessionAuthority(roleProofs(δ)(r'))=∅
    ∧ terminalOutput(δ)=∅}

terminalSessionDisposition(d,Σ) iff
  TerminalSessionDispositionWitness_K(d,Σ)≠∅

SessionAbortWitness(d;Σ,Θ,Φ,Π;Θ') =
  { ρ∈R_out |
      d∈Φ
      ∧ terminalSessionDisposition(d,Σ)
      ∧ finalizationRoute(ρ)
      ∧ ∃E. q_out : R_out → Ctrl[E]
        ∧ ∃r∈dom(Σ),e∈E. terminalCtrl(r,fail(e),ρ,Π,Φ)
      ∧ finalizationOnce(ρ,Θ,Θ')
      ∧ declaredAuthorityFlow(Θ,Θ') }

sessionAbort(d;Σ,Θ,Φ,Π;Θ') iff
  SessionAbortWitness(d;Σ,Θ,Φ,Π;Θ') ≠ ∅

AbortLoweringWitness_{Ω,𝓗}(d,x) =
  {⟨I_a,g_a,D_a⟩∈AbortLoweringProof_K |
    WFHostManifest(𝓗)
    ∧ abortAdapter_Ω(d,x)=I_a
    ∧ g_a=emit_Ω(I_a)
    ∧ validHostManifest(I_a,Ω,𝓗)
    ∧ D_a∈typingDerivations_Ω(𝓗,g_a)
    ∧ targetUseCoherent(Ω,𝓗,g_a)
    ∧ resolvedHostUses(D_a)=requiredHostUses(I_a,Ω)
    ∧ abortImage_Ω(D_a)=⟨d,x⟩}

abortWitness_{Ω,𝓗}(d,x) iff
  AbortLoweringWitness_{Ω,𝓗}(d,x)≠∅
```

See [sessions and outcomes](../metatheory/sessions-outcomes.md), the [typing rules](../typing.md) and [coeffect realization](../realization/coeffects.md) for the exact expansions of these declarations.

The proof predicates can certify a rule or extension but are not object terms. The `Meta_K` projections and report discriminator cannot create proof evidence. `noRawSessionPerform` is exactly the range predicate of proof-relevant `elabΣ`. The [defining clauses](../metatheory/sessions-outcomes.md) admit a session operation only through its checked `perform^ψ` or `ExprEffect^ψ` image. `terminalSessionDisposition(d,Σ)` consumes every active role-local frontier in `Σ` exactly once as an exceptional exit. It does not add an `aborted` session type or a `Ctrl[E]` constructor.

### Observation and Runner Helpers

| Notation | What it identifies |
|---|---|
| `localObs(e,r)` | The observation in `Obs[P,E]` visible at role `r`. |
| `e ⇓_{Obs[P,E]}^{r,Π} o` | Executing a closed source use at `r` under policy `Π` produces observation `o`. |
| `ctrl(o)`, `π_ctrl(o)` | The `Ctrl[E]` component of an observation in `Obs[P,E]`. |
| `liveFrontier(e,r)` | The role observes a nonterminal step with a live successor. |
| `terminalOk(e,r)`, `terminal(r)` | The former says that the computation succeeded terminally at `r`. The latter says that the role is terminal. |
| `releaseOnce(Θ_f)` | Release each resource in the specified finalizable subset `Θ_f` exactly once. Other resources in `Θ` are outside this obligation. |
| `retryAuthority(Θ,Θ')` | Pending execution preserves the ownership needed to retry. |
| `roleSlice(Θ,r)` | The part of resource row `Θ` attributed to `r`. |
| `successorAuthority(ρ)` | Operation-specific evidence for one live successor in the history of the request. |
| `finalizationOnce(ρ,Θ,Θ')` | Under evidence `ρ`, consume the named finalizable subset exactly once and preserve every other authority in `Θ`. |
| `finalizationRoute(ρ)` | The runner evidence explicitly selects a finalizing exit. |
| `sameRoute(ρ,ρ')` | Both pieces of runner evidence refer to the same route. |
| `scheduleIndependentSafety(ρ,ρ',Φ)` | The temporal safety premise for equating the schedules associated with these two pieces of evidence. |

The resource rows before and after a step satisfy `declaredAuthorityFlow` exactly when at least one of the following holds. The rows are equal, an operation authorizes the transition, or the runner takes a finalizing exit and accounts for the resources it releases.

```text
declaredAuthorityFlow(Θ,Θ') iff
  Θ'=Θ
  ∨ ∃op,v. opStep(op,v,Θ,Θ')
  ∨ ∃ρ. finalizationRoute(ρ) ∧ finalizationOnce(ρ,Θ,Θ')
```

`roleSlice : ResourceRow_K×Role→ResourceRow_K` is a `Meta_K` projection. `abs(Θ,Σ,x)` is the `Meta_K` abstract state indexed by the exact resource row and session frontier of a canonical Expr representation or realized frontier `x`. The primitive relation `μ ~ abs(Θ,Σ,x)` is `Proof_K`; it holds only when `μ` materializes that indexed state without supplying a `Δ`, `Θ`, `χ`, or `Σ` transition.

The runner lifecycle has one canonical `Realization_K` operator family:

```text
RunnerMemory_K, RunnerSlab_K, RunnerObservation_K  realization meta-sorts
configuredFrontierRequest(μ,q)                  admitted finite size request
openRunner_Μ : RunnerMemory_K × ℕ
               ⇀ RunnerSlab_K × RunnerMemory_K
liveSlab(μ,slab_m)                              slab_m is live in μ
materialize_Μ : RunnerMemory_K × RunnerSlab_K × View[τ_c,τ_a]
               ⇀ RunnerObservation_K × RunnerMemory_K
closeRunner_Μ : RunnerMemory_K × RunnerSlab_K ⇀ RunnerMemory_K
open(q)                                           runner-open judgment action
drain(slab_m)                                     runner-close judgment action
```

`openRunner_Μ`, three-argument `materialize_Μ`, and `closeRunner_Μ` are the only lifecycle names. Their partiality is discharged by `configuredFrontierRequest` or `liveSlab`; they materialize `Μ` only and never change source `Δ`, `Θ`, `χ`, or `Σ`. `releaseOnce` remains the distinct `Proof_K` obligation for a named finalizable subset of `Θ`.

For a closed, well-typed source use `u` under its fixed `WF_K` derivation, observation production expands without logical-relation membership:

```text
sourceBoundary(u) iff
  value(u) ∨ pureReturn(u) ∨ frontier_K(u)

u ⇓_{Obs[P,E]}^{r,Π} o iff
  ∃u_f. u↦*u_f
    ∧ sourceBoundary(u_f)
    ∧ localObs(u_f,r)=o ∈ Obs[P,E]
```

CQE and runtime-observation helper notation is `Realization_K` unless declared as proof evidence or projected through `q_out`:

```text
CQEView, MoreEvidence_K runner-observation meta-sorts
projectCQE : Shadow[Ring] → CQEView
result(cqe), flags(cqe), errno(obs), payload(obs)
cqeCtrl(obs)        quotient-ready control classifier for CQE observation
moreEvidence : Shadow[Ring] → MoreEvidence_K
temporalRoute : MoreEvidence_K×Φ→Bool
matchedPending : R[Token[Ring]]×Shadow[Ring]→Bool
terminalCQE : Role×R[Token[Ring]]×Shadow[Ring]×R_out×Π×Φ→Bool
level(matchedPending,terminalCQE,temporalRoute)=Proof_K
currentWorld(s)     context carried by indexed suspension s
currentIndex(s)     step-index carried by indexed suspension s
preorderHolds(leq,c,c') world-extension observation
forcingHolds(f,c)   forcing satisfaction observation
forcingMonotoneAt(f,c,c') forcing monotonicity observation
holds(rel,c,n,v)    relation-membership observation
```

None of these helpers is a new `Ctrl[E]` constructor. Endpoint control still uses only `ok`, `wouldBlock`, `errMore`, and `fail(e)`. `preorderHolds`, `forcingHolds`, `forcingMonotoneAt`, and `holds` are `Meta_K`: they observe abstract χ-carriers and never license ordinary source application or an implicit coercion to a function type.

### Equivalence Notation

```text
RoleEnvironment_K, BindingName_K, TypeVariable_K, RelationBinding_K : Meta_K
World_K = ℕ × RoleEnvironment_K × Θ × Σ × Μ × Φ
WorldPredicate_K = World_K → Bool
Proposition_K = {P∈WorldPredicate_K |
                   indexDownwardClosed(P) ∧ kripkeMonotone(P)}
RuntimePart_K = RoleEnvironment_K × Θ × Σ × Μ × Φ
WorldFamily_K = BindingName_K ⇀_fin World_K
RelationBinding_K =
  {U,A,L} × Type_K × (World_K → ℘(Term_K × Term_K))
RelationEnv_K = TypeVariable_K ⇀_fin RelationBinding_K
ζ : RelationEnv_K
VisibleStep_K : Meta_K
CorrespondingVisibleSteps_K :
  VisibleStep_K×VisibleStep_K×RuntimePart_K×RuntimePart_K → Bool
MatchedVisibleStep_K =
  ⟨leftStep : VisibleStep_K,
   rightStep : VisibleStep_K,
   stepInput : RuntimePart_K,
   stepOutput : RuntimePart_K,
   correspondence :
     CorrespondingVisibleSteps_K(leftStep,rightStep,stepInput,stepOutput)⟩
worldIndex : World_K → ℕ
runtimePart : World_K → (RoleEnvironment_K × Θ × Σ × Μ × Φ)
dropIndex : World_K → World_K
Later_K : Proposition_K → Proposition_K
downwardClosed,indexDownwardClosed,kripkeMonotone : WorldPredicate_K → Bool
pendingObligations : Φ → Φ
ftv : Type_K → finite ℘(TypeVariable_K)
relationTypeSubst : RelationEnv_K → (TypeVariable_K ⇀_fin Type_K)
relationUse : RelationEnv_K × Type_K ⇀ {U,A,L}
baseRel_K : Type_K × World_K ⇀ ℘(Term_K × Term_K)
interfaceRel_K : Type_K × World_K ⇀ ℘(Term_K × Term_K)
sourceRel_K : Type_K × RelationEnv_K × World_K
              ⇀ ℘(Term_K × Term_K)
laterRel_K : (World_K → ℘(Term_K × Term_K))
             ⇀ (World_K → ℘(Term_K × Term_K))
EffRel : RelationEnv_K × World_K × Type_K ⇀ ℘(Term_K × Term_K)
InstVal_K,InstComp_K : RelationEnv_K × Type_K → ℘(Term_K)
postWorlds : World_K × Type_K × Term_K × Term_K → ℘(World_K)
valueRelationExhaustive,computationRelationExhaustive :
  ℘(Type_K) → Bool
allFormedValueTypes,allFormedComputationTypes : ℘(Type_K)
BaseRelCarrier_K,InterfaceRelCarrier_K : ℘(Type_K)
ownership : World_K → ResourceRow_K
RelFrame_K : World_K × ResourceRow_K × WorldFamily_K → Bool
supportedBy : Term_K × World_K → Bool
support(t)⊆w iff supportedBy(t,w)
persistentExtension : RoleEnvironment_K × RoleEnvironment_K → Bool
persistentTemporalEvidenceExtension : Φ × Φ → Bool
usageCompatible : {U,A,L} × (World_K → ℘(Term_K × Term_K)) → Bool
targetIndependentSourceFormation : Type_K → Bool
sourceRelatorLaws_K : Bool
relAdmissible :
  {U,A,L} × Type_K × (World_K → ℘(Term_K × Term_K)) → Bool
WFRelationEnv_K : RelationEnv_K → Bool
reflEnv,symEnv,transEnv : RelationEnv_K × Type_K → Bool
WorldStep_K : MatchedVisibleStep_K × World_K × World_K → Bool
pendingResume_K[τ_c,τ_a;Δ](ψ,op,s₁,s₂,(v₁,c₁),(v₂,c₂),a,w') : Bool
pendingDiscard_K(s₁,s₂,a) : Bool
pendingAbort_K(ψ,s₁,s₂,a,w,w') : Bool
pendingSuccessor_K(ψ,op,s₁,s₂,w) : Bool

e₁ ≅ e₂      host-observational equivalence over closing contexts
e₁ ≈ctx e₂   Koto contextual equivalence over Obs[P,E]
γ₁ ~_{ζ,w}^{Γ|Θ} γ₂ relation-environment-, context-, and world-indexed logical environment relation
x ≈_Π y      Π-declared observational quotient
p₁ ≈_P p₂   progress-carrier operational equivalence
o₁ ≈_Obs^Π o₂ endpoint-observation equivalence
e₁ ≈ciu e₂   operational closed-instantiation-of-use equivalence
⟦τ⟧ᵛ_{ζ,w}   value logical relation under relation environment ζ at world w
⟦C⟧ᶜ_{ζ,w}   computation logical relation under ζ at world w
⟦τ⟧_w,⟦C⟧ᶜ_w abbreviations under the fixed enclosing ζ

level(RoleEnvironment_K,BindingName_K,TypeVariable_K,RelationBinding_K,
      World_K,WorldPredicate_K,
      Proposition_K,RuntimePart_K,
      WorldFamily_K,RelationEnv_K,ζ,VisibleStep_K,MatchedVisibleStep_K,
      leftStep,rightStep,stepInput,stepOutput,
      worldIndex,runtimePart,dropIndex,Later_K,pendingObligations,ftv,
      relationTypeSubst,relationUse,
      baseRel_K,interfaceRel_K,sourceRel_K,laterRel_K,
      EffRel,InstVal_K,InstComp_K,postWorlds,
      allFormedValueTypes,allFormedComputationTypes,
      BaseRelCarrier_K,InterfaceRelCarrier_K,ownership)=Meta_K
level(CorrespondingVisibleSteps_K,correspondence,downwardClosed,
      indexDownwardClosed,kripkeMonotone,
      supportedBy,persistentExtension,persistentTemporalEvidenceExtension,
      usageCompatible,targetIndependentSourceFormation,
      sourceRelatorLaws_K,relAdmissible,WFRelationEnv_K,
      reflEnv,symEnv,transEnv,
      valueRelationExhaustive,computationRelationExhaustive,
      RelFrame_K,WorldStep_K,pendingResume_K,pendingDiscard_K,pendingAbort_K,
      pendingSuccessor_K)=Proof_K
```

The predicate `closing_K(γ;Γ|Θ)` holds exactly when `γ` supplies a closed value of the declared type and role for every name in the two contexts, with domain `dom(γ) = dom(Γ) ⊎ dom(Θ)`. The values assigned to names in `Θ` must partition the resources in `Θ` exactly. Each resource belongs to one value, so the assignment can neither drop it nor use it twice.

To close a term in the logical relation, substitute the types first.

```text
e[ζ;γ] ≜ e[relationTypeSubst(ζ)][γ]
```

The values in `γ` have the resulting closed source types. This order gives the instances used in `InstVal_K` and `InstComp_K`. To read `e₁ ≈ciu e₂`, close the terms, place them in a source evaluation context, and compare their observations using `≈_Obs^Π`. Relating the two terms in the logical relation requires a separate theorem. [Closing contexts and CIU](../metatheory/logical-relations.md#ix11--closure-lemmas-compatibility-and-ciu)

Equivalence notation is `Meta_K` or `Proof_K`. It never licenses definitional equality unless a local rule explicitly declares that equality.
