# Koto Formal Properties

These statements specify what a proof of the minimal Koto calculus must establish. Each property is a claim about the calculus and its judgments. See the [correspondence guide](../correspondence.md) for the assumptions and scope of the checked fragments.

The checked fragments cover finite endpoint sequencing, branching, release and local sessions. A separate unrestricted polymorphic fragment establishes progress, preservation and exact call counts under type erasure with recursive functions. Its pure-arrow extension checks each formed usage under type abstraction and preserves every free owner's demand along every finite reduction. For opaque inputs it characterizes which input can return and which calls a certified specialization eliminates. [Scope and proofs](../correspondence.md#owned-arguments-and-pure-utility-specialization) The ground binding fragment proves lexical scope, conservation, executable residual inference and erasure of the scope check. Its symbolic plan preserves the returned value, residual ownership and ordered releases under every kind-preserving assignment. With distinct incoming handles the caller recovers the residual by removing the returned and released identities from its input row. The returned value and release order thus decide equivalence on a fixed, well-formed schema. Plans compose at a lexical bind and lower to one endpoint instruction per release. With a single admitted request borrowing at most one input, consecutive successful-poll counts distinguish all unequal release words. [Ownership plan](../Proof/OwnershipPlan.lean) · [Host observation](../Proof/LoanObservation.lean) The full-calculus obligations below remain open.

For finite open handler bodies, the checked extractor admits a closed endpoint exactly when every reached clause exit is permitted and the erased tree yields that endpoint. The proof covers forwarding through a delimiter, one-shot resumption and operations with an empty answer type. [Open-frame proofs](../Proof/OpenHandler.lean)

[Staged execution](../correspondence.md#from-a-source-argument-to-a-running-endpoint) connects argument evaluation, open handler bodies and saved stacks to a checked endpoint and its host ledger. It proves preservation and progress for that combination through any finite sequence of matching layout replacements. The premises are narrower than `WF_K(J_K)` below.

The [open program proof](../correspondence.md#open-programs-and-saved-work) derives the type of a captured continuation at each operation site. Its source steps preserve typing without requiring a derivation for the successor as an input. The [interpreter](../Proof/KernelExecute.lean) and [trampoline](../examples/trampoline.lean) agree on accepted and rejected finite schedules. [Representation independence](../examples/relations.lean) requires related primitive operations, including agreement of observable tests. These results apply to the administrative language in [KernelSource](../Proof/KernelSource.lean).

The [joint judgment](../correspondence.md#comparing-implementations-at-each-type) covers every term and handler clause of that administrative language. It derives both ordinary typings and recovers ordinary typing exactly at equality. Under guarded definitions, compatible gates and related external inputs, the [fundamental theorem](../Proof/KernelFundamental.lean) gives simultaneous refusal or two runs to typed frontiers with equal observations. Substitution and saved contexts preserve the judgment. Deriving these premises from every source rule and extension below remains open.

For the same kernel, [method replacement](../correspondence.md#which-method-changes-preserve-every-caller) has an exact criterion. Testing each body in every admissible call context under the original definitions characterizes ordinary callers with changing tables and independent worker deployments with freely recombined entries. The [deployment theorem](../Proof/KernelExperiments.lean) preserves and reflects the greatest indexed relation at each budget. It covers the cached worker and independent owner semantics with matching releases. Native host execution requires separate evidence.

## What the proofs must establish

The statements below are the proof obligations for the full calculus. They start with well-formed judgments and structural rules, including framing, substitution at a bind, branch and handler joins, and elaboration of auxiliary forms before typing. Preservation covers source steps, runner steps, policy staging and session transitions. It includes the resource and session transformers of frames, delimiters, saved stacks and suspensions. Ordinary discard needs identity transitions. A session abort requires a witness for that disposition and those exact contexts.

The remaining obligations concern progress, observations and scheduler evidence, checking and elaboration, the fundamental theorem and adequacy, composition, parametricity, and the stated impossibility results. Extensions must preserve consistency and conservativity. Normalization, equivalence, projection, algorithmic completeness and full abstraction have the finite scope stated with each theorem. Each named property below requires proof under its own premises. [Mechanized fragments](../correspondence.md)

For the `T-JOIN` case of `P-FUND`, a well-formed source policy supplies the selected payload merge and the [two compatibility obligations](sessions-outcomes.md#viii22--payload-join-and-source-witness). The kernel-checked criterion applies to arbitrary payload relations, including those used at higher-order types. [Join theorem](../Proof/OutcomeJoin.lean)

## 0  Property Carrier

```text
J_K =
  Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
    ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π

Obs[P,E] = P × Ctrl[E]
Ctrl[E] = {ok, wouldBlock, errMore} ∪ {fail(e) | e ∈ E}
R_out = runnerTemporalEvidence(readOnly(Θ), Μ, Φ, Π)
q_out : R_out → Ctrl[E]
```

`R_out` is proof-only runner-temporal evidence under the endpoint quotient. It may inspect `readOnly(Θ)` to prove retry, lineage, and finalization obligations, but it cannot own, split, synthesize, or consume source authority. It does not extend source syntax or `Ctrl[E]`.

`WF_K(J_K)` states when the judgment is well formed. In particular, the source term must justify the transition from `Σ₀` to `Σ₁`, and both its incoming and remaining owned resources must have a linear or affine type.

```text
WF_K(J_K) iff
  J_K = Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
          ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
  ∧ WF(Γ)
  ∧ row(Δ)
  ∧ usageWellFormed(Θ, linear ∨ affine)
  ∧ usageWellFormed(Θ', linear ∨ affine)
  ∧ modal(χ)
  ∧ session(Σ₀)
  ∧ session(Σ₁)
  ∧ sessionTransformer(Σ₀,Σ₁,sourceProjection(J_K))
  ∧ runner(Μ)
  ∧ temporal(Φ)
  ∧ policy(Π)
  ∧ pairwiseDisjoint(Δ,Θ,χ,Μ)
  ∧ policyIndependent(Π,(Σ₀⇒Σ₁),Φ)
  ∧ ok ≠ wouldBlock
  ∧ ok ≠ errMore
  ∧ wouldBlock ≠ errMore
  ∧ explicit(Γ,Δ,Θ,χ,(Σ₀⇒Σ₁),Μ,Φ,Obs,Π)
```

Each property below requires premises that imply `WF_K(J_K)`. For a derivation using `T-JOIN`, `policy(Π)` includes the [source admission of its selected join](sessions-outcomes.md#viii22--payload-join-and-source-witness) at the payload type of that occurrence.

The judgment and its observations use exactly the nine components in `Planes_K`. A proof world, a typing derivation, or a bound on recursion helps describe them without adding a component. `noExtraKernelPlane` also requires every admitted extension to identify which existing components it uses.

```text
Planes_K = {Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π}
noExtraKernelPlane iff
  canonicalPlanes(J_K,Obs)=Planes_K
  ∧ ∀x∈{Ξ,Primχ,Σ_family,R_out,Ω,Ω_T,Ωχ,Ω_frame,Ω_sys,
         𝓗,HostManifest_K,Planes_K,
         World_K,WorldPredicate_K,Proposition_K,
         TypeVariable_K,RelationBinding_K,RelationEnv_K,WFRelationEnv_K,
         baseRel_K,interfaceRel_K,sourceRel_K,laterRel_K,EffRel,
         BaseRelCarrier_K,InterfaceRelCarrier_K,sourceRelatorLaws_K,
         relationTypeSubst,relationUse,InstVal_K,InstComp_K,
         sideConditions,algorithmicDerive,
         targetIndependentSourceFormation,sessionTerminalAt,
         allFormedValueTypes,allFormedComputationTypes,
         postWorlds,valueRelationExhaustive,computationRelationExhaustive,
         MatchedVisibleStep_K,MachineAnswer_K,
         pendingResume_K,pendingDiscard_K,pendingAbort_K,
         pendingSuccessor_K,
         Val_K,OutcomeJoinWitness_Π,Control_E,ContTest_K,ContTestRel_K,
         Term_K,Type_K,Derivation_K,FixSite_K,
         ReductionPath_K,RecursiveUsePath_K}.
      metaOrDerived(x) ∧ x∉canonicalPlanes(J_K,Obs)
  ∧ ∀X. admittedExtension(X) ⇒ ∅ ≠ planeRoute(X) ⊆ Planes_K
```

### Continuation frames

A frame's typing derivation determines which resources and session states the code expects when it resumes, and which it leaves when it finishes. A bind frame carrying a session annotation `ψ` must record that same transition. The [symbol table](../notation.md#1--core-symbol-ledger) names this law and the four related obligations below.

```text
∀D_φ,φ,f,ψ,Θᵢ,Θₒ,Σᵢ,Σₒ.
  D_φ derives a well-typed φ∈φ_k with exact input/output frontiers
    (Θᵢ,Θₒ,Σᵢ,Σₒ)
  ⇒ frameCap(φ)=Θᵢ⇒Θₒ
    ∧ sessCap(φ)=Σᵢ⇒Σₒ
    ∧ (φ=BindFrame^ψ(f) ⇒ ψ=sessCap(φ))
```

### Handler delimiters

A deep or shallow handler delimiter preserves the resource row. Apply its staged typing rule to the open body. The resulting session transition includes the clauses selected at the body's operation cuts.

```text
∀D,hd,h,h_s.
  hd∈{DeepDelimiter_D(h),ShallowDelimiter_D(h_s)}
  ⇒ frameCap(hd)=id_Θ
```

### Policy delimiters

The policy obligation has three parts. First, each delimiter handles `WouldBlock` and `More`, preserves resources, and leaves the session at the output state specified by its derivation.

```text
∀D,pd,τ_e,y,b.
  pd∈{ReturnPolicyDelimiter_D[τ_e],
      YieldPolicyDelimiter_D[τ_e](y),
      BackoffPolicyDelimiter_D[τ_e](b)}
  ⇒ frameCap(pd)=id_Θ
    ∧ sessCap(pd)=policyBoundarySess(D)
        =id_{out(transformer(D))}
    ∧ ops(pd)={iox::WouldBlock[policyInputType(D)],
               iox::More[policyInputType(D)]}
```

A return policy stops at either operation. A yield or backoff policy stops at `More`. In each case, the frames it skips must leave both the resources and the session unchanged.

```text
∀D,pd,op,τ,τ_e,y,b,σ,σ_i,σ_o.
  splitPolicy(op,σ)=(σ_i,pd,σ_o)
  ∧ (pd∈{ReturnPolicyDelimiter_D[τ_e]}
     ∨ (op=iox::More[τ]
        ∧ pd∈{YieldPolicyDelimiter_D[τ_e](y),
               BackoffPolicyDelimiter_D[τ_e](b)}))
  ⇒ stackCap(σ_i)=id_Θ ∧ stackSessCap(σ_i)=id_Σ
```

On `WouldBlock`, a yield or backoff policy calls `w ()` before resuming. Type-check that sequence with the captured frames and the policy delimiter in the saved continuation.

```text
∀D,pd,w,τ,τ_e,Γ,σ,σ_i,σ_o.
  splitPolicy(iox::WouldBlock[τ],σ)=(σ_i,pd,σ_o)
  ∧ (pd=YieldPolicyDelimiter_D[τ_e](w)
     ∨ pd=BackoffPolicyDelimiter_D[τ_e](w))
  ⇒ ∃Δ_P.
      Γ,p:τ | k_{σ_i++[pd]}:
        Unit⊸[Δ_P]Eff[PolicyFrontier[τ,τ_e]]
      ⊢ then (w()) (k_{σ_i++[pd]} ())
        : Eff[PolicyFrontier[τ,τ_e]] | Δ_P ▷ ·
```

### Saved stacks

The empty stack preserves the open computation. To join two stacks, feed the first stack's entire typed result to the second. A handler may interpret a question that the first stack forwarded. Two computations can have the same effect row and bare session trace while asking their questions at different points. The location determines which choices the peer sees under a handler. The resource rows still compose at the cut.

```text
stackCap([])=id_Θ
∧ stackSessCap([])=id_Σ
stackCap(sf::σ)=frameCap(sf);stackCap(σ)
stackSessCap(σ)=transformer(plugDeriv(D_a,σ))
cap(k_σ)=stackCap(σ)       sessCap(k_σ)=stackSessCap(σ)
```

`D_a` is the derivation at the fresh formal answer for this cut. Keep its resource binding, session state and reply dependencies when joining the stacks. [Definition of the two ledgers](../realization/runner.md)

### Suspended operations

Suppose a sender at `!Bool.end` suspends on its send, with a `close` still to run. The pending action takes the sender to `end` when the send succeeds. The whole suspension also accounts for the close, which removes the role from the session. This is the difference between `actionSessCap(s)` and `suspSessCap(s)`. The equations apply to both the suspension and its pending view. [Typing rules for send and close](../typing.md#ii5--sessions)

```text
∀op,v,k,c,ψ,Θ₀,Θ₁,Θ₂,Σ₀,Σ₁,Σ₂.
  opStep(op,v,Θ₀,Θ₁)
  ∧ cap(k)=Θ₁⇒Θ₂
  ∧ ψ:Σ₀⇒Σ₁
  ∧ sessCap(k)=Σ₁⇒Σ₂
  ⇒ ∀s∈{Suspend^ψ(op,v,k),pending^ψ(op,observe(c,v),k)}.
      suspCap(s)=Θ₀⇒Θ₂
      ∧ actionSessCap(s)=ψ
      ∧ suspSessCap(s)=ψ;sessCap(k):Σ₀⇒Σ₂
```

## 1  Structural Soundness

The structural operations available in one part of the judgment do not automatically apply in another. For example, an ordinary variable in `Γ` can be used twice. An owned handle in `Θ` cannot.

| Component | Permitted structural operations |
|---|---|
| `Γ` | Weaken, contract, or exchange unrestricted assumptions. |
| `Θ` | Exchange resources, or consume, return, or release them by a declared transition. |
| `Δ` | Extend an effect row or forward residual operations. |
| `χ` | Use the declared comonadic, pullback, Kripke, and later-credit structure. |
| `Σ` | Advance an endpoint by a role-local session transition. |
| `Μ` | Materialize a finite runner observation. |
| `Φ` | Refine a temporal proof obligation. |
| `Π` | Apply an explicit policy for merging endpoint controls. |

The following judgments express the corresponding exclusions.

```text
Θ ⊬ weakening
Θ ⊬ contraction
Δ ⊬ ownership
χ ⊬ runner memory
Σ ⊬ endpoint-control merge policy
Μ ⊬ source typing
Φ ⊬ progress from wouldBlock
Π ⊬ session transition
```

Contextual ambient and focus preservation:

```text
ambientForm_{Ξ,Γ}(τ_c)     form_{Ξ,Γ}(τ_a)     row(Δ)
───────────────────────────────────────────────  (P-COEFFECT-FOCUS)
un(τ_c)
∧ use(Req[τ_c])=use(ReqExpr[τ_c])=use(World[τ_c])=U
∧ use(Preorder[τ_c])=use(Transition[τ_c])=U
∧ use(Forcing[τ_c])=use(ForcingExpr[τ_c])=U
∧ use(Relation[τ_c,τ_a])=use(Rule[τ_c])=use(RuleExpr[τ_c])=U
∧ use(View[τ_c,τ_a])=use(IndexedView[τ_c,τ_a])=use(τ_a)
∧ use(Checked[τ_c,τ_a])=use(CheckedExpr[τ_c,τ_a])=use(τ_a)
∧ use(Guarded[τ_c,τ_a])=use(GuardedExpr[τ_c,τ_a])=use(τ_a)
∧ use(SuspensionView[τ_c,τ_a;Δ])=A
∧ use(IndexedSuspensionView[τ_c,τ_a;Δ])=A
∧ use(Frontier[τ_c,τ_a;Δ])=A⊔use(τ_a)
∧ use(IndexedFrontier[τ_c,τ_a;Δ])=A⊔use(τ_a)
∧ use(Checked[τ_c,τ_a]+View[τ_c,τ_a])=use(τ_a)
∧ use(CheckedExpr[τ_c,τ_a]+View[τ_c,τ_a])=use(τ_a)
∧ use(Report×(Guarded[τ_c,τ_a]+View[τ_c,τ_a]))=use(τ_a)
∧ use(Report×(GuardedExpr[τ_c,τ_a]+View[τ_c,τ_a]))=use(τ_a)
```

`P-COEFFECT-FOCUS` permits comonadic duplication of ambient `τ_c`, never of focused `τ_a`. Consuming contextual rules thread `Θ`; `borrowχ(x:τ,Θ)` is the only nonconsuming observation of a contextual carrier in `Θ` and preserves it exactly. An `intoView` success returns the focus under `View`; failure returns the original carrier, so no branch replaces focused authority with `Unit`.

Koto defines auxiliary types such as `Reader` and `Resumed[τ]` before a compiler selects a target. A target profile must show how each host value it admits can be used at one of those types. The finite map `auxElab_Ω` gives the correspondence.

```text
auxElab_Ω = {
  (kont.Resumed,resumeWitness_Ω[τ]) ↦ Resumed[τ],
  iox.Reader ↦ Reader,
  iox.Writer ↦ Writer,
  iox.Seeker ↦ Seeker,
  iox.Op ↦ Op,
  iox.PolicyAction ↦ PolicyAction,
  func(iox.Op) ↦ Effect
}
```

The source rules must define how to form every type in `Aux_K` independently of the target. The image of `auxElab_Ω` must be exactly `Aux_K`. For each host entry, the profile must identify one source type, give a witness for the mapping, and preserve the type's usage class. It must also make any ownership transfer, use of runner memory, or scheduling assumption explicit.

For example, the host type `kont.Resumed` erases the payload type. To use one of its values as `Resumed[τ]`, the profile must supply `resumeWitness_Ω[τ]` showing that `resumePayload_τ` can recover a payload of type `τ`. The source program has no implicit conversion for this step.

Frame:

```text
Γ | Θ₁ ⊢ e @ r : T | Δ ▷ Θ₁'
  ; χ ; (ψ:Σ₀⇒Σ₁) ; Μ ; Φ ; Π
Θ₁ ⊗ Θ₂ defined
e does not mention Θ₂
───────────────────────────────────────────────  (P-FRAME)
Γ | Θ₁⊗Θ₂ ⊢ e @ r : T | Δ ▷ Θ₁'⊗Θ₂
  ; χ ; (ψ:Σ₀⇒Σ₁) ; Μ ; Φ ; Π
```

Stored-stack concatenation acts by composition on open typing derivations. In this rule the same frame witnesses and fresh binders are used on both sides, up to renaming.

```text
stackCap(σ₁):Θ₀⇒Θ₁          stackCap(σ₂):Θ₁⇒Θ₂
D₁=plugDeriv(D,σ₁)          D₂=plugDeriv(D₁,σ₂) defined
───────────────────────────────────────────────────────────  (P-STACK-APPEND)
stackCap(σ₁++σ₂)=stackCap(σ₁);stackCap(σ₂):Θ₀⇒Θ₂
plugDeriv(D,σ₁++σ₂)=D₂
```

Induction on `σ₁` proves the rule. In the nonempty case both sides apply the same frame rule to `D` before using the induction hypothesis. Taking `D=D_a` and projecting `transformer(D₂)` gives the session ledger of the joined stack. This also applies when `splitHandler` or `splitPolicy` separates a prefix, its delimiter and an outer stack. Operational correspondence requires the typing rule for each such frame to agree with its runner transition. [Finite stack proof](../Proof/SavedStack.lean)

Cut / bind admissibility:

```text
Γ | Θ₁ ⊢ m @ r : Eff[σ] | Δ₁ ▷ Θ₁'
  ; χ ; (ψ₁:Σ₀⇒Σ₁) ; Μ ; Φ ; Π
bindResult(Γ,Θ₁',x:σ) ⇓ Γ_x | Θ_x
Γ_x | Θ_x⊗Θ₂ ⊢ e @ r : Eff[τ] | Δ₂ ▷ Θ₂'
  ; χ ; (ψ₂:Σ₁⇒Σ₂) ; Μ ; Φ ; Π
x∉dom(Θ₂')
residualEffectsNamed(Δ₁,Δ₂)
sideConditions(Δ₁,Δ₂,Φ,Π)
───────────────────────────────────────────────  (P-CUT-BIND)
Γ | Θ₁⊗Θ₂ ⊢ bind m (λx. e) @ r : Eff[τ] | Δ₁∪Δ₂ ▷ Θ₂'
  ; χ ; ((ψ₁;ψ₂):Σ₀⇒Σ₂) ; Μ ; Φ ; Π
∧ usageWellFormed(Θ₂', linear ∨ affine)
∧ policyIndependent(Π,(Σ₀⇒Σ₂),Φ)
```

Branch and handler residual admissibility:

```text
branchJoinΘ({Θ₁,Θ₂},Θ)
───────────────────────────────────────────────  (P-BRANCH-JOIN)
Θ₁ = Θ = Θ₂ modulo exchange
∧ notDerivable(weakening(Θ))
∧ notDerivable(contraction(Θ))

handlerJoinΘ({Θ_i},Θ)
───────────────────────────────────────────────  (P-HANDLER-JOIN)
∀i. branchJoinΘ({Θ_i,Θ},Θ)
```

`P-HANDLER-JOIN` also requires each clause to account for every token in `Θ`. A clause cannot create, drop, or duplicate one of those tokens.

```text
k:τ_k∈Θ_k     aff(τ_k)     cap(k)=·⇒·
sessCap(k)=id_Σ
handlerExit(k,Θ_k,Θ')
───────────────────────────────────────────────  (P-HANDLER-EXIT-ID)
k∉dom(Θ') ∧ Θ'=Θ_k\{k:τ_k} ∧ Σ_after=Σ_before
```

A captured continuation with a nonempty resource capability or nonidentity `sessCap` may leave a handler only by one resume or a named terminal `sessionAbort`; affine discharge alone cannot weaken either residual transformer.

Suspension disposition is likewise explicit:

```text
discardAdmissible(s)
───────────────────────────────────────────────  (P-DISCARD-ID)
discard(s) ⇒ consumed(s)
             ∧ Θ_after=Θ_before
             ∧ Σ_after=Σ_before

discard(s)
───────────────────────────────────────────────  (P-DISCARD-ID-INV)
discardAdmissible(s)

sessionAbort(d;Σᵢ,Θᵢ,Φ,Π;Θ')
suspCap(s)=Θᵢ⇒Θₒ
actionSessCap(s)=ψ
suspSessCap(s)=Σᵢ⇒Σₒ
───────────────────────────────────────────────  (P-DISCARD-ABORT)
discard_d(s) consumes s once
∧ terminalSessionDisposition(d,Σᵢ)
∧ Σ_after=∅
∧ declaredAuthorityFlow(Θᵢ,Θ')
```

`P-DISCARD-ID` releases only target frame storage. `P-DISCARD-ABORT` consumes source session/resource obligations only through its named witness; endpoint failure alone proves neither rule.

## 2  Soundness

Carrier preservation:

```text
WF_K(J_K)
J_K ↦K J_K'
───────────────────────────────────────────────  (P-PRES-CARRIER)
WF_K(J_K')
∧ same(Γ, T, r)
∧ routed(Δ',Θ',χ',Σ',Μ',Φ',Π')
∧ ctrl(localObs(J_K',r)) ∈ Ctrl[E]
∧ noCollapse(Δ',Θ',χ',Μ',Σ',Φ',Obs,Π')
```

`P-PRES-CARRIER` is the global subject-reduction theorem. The source, endpoint-control, realization, and adequacy clauses below are projections of this carrier theorem onto one semantic face.

Source preservation:

```text
J_K = Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
        ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
WF_K(J_K)
e ↦ e'
───────────────────────────────────────────────  (P-PRES-SRC)
∃Θ₀. declaredAuthorityFlow(Θ,Θ₀)
     ∧ Γ | Θ₀ ⊢ e' @ r : T | Δ ▷ Θ'
         ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
```

Session elaboration preservation:

```text
D : Γ|Θ⊢a@r:T|Δ▷Θ' ; ψ:Σ₀⇒Σ₁
elabΣ_D(a) ↦ a°
─────────────────────────────────────────────  (P-PRES-SESSION-ELAB)
adminTyped(a°,T,Δ,Θ',ψ) ∧ noRawSessionPerform(a°)
```

Resource suspension preservation:

```text
(ξ_e=ExprEffect(op,v) ∧ ψ=id_Σ)
  ∨ ξ_e=ExprEffect^ψ(op,v)
opStep(op,v,Θ₀,Θ₁)
stackCap(σ):Θ₁⇒Θ₂
noEffectDelimiter(op,σ)
⟨ξ_e,σ⟩ ⇓ s
───────────────────────────────────────────────  (P-PRES-RESOURCE-SUSP)
s=Suspend^ψ(op,v,k_σ)
∧ cap(k_σ)=stackCap(σ)
∧ suspCap(s)=Θ₀⇒Θ₂
```

The theorem composes the operation's resource transition with the exact stored-tail transformer. Thus neither the request-carried authorities nor an enclosing continuation frame disappear when reification stops at an unhandled operation.

Session suspension preservation:

```text
D : Γ|Θ⊢a@r:T|Δ▷Θ' ; ψ:Σ₀⇒Σ₁
reify_D(a) ↦* ξ
⟨ξ,σ⟩ ⇒* ⟨ExprEffect^ψₕ(op,v),σₕ⟩
⟨ExprEffect^ψₕ(op,v),σₕ⟩ ⇓ s
─────────────────────────────────────────────  (P-PRES-SESSION-SUSP)
s = Suspend^ψₕ(op,v,k_σₕ)
∧ ψₕ;stackSessCap(σₕ)=ψ;stackSessCap(σ)
∧ sessCap(k_σₕ)=stackSessCap(σₕ)
∧ actionSessCap(s)=ψₕ
∧ suspSessCap(s)=ψₕ;stackSessCap(σₕ)
```

Here `σ` and `σₕ` range over the mixed stack from §V: ordinary continuation frames and proof-indexed effect delimiters. Thus a residual session action cannot lose an enclosing handler or policy boundary, or its `sessCap`, on suspension.

Policy delimiters are session-neutral:

```text
D_ξ : Γ ⊢ ξ : Expr[τ] | Δ∪Σ_iox[τ] ; ψ:Σ₀⇒Σ₁
D_P derives the matching T-EXPR-POLICY-* form over ξ with transformer ψ
pd is the PolicyDelimiter_D_P created by that form
────────────────────────────────────────────────────  (P-PRES-POLICY-SESSION)
sessCap(pd)=policyBoundarySess(D_P)=id_{Σ₁}
∧ ψ;sessCap(pd)=ψ
```

`P-PRES-POLICY-SESSION` also requires every retry arm to resume its affine continuation once with transformer `ψ`. An arm that stops requires `sessCap(k)=id_Σ`. Every clause exit must satisfy `branchJoinΣ` at `Σ₁`. The policy wrapper contributes no session action. All nonidentity flow remains in `ξ` and its captured frames, so `TM-SUSPEND-Σ` composes an enclosed session action with the policy boundary exactly once.

Policy staging preserves the dedicated source derivation:

```text
D_P : Γ ⊢ PolicyCtx[m] : Eff[PolicyFrontier[τ,τ_e]] | Δ_P ; ψ
(D_m,m) ⇓_stage ξ
(PolicyCtx[m],ξ_P) ∈ {
  (ReturnPolicy_{τ_e}(m),ExprReturnPolicy_{τ_e}(ξ)),
  (YieldPolicy_{τ_e}(y,m),ExprYieldPolicy_{τ_e}(y,ξ)),
  (BackoffPolicy_{τ_e}(b,m),ExprBackoffPolicy_{τ_e}(b,ξ)) }
───────────────────────────────────────────────────────────────  (P-PRES-POLICY-STAGE)
Γ ⊢ ξ_P : Expr[PolicyFrontier[τ,τ_e]] | Δ_P ; ψ
∧ reflect ξ_P ↦ PolicyCtx[reflect ξ]
```

An unrelated residual effect retains the policy boundary in its affine continuation:

```text
D_P : Γ ⊢ PolicyCtx[m] : Eff[PolicyFrontier[τ,τ_e]] | Δ_P ; ψ
reify_{D_P}(PolicyCtx[m]) ↦* ξ_P
⟨ξ_P,[]⟩ ⇒* ⟨ExprEffect(op,p),σ⟩
σ=σ_i++pd::σ_o       pd∈PolicyDelimiter_K
¬ioxControlOp(op)     op∉SessionOps     noEffectDelimiter(op,σ)
───────────────────────────────────────────────────────────────  (P-PRES-POLICY-FRONTIER)
⟨ExprEffect(op,p),σ⟩ ⇓ Suspend^id_Σ(op,p,k_σ)
∧ actionSessCap(Suspend^id_Σ(op,p,k_σ))=id_Σ
∧ suspSessCap(Suspend^id_Σ(op,p,k_σ))=id_Σ;sessCap(k_σ)
∧ ∀a:result(op).
    run(k_σ,a)
      = plugStack(wrapPolicy(pd,plugStack(ExprPure(a),σ_i)),σ_o)
```

`P-PRES-POLICY-FRONTIER` is the policy case of total reification. The stopped iox arms may remove their captured prefix only under the identity `stackCap`/`stackSessCap` premises of `TM-POLICY-*-WB/MORE`; the retry arms consume the rewrapped continuation once. No residual operation can erase the policy wrapper.

Source progress:

```text
OutcomeJoinWitness_Π[τ_e]
∅ ⊢ o₁ : Outcome[τ_e] | ε     ∅ ⊢ o₂ : Outcome[τ_e] | ε
value(o₁) ∧ value(o₂)
───────────────────────────────────────────────  (P-JOIN-TOTAL)
∃o. o₁ ⊔ₒ o₂ ↦ o
  ∧ value(o)
  ∧ ∅ ⊢ o : Outcome[τ_e] | ε

J_K = Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
        ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
WF_K(J_K)    closing_K(γ;Γ|Θ) in a compatible input world    u = e[γ]
───────────────────────────────────────────────  (P-PROG)
value(u) ∨ pureReturn(u) ∨ (∃u'. u ↦ u') ∨ frontier_K(u)
```

`P-JOIN-TOTAL` follows by the finite canonical-outcome cases in §III.9; the failure/failure case uses the payload join carried by `OutcomeJoinWitness_Π[τ_e]`. Thus algebraic commutativity is not an operational premise of progress.

The closing assignment supplies typed values for ordinary variables and the exact disjoint authority required by each resource variable, including operation tokens. For example, the open projection `π₁ x` can take its projection step once its pair has been supplied. The input world accounts for its resource-bearing component.

`T-JOIN` remains compositional under `Γ`; reduction totality is a closed-instance theorem:

```text
Γ ⊢ o_i : Outcome[τ_e] | ε ∧ value(o_i) ∧ closing_K(γ;Γ|·)
  ⇒ ∅ ⊢ o_i[γ] : Outcome[τ_e] | ε ∧ value(o_i[γ])
```

Hence `J-FAIL-MERGE` applies exactly when both payloads already inhabit `Val_K(τ_e)`; a payload that depends on `Γ` enters that carrier only after a closing instance.

`wouldBlock` is a visible guarded frontier, not stuckness and not completion.

Endpoint-control soundness:

```text
o=ctrl(localObs(e,r))     o ∈ Ctrl[E]
───────────────────────────────────────────────  (P-OBS)
o ∈ {ok,wouldBlock,errMore} ∨ ∃x∈E. o=fail(x)
```

```text
o=ctrl(localObs(e,r))
o = wouldBlock ⇒ Θ_after = Θ_before ∧ Σ_after = Σ_before
o = errMore    ⇒ liveFrontier(e,r) ∧ ¬terminalOk(e,r)
                    ∧ declaredAuthorityFlow(Θ_before,Θ_after)
                    ∧ (Σ_after=Σ_before
                       ∨ ∃a.sessionStep(Σ_before,r,a,Σ_after))
o = fail(x) ∧ terminalPolicy(r,x,Π,Φ)
  ⇒ terminal(r) ∧ declaredAuthorityFlow(Θ_before,Θ_after)
       ∧ ((Σ_after=Σ_before ∧ sessionTerminalAt(r,Σ_before))
          ∨ (Σ_after=∅
             ∧ ∃d. sessionAbort(d;Σ_before,Θ_before,Φ,Π;Θ_after)))
o = fail(x) ∧ ¬terminalPolicy(r,x,Π,Φ)
  ⇒ recoverableFailure(r,x,Π,Φ)
       ∧ declaredAuthorityFlow(Θ_before,Θ_after)
       ∧ roleSlice(Θ_after,r)=roleSlice(Θ_before,r)
       ∧ Σ_after=Σ_before
```

Runner-control quotient:

```text
J_K = Γ | Θ ⊢ e @ r : Eff[τ] | Δ ▷ Θ'
        ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
WF_K(J_K)
reify_{J_K}(e) ↦* ξ ∧ canonical(ξ)
μ ~ abs(Θ,Σ₀,ξ)
D_run : μ ; c ⊢_Μ stepObserve(c,ξ) ⇓ f ; μ'
D_route : routedFrontier(f,readOnly(Θ),Φ,Π)
ρ = routeEvidence(D_run,D_route) ∈ R_out
q_out : R_out → Ctrl[E]
───────────────────────────────────────────────  (P-RUN-CTRL)
q_out(ρ) = ctrl(localObs(e,r))
∧ q_out(ρ) ∈ Ctrl[E]
∧ noHidden(routeLineage, cancelAuthority, scheduler, endpointOwnership)
∧ (terminalCtrl(r,q_out(ρ),ρ,Π,Φ)
     ⇒ finalizationOnce(ρ, Θ, Θ'))
∧ (q_out(ρ)=wouldBlock ⇒ retryAuthority(Θ, Θ))
∧ (q_out(ρ)=errMore ⇒ successorAuthority(ρ)
                           ∧ liveFrontier(e,r) ∧ ¬finalized(ρ))
```

The runner can record what an operation is waiting for, which request is still live, and how it finished. Its evidence in `R_out` can distinguish success, failure, cancellation, timeout, close, and finalization. The endpoint receives the control result `q_out(ρ)`. For example, `wouldBlock` tells the caller it can retry with the same authority. Several histories can give that answer, so the caller cannot reconstruct the history from the result.

To establish `terminalCtrl(r,c,ρ,Π,Φ)`, use the route evidence for the same policy. For `ok`, show that the operation has completed. For `fail(x)`, show that the policy treats this failure as terminal for role `r`. Ending the session and draining the runner each require their own evidence. Abandoning a nonidentity session transition requires a `SessionAbortWitness`. The runner releases its slab at drain under `MR-CLOSE`.

Realization preservation:

```text
J_K = Γ|Θ⊢e@r:Eff[τ]|Δ▷Θ' ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
WF_K(J_K)
reify_{J_K}(e) ↦* ξ ∧ canonical(ξ)
μ ~ abs(Θ,Σ₀,ξ) ∧ liveSlab(μ,slab_m)
μ ; c ⊢_Μ stepObserve(c,ξ) ⇓ f ; μ'
───────────────────────────────────────────────  (P-PRES-RUN)
∃Θ_f,Σ_f. μ' ~ abs(Θ_f,Σ_f,f)
  ∧ liveSlab(μ',slab_m)
  ∧ (f=done(v,completed(c_f)) ⇒ Θ_f=Θ' ∧ Σ_f=Σ₁)
```

`Μ` preserves the abstraction relation. It never changes `τ`, `Δ`, `Θ`, `χ`, or `Σ`: any `Θ_f/Σ_f` transition is represented by the typed frontier, not supplied by `Μ`. A realized frontier forms `ρ ∈ R_out` only through `MR-ROUTE`; `P-RUN-CTRL` is the only admitted projection into endpoint-facing control. Only explicit `MR-CLOSE`, outside `stepObserve`, closes `slab_m`.

Adequacy uses the value, term, and computation relations defined in [the logical relation](logical-relations.md):

```text
D : J_K[e]
J_K[e] = Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
           ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
WF_K(J_K[e])        WFRelationEnv_K(ζ)
ftv(T)⊆dom(ζ)        WF(w)
γ₁ ~_{ζ,w}^{Γ|Θ} γ₂
───────────────────────────────────────────────  (P-FUND)
(e[ζ;γ₁], e[ζ;γ₂]) ∈ ⟦T⟧ᴷ_{ζ,w}

WFRelationEnv_K(∅)     ftv(T)=∅
e₁,e₂ : T closed
∀w_init. WF(w_init) ∧ support(e₁)∪support(e₂)⊆w_init
  ⇒ ∀(i,j)∈{(1,2),(2,1)}.
       (e_i,e_j) ∈ ⟦T⟧ᴷ_{∅,w_init}
───────────────────────────────────────────────  (P-ADEQ)
e₁ ≈ctx e₂ at T
  over endpoint-facing Obs[P,E] labels
```

Algorithmic soundness:

```text
algorithmicDerive(e, Γ, Θ, Σ₀, r) ⇓ (S,D)
θ is an admissible ground instance of S
θ(S) = (T, Δ, Θ', Σ₁)
───────────────────────────────────────────────  (P-ALG-SOUND)
Γ | Θ ⊢ e @ r : T | Δ ▷ Θ' ; Σ₀⇒Σ₁
∧ θ(D) elaborates to a declarative derivation
```

The algorithm synthesizes one principal judgment scheme up to renaming fresh metavariables. Variables already fixed by the input stay rigid. An instance must satisfy the scheme's formation, effect and linearity constraints. For `inl ()`, the principal result is `∀α. Unit + α` over formed alternative types. Both `Unit + Unit` and `Unit + Bool` use the same derivation scheme. At a source join, the ground instance also determines the payload type used to select the policy witness. Elaboration retains that choice in `θ(D)` even when the final tuple omits it. Two derivations of one instantiated judgment must agree on the choice or justify its erasure by observational equivalence.

Algorithmic procedures are admissible only as checking and elaboration evidence. They do not create source syntax, hidden coercions, hidden ownership, hidden handler coverage, hidden runner memory, hidden terminality, or endpoint-control constructors.

To establish `VerificationEvidence(V)`, identify the artifact, its specification, and the class of properties checked. Record the model or semantics, method, toolchain, assumptions, and fragment or bound. The record must identify at least one existing kernel plane and use only those planes (`∅ ≠ planeRoute(V) ⊆ Planes_K`). It must account for coercions, ownership, scheduling, runner memory, and terminality wherever the claim relies on them.

```text
VerificationEvidence(V)
conservative(K_core + V, K_core)
preserves(Obs[P,E] = P × Ctrl[E])
preserves(q_out : R_out → Ctrl[E])
───────────────────────────────────────────────  (P-VERIFY-ADM)
admissibleEvidence_K(V)
```

`P-VERIFY-ADM` applies to formal verification, model checking, theorem proving, compiler correctness, and verified systems. For example, admitting a model-checking result for a bounded fragment carries its bound and assumptions into Koto. A claim about the whole system needs its own proof.

## 3  Completeness Boundary

Completeness is indexed by `F_fin`, defined in the [kernel's metatheoretic contract](../kernel.md#4--metatheoretic-contract). The obligations below use that exact fragment and its bound.

The canonical abbreviation `complete_K(F_fin)` is exactly the conjunction of `P-NORM-FIN`, `P-EQ-COMP-FIN`, `P-PROJ-COMP-FIN`, `P-ALG-COMP-FIN`, and `P-FA-FIN`.

`P-ALG-SOUND` is the soundness half of algorithmic typing; it is global for successful admitted algorithms. `P-ALG-COMP-FIN` is the completeness half and remains scoped to `F_fin`.

Finite-fragment normalization:

```text
u = e[γ]    closing_K(γ;Γ|Θ) in a compatible input world    u ∈ F_fin
───────────────────────────────────────────────  (P-NORM-FIN)
∃u_nf. u ↦* u_nf ∧ nf_K(u_nf)
```

Equational completeness:

```text
e₁,e₂ ∈ F_fin
⟦e₁⟧ = ⟦e₂⟧ in the initial guarded effect model
───────────────────────────────────────────────  (P-EQ-COMP-FIN)
kernelLaws ⊢ e₁ ≡ e₂
```

Projection completeness:

```text
G finite ∧ WF_projectable(G)
───────────────────────────────────────────────  (P-PROJ-COMP-FIN)
∀r∈roles(G). proj(G,r) defined and dual-compatible where required
```

The [projection proof](../correspondence.md#from-a-global-session-to-local-types) derives local formation for every role and duality for two-party sessions. Payload equality and formation use a fixed signature.

Algorithmic completeness for the finite rule set:

```text
e ∈ F_fin
Γ | Θ ⊢ e @ r : T | Δ ▷ Θ' ; Σ₀⇒Σ₁
───────────────────────────────────────────────  (P-ALG-COMP-FIN)
algorithmicDerive(e, Γ, Θ, Σ₀, r) ⇓ (S,D)
  ∧ ∃ admissible ground θ. θ(S) = (T, Δ, Θ', Σ₁)
    ∧ θ(D) elaborates to that declarative judgment
```

Finite-fragment full abstraction:

```text
e₁,e₂ ∈ F_fin
───────────────────────────────────────────────  (P-FA-FIN)
⟦e₁⟧ = ⟦e₂⟧ ⇔ e₁ ≈ctx e₂
```

Outside `F_fin`, Koto claims soundness, adequacy, simulation, may/must/fair testing, valid-reordering equivalence, or refinement. It does not claim a complete decision procedure for all higher-order handlers, recursive services, dynamic role participation, unbounded proof search, or fair infinite runs.

## 4  Conservativity and Consistency

Conservative extension:

```text
admissible_K(X)
φ ∈ Lang(K_core)
K_core + X ⊢ φ
───────────────────────────────────────────────  (P-CONS-EXT)
K_core ⊢ φ
```

`P-CONS-EXT` says that extensions may add named evidence, new routed syntax, and theorems about the extended language, but they cannot prove new old-language facts, equalities, coercions, ownership transfers, scheduler facts, runner-memory facts, or terminality claims over `K_core`.

Consistency / nontriviality:

```text
WF_K(J_K)
───────────────────────────────────────────────  (P-CONSIST)
notDerivable(ok = wouldBlock)
∧ notDerivable(ok = errMore)
∧ notDerivable(wouldBlock = errMore)
∧ notDerivable(collapse(Δ,Θ,χ,Μ))
∧ notDerivable(uniform(Ctrl[E] → R_out) without named route evidence)
∧ notDerivable(R_out → Θ as source ownership)
∧ notDerivable(hidden(coercion, ownership, scheduler, runnerMemory, terminality))
∧ notDerivable(reachable(C) ∧ ownerOccurrences(C,t) > 1
               from admitted initial ownership)
```

`P-CONSIST` states what a well-formed kernel judgment rules out. For example, learning that a read would block gives the observer neither a completion nor ownership of the handle. The distinction applies throughout execution. Starting from admitted ownership, even a computation that never returns may have at most one independently usable claim to a token at each reachable step. [Ownership and endpoint laws](#6--parametricity-and-impossibility)

## 5  Composability

Sorted composition notation:

```text
Σ₁⊗_ΣΣ₂ ↓ iff dom(Σ₁)∩dom(Σ₂)=∅
dom(Σ₁⊗_ΣΣ₂)=dom(Σ₁)∪dom(Σ₂)
(Σ₁⊗_ΣΣ₂)(r)=Σᵢ(r) when r∈dom(Σᵢ)

Μ₁⊗_ΜΜ₂ ↓ iff runner_memory_independent(Μ₁,Μ₂)
Μ₁⊗_ΜΜ₂=(Μ₁,Μ₂)

Φ₁⊗_ΦΦ₂ ↓ iff temporal_obligations_compatible(Φ₁,Φ₂)
Φ₁⊗_ΦΦ₂=Φ₁∪Φ₂

ρ₁⊗_Rρ₂ ↓ iff runner_evidence_independent(ρ₁,ρ₂)
ρ₁⊗_Rρ₂=(ρ₁,ρ₂)

stepObserve(c₁,ξ₁)⊗_run stepObserve(c₂,ξ₂)
  ≜ (stepObserve(c₁,ξ₁),stepObserve(c₂,ξ₂))

obs₁⊗_Obs^Πobs₂ =
  ((π_P(obs₁),π_P(obs₂)),π_ctrl(obs₁) ⊔ₒ^Π π_ctrl(obs₂))
  : Obs[P₁×P₂,E]
  when obsᵢ∈Obs[Pᵢ,E] ∧ payloadJoin(Π,E)

SessPair_K(J₁,J₂) =
  ⟨J₁,J₂,Θ₁⊗Θ₂,Θ₁'⊗Θ₂',
          Σ₁⊗_ΣΣ₂,Σ₁'⊗_ΣΣ₂',Μ₁⊗_ΜΜ₂,Φ₁⊗_ΦΦ₂,Π⟩
  where J_i = Γ_i | Θ_i ⊢ e_i @ r_i : T_i | Δ_i ▷ Θ_i'
          ; χ_i ; (Σ_i⇒Σ_i') ; Μ_i ; Φ_i ; Π
```

`SessPair_K` is a proof record over two full kernel derivations, not a source parallel term or a scheduler. Each sorted operator is partial on its displayed premise and preserves the kernel-plane partition.

Term composition:

```text
Γ | Θ₁ ⊢ m @ r : Eff[σ] | Δ₁ ▷ Θ₁'
  ; χ ; (ψ₁:Σ₀⇒Σ₁) ; Μ ; Φ ; Π
bindResult(Γ,Θ₁',x:σ) ⇓ Γ_x | Θ_x
Γ_x | Θ_x ⊢ e @ r : Eff[τ] | Δ₂ ▷ Θ₂'
  ; χ ; (ψ₂:Σ₁⇒Σ₂) ; Μ ; Φ ; Π
x∉dom(Θ₂')
residualEffectsNamed(Δ₁,Δ₂)
───────────────────────────────────────────────  (P-COMP-TERM)
Γ | Θ₁ ⊢ bind m (λx. e) @ r : Eff[τ] | Δ₁⊔Δ₂ ▷ Θ₂'
  ; χ ; ((ψ₁;ψ₂):Σ₀⇒Σ₂) ; Μ ; Φ ; Π
```

Session composition:

```text
J_p = Γ_p | Θ_p ⊢ p @ r : Eff[τ_p] | Δ_p ▷ Θ_p'
        ; χ_p ; ({r↦S_p⁰}⇒Σ_p') ; Μ_p ; Φ_p ; Π
J_q = Γ_q | Θ_q ⊢ q @ r' : Eff[τ_q] | Δ_q ▷ Θ_q'
        ; χ_q ; ({r'↦S_q⁰}⇒Σ_q') ; Μ_q ; Φ_q ; Π
D_p : J_p       D_q : J_q       un(τ_p) ∧ un(τ_q)
r ≠ r'
dom(Σ_p')⊆{r} ∧ dom(Σ_q')⊆{r'}
compatibleTransformer_{r,r'}(D_p,D_q)
Θ_p⊗Θ_q ↓ ∧ Θ_p'⊗Θ_q' ↓
{r↦S_p⁰}⊗_Σ{r'↦S_q⁰} ↓ ∧ Σ_p'⊗_ΣΣ_q' ↓
Μ_p⊗_ΜΜ_q ↓ ∧ Φ_p⊗_ΦΦ_q ↓
localObs(p,r)∈Obs[P_p,E] ∧ localObs(q,r')∈Obs[P_q,E]
payloadJoin(Π,E)
────────────────────────────────────────────────────────────  (P-COMP-SESS)
SessPair_K(J_p,J_q) ↓
∧ WF_K(J_p) ∧ WF_K(J_q)
∧ preserves(SessPair_K(J_p,J_q), endpointLocality, linearOwnership, matched session duality)
∧ localObs(p,r) ⊗_Obs^Π localObs(q,r') ∈ Obs[P_p×P_q,E]
```

`SessPair_K` records the two derivations and their joined evidence. Two successful closes leave both exit maps empty. At a live cut the two residual protocols must be dual. Each role may return its own unrestricted value. For example, the referee returns a Boolean and its synthesized peer returns Unit. Keeping those values adds no resource to either residual row. Pairing owned results would also require joining their returned authority. An application can require exact dual languages or a relation on the two values in addition to matching the exchanges. [Session pairing](sessions-outcomes.md#pairing-two-session-derivations)

Runner composition:

```text
J_i = Γ_i | Θ_i ⊢ e_i @ r_i : Eff[τ_i] | Δ_i ▷ Θ_i'
        ; χ_i ; (Σ_i⇒Σ_i') ; Μ_i ; Φ_i ; Π_i       for i∈{1,2}
WF_K(J_i)
reify_{J_i}(e_i) ↦* ξ_i ∧ canonical(ξ_i)
μ_i ~ abs(Θ_i,Σ_i,ξ_i) ∧ liveSlab(μ_i,slab_{m_i})
μ_i ; c_i ⊢_{Μ_i} stepObserve(c_i,ξ_i) ⇓ f_i ; μ_i'
μ_i' ~ abs(Θ_{f_i},Σ_{f_i},f_i) ∧ liveSlab(μ_i',slab_{m_i})
f_i=done(v_i,completed(c_{f_i}))
  ⇒ Θ_{f_i}=Θ_i' ∧ Σ_{f_i}=Σ_i'                    for i∈{1,2}
Θ₁⊗Θ₂ ↓ ∧ Θ₁'⊗Θ₂' ↓ ∧ Θ_{f₁}⊗Θ_{f₂} ↓
Σ₁⊗_ΣΣ₂ ↓ ∧ Σ₁'⊗_ΣΣ₂' ↓ ∧ Σ_{f₁}⊗_ΣΣ_{f₂} ↓
Μ₁⊗_ΜΜ₂ ↓ ∧ Φ₁⊗_ΦΦ₂ ↓
────────────────────────────────────────────────────────────  (P-COMP-RUN)
(μ₁,μ₂) ; (c₁,c₂) ⊢_{Μ₁⊗_ΜΜ₂}
  stepObserve(c₁,ξ₁) ⊗_run stepObserve(c₂,ξ₂)
  ⇓ (f₁,f₂) ; (μ₁',μ₂')
```

Runner-control composition:

```text
ρ₁,ρ₂ ∈ R_out
ρ₁ ⊗_R ρ₂ ↓ ∧ ρ₁ ⊗_R ρ₂ ∈ R_out
Π declares π_cf(q_out(ρ₁)) ⊔_cf^Π π_cf(q_out(ρ₂))
───────────────────────────────────────────────  (P-COMP-RUN-CTRL)
π_cf(q_out(ρ₁ ⊗_R ρ₂)) =
  π_cf(q_out(ρ₁)) ⊔_cf^Π π_cf(q_out(ρ₂))
```

`P-COMP-RUN-CTRL` is defined only when the runner evidence is composable and `Π` declares the quotient merge. It cannot synthesize a failure payload, lineage, ownership, cancellation authority, or terminality from endpoint control. Payload lifting remains confined to `P-COMP-OUT`.

Runner schedule quotient:

```text
ρ₁,ρ₂ ∈ R_out
sameRoute(ρ₁,ρ₂)
scheduleIndependentSafety(ρ₁,ρ₂,Φ)
Π declares observational quotient ≈_Π
───────────────────────────────────────────────  (P-RUN-SCHED-QUOT)
q_out(ρ₁) ≈_Π q_out(ρ₂)
```

`P-RUN-SCHED-QUOT` is a bounded observational collapse theorem. It applies only when `Φ` proves schedule-independent safety for the compared route evidence and `Π` declares the quotient. It is not a determinization theorem for arbitrary nondeterministic computation.

Endpoint-control composition:

```text
obs₁∈Obs[P₁,E]
obs₂∈Obs[P₂,E]
payloadJoin(Π,E)
───────────────────────────────────────────────  (P-COMP-OUT)
obs₁ ⊗_Obs^Π obs₂ =
  ((π_P(obs₁),π_P(obs₂)),ctrl(obs₁) ⊔ₒ^Π ctrl(obs₂))
∧ obs₁ ⊗_Obs^Π obs₂ ∈ Obs[P₁×P₂,E]
∧ ctrl(obs₁ ⊗_Obs^Π obs₂) = ctrl(obs₁) ⊔ₒ^Π ctrl(obs₂)
```

No composition theorem may transfer authority between `Δ`, `Θ`, `χ`, `Σ`, `Μ`, `Φ`, `Obs`, and `Π` implicitly.

## 6  Parametricity and Impossibility

```text
notDerivable(pure total uniform parametric
             ∀τ_c,τ_a,Δ. SuspensionView[τ_c,τ_a;Δ] → τ_a) (P-NO-CLAIR)
admitted(C₀) ∧ C₀ →* C ∧ token(t)
  ⇒ ownerOccurrences(C,t) ≤ 1   (P-NO-CLONE)
∀r≠r'. Located_r[τ_a] ↛ Located_{r'}[τ_a]         (P-NO-COERCE)
Μ ↛ τ  ∧  Μ ↛ Δ  ∧  Μ ↛ Θ  ∧  Μ ↛ χ              (P-NO-MEM-SRC)
Ctrl[E] ↛ Obs[P,E] without an explicit P witness    (P-NO-CTRL-EXPAND)
∃p₁≠p₂∈P ⇒ π_ctrl : Obs[P,E]→Ctrl[E] is not injective
                                                        (P-NO-OBS-COLLAPSE)
Ctrl[E] ↛ R_out without named route/preimage evidence (P-NO-CTRL-LINEAGE)
R_out ↛ Θ as source ownership                    (P-NO-ROUT-OWN)
notDerivable(endpointCtrlRewrite(wouldBlock,ok)
             without successorTerminalOkEvidence)          (P-NO-WB-OK)
notDerivable(endpointCtrlRewrite(wouldBlock,errMore)
             without successorLiveFrontierEvidence)        (P-NO-WB-MORE)
notDerivable(endpointCtrlRewrite(errMore,ok)
             without successorTerminalOkEvidence)          (P-NO-MORE-OK)
```

An independently usable owner occurrence carries the right to dispose of or transfer the token. Count every such occurrence in an active value, a stored continuation, or an in-flight handoff, including repeated occurrences at the same location. A transport escrow carries the single pending right until one recipient accepts it. Access under a loan contributes no independent owner. The initial environment must assign distinct claims. Each admitted source, runner and host transition must preserve the bound, including nonreturning execution prefixes. The [finite custody proof](../Proof/Ownership.lean) establishes these cases for explicit movement between custody locations.

`endpointCtrlRewrite` ranges only over rewrites claimed to preserve endpoint observations. Ordinary case analysis may construct another `Ctrl[E]`, but it acquires no endpoint-preservation theorem without the named successor evidence. The canonical projection `π_ctrl` remains total; it erases the `P` component and cannot reconstruct distinct payloads.

These impossibility results are part of the calculus identity. Removing one requires changing a kernel plane or an endpoint-control distinction, so it is not a presentation-only edit.

## 7  Extension Admissibility

Every proposed extension `X` uses the exact `admissible_K(X)` predicate in the [kernel's admission test](../kernel.md#3--admission-test).

If any premise fails, `X` remains a proof artifact, implementation detail, external model, or non-authoritative mapping note.
