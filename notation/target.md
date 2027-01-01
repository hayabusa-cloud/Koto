# Koto Target and Admission Notation

Use these tables alongside the [source notation](../notation.md) when mapping a program to a target.

## How to read a target mapping

The tables give the sort and level of each symbol used for a target profile, host manifest, Go signature, extracted host operation, inverse mapping, checked emission or specification-closure claim. The mapping must preserve `J_K`. For session-indexed IR, erasure binds the exact typing derivation and the compiled argument or frame for that derivation. The proactor rules use this evidence when they dispose of a submitted operation. New abbreviations must satisfy `admit_notation` below.

## 10  Target Mapping Notation

```text
⟦e⟧_target        compile Koto term to target surface
⟦target⟧⁻¹        lift target surface to Koto
⟦e⟧_Cont          Cont-world specification image
⟦e⟧_Expr          Expr-world execution image
⟦e⟧_C^D           exact derivation-indexed term compilation
⟦e⟧_C             abbreviation for `⟦e⟧_C^D` only when the enclosing
                    derivation `D` is fixed
⟦τ⟧_T             type compilation
⟦τ⟧_T^Ω           type compilation under selected target profile `Ω`
⟦K⟧_K             constraint-family compilation
⟦h⟧_H             handler compilation
⟦ξ⟧_E             Expr-world compilation
⟦φ⟧_F             continuation-frame compilation
⟦s⟧_S             statement or surface-fragment compilation
⟦target⟧⁻¹_T      target type abstraction
⟦target⟧⁻¹_K      target constraint abstraction
⟦target⟧⁻¹_E      target expression abstraction
⟦target⟧⁻¹_F      target continuation-frame abstraction
⟦target⟧⁻¹_S      target statement abstraction
defun(e), refun(φ) defunctionalization and refunctionalization witnesses
x ≈_Ω y            target-profile observational equivalence
submitDiscard_{Ω,𝓗}(s,x;Φ,Π) : Proof_K
outcomeJoin_{Π,W_J} : Target_K
(⇓submit) ⊆
  (Target_K × Frontier[Unit,τ_a;Δ])
  × (Target_K × ⟦τ_a⟧_T × Bool × Ctrl[HostError]) : Meta_K
```

A target must preserve the source behavior under the stated observations. Document the correspondence between the source code, its specification, the tests, and the emitted artifacts so that a reader can check that claim.

`⇓submit` is the target-level proactor submission relation defined exactly by the `AP-SUBMIT-*` rules in the [proactor model](../realization/proactor.md). Its two `Target_K` components are the target loop state before and after submission. The relation adds no source judgment or kernel plane.

Target-profile, host-manifest, and specification-closure notation is typed:

```text
GoPackagePath, GoIdentifier, GoType, GoTypeParameter, GoConstraint,
GoTypeParameterName,
GoNameKind_K, QualifiedGoName, GoReceiver_K, GoSignature,
HostUse_K, TargetProfile_K, HostManifest_K,
GIRNode_K, TargetTypingDerivation_K, SchemaDerivation_K,
ConversionWitness_K, ProvenanceFact_K, TargetObservation_K,
InverseSchemaWitness_K : Meta_K
GoNameKind_K = function | method(GoType)
QualifiedGoName =
  ⟨packagePath : GoPackagePath,
   identifier : GoIdentifier,
   kind : GoNameKind_K⟩
GoReceiver_K = none | value(GoType) | pointer(GoType)
GoSignature =
  ⟨receiver : GoReceiver_K,
   receiverTypeParameters : GoTypeParameter*,
   typeParameters : GoTypeParameter*,
   parameters : GoType*,
   results : GoType*,
   variadic : Bool⟩
HostUse_K = QualifiedGoName × GoSignature
HostManifest_K = QualifiedGoName ⇀ GoSignature
GIRNode_K ⊆ Target_K

Ω : TargetProfile_K
𝓗 : HostManifest_K

typeParameterName : GoTypeParameter → GoTypeParameterName
constraintOf : GoTypeParameter → GoConstraint
constraintShape : GoTypeParameter × GoTypeParameter* ⇀ GoConstraint
receiverBase : GoReceiver_K ⇀ GoType
baseDefinedType : GoType ⇀ GoType
declaredTypeParameters : GoType → GoTypeParameter*
namedReceiverTypeParameters : GoSignature → GoTypeParameter*
receiverArguments : GoType ⇀ GoTypeParameterName*
receiverBinderShape : GoSignature → Bool
receiverAliases : GoType → finite ℘(GoType)
declarationPackage : GoType ⇀ GoPackagePath
slice : GoType → GoType
formedGoConstraint : GoConstraint × GoTypeParameter* → Bool
formedGoType : GoType × GoTypeParameter* → Bool
definedType, aliasType, genericAlias, interfaceType : GoType → Bool
denotesInstantiatedGenericType : GoType → Bool
receiverBase(none)↑
receiverBase(value(U))=baseDefinedType(U)
receiverBase(pointer(U))=baseDefinedType(U)

namedReceiverTypeParameters(s) =
  [P∈s.receiverTypeParameters | typeParameterName(P)≠_]
binders(s) = namedReceiverTypeParameters(s) ++ s.typeParameters
receiverBinderShape(s) iff
  (s.receiver=none ∧ s.receiverTypeParameters=·)
  ∨ ∃U.
      s.receiver∈{value(U),pointer(U)}
      ∧ receiverArguments(U)
          =[typeParameterName(P) | P∈s.receiverTypeParameters]
WFGoTypes(s) iff
  ∀P∈s.typeParameters. typeParameterName(P)≠_
  ∧ pairwiseDistinct([typeParameterName(P) | P∈binders(s)])
  ∧ ∀P∈s.typeParameters.
      formedGoConstraint(constraintOf(P),binders(s))
  ∧ ∀P∈s.receiverTypeParameters.
      constraintShape(P,s.receiverTypeParameters)↓
  ∧ receiverBinderShape(s)
  ∧ ∀T∈s.parameters∪s.results.
      formedGoType(T,binders(s))

variadicLastAdmissible(s) iff
  s.parameters≠·
  ∧ ∃U. last(s.parameters)=slice(U)

receiverSpellingAdmissible(U,T) iff
  baseDefinedType(U)=T
  ∧ ∀A∈receiverAliases(U).
      aliasType(A)
      ∧ ¬genericAlias(A)
      ∧ ¬denotesInstantiatedGenericType(A)

receiverTypeParametersMatch(q,s) iff
  ∃T.
    q.kind=method(T)
    ∧ receiverBase(s.receiver)=T
    ∧ |s.receiverTypeParameters|=|declaredTypeParameters(T)|
    ∧ ∀i.
        constraintShape(s.receiverTypeParameters[i],
                        s.receiverTypeParameters)↓
        ∧ constraintShape(declaredTypeParameters(T)[i],
                          declaredTypeParameters(T))↓
        ∧ constraintShape(s.receiverTypeParameters[i],
                          s.receiverTypeParameters)
          =constraintShape(declaredTypeParameters(T)[i],
                           declaredTypeParameters(T))

qualified(q) iff
  q.packagePath∈GoPackagePath
  ∧ q.identifier∈GoIdentifier
  ∧ q.packagePath≠""
  ∧ q.identifier≠_
  ∧ (q.kind=function ∨ ∃T∈GoType. q.kind=method(T))

definedNonAliasNonInterfaceBase(T) iff
  definedType(T) ∧ ¬aliasType(T) ∧ ¬interfaceType(T)

declaredIn(T,p) iff declarationPackage(T)=p

WFGoSignature(q,s) iff
  qualified(q)
  ∧ WFGoTypes(s)
  ∧ ((q.kind=function
       ∧ s.receiver=none
       ∧ s.receiverTypeParameters=·)
      ∨ (∃T,U.
          q.kind=method(T)
          ∧ s.receiver∈{value(U),pointer(U)}
          ∧ receiverBase(s.receiver)=T
          ∧ receiverSpellingAdmissible(U,T)
          ∧ definedNonAliasNonInterfaceBase(T)
          ∧ declaredIn(T,q.packagePath)
          ∧ s.typeParameters=·
          ∧ receiverTypeParametersMatch(q,s)))
  ∧ (s.variadic ⇒ variadicLastAdmissible(s))

WFHostManifest(𝓗) iff
  finite(dom(𝓗))
  ∧ ∀q∈dom(𝓗). WFGoSignature(q,𝓗(q))

compilerDomain :
  TargetProfile_K × HostManifest_K → ℘(Derivation_K × Term_K)
recognizedGo : TargetProfile_K × HostManifest_K → ℘(Target_K)
requiredHostUses : Target_K × TargetProfile_K → ℘(HostUse_K)
emittedHostUses :
  Target_K × TargetProfile_K × HostManifest_K → ℘(HostUse_K)
children_GIR, children_GIR^* :
  GIRNode_K → finite ℘(GIRNode_K)
retainedHostUses, directHostUses_Ω :
  GIRNode_K → finite ℘(HostUse_K)
selectedAdapter_Ω : GIRNode_K ⇀ Target_K
adapterHostUses_Ω : Target_K → finite ℘(HostUse_K)
typingDerivations_Ω :
  HostManifest_K × Target_K → ℘(TargetTypingDerivation_K)
resolvedHostUses : TargetTypingDerivation_K → finite ℘(HostUse_K)
IRHostUse : TargetProfile_K × GIRNode_K × HostUse_K → Bool
GoHostUse : TargetTypingDerivation_K × HostUse_K → Bool
WFHostExtraction : TargetProfile_K × Target_K → Bool
targetUseCoherent :
  TargetProfile_K × HostManifest_K × Target_K → Bool
InverseSchemaWitness :
  TargetProfile_K × HostManifest_K × Target_K
  × Derivation_K × Term_K → ℘(InverseSchemaWitness_K)
inverseImages :
  TargetProfile_K × HostManifest_K × Target_K
  → ℘(Derivation_K × Term_K)
XIInverseDerivation :
  TargetProfile_K × HostManifest_K × Target_K
  × Derivation_K × Term_K → ℘(SchemaDerivation_K)
conversionComplete, provenanceComplete,
resultObservationInjective :
  TargetProfile_K × SchemaDerivation_K → Bool
nonExactNodes, resultNodes :
  SchemaDerivation_K → finite ℘(GIRNode_K)
conversionAt_Ω :
  SchemaDerivation_K × GIRNode_K ⇀ ConversionWitness_K
provenanceAt_Ω :
  SchemaDerivation_K × GIRNode_K ⇀ ProvenanceFact_K
resultObservationAt_Ω :
  SchemaDerivation_K × GIRNode_K ⇀
    (TargetObservation_K ⇀ TargetObservation_K)
emit_Ω : Target_K ⇀ Target_K
validHostManifest : Target_K × TargetProfile_K × HostManifest_K → Bool
checkedEmission :
  Target_K × TargetProfile_K × HostManifest_K × Target_K → Bool
𝓗 ⊢_Go^Ω g ok : Proof_K
closure_certificate_K : HostManifest_K × TargetProfile_K → Bool

level(Ω,𝓗,GoPackagePath,GoIdentifier,GoNameKind_K,QualifiedGoName,
      GoType,GoTypeParameter,GoConstraint,GoTypeParameterName,
      GoReceiver_K,GoSignature,HostUse_K,
      TargetProfile_K,HostManifest_K,GIRNode_K,
      TargetTypingDerivation_K,SchemaDerivation_K,
      ConversionWitness_K,ProvenanceFact_K,TargetObservation_K,
      InverseSchemaWitness_K)=Meta_K
level(typeParameterName,constraintOf,constraintShape,binders,
      namedReceiverTypeParameters,receiverArguments,receiverAliases,
      receiverBase,baseDefinedType,declaredTypeParameters,
      declarationPackage,slice,compilerDomain,recognizedGo,
      requiredHostUses,emittedHostUses,children_GIR,children_GIR^*,
      retainedHostUses,directHostUses_Ω,adapterHostUses_Ω,
      typingDerivations_Ω,resolvedHostUses,InverseSchemaWitness,
      inverseImages,XIInverseDerivation,nonExactNodes,resultNodes,
      conversionAt_Ω,provenanceAt_Ω,
      resultObservationAt_Ω)=Meta_K
level(selectedAdapter_Ω)=Target_K
level(formedGoConstraint,formedGoType,receiverBinderShape,
      definedType,aliasType,genericAlias,
      interfaceType,denotesInstantiatedGenericType,
      qualified,definedNonAliasNonInterfaceBase,declaredIn,
      WFGoTypes,variadicLastAdmissible,receiverSpellingAdmissible,
      receiverTypeParametersMatch,
      WFGoSignature,WFHostManifest,IRHostUse,GoHostUse,
      WFHostExtraction,targetUseCoherent,
      conversionComplete,provenanceComplete,
      resultObservationInjective)=Proof_K
level(emit_Ω)=Target_K
level(validHostManifest,checkedEmission,⊢_Go,closure_certificate_K)=Proof_K
```

`GoSignature.parameters` contains normalized typechecked parameter types, so the last parameter of a variadic signature is an unnamed slice type. Receiver type-parameter names may be blank; ordinary function type-parameter names may not. Every receiver position retains the constraint implied by its base declaration, including a position whose binder is blank. `baseDefinedType(U)` resolves the finite receiver-alias chain, removes a named-type instantiation to its origin, and returns the receiver base definition. `receiverAliases(U)` is exactly the set of alias nodes traversed by that resolution and excludes the returned base definition. Hence a receiver spelling admits neither a generic alias nor an alias denoting an instantiated generic type. `receiverBinderShape` checks the receiver's actual bracketed identifier list separately from ordinary parameter/result type formation, so a blank receiver parameter is legal only in that receiver list and never becomes a usable binder.

For a fixed profile `Ω` and host manifest `𝓗`, `compilerDomain(Ω,𝓗)` contains the pairs of Koto terms and typing derivations eligible for emission. A Go program belongs to `recognizedGo(Ω,𝓗)` when it meets the profile's typing and host requirements and has a unique inverse image in Koto. [Round trip](../realization/abstraction.md#x3--roundtrip)

The manifest must supply the signatures the IR requires (`validHostManifest`). For an emission to satisfy `checkedEmission_Ω`, the Go program must use exactly those host operations (`emittedHostUses = requiredHostUses`) and type-check under the same manifest (`𝓗 ⊢_Go^Ω g ok`). The emission rules define the partial function `emit_Ω`. The kernel gives the obligations for the whole profile in `closure_certificate_K(𝓗,Ω)`. [Host manifest](../realization/compilation.md#vi0--checked-host-manifest) · [Specification closure](../kernel.md#5--specification-closure)

The following signatures distinguish target code from the evidence required to emit handlers, policies, and session operations.

```text
directKontHandler_Ω(D_m,h)  Proof_K eligibility for the restricted direct
                              `kont.Handler` image; expands in §VI.7
pureTarget_Ω(v)              Proof_K evidence that v emits without effects,
                              ownership, session, runner, or policy change

HandlerIR_Ω[τ,O] : Target_K
HandlerClausesIR_Ω[τ,τ',O,Δ_h] : Target_K
HandlerLike_K[τ,τ'] = Handler[τ,τ'] ⊎ ShallowHandler[τ,τ']
clausesIR_Ω : HandlerLike_K[τ,τ'] ⇀ HandlerClausesIR_Ω[τ,τ',O,Δ_h]
clausesIR_Ω({return x→e_r; op_i(p_i,k_i)→e_i}_{i∈I})
  = ⟨x↦⟦e_r⟧_C,
      {op_i↦(p_i,k_i↦⟦e_i⟧_C)}_{i∈I},
      {affine(k_i),handlerExit(k_i,Θ_i,Θ_o),Δ_h}_{i∈I}⟩
  when the source handler derivation is targetable_Ω

KontHandleIR : GIR[Eff[τ]] × HandlerIR_Ω[τ,O] ⇀ GIR[Eff[τ]]
HandleDeepIR : GIR[Eff[τ]] × HandlerClausesIR_Ω[τ,τ',O,Δ_h]
               ⇀ GIR[Eff[τ']]
HandleDeepIR : GIR[Expr[τ]] × HandlerClausesIR_Ω[τ,τ',O,Δ_h]
               ⇀ GIR[Expr[τ']]
HandleStepIR : GIR[Eff[τ]] × HandlerClausesIR_Ω[τ,τ',O,Δ_h]
               ⇀ GIR[Eff[τ']]
HandleStepIR : GIR[Expr[τ]] × HandlerClausesIR_Ω[τ,τ',O,Δ_h]
               ⇀ GIR[Expr[τ']]
IoxReturnPolicyIR_{τ_e} : GIR[W[τ]]
  ⇀ GIR[W[PolicyFrontier[τ,τ_e]]]
IoxYieldPolicyIR_{τ_e} : GIR[Unit⇒[Δ_y]Eff[Unit]] × GIR[W[τ]]
  ⇀ GIR[W[PolicyFrontier[τ,τ_e]]]
IoxBackoffPolicyIR_{τ_e} : GIR[Unit⇒[Δ_b]Eff[Unit]] × GIR[W[τ]]
  ⇀ GIR[W[PolicyFrontier[τ,τ_e]]]
  where W∈{Eff,Expr} and the matching `T-POLICY-*` or
  `T-EXPR-POLICY-*` derivation is targetable_Ω

SessionPerformIR_D(op,v,ψ) : GIR[Eff[result(op)]]
SessionExprEffectIR_D(op,v,ψ) : GIR[Expr[result(op)]]
SessionBindFrameIR_D(f,ψ) : GIR[Frame[τ₁,τ₂]]
ExprBindIR : GIR[Expr[τ₁]] × GIR[Frame[τ₁,τ₂]] ⇀ GIR[Expr[τ₂]]
sessionArgIR_Ω(op,p) : Target_K when op∈SessionOps ∧ p:param(op)
emitSessionOp_Ω : SessionOps × Target_K ⇀ Target_K

sessionArgIR_Ω(sess::Send[τ],p)=⟦p⟧
sessionArgIR_Ω(sess::Recv[τ],())=()
sessionArgIR_Ω(sess::Close,())=()
sessionArgIR_Ω(sess::SelectL,())=()
sessionArgIR_Ω(sess::SelectR,())=()
sessionArgIR_Ω(sess::Offer,())=()

checkedSessionErase_{Ω,𝓗}(I_D,ψ) : Proof_K
∀𝓗,D,I_D,ψ. checkedSessionErase_{Ω,𝓗}(I_D,ψ) iff
  WFHostManifest(𝓗)
  ∧ targetable_Ω(D)
  ∧ transformer(D)=ψ
  ∧ validHostManifest(I_D,Ω,𝓗)
  ∧ ((∃op,p.
        I_D∈{SessionPerformIR_D(op,sessionArgIR_Ω(op,p),ψ),
             SessionExprEffectIR_D(op,sessionArgIR_Ω(op,p),ψ)}
        ∧ op∈SessionOps
        ∧ action(D)=(op,p)
        ∧ ∀σ,Σ₀,Σ₁,Σ₂.
            ψ:Σ₀⇒Σ₁ ∧ stackSessCap(σ):Σ₁⇒Σ₂
            ⇒ actionSessCap(Suspend^ψ(op,p,k_σ))=ψ
              ∧ suspSessCap(Suspend^ψ(op,p,k_σ))
                  =ψ;stackSessCap(σ))
     ∨ (∃f_s.
        I_D=SessionBindFrameIR_D(⟦f_s⟧_F,ψ)
        ∧ D derives BindFrame^ψ(f_s)
        ∧ sessCap(BindFrame^ψ(f_s))=ψ))
  ∧ noHidden(coercion,ownership,scheduler,runnerMemory,terminality)

SessionInterpreterIR_Ω : Target_K
SessionInterpreter_Ω(D_Σ)=⟨D_Σ,SessionInterpreterIR_Ω⟩ : Target_K

Reach₀(D_m)={s | reify_{D_m}(m) ↦* ξ ∧ ⟨ξ,[]⟩ ⇒* ⟨ξ_s,σ_s⟩
                   ∧ ⟨ξ_s,σ_s⟩ ⇓ s}
op(Suspend^ψ(op,p,k_σ))=op
request(Suspend^ψ(op,p,k_σ))=op(p)
resumeImage(Suspend^ψ(op,p,k_σ),v)=run(k_σ,v)
nextSusp(s)={s' | ∃v:result(op(s)).
  ⟨resumeImage(s,v),[]⟩ ⇒* ⟨ξ',σ'⟩ ∧ ⟨ξ',σ'⟩ ⇓ s'}
reachClosed(D_m,S) iff Reach₀(D_m)⊆S ∧ ∀s∈S.nextSusp(s)⊆S
Reach(D_m)=⋂{S | reachClosed(D_m,S)}
dispatchDomain(d)={op | ∀p:param(op).∃v,err.dispatch(d,op(p))=(v,err)}
resumeOnce(s,v) iff
  v:result(op(s)) ∧ ¬consumed_before(s) ∧ resume(s,v)↓ ∧ consumed_after(s)
preservesSuspension(s) iff
  consumed_after(s)=consumed_before(s)=false
  ∧ request_after(s)=request_before(s)
  ∧ ∀v:result(op(s)).resumeImage_after(s,v)=resumeImage_before(s,v)
  ∧ suspCap_after(s)=suspCap_before(s)
  ∧ actionSessCap_after(s)=actionSessCap_before(s)
  ∧ suspSessCap_after(s)=suspSessCap_before(s)
preservesLiveRoute(D_m,s) iff
  ∃Γ,Θ,m,r,T,Δ_m,Θ',χ,Σ,Μ,Φ,Π,μ,c,ξ,μ',D_run,D_route.
    D_m : Γ|Θ ⊢ m@r:T|Δ_m▷Θ' ; χ ; Σ ; Μ ; Φ ; Π
    ∧ s∈Reach(D_m)
    ∧ D_run : μ;c ⊢_Μ stepObserve(c,ξ) ⇓ suspend(s);μ'
    ∧ D_route : routedFrontier(suspend(s),readOnly(Θ),Φ,Π)
    ∧ q_out(routeEvidence(D_run,D_route))=errMore
DispatcherInterpretation_Ω(D_m,d) : Proof_K iff
  dom(Δ_m)⊆dispatchDomain(d)
  ∧ ∀s∈Reach(D_m),v,err. dispatch(d,request(s))=(v,err) ⇒
      (fromError_Ω(err)=ok ∧ resumeOnce(s,v)
       ∨ fromError_Ω(err)=wouldBlock ∧ preservesSuspension(s)
       ∨ fromError_Ω(err)=errMore ∧ actionSessCap(s)=id_Σ
          ∧ resumeOnce(s,v) ∧ preservesLiveRoute(D_m,s))
  ∧ preserves(P-PRES-RUN,P-RUN-CTRL,P-RUN-SCHED-QUOT)
  ∧ noHidden(ownership,scheduler,runnerMemory,terminality)
ExecRealization_Ω(D_m,d) : Target_K
  =⟨D_m,DispatcherInterpretation_Ω(D_m,d),ExecIR_Ω⟩
```

`C-ELAB` checks where each partial target form applies. It preserves the effects of a handler clause, the use of its affine continuation at exit, and the session transitions. `SessionInterpreter_Ω` records the target interpreter for the given session derivation.

**Erasing a session annotation.** Each of the three `Session*IR_D` forms carries the source derivation `D` and its session transition `ψ`. To erase them, the compiler must use that very derivation and the manifest it will use for emission. For an operation, it checks the action and its argument. For example, `Send` carries the compiled payload and `Recv` carries `()`. The action accounts for `ψ`. A suspension also accounts for the session transitions of its saved frames. For a bind frame, the compiler checks that the frame comes from `D` and has transition `ψ`. The exact conditions are given by `checkedSessionErase` above.

**Dispatching a suspended operation.** Start with the suspensions the computation can first reach (`Reach₀`). Include every suspension reachable after resuming one of them with a value of the required type. `Reach(D_m)` is the least set closed this way. For each request in that set, the dispatcher contract specifies what its result permits.

| Result | What the dispatcher must establish |
|---|---|
| `ok` | Resume the suspension once with the returned value. |
| `wouldBlock` | Keep the suspension available for retry, with the same request, continuation, resources, and session transitions. |
| `errMore` | Resume once. The action must leave the session state unchanged, and runner evidence must show that the route is still live. |

The dispatcher must cover the computation's effect row. A reachable `fail(e)` requires a separate justification. `Reach₀`, `op`, `request`, `resumeImage`, `nextSusp`, `Reach`, and `dispatchDomain` belong to `Meta_K`. The closure condition `reachClosed` belongs to `Proof_K`. The remaining records describe proof obligations or target code.

The target mapping starts from the full source judgment.

```text
Γ | Θ ⊢ e @ r : T | Δ ▷ Θ' ; χ ; Σ ; Μ ; Φ ; Π
```

`target_map_OK(e,target)` holds exactly when the target implements the behavior of this judgment. It must preserve the type `T`, effects `Δ`, ownership from `Θ` to `Θ'`, context `χ`, sessions `Σ`, observations `Obs`, and policy `Π`. Record realization evidence in `Μ`. Discharge each temporal obligation in `Φ` or carry it forward. Account explicitly for every coercion, ownership transfer, scheduling assumption, use of runner memory, and claim that an operation has finished.

Target and lift subscripts belong to `Target_K`. Read them as mappings that preserve or reflect a source judgment. For example, `submitDiscard_{Ω,𝓗}(s,x;Φ,Π)` requires either an identity discard or a named session-abort witness. [Proactor rules](../realization/proactor.md)

## 11  Forbidden Notation

`admit_notation(s)` holds exactly when the author gives the sort, level, and expansion of `s` in the existing kernel planes, and the abbreviation is conservative over `K_core`. Expanding it must preserve the distinctions among those planes and expose every coercion, ownership transfer, scheduling assumption, use of runner memory, and terminality assumption.

`Outcome` is a projection of an endpoint observation. Timeout and cancellation acquire an endpoint interpretation through the declared control mapping.

Keep runner memory (`Μ`), context (`χ`), effects (`Δ`), ownership (`Θ`), sessions (`Σ`), fairness (`Φ`) and policy (`Π`) in their declared roles. In particular, a fairness assumption supplies no delivered observation. Handler reduction must state the policy it uses. A CPS translation needs a correspondence argument. It cannot be assumed definitionally equal to its source. `deepFix` is a meta-level operation. The source calculus governs the interpretation of target code.

Use unexpanded shorthand only in commentary or as target syntax.
