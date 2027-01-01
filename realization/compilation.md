# Koto Compilation

## What emission requires

Elaboration (`C-ELAB`) requires a source derivation that is targetable under profile `Ω`. Emission (`C-EMIT`) binds a well-formed host manifest `𝓗` and requires `checkedEmission_Ω`. The compiler extracts required host operations from the IR and resolves emitted operations by target typing. Each adapter declares its profile and proof obligations. The resource and shadow mappings are defined on exactly the kinds admitted by `resourceInstantiable_Ω` and `shadowable_Ω`, respectively.

Every proof-indexed session form needs a checked IR rule. Before erasure, the compiler checks the exact source derivation, its argument or frame, and both `actionSessCap` and `suspSessCap`. An `ExecIR` requires a dispatcher interpretation. An `IoxPolicyIR` requires a matching source or `Expr` derivation. Discarding a submission with a nonidentity action or tail needs `abortWitness_{Ω,𝓗}`. A dispatcher resuming a nonidentity session action must exclude `errMore`.

The rules also cover types, constraints, F-bounds, handlers in direct and loop form, proactors, endpoint control, systems operations and contextual requirements. Compilation is defined only for declared source forms. Its correctness obligation is to preserve the source judgment and the observed pair `Obs[P,E] = P × Ctrl[E]`, with ownership, scheduling, runner memory, coercions and terminality accounted for explicitly.

## VI  COMPILATION  ⟦·⟧_C  (Koto → Target; Go Realization Instance)

The clauses in this file give the canonical Go/runtime realization instance of Koto compilation. Compilation first produces typed IR and then emits only against a checked host manifest:

```text
D_K : J_K[e]
J_K[e] = Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
           ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
targetable_Ω(D_K)
────────────────────────────────────────────── (C-ELAB)
Ω ; ⟦Γ⟧ ; ⟦Θ⟧ ⊢ ⟦e⟧_C^{D_K} : GIR[⟦T⟧_T] ! ⟦Δ⟧ ▷ ⟦Θ'⟧

𝓗 : HostManifest_K
WFHostManifest(𝓗)
checkedEmission_Ω(⟦e⟧_C^{D_K},𝓗,g)
────────────────────────────────────────────── (C-EMIT)
g : ⟦T⟧_T
```

`Ω` records argument/result conversion, resource flow, effect rows, resumption use, allocation/escape facts, and proof obligations. Target compilation is intentionally partial:

```text
targetable_Ω(D_K) iff
  ∀τ∈types(D_K). ⟦τ⟧_T^Ω↓
  ∧ ∀κ∈resourceKinds(D_K). resourceInstantiable_Ω(κ)
  ∧ ∀κ∈shadowKinds(D_K). shadowable_Ω(κ)
  ∧ ∀m∈conditionalMappings(D_K). witness_Ω(m)↓
```

Missing targetability evidence or a missing, ambiguous, or stale host symbol blocks `(C-ELAB)` or emission. Source formation is unaffected. Other targets are governed by the [target mapping rules](../rules/target/mapping.md) and preserve the same Koto judgment. The unindexed `⟦e⟧_C` notation is admissible only where the enclosing declarative derivation is already fixed. Compilation domains, roundtrip claims, and closure certificates must display that derivation.

### VI.0  Checked Host Manifest

The caller-selected `𝓗` is an explicit compilation input, not ambient package knowledge or a repository snapshot alias:

```text
𝓗 : HostManifest_K

children_GIR : GIRNode_K → finite ℘(GIRNode_K)
retainedHostUses : GIRNode_K → finite ℘(HostUse_K)
selectedAdapter_Ω : GIRNode_K ⇀ Target_K
adapterHostUses_Ω : Target_K → finite ℘(HostUse_K)

directHostUses_Ω(n) =
  retainedHostUses(n)
  ∪ ⋃{adapterHostUses_Ω(a) | selectedAdapter_Ω(n)=a}

children_GIR^*(n) =
  ⋂{S⊆GIRNode_K |
      n∈S ∧ ∀m∈S. children_GIR(m)⊆S}

u∈directHostUses_Ω(n)
────────────────────────────────────────────── (IR-HOST-DIRECT)
IRHostUse(Ω,n,u)

n'∈children_GIR(n)       IRHostUse(Ω,n',u)
────────────────────────────────────────────── (IR-HOST-CHILD)
IRHostUse(Ω,n,u)

requiredHostUses(IR,Ω) =
  {u∈HostUse_K | IRHostUse(Ω,IR,u)}

typingDerivations_Ω(𝓗,g) =
  {D_g∈TargetTypingDerivation_K | D_g : 𝓗 ⊢_Go^Ω g ok}

GoHostUse(D_g,u) iff u∈resolvedHostUses(D_g)

emittedHostUses(g,Ω,𝓗) =
  {u∈HostUse_K |
    ∃D_g∈typingDerivations_Ω(𝓗,g). GoHostUse(D_g,u)}

targetUseCoherent(Ω,𝓗,g) iff
  ∀D₁,D₂∈typingDerivations_Ω(𝓗,g).
    resolvedHostUses(D₁)=resolvedHostUses(D₂)

WFHostExtraction(Ω,IR) iff
  IR∈GIRNode_K
  ∧ finite(children_GIR^*(IR))
  ∧ ∀n∈children_GIR^*(IR).
      directHostUses_Ω(n)↓
      ∧ ∀a. selectedAdapter_Ω(n)=a
          ⇒ finite(adapterHostUses_Ω(a))

validHostManifest(IR,Ω,𝓗) iff
  WFHostManifest(𝓗)
  ∧ WFHostExtraction(Ω,IR)
  ∧ ∀⟨q,s⟩∈requiredHostUses(IR,Ω).
    q∈dom(𝓗) ∧ 𝓗(q)=s

checkedEmission_Ω(IR,𝓗,g) iff
  g=emit_Ω(IR)
  ∧ validHostManifest(IR,Ω,𝓗)
  ∧ typingDerivations_Ω(𝓗,g)≠∅
  ∧ targetUseCoherent(Ω,𝓗,g)
  ∧ emittedHostUses(g,Ω,𝓗)=requiredHostUses(IR,Ω)
```

`WFGoSignature` and `WFHostManifest` are the exact predicates in the [target notation](../notation/target.md). `IR-HOST-DIRECT` and `IR-HOST-CHILD` are the least inductive closure over the finite GIR tree. `resolvedHostUses(D_g)` is the finite set of qualified references and full structural signatures recorded by the target typing derivation `D_g`. `targetUseCoherent` makes that projection derivation-independent. Exact equality of the required and emitted sets rejects missing, extra, ambiguous, ill-formed, or stale host references. The manifest, target profile, and host typing derivation are indexed by the same `(C-EMIT)` inputs. Inverse recognition is checked separately by `closure_certificate_K`. It cannot occur inside the forward predicate used to define `compilerDomain(Ω,𝓗)`.

### VI.1  Term Compilation

Monadic IR nodes retain the computation carrier from their typing derivation: `Eff[τ]` or `Cont[R,τ]`. The `T-CONT-*` instances retain the same fixed `R` through return, bind, map, and sequencing. A host manifest must supply operators with that exact answer type; an Eff operator does not discharge a Cont node. `ShiftIR` binds an affine continuation returning `Eff[R]`, and `ResetIR` maps `Cont[R,R]` to `Eff[R]`, matching §II.6.

```text
⟦()⟧                         = struct{}{}
⟦b⟧                          = b, b∈{true,false}
⟦n⟧                          = int(n) when fitsTargetInt_Ω(n)       (CC-BASE)

⟦pure v⟧_C                   = PureIR(⟦v⟧)                          (CC-PURE)
⟦bind m (λx.e)⟧_C            = BindIR(⟦m⟧_C,x↦⟦e⟧_C)               (CC-BIND)
⟦map m f⟧_C                  = MapIR(⟦m⟧_C,⟦f⟧)                    (CC-MAP)
⟦then m n⟧_C                 = ThenIR(⟦m⟧_C,⟦n⟧_C)                 (CC-THEN)
⟦perform op(v)⟧_C            = PerformIR(⟦op(v)⟧) when op∉SessionOps (CC-PERFORM)
⟦handle m with h⟧_C^{D_m}    =                                      (CC-HANDLE)
  | KontHandleIR(⟦m⟧_C,⟦h⟧_H) if directKontHandler_Ω(D_m,h)
  | HandleDeepIR(⟦m⟧_C,clausesIR_Ω(h)) otherwise
⟦handleShallow m with h_s⟧_C = HandleStepIR(⟦m⟧_C,clausesIR_Ω(h_s)) (CC-HANDLE-S)
⟦ReturnPolicy_{τ_e}(m)⟧_C      = IoxReturnPolicyIR_{τ_e}(⟦m⟧_C)      (CC-POLICY-RETURN)
⟦YieldPolicy_{τ_e}(y,m)⟧_C     = IoxYieldPolicyIR_{τ_e}(⟦y⟧,⟦m⟧_C)   (CC-POLICY-YIELD)
⟦BackoffPolicy_{τ_e}(b,m)⟧_C   = IoxBackoffPolicyIR_{τ_e}(⟦b⟧,⟦m⟧_C) (CC-POLICY-BACKOFF)
⟦shift (λk.e)⟧_C             = ShiftIR(k↦⟦e⟧_C)                    (CC-SHIFT)
⟦reset m⟧_C                  = ResetIR(⟦m⟧_C)                      (CC-RESET)
⟦reify m⟧_C                  = ReifyIR(⟦m⟧_C)                      (CC-REIFY)
⟦reflect e⟧_C                = ReflectIR(⟦e⟧_C)                    (CC-REFLECT)
  where e : Expr[τ]; completed ξ uses CC-EXPR-STATE

⟦x,λx.e,e₁ e₂,(e₁,e₂),πᵢe,inl e,inr e,case e,if e,let e,fix(λf.λx:σ.e)⟧_C
  = the corresponding typed Var/Lambda/App/Product/Sum/Case/If/Let/RecFun IR node
                                                                    (CC-STRUCTURAL)

ξ₀ ∈ {ExprPure(v), ExprBind(ξ,φ) where φ≠BindFrame^ψ(f),
      ExprMap(ξ,φ), ExprThen(ξ,ξ'),
      ExprEffect(op,v) where op∉SessionOps}
⟦ξ₀⟧_E = the corresponding typed kont.Expr/frame IR node           (CC-EXPR)
⟦perform^ψ op(v)⟧_C^D = SessionPerformIR_D(op,sessionArgIR_Ω(op,v),ψ)
  when op∈SessionOps ∧ transformer(D)=ψ                    (CC-SESSION-PERFORM)
⟦ExprEffect^ψ(op,v)⟧_E^D = SessionExprEffectIR_D(op,sessionArgIR_Ω(op,v),ψ)
  when op∈SessionOps ∧ transformer(D)=ψ                       (CC-SESSION-EXPR)
⟦BindFrame^ψ(f)⟧_F^D = SessionBindFrameIR_D(⟦f⟧_F,ψ)
  when transformer(D)=ψ                                      (CC-SESSION-FRAME)
⟦ExprBind(ξ,BindFrame^ψ(f))⟧_E^{D_ξ,D_f}
  = ExprBindIR(⟦ξ⟧_E^{D_ξ},SessionBindFrameIR_{D_f}(⟦f⟧_F,ψ))
  when transformer(D_f)=ψ                               (CC-SESSION-EXPR-BIND)
⟦ξ⟧_C = ⟦ξ⟧_E                                                   (CC-EXPR-STATE)
⟦ExprUnwind(ξ,φ)⟧_E = UnwindIR with an exact `kont.UnwindFrame` record
                                                                    (CC-EXPR-UNWIND)
⟦ExprHandle(ξ,h)⟧_E = HandleDeepIR(⟦ξ⟧_E,clausesIR_Ω(h))       (CC-EXPR-HANDLE)
⟦ExprHandleStep(ξ,h_s)⟧_E = HandleStepIR(⟦ξ⟧_E,clausesIR_Ω(h_s)) (CC-EXPR-HANDLE-S)
⟦ExprReturnPolicy_{τ_e}(ξ)⟧_E
  = IoxReturnPolicyIR_{τ_e}(⟦ξ⟧_E)                       (CC-EXPR-POLICY-RETURN)
⟦ExprYieldPolicy_{τ_e}(y,ξ)⟧_E
  = IoxYieldPolicyIR_{τ_e}(⟦y⟧,⟦ξ⟧_E)                   (CC-EXPR-POLICY-YIELD)
⟦ExprBackoffPolicy_{τ_e}(b,ξ)⟧_E
  = IoxBackoffPolicyIR_{τ_e}(⟦b⟧,⟦ξ⟧_E)               (CC-EXPR-POLICY-BACKOFF)
```

The `RecFun` node binds the function and argument in its body. Constructing the function runs no body code. A target may use a direct recursive call for a statically known function. Its environment contains only unrestricted captures. Computation recursion uses this node at a thunk type.

Each `Iox*PolicyIR` is sort-indexed over `Eff` or `Expr`, requires its matching policy derivation, installs the exact `policyClauses`, preserves `errMore`, and rejects generic-handler or value-only `IsProgress` lowering. The two images commute with staging:

```text
ReifyIR(IoxReturnPolicyIR_{τ_e}(M))
  ≈_Ω IoxReturnPolicyIR_{τ_e}(ReifyIR(M))
ReifyIR(IoxYieldPolicyIR_{τ_e}(Y,M))
  ≈_Ω IoxYieldPolicyIR_{τ_e}(Y,ReifyIR(M))
ReifyIR(IoxBackoffPolicyIR_{τ_e}(B,M))
  ≈_Ω IoxBackoffPolicyIR_{τ_e}(B,ReifyIR(M))       (C-POLICY-STAGE)
```

The Expr lowering implements every `TM-POLICY-*` transition. A stopping arm releases the eliminated target stack prefix exactly once only after its identity `stackCap` and `stackSessCap` premises are checked; this release does not consume source `Θ` or advance source `Σ`.

`HandleDeepIR`, `HandleStepIR`, and the Expr `Iox*PolicyIR` images realize the exact §V effect-delimiter transitions with `kont.Step` or `kont.StepExpr`; none invents a host handler primitive. Out-of-range target integers block emission.

### VI.2  Session Compilation

```
D_s derives the displayed §II.5 action and transformer(D_s)=ψ

⟦send[τ] v⟧_C^{D_s}
  = SessionPerformIR_{D_s}(
      sess::Send[τ],sessionArgIR_Ω(sess::Send[τ],v),ψ)       (CC-SEND)
⟦recv[τ]⟧_C^{D_s}
  = SessionPerformIR_{D_s}(
      sess::Recv[τ],sessionArgIR_Ω(sess::Recv[τ],()),ψ)      (CC-RECV)
⟦close⟧_C^{D_s}
  = SessionPerformIR_{D_s}(
      sess::Close,sessionArgIR_Ω(sess::Close,()),ψ)            (CC-CLOSE)
⟦select_l⟧_C^{D_s}
  = SessionPerformIR_{D_s}(
      sess::SelectL,sessionArgIR_Ω(sess::SelectL,()),ψ)        (CC-SEL-L)
⟦select_r⟧_C^{D_s}
  = SessionPerformIR_{D_s}(
      sess::SelectR,sessionArgIR_Ω(sess::SelectR,()),ψ)        (CC-SEL-R)

transformer(D_o)=ψ_o       transformer(D_b)=ψ_b
transformer(D)=ψ_o;ψ_b
action(D_o)=(sess::Offer,())
f_b=λb.reify(case b {inl x→e₁;inr y→e₂})
D_b derives the certified BindFrame^ψ_b(f_b) for the two offer branches
D_b retains both branch derivations and branchJoinΣ
───────────────────────────────────────────────────────────────
⟦offer {l→e₁; r→e₂}⟧_C^D
  = BindIR(
      SessionPerformIR_{D_o}(
        sess::Offer,sessionArgIR_Ω(sess::Offer,()),ψ_o),
      SessionBindFrameIR_{D_b}(⟦f_b⟧_F,ψ_b))                  (CC-OFFER)
```

The indexed IR is the only compilation image of a session action. It cannot enter ordinary `PerformIR`. Emission is defined only after the checked erasure predicate has bound the IR's displayed derivation, matched the exact compiled payload or frame image, and proved the action and suspension ledger:

```text
emitSessionOp_Ω(sess::Send[τ],v)=sess.Send[⟦τ⟧_T]{Value:v}
emitSessionOp_Ω(sess::Recv[τ],())=sess.Recv[⟦τ⟧_T]{}
emitSessionOp_Ω(sess::Close,())=sess.Close{}
emitSessionOp_Ω(sess::SelectL,())=sess.SelectL{}
emitSessionOp_Ω(sess::SelectR,())=sess.SelectR{}
emitSessionOp_Ω(sess::Offer,())=sess.Offer{}              (CE-SESSION-OP)

checkedSessionErase_{Ω,𝓗}(SessionPerformIR_D(op,v,ψ),ψ)
──────────────────────────────────────────────────────── (CE-SESSION-PERFORM)
emit_Ω(SessionPerformIR_D(op,v,ψ))
  = kont.Perform(emitSessionOp_Ω(op,v))

checkedSessionErase_{Ω,𝓗}(SessionExprEffectIR_D(op,v,ψ),ψ)
─────────────────────────────────────────────────────────── (CE-SESSION-EXPR)
emit_Ω(SessionExprEffectIR_D(op,v,ψ))
  = kont.Reify(kont.Perform(emitSessionOp_Ω(op,v)))

checkedSessionErase_{Ω,𝓗}(SessionBindFrameIR_D(f,ψ),ψ)
────────────────────────────────────────────────────────── (CE-SESSION-FRAME)
emit_Ω(SessionBindFrameIR_D(f,ψ))=emit_Ω(f)

checkedSessionErase_{Ω,𝓗}(SessionBindFrameIR_D(f,ψ),ψ)
──────────────────────────────────────────────────────── (CE-SESSION-EXPR-BIND)
emit_Ω(ExprBindIR(X,SessionBindFrameIR_D(f,ψ)))
  = kont.Reify(kont.Bind(kont.Reflect(emit_Ω(X)),emit_Ω(f)))

checkedSessionErase_{Ω,𝓗}(SessionPerformIR_{D_o}(sess::Offer,(),ψ_o),ψ_o)
checkedSessionErase_{Ω,𝓗}(SessionBindFrameIR_{D_b}(f,ψ_b),ψ_b)
──────────────────────────────────────────────────────────── (CE-SESSION-OFFER)
emit_Ω(BindIR(SessionPerformIR_{D_o}(sess::Offer,(),ψ_o),
              SessionBindFrameIR_{D_b}(f,ψ_b)))
  = kont.Bind(kont.Perform(sess.Offer{}),emit_Ω(f))
```

`emitSessionOp_Ω` is the checked, manifest-resolved partial target map above; it is not source syntax. Offer retains `D_o`, both branch derivations, `branchJoinΣ`, and `D_b` until both `ψ_o` and `ψ_b` have passed checked erasure. Thus proof indices erase only at typed emission, never into ordinary `PerformIR`.

### VI.3  F-Bounded Compilation

```text
⟦Λα.v⟧_C, ⟦Λα<:F[α].v⟧_C ⇒
  named generic declaration at package scope
  ∨ closed-world monomorphization at every admitted type application

⟦e [σ]⟧_C = instantiate_Ω(⟦e⟧_C,⟦σ⟧_T)                           (CC-TAPP)
```

Go admits neither generic function literals nor polymorphic function values. Emission of `func[T ...](...)` in expression position is forbidden. Family satisfaction becomes an exact Go constraint only on a named generic declaration; otherwise specialization is discharged before emission.

### VI.4  Proactor Compilation

`DispatcherIR` is the target representation (`Target_K`) admitted by `⟦DispatcherF[α]⟧_K`.

```text
ExecIR_Ω : DispatcherIR × GIR[⟦Eff[τ]⟧_T] ⇀ GIR[⟦τ⟧_T]
StepIR_Ω : GIR[⟦Expr[τ]⟧_T] ⇀ GIR[⟦Frontier[Unit,τ;Δ]⟧_T]

D_m : Γ | Θ ⊢ m @ r : Eff[τ] | Δ_m ▷ Θ'
        ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
D_d : DispatcherInterpretation_Ω(D_m,d)
targetable_Ω(D_m) ∧ witness_Ω(D_d,ExecIR_Ω(d,⟦m⟧_C))
──────────────────────────────────────────────────────────── (CC-EXEC)
emit_Ω(ExecIR_Ω(d,⟦m⟧_C))
  = takt.Exec(d,emit_Ω(⟦m⟧_C))

D_ξ : Γ | Θ ⊢ ξ @ r : Expr[τ] | Δ ▷ Θ'
targetable_Ω(D_ξ) ∧ witness_Ω(StepIR_Ω(⟦ξ⟧_E))
──────────────────────────────────────────────────────────────────────── (CC-STEP)
emit_Ω(StepIR_Ω(⟦ξ⟧_E))
  = decodeStep_Ω(takt.Step(emit_Ω(⟦ξ⟧_E)))
```

`ExecIR_Ω` and `StepIR_Ω` are typed target-realization adapters. The former retains `D_m` plus `DispatcherInterpretation_Ω`; it is not a source `handle`. The latter abstracts to `stepObserve((),ξ)`. Neither licenses a new source loop or computation-step former.

The one-shot Go runner `takt.Loop` realizes [observation memory `Μ`](coeffects.md#i17--runner-boundary-observation-memory--μ--meta) with `takt.CompletionMemory`. Use `takt.WithMemory` to select the provider and `takt.WithMaxCompletions` to limit offers, observations and resumptions per poll. Both choices leave the Koto term and its effect row unchanged.

Any checked proactor mapping that can abandon suspension `s` after submit failure `x` must discharge `submitDiscard_{Ω,𝓗}(s,x;Φ,Π)`. Identity action and tail need no target session operation; every other case requires both `SessionAbortWitness` and `abortWitness_{Ω,𝓗}(d,x)` before `(C-ELAB)`.

### VI.5  Type Compilation  ⟦·⟧_T

```
⟦Unit⟧_T                      = struct{}                              (CT-UNIT)
⟦Bool⟧_T                      = bool                                  (CT-BOOL)
⟦Int⟧_T                       = int                                   (CT-INT)
⟦Bytes⟧_T                     = []byte                                (CT-BYTES)
⟦Addr⟧_T                      = sock.Addr                             (CT-ADDR)
⟦Duration⟧_T                  = time.Duration                         (CT-DUR)
⟦HostError⟧_T                 = error                                 (CT-HOST-ERROR)
⟦τ₁→τ₂⟧_T                    = func(⟦τ₁⟧_T) ⟦τ₂⟧_T                  (CT-FUN)
⟦τ⇒[Δ]T⟧_T                    = func(⟦τ⟧_T) ⟦T⟧_T                    (CT-KLEISLI-FUN)
⟦τ⊸[Δ]T⟧_T                    = Affine1[func(⟦τ⟧_T) ⟦T⟧_T]           (CT-AFFINE-FUN)
⟦τ₁×τ₂⟧_T                    = struct{Fst ⟦τ₁⟧_T; Snd ⟦τ₂⟧_T}      (CT-PROD)
⟦τ₁+τ₂⟧_T                    = kont.Either[⟦τ₁⟧_T, ⟦τ₂⟧_T]          (CT-SUM)
⟦Eff[τ]⟧_T                    = kont.Eff[⟦τ⟧_T]                      (CT-EFF)
⟦Cont[R,τ]⟧_T                 = kont.Cont[⟦R⟧_T, ⟦τ⟧_T]             (CT-CONT)
⟦Expr[τ]⟧_T                   = kont.Expr[⟦τ⟧_T]                     (CT-EXPR)
shadowable_Ω(κ)
────────────────────────────────────────────────────────────── (CT-SHADOW)
⟦Shadow[κ]⟧_T                 = instShadow_Ω(κ)

resourceInstantiable_Ω(κ)
──────────────────────────────────────────────────────────── (CT-RESOURCE)
⟦R[κ]⟧_T                      = instResource_Ω(κ)
⟦⊥⟧_T                         = Empty_Ω iff emptyWitness_Ω          (CT-BOTTOM)
α∈dom(Ω)
─────────────────────────────────────────────────────────────── (CT-VAR)
⟦α⟧_T^Ω                       = Ω(α)

recursiveRep_Ω(μα.τ) = (T_μ,fold_μ^Ω,unfold_μ^Ω)
witness_Ω(recursiveRep_Ω(μα.τ))↓
fold_μ^Ω : ⟦τ⟧_T^{Ω[α↦T_μ]} → T_μ
unfold_μ^Ω : T_μ → ⟦τ⟧_T^{Ω[α↦T_μ]}
fold_μ^Ω ∘ unfold_μ^Ω ≈_Ω id_{T_μ}
unfold_μ^Ω ∘ fold_μ^Ω ≈_Ω id_{⟦τ⟧_T^{Ω[α↦T_μ]}}
─────────────────────────────────────────────────────────────── (CT-REC)
⟦μα.τ⟧_T^Ω                    = T_μ

⟦∀α.τ⟧_T, ⟦∀α<:F[α].τ⟧_T      = quantifiedDeclOrSpecialization_Ω
                                                                         (CT-FORALL)
```

Without `emptyWitness_Ω`, bottom-type emission is blocked. A nullable or zero placeholder is not an empty-target witness.

`Affine1` lowers only to a proved one-shot carrier. `(CT-REC)` requires a named regular target representation and checked fold/unfold adapters; equirecursive equality never becomes implicit target assignability.

### VI.6  Constraint Compilation  ⟦·⟧_K

```
⟦OpF[α,τ]⟧_K                = [O kont.Op[O, ⟦τ⟧_T]]                 (CK-OP)
⟦HandlerF[α,τ]⟧_K           = [H kont.Handler[H, ⟦τ⟧_T]]          (CK-HANDLER)
⟦DispatcherF[α]⟧_K          = [D takt.Dispatcher[D]]               (CK-DISP)
⟦BackendF[α]⟧_K             = [B takt.Backend[B]]                   (CK-BACK)
⟦Ambient⟧_K                  = any with Ambient evidence                  (CK-AMBIENT)
⟦Focus⟧_K                    = any with Focus evidence                    (CK-FOCUS)
```

`O`, `H`, `D`, and `B` are fresh Target_K names for the compiled source self-type variable `α`; they do not denote source types or operation footprints.

### VI.7  Handler Compilation  ⟦·⟧_H

```text
directKontHandler_Ω(D_m,h) iff
  D_m : Γ|·⊢m:Eff[τ]|Δ_m▷·
  ∧ Γ⊢h:Handler[τ,τ] handles O|ε
  ∧ dom(Δ_m)⊆O ∧ dom(Δ_m)∩SessionOps=∅
  ∧ ∀op∈O. resourceNeutral(op) ∧ op∉SessionOps ∧ ¬ioxControlOp(op)
  ∧ h.return=(return x→pure x)
  ∧ ∀(op_i(p_i,k_i)→e_i)∈h.
      (e_i=k_i v_i ∧ pureTarget_Ω(v_i))
      ∨ (e_i=pure w_i ∧ pureTarget_Ω(w_i))              (CH-DIRECT)

directKontHandler_Ω(D_m,h)
───────────────────────────────────────────────────────────── (CH-HANDLER)
⟦h⟧_H emits `Dispatch(op) (kont.Resumed,bool)` with
  e_i=k_i v_i  ↦  return ⟦v_i⟧, true
  e_i=pure w_i ↦  return ⟦w_i⟧, false
  default       ↦  panic("unreachable Koto handler operation")
```

The direct image covers both cases. `true` resumes and `false` terminates. The general images use the exact `clausesIR_Ω` expansion from the [target notation](../notation/target.md) and implement `TM-RETURN-*`, `TM-HANDLE-*`, `TM-POLICY-*`, and `TM-SUSPEND`. Thus deep handler and retry-policy tails reinstall one delimiter, shallow tails stay raw, stopping policy arms discharge only checked identity tails, and residual effects retain the complete outer stack.

### VI.8  Endpoint-Control Compilation

```text
KOutcome[E] = tagged { OK | WouldBlock | More | Failure(E) }
KPolicyFrontier[A,E] = Completed(A) | Stopped(A,KOutcome[E])
KFrontier[C,A] = Done(A,step.View[C,A])
               | Suspended(step.View[C,A])
KIndexedFrontier[C,A] = DoneAt(A,world.Frontier[C,A])
                       | SuspendedAt(world.Frontier[C,A])

⟦Outcome[τ]⟧_T                 = KOutcome[⟦τ⟧_T]
⟦PolicyFrontier[τ₁,τ₂]⟧_T        = KPolicyFrontier[⟦τ₁⟧_T,⟦τ₂⟧_T]
⟦Frontier[τ₁,τ₂;Δ]⟧_T            = KFrontier[⟦τ₁⟧_T,⟦τ₂⟧_T] with row proof Δ
⟦IndexedFrontier[τ₁,τ₂;Δ]⟧_T     = KIndexedFrontier[⟦τ₁⟧_T,⟦τ₂⟧_T]
                                  with row proof Δ

⟦ok⟧_C                         = OK                                 (CO-OK)
⟦wouldBlock⟧_C                 = WouldBlock                         (CO-WB)
⟦errMore⟧_C                    = More                               (CO-MORE)
⟦fail e⟧_C                     = Failure(⟦e⟧_C)                    (CO-FAIL)
W_J : OutcomeJoinWitness_Π[τ_e]
witness_Ω(outcomeJoin_{Π,W_J} :
  KOutcome[⟦τ_e⟧_T] × KOutcome[⟦τ_e⟧_T] → KOutcome[⟦τ_e⟧_T])↓
⟦e₁ ⊔ₒ e₂⟧_C                  = outcomeJoin_{Π,W_J}(⟦e₁⟧_C,⟦e₂⟧_C)  (CO-JOIN)
⟦match_o e {…}⟧_C             = exhaustive typed switch over KOutcome
                                                                    (CO-MATCH)

decodePair_Ω(a,s) = Done(a,s)       when s.Completed()
decodePair_Ω(z,s) = Suspended(s)    when ¬s.Completed()
decodeIndexed_Ω(a,s) = DoneAt(a,s)  when s.Completed()
decodeIndexed_Ω(z,s) = SuspendedAt(s) when ¬s.Completed()
```

`outcomeJoin_{Π,W_J}` realizes the exact payload join and policy cases proved by `W_J`; the target profile cannot replace that witness.

The suspended branches ignore the host zero placeholder `z`. The completed branches retain `s`, including its ambient context and remaining step index, so relation checking does not reconstruct context from the result payload.

At an `Outcome[HostError]` Go boundary only, the explicit bridge is:

```text
toError_Ω(ok)=nil                 fromError_Ω(nil)=ok
toError_Ω(wouldBlock)=iox.ErrWouldBlock
toError_Ω(errMore)=iox.ErrMore
toError_Ω(fail(e))=e

fromError_Ω(e)=wouldBlock if iox.IsWouldBlock(e)
              | errMore    if iox.IsMore(e)
              | fail(e)    otherwise
```

This mapping specializes `Outcome[HostError]` to Go's `error`. Read the cases in order. A Go error that matches both semantic sentinels decodes to `wouldBlock`. To round-trip a source `fail(e)` through this mapping, `e` must be non-nil and match neither sentinel. For example, `fail(nil)` would decode as `ok`. Preserving the identity of a wrapper around a semantic sentinel requires a separate injective result encoding in `Ω`.

### VI.9  Systems Type Compilation

```
⟦Report⟧_T                   = cove.Report                           (CT-REPORT)
resourceInstantiable_Ω(κ) iff
  κ ∈ {Fd,Sock,Ring,EventFd,TimerFd,BufReg,IoVecReg,CQEBuf,
       Token[Ring],SQE[Ring]}
shadowable_Ω(κ) iff κ ∈ {Ring,IoVecReg}

dom(instResource_Ω) = {κ | resourceInstantiable_Ω(κ)}
dom(instShadow_Ω) = {κ | shadowable_Ω(κ)}

¬resourceInstantiable_Ω(κ) ⇒ ¬(⟦R[κ]⟧_T^Ω↓)
¬shadowable_Ω(κ) ⇒ ¬(⟦Shadow[κ]⟧_T^Ω↓)

instResource_Ω(Fd)             = iofd.FD                               (CT-FD)
instResource_Ω(Sock)           = sock.Socket under ifaceCap_Ω          (CT-SOCK)
instResource_Ω(Ring)           = *uring.Uring                          (CT-RING)
instResource_Ω(EventFd)        = iofd.EventFD                          (CT-EVENTFD)
instResource_Ω(TimerFd)        = iofd.TimerFD                          (CT-TIMERFD)
instResource_Ω(BufReg)         = []byte                                (CT-BUFREG)
instResource_Ω(IoVecReg)       = []iobuf.IoVec under iovecRegion_Ω     (CT-IOVECREG)
instResource_Ω(CQEBuf)         = []uring.CQEView                       (CT-CQE-BUF)
instResource_Ω(Token[Ring])    = uint64                                (CT-TOKEN)
instResource_Ω(SQE[Ring])      = uring.SQEContext                      (CT-SQE)
instShadow_Ω(Ring)             = uring.CQEView                         (CT-CQE)
instShadow_Ω(IoVecReg)         = iobuf.IoVec under backingLifetime_Ω   (CT-IOVEC-SHADOW)
⟦Req[τ_c]⟧_T                   = cove.Req[⟦τ_c⟧_T]                       (CT-REQ)
⟦ReqExpr[τ_c]⟧_T               = expr.Req[⟦τ_c⟧_T]                        (CT-REQ-EXPR)
⟦World[τ_c]⟧_T                 = ⟦τ_c⟧_T with world evidence in χ         (CT-WORLD)
⟦StepIndex⟧_T                = kont.StepIndex                         (CT-STEP-INDEX)
⟦Preorder[τ_c]⟧_T              = world.Preorder[⟦τ_c⟧_T]                  (CT-PREORDER)
⟦Transition[τ_c]⟧_T            = ⟦τ_c × τ_c⟧_T                            (CT-TRANSITION)
⟦Forcing[τ_c]⟧_T               = world.Forcing[⟦τ_c⟧_T]                   (CT-FORCING)
⟦ForcingExpr[τ_c]⟧_T           = world.Forcing[⟦τ_c⟧_T]                   (CT-FORCING-EXPR)
⟦Relation[τ_c,τ_a]⟧_T            = world.Relation[⟦τ_c⟧_T, ⟦τ_a⟧_T]       (CT-REL)
⟦IndexedView[τ_c,τ_a]⟧_T         = cove.View[world.Point[⟦τ_c⟧_T], ⟦τ_a⟧_T] (CT-IVIEW)
⟦Rule[τ_c]⟧_T                  = cove.Rule[⟦τ_c⟧_T]                      (CT-RULE)
⟦RuleExpr[τ_c]⟧_T              = cove.Rule[⟦τ_c⟧_T]                       (CT-RULE-EXPR)
⟦View[τ_c,τ_a]⟧_T                = cove.View[⟦τ_c⟧_T, ⟦τ_a⟧_T]               (CT-VIEW)
⟦Checked[τ_c,τ_a]⟧_T             = cove.Checked[⟦τ_c⟧_T, ⟦τ_a⟧_T]            (CT-CHECKED)
⟦CheckedExpr[τ_c,τ_a]⟧_T         = cove.Checked[⟦τ_c⟧_T, ⟦τ_a⟧_T]         (CT-CHECKED-EXPR)
⟦Guarded[τ_c,τ_a]⟧_T             = cove.Guarded[⟦τ_c⟧_T, ⟦τ_a⟧_T]            (CT-GUARDED)
⟦GuardedExpr[τ_c,τ_a]⟧_T         = cove.Guarded[⟦τ_c⟧_T, ⟦τ_a⟧_T]         (CT-GUARDED-EXPR)
⟦SuspensionView[τ_c,τ_a;Δ]⟧_T    = step.View[⟦τ_c⟧_T,⟦τ_a⟧_T]
                                with erased row proof Δ and checked
                                actionSessCap / suspSessCap erasure       (CT-SVIEW)
⟦IndexedSuspensionView[τ_c,τ_a;Δ]⟧_T
                              = world.Frontier[⟦τ_c⟧_T,⟦τ_a⟧_T]
                                with erased row proof Δ and checked
                                actionSessCap / suspSessCap erasure       (CT-ISVIEW)
⟦Resumed[τ_r]⟧_T               = kont.Resumed under resumeWitness_Ω[τ_r]  (CT-RESUMED)
⟦Reader⟧_T                   = iox.Reader                             (CT-READER)
⟦Writer⟧_T                   = iox.Writer                             (CT-WRITER)
⟦Seeker⟧_T                   = iox.Seeker                             (CT-SEEKER)
⟦Op⟧_T                       = iox.Op                                 (CT-OPDESC)
⟦PolicyAction⟧_T             = iox.PolicyAction                       (CT-POLICY-ACTION)
⟦Effect⟧_T                   = func(iox.Op)                           (CT-POLICY-EFFECT)
```

`iovecRegion_Ω` proves that the descriptor slice and every referenced backing region remain live for the syscall interval. `backingLifetime_Ω` proves the same observation obligation for one copyable descriptor; neither witness creates ownership.

The copy adapters are explicit Target_K evidence:

```text
⟦seekCap_Ω(src)⟧_C = CheckedInterfaceIR(⟦src⟧_C, iox.Seeker)
  : Unit + iox.Seeker                                      (CC-SEEK-CAP)

Ω_copy declares buf_Ω, read_Ω, write_Ω, seekCurrent_Ω,
copyRollbackSemantic_Ω, and fastPathCorresponds_Ω together with their
current-relative seek mode, host-result bounds, buffer-lifetime,
allocation/escape, payload-preservation, result-conversion, exact-sentinel
endpoint classification, wrapped-semantic rollback detection, conditional
fast-path correspondence, and latent-effect-row obligations
                                                            (CC-COPY-ADAPTERS)

⟦copyEngine_{P_io,Ω}(dst,src)⟧_C
  = ⟦copyEngine_{P_io}(dst,src,seekCap_Ω(src))⟧_C          (CC-COPY-ENGINE)
```

`CheckedInterfaceIR` emits a two-result host interface assertion recorded in `Ω`; a one-result assertion, panic path, or implicit Reader-to-Seeker coercion is rejected.

### VI.10  Systems Operation Compilation

```text
Ω_sys(opid) =
  (hostSymbol, goSignature, argumentConversion, resultConversion,
   opStepWitness, ownershipTransition, sessionTransition,
   errnoOutcomeMap, allocationEscapeFacts, proofObligations)

opid=family::name
Ω_sys(opid)↓
𝓗:HostManifest_K
WFHostManifest(𝓗)
𝓗(Ω_sys(opid).hostSymbol)=Ω_sys(opid).goSignature
─────────────────────────────────────────────────────────────── (CS-ADAPTER)
⟦perform opid(v)⟧_C = SystemCallIR(opid,⟦v⟧,Ω_sys(opid))
```

`Ω_sys` covers the declared `fd`, `io`, `sock`, `ring`, `buf`, `timer`, `event`, and `sync` families. It is the sole systems emission route. Every resource result must be justified by the operation's total `resourceFlow` and `opStep`; an interface value also requires `ifaceCap_Ω` so copying the host interface cannot copy its underlying authority.

For the current ring profile, manifest bindings use actual `uring` operations such as `SubmitExtended`, `Wait`, `AsyncCancel`, `Timeout`, `PollAdd`, and `PollRemove` through checked `uring.SQEContext`, CQE-buffer, token-lineage, and result-conversion adapters. Fictional direct methods such as `Submit`, `Complete`, or `Cancel` are not admissible host symbols. An arity mismatch, missing conversion, unproved ownership transition, or stale symbol blocks emission.

### VI.11  Contextual Compilation

Use `code.hybscloud.com/cove` and its `expr`, `step` and `world` subpackages. Write `C = ⟦τ_c⟧_T` and `A = ⟦τ_a⟧_T`. Each right-hand side uses operands bound once in source evaluation order. In particular, bind the context before calling a predicate, and bind a projection before its pullback operand. The notation `⟨…⟩` packs the source product according to CT-PROD.

```
⟦observe(c,v)⟧_C            = cove.Observe(⟦c⟧, ⟦v⟧)                (CCV-OBSERVE)
⟦extract v⟧_C               = ⟦v⟧.Extract()                          (CCV-EXTRACT)
⟦duplicate v⟧_C             = cove.Duplicate(⟦v⟧)                   (CCV-DUPLICATE)
⟦extend v f⟧_C              = cove.Extend(⟦v⟧, ⟦f⟧)                (CCV-EXTEND)
⟦need(c,r)⟧_C               = ⟦r⟧(⟦c⟧)                             (CCV-NEED)
⟦needExpr(c,χ)⟧_C           = ⟦χ⟧.Eval(⟦c⟧)                        (CCV-NEED-EXPR)
⟦reqTrue[τ_c]⟧_C            = expr.True[C]()                       (CCV-REQ-TRUE)
⟦reqFalse[τ_c]⟧_C           = expr.False[C]()                      (CCV-REQ-FALSE)
⟦reqAtom[τ_c](p)⟧_C         = expr.Atom[C](⟦p⟧)                    (CCV-REQ-ATOM)
⟦reqAll(χ₁,…,χₙ)⟧_C         = expr.All[C](⟦χ₁⟧,…,⟦χₙ⟧)             (CCV-REQ-ALL)
⟦reqAny(χ₁,…,χₙ)⟧_C         = expr.Any[C](⟦χ₁⟧,…,⟦χₙ⟧)             (CCV-REQ-ANY)
⟦reqNot χ⟧_C                = expr.Not(⟦χ⟧)                        (CCV-REQ-NOT)
⟦pullback(f,r)⟧_C           = cove.Pullback(⟦r⟧, ⟦f⟧)              (CCV-PULLBACK)
⟦exprPullback(f,χ)⟧_C       = expr.Pullback(⟦χ⟧, ⟦f⟧)              (CCV-PULLBACK-E)
⟦reportOK n⟧_C              = cove.Report{Checked: ⟦n⟧}            (CCV-REPORT-OK)
⟦reportErr(ℓ,n)⟧_C          = cove.Report{Failed: cove.RuleError(ℓ),
                                           Checked: ⟦n⟧}            (CCV-REPORT-ERR)
⟦require(ℓ,r)⟧_C            = cove.Require(ℓ, ⟦r⟧)                 (CCV-REQUIRE)
⟦requireExpr(ℓ,χ)⟧_C        = cove.Require(ℓ, ⟦χ⟧.Predicate())     (CCV-REQUIRE-EXPR)
⟦checkRule(c,rule)⟧_C       = cove.CheckRule(⟦c⟧, ⟦rule⟧)          (CCV-CHECK-RULE)
⟦checkRuleExpr(c,rule)⟧_C   = cove.CheckRule(⟦c⟧, ⟦rule⟧)          (CCV-CHECK-RULE-EXPR)
⟦guardReq(r,v)⟧_C           = cove.Guard(⟦r⟧, ⟦v⟧)                (CCV-GUARD-REQ)
⟦guardReqExpr(χ,v)⟧_C       = cove.Guard(⟦χ⟧.Predicate(), ⟦v⟧)     (CCV-GUARD-REQ-EXPR)
⟦guardRule(rule,v)⟧_C       = cove.GuardRule(⟦rule⟧, ⟦v⟧)         (CCV-GUARD-RULE)
⟦guardRuleExpr(rule,v)⟧_C   = cove.GuardRule(⟦rule⟧, ⟦v⟧)          (CCV-GUARD-RULE-EXPR)
⟦check(x,c)⟧_C              = ⟦x⟧.Check(⟦c⟧)                      (CCV-CHECK)
⟦intoView(x,c)⟧_C           = let x₀=⟦x⟧ in decodeCheckedView_Ω(
                                 x₀, x₀.IntoView(⟦c⟧))
  when x : Checked[τ_c,τ_a] or CheckedExpr[τ_c,τ_a]                 (CCV-INTO-VIEW-CHECKED)
⟦intoView(x,c)⟧_C           = let x₀=⟦x⟧ in decodeGuardedView_Ω(
                                 x₀, x₀.IntoView(⟦c⟧))
  when x : Guarded[τ_c,τ_a] or GuardedExpr[τ_c,τ_a]                 (CCV-INTO-VIEW-GUARDED)
⟦mapChecked(x,f)⟧_C         = cove.MapChecked(⟦x⟧, ⟦f⟧)           (CCV-MAP-CHECKED)
⟦mapCheckedExpr(x,f)⟧_C     = cove.MapChecked(⟦x⟧, ⟦f⟧)            (CCV-MAP-CHECKED-EXPR)
⟦mapGuarded(x,f)⟧_C         = cove.MapGuarded(⟦x⟧, ⟦f⟧)           (CCV-MAP-GUARDED)
⟦mapGuardedExpr(x,f)⟧_C     = cove.MapGuarded(⟦x⟧, ⟦f⟧)            (CCV-MAP-GUARDED-EXPR)
⟦reflectReq χ⟧_C            = ⟦χ⟧.Predicate()                      (CCV-REFLECT-REQ)
⟦quoteReq r⟧_C              = expr.Atom[C](⟦r⟧)
  when witness_Ω(⟦r⟧ ≠ nil_host)                                  (CCV-QUOTE-REQ)
⟦force(leq,r)⟧_C            = world.Force(⟦leq⟧, ⟦r⟧)              (CCV-FORCE)
⟦forceExpr(leq,χ)⟧_C        = world.Force(⟦leq⟧, ⟦χ⟧.Predicate())  (CCV-FORCE-EXPR)
⟦transition(c,c')⟧_C        = ⟨⟦c⟧, ⟦c'⟧⟩                          (CCV-TRANSITION)
⟦checkTransition(leq,t)⟧_C  = ⟦leq⟧(⟦t⟧.Fst, ⟦t⟧.Snd)              (CCV-CHECK-TRANSITION)
⟦checkInvariantTransition(leq,r,t)⟧_C                         (CCV-CHECK-INVARIANT-TRANSITION)
                             = world.Force(⟦leq⟧, ⟦r⟧).HoldsAcross(⟦t⟧.Fst, ⟦t⟧.Snd)
⟦relate(leq,p)⟧_C           = world.Relate(⟦leq⟧, indexed_Ω(⟦p⟧))        (CCV-RELATE)
⟦later rel⟧_C               = world.Later(⟦rel⟧)                         (CCV-LATER)
⟦observeIndexed(c,n,v)⟧_C   = cove.Observe(world.Point[C]{World: ⟦c⟧, Index: ⟦n⟧}, ⟦v⟧)
                                                                         (CCV-OBSERVE-INDEXED)
⟦stepObserve(c,ξ)⟧_C        = decodePair_Ω(step.StartExpr(⟦c⟧, ⟦ξ⟧_E))
                                                                         (CCV-OBS-SUSP)
⟦stepObserveIndexed(c,n,ξ)⟧_C
  = let (a,h) = kont.StepExpr(⟦ξ⟧_E) in
    decodeIndexed_Ω(a, world.Observe(order_Ω, world.Point[C]{World: ⟦c⟧, Index: ⟦n⟧}, h))
    when witness_Ω(order_Ω is fixed for this trace before stepping)↓     (CCV-OBS-SUSP-I)
⟦resumeTo(leq,s,x,c')⟧_C
  = decodeIndexed_Ω(⟦s⟧.ResumeTo(resumePayload_R(⟦x⟧), ⟦c'⟧))
    when witness_Ω(leq realizes the order bound to s)↓                   (CCV-RESUME-TO)
⟦checkCompletedRelation(s,v,rel)⟧_C
  = ⟦rel⟧.CheckCompleted(⟦s⟧, ⟦v⟧)                                       (CCV-CHECK-COMPLETED-REL)
```

The relation adapter takes a bound predicate and returns a predicate on indexed views.

```text
indexed_Ω(p) = func(v cove.View[world.Point[C], A]) bool {
    return p(⟨v.Ctx.World, v.Ctx.Index, v.Value⟩)
}
```

Before stepping, the Go profile supplies a stable, non-nil `order_Ω : world.Preorder[C]` with evidence of reflexivity and transitivity. The witness ties that binding to every `leq` used to resume this trace, including its successors. Check the binding by provenance. Go function values cannot establish equality of preorders. This profile cannot directly translate a trace that chooses its order from a later reply or changes it between resumptions. An associated Kripke proof also needs evidence that the relation uses the same order.

Keep the result with the constructed frontier. An immediate return can complete at zero credit. A pending frontier at zero credit cannot dispatch. For a resumption, establish positive credit, the successor edge and the reply witness before consuming the claim. The successor spends exactly one credit even on completion. `CheckCompleted` borrows the frontier and tests the supplied value at its point only on completion. A pending frontier returns false. A zero Go frontier is invalid.

The target adapters discriminate the checked and guarded results.

```text
decodeCheckedView_Ω(x,v,true)   = inr v
decodeCheckedView_Ω(x,z,false)  = inl x
decodeGuardedView_Ω(x,v,report) = (report,inr v) when report.OK()
decodeGuardedView_Ω(x,z,report) = (report,inl x) otherwise
witness_Ω(decodeCheckedView_Ω preserves P-COEFFECT-FOCUS)↓
witness_Ω(decodeGuardedView_Ω preserves P-COEFFECT-FOCUS)↓
```

The rejected branches ignore `z`; a host zero placeholder is never interpreted as a source `View[τ_c,τ_a]`. The compiler evaluates `x` once. The success branch makes `x₀` dead and transfers its focus to the returned view; the failure branch returns `x₀`. Target admission requires the same exact branch authority flow as the source sum, so neither branch may retain both values or discard both.

Labels `ℓ` compile to nonempty host string constants. The source derivation selects the `cove.Checked` or `cove.Guarded` receiver and records whether its policy came from an expression. Projection to a predicate erases the tree. Keep the original expression for any subsequent structural inspection.

`quoteReq` emits one `expr.Atom`, including after reflection. Only the explicit `NilReqAsTrue_Ω` adapter may normalize an omitted predicate with `cove.OrDefault(r, cove.True[C]())` before quotation. Reject missing required predicates and unset trees. `preorderHolds`, `forcingHolds`, `forcingMonotoneAt` and `holds` remain `Meta_K` observations.

`resumePayload_R` consumes `Resumed[R]`, checks the `resumeWitness_Ω[R]` selected by the suspension result type, and only then erases the payload to `kont.Resumed`. An unchecked host assertion is not a valid source compilation.

---
