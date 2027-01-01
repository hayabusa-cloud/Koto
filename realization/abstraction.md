# Koto Reasoning and Abstraction

## What a round trip must recover

Abstraction reconstructs a Koto term and its typing derivation from a recognized target artifact. The rules cover types and constraints, expressions and statements, handlers and their effects, requirements, source and staged policies, session-indexed IR and systems operations. The [proactor rules](proactor.md) treat submission and completion memory.

For each host manifest `𝓗` and profile `Ω`, the two directions have distinct obligations. Emitting an admitted pair `⟨D,e⟩ ∈ compilerDomain(Ω,𝓗)` and abstracting the result must recover a term equivalent to `e`. Conversely, every `g ∈ recognizedGo(Ω,𝓗)` must yield a derivation `D_g` for its inverse image in that same compiler domain. Re-emitting that pair must produce Go equivalent to `g`. Section X.3 defines both comparisons.

## X  REASONING PROTOCOL

### X.1  Design Direction  (Koto → Target)

1. State the source judgment and its session transition `Σ₀⇒Σ₁`.
2. Typecheck the term, including its effects, resource usage and peer duality.
3. Apply the reduction rules. To claim a normal form, establish that reduction reaches it.
4. Compile the result using the rules for the selected target.
5. Verify `reify(reflect(ξ)) ↦* nf_E(ξ)`. For a canonical expression, `nf_E(ξ) = ξ`.

### X.2  Review Direction  (Target → Koto)

1. Use the inverse target mapping to recover a source term and its judgment, including the session transition.
2. Simplify the term under the applicable laws.
3. Check typing, the claimed laws and the scope of any completeness result.
4. Map the verified term back to the selected target. Retain the model if it can be reused.

### X.3  Roundtrip

```text
compilerDomain(Ω,𝓗) = {
  ⟨D,e⟩ | D : J_K[e]
          ∧ targetable_Ω(D)
          ∧ ∃g:Target_K.
              checkedEmission_Ω(⟦e⟧_C^D,𝓗,g) }

inverseImages_{Ω,𝓗}(g) =
  {⟨D,e⟩ |
    InverseSchemaWitness(Ω,𝓗,g,D,e)≠∅}

InverseSchemaWitness(Ω,𝓗,g,D,e) =
  {⟨δ,D_g,C_δ,P_δ,I_δ⟩ |
    D_g∈typingDerivations_Ω(𝓗,g)
    ∧ δ∈XIInverseDerivation_{Ω,𝓗}(g,D,e)
    ∧ C_δ : conversionComplete_Ω(δ)
    ∧ P_δ : provenanceComplete_Ω(δ)
    ∧ I_δ : resultObservationInjective_Ω(δ)
    ∧ requiredHostUses(⟦e⟧_C^D,Ω)
        =resolvedHostUses(D_g)}
```

`δ∈XIInverseDerivation_{Ω,𝓗}(g,D,e)` iff `δ` is a finite derivation tree rooted at the judgment that `g` abstracts to `D:J_K[e]`, every leaf or internal node is an instance of exactly one displayed `AT-*`, `AK-*`, `AE-*`, `AS-*`, `AP-*`, `AO-*`, `IP-*`, or `AH-*` rule in §XI.1–§XI.10, and every premise of that rule is a child or a discharged side condition of `δ`. This is the least such proof relation; no prose pattern supplies a constructor.

```text
conversionComplete_Ω(δ) iff
  dom(conversionAt_Ω(δ,·))=nonExactNodes(δ)

provenanceComplete_Ω(δ) iff
  dom(provenanceAt_Ω(δ,·))=nonExactNodes(δ)

resultObservationInjective_Ω(δ) iff
  dom(resultObservationAt_Ω(δ,·))=resultNodes(δ)
  ∧ ∀n∈resultNodes(δ). injective(resultObservationAt_Ω(δ,n))

recognizedGo(Ω,𝓗) = {
  g | WFHostManifest(𝓗)
      ∧ typingDerivations_Ω(𝓗,g)≠∅
      ∧ targetUseCoherent(Ω,𝓗,g)
      ∧ ∀⟨q,s⟩∈emittedHostUses(g,Ω,𝓗).
          q∈dom(𝓗) ∧ 𝓗(q)=s
      ∧ ∃!⟨D,e⟩∈inverseImages_{Ω,𝓗}(g). true }

⟦emit_Ω(⟦e⟧_C^D)⟧⁻¹ ≅ e
  when ⟨D,e⟩∈compilerDomain(Ω,𝓗)
emit_Ω(⟦⟦g⟧⁻¹⟧_C^{D_g}) ≅_Go g
  when g∈recognizedGo(Ω,𝓗)
    ∧ ⟨D_g,⟦g⟧⁻¹⟩∈compilerDomain(Ω,𝓗)
```

`≅_Go` is contextual equivalence over values, effects, ownership, and endpoint observations, not syntax identity. Outside the declared image, lifting is sound or undefined; a noninjective classification requires an explicit roundtrip schema. Compilation is indexed by the exact declarative derivation because session actions, certified frames, and handler selection retain proof-relevant data until their checked target boundary; a bare source term is not a complete compiler input.

---

## XI  ABSTRACTION  ⟦·⟧⁻¹  (Target → Koto; Go Realization Instance)

This is the §VI inverse for the canonical Go/runtime instance selected by the [target mapping](../rules/target/mapping.md). Reason in Koto and persist only reusable lifted terms.

```text
∀𝓗:HostManifest_K.
  ⟦·⟧⁻¹ : recognizedGo(Ω,𝓗) ⇀
    (Γ | Θ ⊢ e @ r : T | Δ ▷ Θ' ; Σ₀⇒Σ₁)
```

### XI.1  Type Abstraction  ⟦·⟧⁻¹_T

For the contextual types below, an origin records the checked source constructor before erasure. This evidence also distinguishes a requirement from a function of the same Go type, including a Boolean command over a view. If two origins fit and the artifact supplies no discriminator, abstraction is undefined.

```
⟦struct{}⟧⁻¹_T                  = Unit                    (AT-UNIT)
⟦bool⟧⁻¹_T                     = Bool                     (AT-BOOL)
⟦int⟧⁻¹_T                      = Int                      (AT-INT)
⟦[]byte⟧⁻¹_T                   = Bytes                    (AT-BYTES)
⟦owned/syscall []byte⟧⁻¹_T     = R[BufReg]                (AT-BUFREG)
⟦iofd.FD⟧⁻¹_T                  = R[Fd]                    (AT-FD)
⟦iofd.EventFD⟧⁻¹_T             = R[EventFd]               (AT-EVENTFD)
⟦iofd.TimerFD⟧⁻¹_T             = R[TimerFd]               (AT-TIMERFD)
⟦sock.Addr⟧⁻¹_T                = Addr                     (AT-ADDR)
⟦sock.Socket with ifaceCap_Ω⟧⁻¹_T = R[Sock]               (AT-SOCK)
⟦*uring.Uring⟧⁻¹_T             = R[Ring]                  (AT-RING)
⟦error payload⟧⁻¹_T            = HostError                (AT-HOST-ERROR)
⟦error result slot⟧⁻¹_T        = Outcome[HostError] via the explicit bridge
                                                           (AT-OUTCOME)
⟦iox.Reader⟧⁻¹_T               = Reader                   (AT-READER)
⟦iox.Writer⟧⁻¹_T               = Writer                   (AT-WRITER)
⟦iox.Seeker⟧⁻¹_T               = Seeker                   (AT-SEEKER)
⟦time.Duration⟧⁻¹_T            = Duration                 (AT-DUR)
⟦uint64⟧⁻¹_T  (token context)  = R[Token[Ring]]           (AT-TOKEN)
⟦uring.SQEContext⟧⁻¹_T        = R[SQE[Ring]]             (AT-SQE)
⟦uring.CQEView⟧⁻¹_T           = Shadow[Ring]             (AT-CQE)
⟦owned []uring.CQEView⟧⁻¹_T   = R[CQEBuf]                (AT-CQE-BUF)
⟦iobuf.IoVec with backing-lifetime evidence⟧⁻¹_T
                                  = Shadow[IoVecReg]         (AT-IOVEC)
⟦owned/syscall []iobuf.IoVec with backing-region provenance⟧⁻¹_T
                                  = R[IoVecReg]              (AT-IOVEC-REG)
⟦func(A) B⟧⁻¹_T               = ⟦A⟧⁻¹_T → ⟦B⟧⁻¹_T      if B is a value
⟦func(A) T with body row Δ⟧⁻¹_T = ⟦A⟧⁻¹_T ⇒[Δ] ⟦T⟧⁻¹_T
⟦proven one-shot func(A) T with row Δ⟧⁻¹_T
                                  = ⟦A⟧⁻¹_T ⊸[Δ] ⟦T⟧⁻¹_T
⟦struct{Fst A; Snd B}⟧⁻¹_T    = ⟦A⟧⁻¹_T × ⟦B⟧⁻¹_T      (AT-PROD)
⟦(A, B)⟧⁻¹_T  (multi-return)  = ⟦A⟧⁻¹_T × ⟦B⟧⁻¹_T      (AT-MULTI)
⟦kont.Either[A,B]⟧⁻¹_T        = ⟦A⟧⁻¹_T + ⟦B⟧⁻¹_T       (AT-SUM)
⟦kont.Eff[A]⟧⁻¹_T             = Eff[⟦A⟧⁻¹_T]             (AT-EFF)
⟦kont.Cont[R,A]⟧⁻¹_T          = Cont[⟦R⟧⁻¹_T, ⟦A⟧⁻¹_T]  (AT-CONT)
⟦kont.Expr[A]⟧⁻¹_T            = Expr[⟦A⟧⁻¹_T]            (AT-EXPR)
⟦cove.Report⟧⁻¹_T             = Report                   (AT-REPORT)
⟦cove.Req[C]⟧⁻¹_T             = Req[⟦C⟧⁻¹_T]             (AT-REQ)
⟦expr.Req[C]⟧⁻¹_T                 = ReqExpr[⟦C⟧⁻¹_T]         (AT-REQ-EXPR)
⟦kont.StepIndex⟧⁻¹_T          = StepIndex                 (AT-STEP-INDEX)
⟦C with world evidence in χ⟧⁻¹_T  = World[⟦C⟧⁻¹_T]           (AT-WORLD)
⟦world.Preorder[C]⟧⁻¹_T           = Preorder[⟦C⟧⁻¹_T]        (AT-PREORDER)
⟦struct{Fst C; Snd C} with Transition origin⟧⁻¹_T
                                  = Transition[⟦C⟧⁻¹_T]      (AT-TRANSITION)
⟦world.Forcing[C] with Forcing origin⟧⁻¹_T
                                = Forcing[⟦C⟧⁻¹_T]         (AT-FORCING)
⟦world.Forcing[C] with ForcingExpr origin⟧⁻¹_T
                                = ForcingExpr[⟦C⟧⁻¹_T]     (AT-FORCING-EXPR)
⟦world.Relation[C,A]⟧⁻¹_T         = Relation[⟦C⟧⁻¹_T, ⟦A⟧⁻¹_T] (AT-REL)
⟦cove.View[world.Point[C],A] with IndexedView origin⟧⁻¹_T
                                  = IndexedView[⟦C⟧⁻¹_T, ⟦A⟧⁻¹_T]
                                                           (AT-IVIEW)
⟦cove.Rule[C] with Rule origin⟧⁻¹_T
                                = Rule[⟦C⟧⁻¹_T]            (AT-RULE)
⟦cove.Rule[C] with RuleExpr origin⟧⁻¹_T
                                = RuleExpr[⟦C⟧⁻¹_T]        (AT-RULE-EXPR)
⟦cove.View[C,A]⟧⁻¹_T          = View[⟦C⟧⁻¹_T, ⟦A⟧⁻¹_T]  (AT-VIEW)
⟦cove.Checked[C,A] with Checked origin⟧⁻¹_T
                                = Checked[⟦C⟧⁻¹_T, ⟦A⟧⁻¹_T]
                                                           (AT-CHECKED)
⟦cove.Checked[C,A] with CheckedExpr origin⟧⁻¹_T
                                = CheckedExpr[⟦C⟧⁻¹_T, ⟦A⟧⁻¹_T]
                                                           (AT-CHECKED-EXPR)
⟦cove.Guarded[C,A] with Guarded origin⟧⁻¹_T
                                = Guarded[⟦C⟧⁻¹_T, ⟦A⟧⁻¹_T]
                                                           (AT-GUARDED)
⟦cove.Guarded[C,A] with GuardedExpr origin⟧⁻¹_T
                                = GuardedExpr[⟦C⟧⁻¹_T, ⟦A⟧⁻¹_T]
                                                           (AT-GUARDED-EXPR)
⟦step.View[C,A] with provenance row Δ⟧⁻¹_T
                                  = SuspensionView[⟦C⟧⁻¹_T,⟦A⟧⁻¹_T;Δ]
                                                           (AT-SVIEW)
⟦world.Frontier[C,A] with provenance row Δ⟧⁻¹_T
                                  = IndexedSuspensionView[⟦C⟧⁻¹_T,⟦A⟧⁻¹_T;Δ]
                                                           (AT-ISVIEW)
⟦KOutcome[E]⟧⁻¹_T             = Outcome[⟦E⟧⁻¹_T]         (AT-OUTCOME-IR)
⟦KPolicyFrontier[A,E]⟧⁻¹_T    = PolicyFrontier[⟦A⟧⁻¹_T,⟦E⟧⁻¹_T]
                                                           (AT-POLICY-FRONTIER-IR)
⟦KFrontier[C,A] with provenance row Δ⟧⁻¹_T
                                  = Frontier[⟦C⟧⁻¹_T,⟦A⟧⁻¹_T;Δ]
                                                           (AT-FRONTIER-IR)
⟦KIndexedFrontier[C,A] with provenance row Δ⟧⁻¹_T
                                  = IndexedFrontier[⟦C⟧⁻¹_T,⟦A⟧⁻¹_T;Δ]
                                                           (AT-IFRONTIER-IR)
⟦kont.Resumed under witness R⟧⁻¹_T = Resumed[R]            (AT-RESUMED)
⟦[T F[T]] τ⟧⁻¹_T              = ∀α <: F[α]. ⟦τ⟧⁻¹_T     (AT-FORALL-F)
```

### XI.2  Constraint Abstraction  ⟦·⟧⁻¹_K

```
⟦[O kont.Op[O,A]]⟧⁻¹_K = OpF[⟦O⟧⁻¹_T,⟦A⟧⁻¹_T] (AK-OP)
⟦[H kont.Handler[H,R]]⟧⁻¹_K = HandlerF[⟦H⟧⁻¹_T,⟦R⟧⁻¹_T] (AK-HANDLER)
⟦[D takt.Dispatcher[D]]⟧⁻¹_K = DispatcherF[⟦D⟧⁻¹_T] (AK-DISP)
⟦[B takt.Backend[B]]⟧⁻¹_K = BackendF[⟦B⟧⁻¹_T] (AK-BACK)
⟦any with Ambient evidence⟧⁻¹_K   = Ambient (AK-AMBIENT)
⟦any with Focus evidence⟧⁻¹_K     = Focus   (AK-FOCUS)
⟦Empty_Ω⟧⁻¹_T = ⊥ iff emptyWitness_Ω (AT-BOTTOM)
```

### XI.3  Term Abstraction  ⟦·⟧⁻¹_E  (Direct)

```
⟦kont.Pure(v)⟧⁻¹               = pure ⟦v⟧⁻¹              (AE-PURE)
⟦kont.Return[R](v)⟧⁻¹          = pure ⟦v⟧⁻¹              (AE-RETURN)
⟦kont.Bind(m, f)⟧⁻¹            = bind ⟦m⟧⁻¹ ⟦f⟧⁻¹       (AE-BIND)
⟦kont.Map(m, f)⟧⁻¹             = map ⟦m⟧⁻¹ ⟦f⟧⁻¹        (AE-MAP)
⟦kont.Then(m, n)⟧⁻¹            = then ⟦m⟧⁻¹ ⟦n⟧⁻¹       (AE-THEN)
⟦kont.Perform(op)⟧⁻¹           = perform o(v)
  when ⟦op⟧⁻¹=o(v) ∧ o∉SessionOps                     (AE-PERFORM)
⟦kont.Handle(m,h)⟧⁻¹ = handle ⟦m⟧⁻¹ with ⟦h⟧⁻¹
  if directKontHandler_Ω(D_m,⟦h⟧⁻¹)                         (AE-HANDLE)
⟦kont.Reify(m)⟧⁻¹              = reify ⟦m⟧⁻¹              (AE-REIFY)
⟦kont.Reflect(ξ)⟧⁻¹            = reflect ⟦ξ⟧⁻¹            (AE-REFLECT)
⟦emit_Ω(IoxReturnPolicyIR_{τ_e}(M))⟧⁻¹
  = ReturnPolicy_{τ_e}(⟦M⟧⁻¹) when M:GIR[Eff[τ]]          (AE-POLICY-RETURN)
⟦emit_Ω(IoxYieldPolicyIR_{τ_e}(Y,M))⟧⁻¹
  = YieldPolicy_{τ_e}(⟦Y⟧⁻¹,⟦M⟧⁻¹) when M:GIR[Eff[τ]]    (AE-POLICY-YIELD)
⟦emit_Ω(IoxBackoffPolicyIR_{τ_e}(B,M))⟧⁻¹
  = BackoffPolicy_{τ_e}(⟦B⟧⁻¹,⟦M⟧⁻¹) when M:GIR[Eff[τ]] (AE-POLICY-BACKOFF)
⟦emit_Ω(IoxReturnPolicyIR_{τ_e}(X))⟧⁻¹
  = ExprReturnPolicy_{τ_e}(⟦X⟧⁻¹) when X:GIR[Expr[τ]]  (AE-EXPR-POLICY-RETURN)
⟦emit_Ω(IoxYieldPolicyIR_{τ_e}(Y,X))⟧⁻¹
  = ExprYieldPolicy_{τ_e}(⟦Y⟧⁻¹,⟦X⟧⁻¹)
      when X:GIR[Expr[τ]]                              (AE-EXPR-POLICY-YIELD)
⟦emit_Ω(IoxBackoffPolicyIR_{τ_e}(B,X))⟧⁻¹
  = ExprBackoffPolicy_{τ_e}(⟦B⟧⁻¹,⟦X⟧⁻¹)
      when X:GIR[Expr[τ]]                            (AE-EXPR-POLICY-BACKOFF)
⟦KOutcome.OK⟧⁻¹                = ok                         (AE-OUTCOME-OK)
⟦KOutcome.WouldBlock⟧⁻¹        = wouldBlock                 (AE-OUTCOME-WB)
⟦KOutcome.More⟧⁻¹              = errMore                    (AE-OUTCOME-MORE)
⟦KOutcome.Failure(e)⟧⁻¹        = fail ⟦e⟧⁻¹                (AE-OUTCOME-FAIL)
⟦decodePair_Ω(step.StartExpr(c,ξ))⟧⁻¹
                                  = stepObserve(⟦c⟧⁻¹,⟦ξ⟧⁻¹)
                                                           (AE-COVE-STEP-OBSERVE)
⟦let (a,h) = kont.StepExpr(ξ) in
  decodeIndexed_Ω(a, world.Observe(order_Ω, world.Point[C]{World: c, Index: n}, h))⟧⁻¹
                                  = stepObserveIndexed(⟦c⟧⁻¹,⟦n⟧⁻¹,⟦ξ⟧⁻¹)
                                                           (AE-COVE-STEP-OBSERVE-I)
⟦cove.Observe(c, v)⟧⁻¹         = observe(⟦c⟧⁻¹, ⟦v⟧⁻¹)    (AE-COVE-OBSERVE)
⟦v.Extract()⟧⁻¹                = extract ⟦v⟧⁻¹            (AE-COVE-EXTRACT)
⟦cove.Duplicate(v)⟧⁻¹          = duplicate ⟦v⟧⁻¹          (AE-COVE-DUPLICATE)
⟦cove.Extend(v, f)⟧⁻¹          = extend ⟦v⟧⁻¹ ⟦f⟧⁻¹      (AE-COVE-EXTEND)
⟦r(c)⟧⁻¹                       = need(⟦c⟧⁻¹, ⟦r⟧⁻¹)        (AE-COVE-NEED)
⟦χ.Eval(c)⟧⁻¹                  = needExpr(⟦c⟧⁻¹, ⟦χ⟧⁻¹)    (AE-COVE-NEED-EXPR)
⟦expr.True[C]()⟧⁻¹             = reqTrue[⟦C⟧⁻¹_T]          (AE-COVE-REQ-TRUE)
⟦expr.False[C]()⟧⁻¹            = reqFalse[⟦C⟧⁻¹_T]         (AE-COVE-REQ-FALSE)
⟦expr.Atom[C](p)⟧⁻¹            = reqAtom[⟦C⟧⁻¹_T](⟦p⟧⁻¹)
  when total(⟦p⟧⁻¹)                                       (AE-COVE-REQ-ATOM)
⟦expr.All[C](χ₁,…,χₙ)⟧⁻¹       = reqAll(⟦χ₁⟧⁻¹,…,⟦χₙ⟧⁻¹)   (AE-COVE-REQ-ALL)
⟦expr.Any[C](χ₁,…,χₙ)⟧⁻¹       = reqAny(⟦χ₁⟧⁻¹,…,⟦χₙ⟧⁻¹)   (AE-COVE-REQ-ANY)
⟦expr.Not(χ)⟧⁻¹                = reqNot ⟦χ⟧⁻¹              (AE-COVE-REQ-NOT)
⟦cove.Pullback(r, f)⟧⁻¹        = pullback(⟦f⟧⁻¹, ⟦r⟧⁻¹)
  when total(⟦f⟧⁻¹)                                       (AE-COVE-PULLBACK)
⟦expr.Pullback(χ, f)⟧⁻¹        = exprPullback(⟦f⟧⁻¹, ⟦χ⟧⁻¹)
  when total(⟦f⟧⁻¹)                                       (AE-COVE-PULLBACK-E)
⟦cove.Report{Checked:n}⟧⁻¹     = reportOK ⟦n⟧⁻¹            (AE-COVE-REPORT-OK)
⟦cove.Report{Failed:cove.RuleError(ℓ), Checked:n}⟧⁻¹
  = reportErr(ℓ, ⟦n⟧⁻¹) when ℓ∈RuleLabel_K            (AE-COVE-REPORT-ERR)
⟦report.OK()⟧⁻¹                 = reportPass(⟦report⟧⁻¹)     (AE-COVE-REPORT-PASS)
⟦cove.Require(ℓ, r)⟧⁻¹         = require(ℓ, ⟦r⟧⁻¹) when ℓ∈RuleLabel_K
                                                           (AE-COVE-REQUIRE)
⟦cove.Require(ℓ, χ.Predicate())⟧⁻¹ = requireExpr(ℓ, ⟦χ⟧⁻¹) when ℓ∈RuleLabel_K
                                                           (AE-COVE-REQUIRE-EXPR)
⟦cove.CheckRule(c, rule)⟧⁻¹    = checkRule(⟦c⟧⁻¹, ⟦rule⟧⁻¹)
                                                           (AE-COVE-CHECK-RULE)
⟦cove.CheckRule(c, rule)⟧⁻¹    = checkRuleExpr(⟦c⟧⁻¹, ⟦rule⟧⁻¹)
                                                           (AE-COVE-CHECK-RULE-E)
⟦cove.Guard(r, v)⟧⁻¹           = guardReq(⟦r⟧⁻¹, ⟦v⟧⁻¹)    (AE-COVE-GUARD-REQ)
⟦cove.Guard(χ.Predicate(), v)⟧⁻¹ = guardReqExpr(⟦χ⟧⁻¹, ⟦v⟧⁻¹)
                                                           (AE-COVE-GUARD-REQ-E)
⟦cove.GuardRule(rule, v)⟧⁻¹    = guardRule(⟦rule⟧⁻¹, ⟦v⟧⁻¹)
                                                           (AE-COVE-GUARD-RULE)
⟦cove.GuardRule(rule, v)⟧⁻¹    = guardRuleExpr(⟦rule⟧⁻¹, ⟦v⟧⁻¹)
                                                           (AE-COVE-GUARD-RULE-E)
⟦x.Check(c)⟧⁻¹                 = check(⟦x⟧⁻¹, ⟦c⟧⁻¹)       (AE-COVE-CHECK)
d∈{decodeCheckedView_Ω,decodeGuardedView_Ω}
  ⇒ ⟦d(x,x.IntoView(c))⟧⁻¹ = intoView(⟦x⟧⁻¹,⟦c⟧⁻¹) (AE-COVE-INTO-VIEW)
⟦cove.MapChecked(x, f)⟧⁻¹      = mapChecked(⟦x⟧⁻¹, ⟦f⟧⁻¹)  (AE-COVE-MAP-CHECKED)
⟦cove.MapChecked(x, f)⟧⁻¹      = mapCheckedExpr(⟦x⟧⁻¹, ⟦f⟧⁻¹)
                                                           (AE-COVE-MAP-CHECKED-E)
⟦cove.MapGuarded(x, f)⟧⁻¹      = mapGuarded(⟦x⟧⁻¹, ⟦f⟧⁻¹)  (AE-COVE-MAP-GUARDED)
⟦cove.MapGuarded(x, f)⟧⁻¹      = mapGuardedExpr(⟦x⟧⁻¹, ⟦f⟧⁻¹)
                                                           (AE-COVE-MAP-GUARDED-E)
⟦χ.Predicate()⟧⁻¹              = reflectReq ⟦χ⟧⁻¹          (AE-COVE-REFLECT-REQ)
⟦expr.Atom[C](r)⟧⁻¹            = quoteReq ⟦r⟧⁻¹
  when r is non-nil and total                              (AE-COVE-QUOTE-REQ)
⟦world.Force(leq,r)⟧⁻¹         = force(⟦leq⟧⁻¹, ⟦r⟧⁻¹)
  when χ⊢monotone(⟦leq⟧⁻¹,⟦r⟧⁻¹)                         (AE-COVE-FORCE)
⟦world.Force(leq,χ.Predicate())⟧⁻¹ = forceExpr(⟦leq⟧⁻¹, ⟦χ⟧⁻¹)
  when χ⊢monotone(⟦leq⟧⁻¹,⟦χ⟧⁻¹)                         (AE-COVE-FORCE-EXPR)
⟦⟨b,a⟩ with Transition origin⟧⁻¹
                                  = transition(⟦b⟧⁻¹, ⟦a⟧⁻¹)
                                                           (AE-COVE-TRANSITION)
⟦world.Relate(leq,indexed_Ω(p))⟧⁻¹ = relate(⟦leq⟧⁻¹, ⟦p⟧⁻¹)
  when total(⟦p⟧⁻¹) ∧ χ⊢kripkeStepLaw(⟦leq⟧⁻¹,⟦p⟧⁻¹)
                                                           (AE-COVE-RELATE)
⟦world.Later(rel)⟧⁻¹           = later ⟦rel⟧⁻¹             (AE-COVE-LATER)
⟦cove.Observe(world.Point[C]{World: c, Index: n},v)⟧⁻¹ = observeIndexed(⟦c⟧⁻¹, ⟦n⟧⁻¹, ⟦v⟧⁻¹)
                                                           (AE-COVE-OBSERVE-INDEXED)
⟦decodeIndexed_Ω(s.ResumeTo(resumePayload_R(x),c'))⟧⁻¹
  = resumeTo(⟦leq⟧⁻¹, ⟦s⟧⁻¹, ⟦x⟧⁻¹, ⟦c'⟧⁻¹)
    when witness_Ω(leq realizes the order bound to s)↓
                                                           (AE-COVE-RESUME-TO)
⟦leq(t.Fst,t.Snd)⟧⁻¹
                                  = checkTransition(⟦leq⟧⁻¹, ⟦t⟧⁻¹)
                                                           (AE-COVE-CHECK-TRANSITION)
⟦world.Force(leq,r).HoldsAcross(t.Fst,t.Snd)⟧⁻¹
                                  = checkInvariantTransition(⟦leq⟧⁻¹, ⟦r⟧⁻¹, ⟦t⟧⁻¹)
                                                           (AE-COVE-CHECK-INVARIANT-TRANSITION)
⟦leq(c,c')⟧⁻¹
  = preorderHolds(⟦leq⟧⁻¹,⟦c⟧⁻¹,⟦c'⟧⁻¹)       (AE-COVE-PREORDER-HOLDS)
⟦rel.CheckCompleted(s,v)⟧⁻¹
                                  = checkCompletedRelation(⟦s⟧⁻¹, ⟦v⟧⁻¹, ⟦rel⟧⁻¹)
                                                           (AE-COVE-CHECK-COMPLETED-REL)
⟦kont.Shift(f)⟧⁻¹              = shift ⟦f⟧⁻¹              (AE-SHIFT)
⟦kont.Reset(m)⟧⁻¹              = reset ⟦m⟧⁻¹              (AE-RESET)
⟦decodeStep_Ω(kont.StepExpr(m))⟧⁻¹
                                  = stepObserve((),⟦m⟧⁻¹)   (AE-STEP)
```

The contextual clauses invert [VI.11](compilation.md#vi11--contextual-compilation) with checked typing and origin evidence. Use the recorded operands in source order. The origin distinguishes predicate application from other calls, a transition from a product, an indexed view from an ordinary view, and the expression forms from their predicate projections. In particular, `expr.Atom` may implement `reqAtom` or `quoteReq`. A bare closure or an ambiguous representation has no inverse.

The receiver selects the checked or guarded decoder. The decoder drops the unavailable zero placeholder and transfers the focus on exactly one branch. For indexed observation, require a constructed frontier and the checked trace binding. Recover `leq` from that binding at resumption and recover `x` through its reply witness. A raw pair, a changed order or an untyped reply does not justify the inverse.

Host observations of `Report`, `Preorder`, `Forcing`, `ForcingExpr` or `Relation` alone lift only to `Meta_K` helpers. The explicit source checks above require their corresponding typed derivations.

`decodeStep_Ω` is a checked done/suspended discriminator and Unit-context wrapper; the raw host pair is not a source `Frontier`.

### XI.4  Session Abstraction

```
⟦SessionPerformIR_D(op,sessionArgIR_Ω(op,p),ψ)⟧⁻¹_{E,D,Ω}
  = perform^ψ op(p) when action(D)=(op,p) ∧ transformer(D)=ψ
                                                        (AS-SESSION-PERFORM-IR)
⟦SessionExprEffectIR_D(op,sessionArgIR_Ω(op,p),ψ)⟧⁻¹_{E,D,Ω}
  = ExprEffect^ψ(op,p) when action(D)=(op,p) ∧ transformer(D)=ψ
                                                           (AS-SESSION-EXPR-IR)
⟦SessionBindFrameIR_D(⟦f_s⟧_F,ψ)⟧⁻¹_{F,D}
  = BindFrame^ψ(f_s) when D derives BindFrame^ψ(f_s)
    ∧ transformer(D)=ψ                                  (AS-SESSION-FRAME-IR)

I_D∈{SessionPerformIR_D(op,v,ψ),SessionExprEffectIR_D(op,v,ψ)}
checkedSessionErase_{Ω,𝓗}(I_D,ψ)
───────────────────────────────────────────────────── (AS-SESSION-CHECKED-E)
⟦emit_Ω(I_D)⟧⁻¹_{E,D,Ω}=⟦I_D⟧⁻¹_{E,D,Ω}

checkedSessionErase_{Ω,𝓗}(SessionBindFrameIR_D(f,ψ),ψ)
───────────────────────────────────────────────────── (AS-SESSION-CHECKED-F)
⟦emit_Ω(SessionBindFrameIR_D(f,ψ))⟧⁻¹_{F,D,Ω}
  =⟦SessionBindFrameIR_D(f,ψ)⟧⁻¹_{F,D}

offer_D ≜ offer {l→e₁;r→e₂}
f_b ≜ λb.reify(case b {inl x→e₁;inr y→e₂})
⟦BindIR(
    SessionPerformIR_{D_o}(
      sess::Offer,sessionArgIR_Ω(sess::Offer,()),ψ_o),
    SessionBindFrameIR_{D_b}(⟦f_b⟧_F,ψ_b))⟧⁻¹_{D,Ω}
  = offer_D
  when targetable_Ω(D_o) ∧ targetable_Ω(D_b)
    ∧ action(D_o)=(sess::Offer,())
    ∧ transformer(D_o)=ψ_o ∧ transformer(D_b)=ψ_b
    ∧ D_b derives BindFrame^ψ_b(f_b)
    ∧ transformer(D)=ψ_o;ψ_b ∧ D_b retains branchJoinΣ
                                                           (AS-SESSION-OFFER-IR)

⟦Perform(sess.Send[T]{Value:v})⟧⁻¹  = send[⟦T⟧⁻¹_T] ⟦v⟧⁻¹    (AS-SEND)
⟦Perform(sess.Recv[T]{})⟧⁻¹         = recv[⟦T⟧⁻¹_T]            (AS-RECV)
⟦Perform(sess.Close{})⟧⁻¹           = close                     (AS-CLOSE)
⟦Perform(sess.SelectL{})⟧⁻¹         = select_l                  (AS-SEL-L)
⟦Perform(sess.SelectR{})⟧⁻¹         = select_r                  (AS-SEL-R)
⟦kont.Bind(kont.Perform(sess.Offer{}), λchoice. caseEither(choice,e₁,e₂))⟧⁻¹
                                      = offer {l→⟦e₁⟧⁻¹; r→⟦e₂⟧⁻¹}
                                                                  (AS-OFFER)
```

The derivation-indexed inverses are defined only on the exact compiled source image and are used for compiler roundtrips before the proof record is forgotten. For a surface session action, the administrative `perform^ψ` inverse composes with `SESSION-ELAB` and `actionΣ` to recover the original action up to `≅`. The unindexed `Perform(sess.*)` clauses are the direct review lift for recognized target code; they reconstruct surface session actions and cannot manufacture `ψ`.

### XI.5  Proactor Abstraction

The [proactor rules](proactor.md) define how to recover a proactor operation and account for its suspension and completion memory.

### XI.6  Systems Operation Abstraction

```
⟦zcall.Read(fd, buf)⟧⁻¹         = perform io::Read(⟦fd⟧⁻¹, ⟦buf⟧⁻¹)    (AO-READ)
⟦zcall.Write(fd, buf)⟧⁻¹        = perform io::Write(⟦fd⟧⁻¹, ⟦buf⟧⁻¹)   (AO-WRITE)
⟦zcall.Readv(fd, iov)⟧⁻¹        = perform io::Readv(⟦fd⟧⁻¹, ⟦iov⟧⁻¹)   (AO-READV)
⟦zcall.Writev(fd, iov)⟧⁻¹       = perform io::Writev(⟦fd⟧⁻¹, ⟦iov⟧⁻¹)  (AO-WRITEV)
⟦zcall.Socket(d,t,p)⟧⁻¹         = perform sock::Socket(⟦d⟧⁻¹, ⟦t⟧⁻¹, ⟦p⟧⁻¹)
                                                                       (AO-SOCKET)
⟦zcall.Bind(fd, addr)⟧⁻¹        = perform sock::Bind(⟦fd⟧⁻¹, ⟦addr⟧⁻¹)   (AO-BIND)
⟦zcall.Listen(fd, n)⟧⁻¹         = perform sock::Listen(⟦fd⟧⁻¹, ⟦n⟧⁻¹)    (AO-LISTEN)
⟦zcall.Accept4(fd,addr,addrlen,flags)⟧⁻¹
                                    = perform sock::Accept4(⟦fd⟧⁻¹,⟦flags⟧⁻¹)
                                                                        (AO-ACCEPT4)
⟦zcall.Connect(fd, a)⟧⁻¹        = perform sock::Connect(⟦fd⟧⁻¹, ⟦a⟧⁻¹)   (AO-CONNECT)
⟦zcall.Shutdown(fd, how)⟧⁻¹     = perform sock::Shutdown(⟦fd⟧⁻¹, ⟦how⟧⁻¹)
                                                                        (AO-SHUTDOWN)
⟦fd.Close()⟧⁻¹                   = perform fd::Close(⟦fd⟧⁻¹)             (AO-CLOSE)
⟦fd.Dup()⟧⁻¹                     = perform fd::Dup(⟦fd⟧⁻¹)               (AO-DUP)
g_uring ∈ {ring.SubmitExtended(ctx), ring.Wait(cqes),
           ring.AsyncCancel(ctx,tok,...), ring.Timeout(ctx,d,...),
           ring.PollAdd(ctx,events,...), ring.PollRemove(ctx,tok,...)}
Ω_sys⁻¹(g_uring)=(opid,v)     opid∈{ring::RingSubmit,ring::RingComplete,
                                    ring::RingCancel,ring::RingTimeout,
                                    ring::RingPollAdd,ring::RingPollRemove}
─────────────────────────────────────────────────────────────── (AO-RING)
⟦g_uring⟧⁻¹ = perform opid(v)
⟦sl.Lock()⟧⁻¹                   = perform sync::SpinLock()                 (AO-LOCK)
⟦sl.Unlock()⟧⁻¹                 = perform sync::SpinUnlock()               (AO-UNLOCK)
⟦sl.Try()⟧⁻¹                    = perform sync::SpinTry()                  (AO-TRY)
⟦spin.Pause(n)⟧⁻¹               = perform sync::Pause(⟦n⟧⁻¹)        (AO-PAUSE)
⟦efd.Signal(v)⟧⁻¹               = perform event::EventSignal(⟦efd⟧⁻¹, ⟦v⟧⁻¹)
                                                                        (AO-ESIGNAL)
⟦efd.Wait()⟧⁻¹                  = perform event::EventWait(⟦efd⟧⁻¹)  (AO-EWAIT)
⟦tfd.Arm(i, r)⟧⁻¹               = perform timer::TimerArm(⟦tfd⟧⁻¹, ⟦i⟧⁻¹, ⟦r⟧⁻¹)
                                                                        (AO-TARM)
⟦tfd.Disarm()⟧⁻¹                = perform timer::TimerDisarm(⟦tfd⟧⁻¹) (AO-TDISARM)
⟦pool.Get()⟧⁻¹                  = perform buf::PoolGet()              (AO-POOL-GET)
⟦pool.Put(buf)⟧⁻¹               = perform buf::PoolPut(⟦buf⟧⁻¹)      (AO-POOL-PUT)
```

### XI.7  Statement Abstraction  ⟦·⟧⁻¹_S

```
⟦s₁; s₂⟧⁻¹_S                   = then ⟦s₁⟧⁻¹_S ⟦s₂⟧⁻¹_S           (AS-SEQ)
⟦x := e; rest⟧⁻¹_S             = let x = ⟦e⟧⁻¹_E in ⟦rest⟧⁻¹_S    (AS-LET)
⟦return v⟧⁻¹_S                  = pure ⟦v⟧⁻¹                         (AS-RET)
⟦return v, nil⟧⁻¹_S             = pure (⟦v⟧⁻¹, ok)                   (AS-RET-OK)
⟦return v, err⟧⁻¹_S             = pure (⟦v⟧⁻¹, fromError_Ω(err))     (AS-RET-ERR)
⟦func(x T) R { body }⟧⁻¹_S    = λx:⟦T⟧⁻¹_T. ⟦body⟧⁻¹_S           (AS-FUNC)
⟦if c { e₁ } else { e₂ }⟧⁻¹_S = if ⟦c⟧⁻¹ then ⟦e₁⟧⁻¹ else ⟦e₂⟧⁻¹
                                                                       (AS-IF)
```

`fromError_Ω` is the explicit `Outcome[HostError]` bridge from `VI.8`. A raw host `error` is never inserted directly into an `Outcome` slot.

### XI.8  Idiomatic Pattern Abstraction

#### Returning an error

```text
⟦ n, err := op()
  if err != nil { return 0, err }
  ⟨rest using n⟩ ⟧⁻¹
  = bind (perform ⟦op⟧⁻¹) (λn. ⟦rest⟧⁻¹)                     (IP-BIND-ERR)
```

Use `IP-BIND-ERR` only when the profile `Ω` declares `Outcome[HostError]` and maps `fail x` to this early return. When the return needs to distinguish other outcomes, keep `fromError_Ω` and match every case with `match_o`.

#### Classifying an I/O result

```text
⟦ switch { case err == nil: e₁
           case iox.IsWouldBlock(err): e₂
           case iox.IsMore(err): e₃
           default: e₄ } ⟧⁻¹
  = match_o fromError_Ω(err) { ok→⟦e₁⟧⁻¹; wb→⟦e₂⟧⁻¹;
                               more→⟦e₃⟧⁻¹; fail x→⟦e₄⟧⁻¹ } (IP-CLASSIFY)
```

#### Retrying a blocked dispatch

```text
⟦ var bo iox.Backoff
  for {
    v, err := d.Dispatch(op)
    if err == nil || iox.IsMore(err) { return v, err }
    if !iox.IsWouldBlock(err) { panic(err) }
    bo.Wait()
  } ⟧⁻¹
  = BackoffPolicy_{τ_e}(b, perform ⟦op⟧⁻¹)                     (IP-BACKOFF)
```

This loop tests `IsMore` first. To interpret it as `BackoffPolicy`, the dispatcher must exclude reachable errors that match both `ErrMore` and `ErrWouldBlock`. For example, given `errors.Join(iox.ErrWouldBlock, iox.ErrMore)`, the loop returns immediately. The Go decoder classifies that reply as `wouldBlock`, which requires a retry. A dispatcher loop that accepts such errors can switch on `iox.Classify(err)` to apply the declared precedence. [Go outcome mapping](compilation.md#vi8--endpoint-control-compilation)

On success or `errMore`, the endpoint receives both `v` and `err`. The profile maps the pair to `PolicyFrontier[τ,τ_e]`. Returning just `v` when `iox.IsProgress(err)` is true would erase the distinction between those outcomes, violating `P-NO-MORE-OK`.

#### Copying a stream

```text
⟦ for {
    nr, er := src.Read(buf)
  if nr > 0 { nw, ew := dst.Write(buf[:nr]); ... }
    if er != nil { ... break }
  } ⟧⁻¹
  = copyEngine_{P_io,Ω}(dst,src)                                (IP-COPY)
```

Once the profile has lowered the copy adapters, the copy engine recurs by calling `self ()`. Its recursive function takes a `Unit` argument and can be used again under `E-FIX`. [Copy engine](../metatheory/sessions-outcomes.md#viii8--copy-engine)

#### Holding a lock

```text
⟦ sl.Lock(); ⟨body⟩; sl.Unlock() ⟧⁻¹
  = bind (perform sync::SpinLock()) (λ_.
    let r = ⟦body⟧⁻¹ in
    then (perform sync::SpinUnlock()) (pure r))                 (IP-CRITICAL)
```

#### Submitting a suspended operation

```text
⟦ result, susp := kont.StepExpr(m)
  if susp == nil { return result }
  tok := backend.Submit(susp.Op())
  pending.put(tok, susp) ⟧⁻¹
  = submitFrontier_Ω(loop,stepObserve((),m))                 (IP-PROACTOR)
```

On the pending branch, the loop stores the suspension under the token returned by the backend. Its one-shot continuation is still available when the completion arrives.

#### Handling a multishot completion

```text
⟦ if cqe.Flags & IORING_CQE_F_MORE != 0 { continue }
  break ⟧⁻¹
  = match_o (cqeCtrl obs) {
      more  → k_more(cqeValue obs)
    ; ok    → k_ok(cqeValue obs)
    ; wb    → k_wb()
    ; fail x→ k_fail(x) }
                                                                 (IP-MULTISHOT)

  where k_more : Int⇒[Δ_more]T
        k_ok   : Int⇒[Δ_ok]T
        k_wb   : Unit⇒[Δ_wb]T
        k_fail : HostError⇒[Δ_fail]T
```

### XI.9  Handler Reconstruction

The direct handler below returns a value and a Boolean. A `true` reply resumes the captured code with that value. A `false` reply supplies the result of the handled computation.

```text
⟦ type H struct { ⟨fields⟩ }
  func (h H) Dispatch(raw kont.Operation) (kont.Resumed, bool) {
    switch op := raw.(type) {
    case Op₁: return ⟨e₁⟩, true
    case Op₂: return ⟨e₂⟩, false
    default:  panic("unhandled")
    }
  } ⟧⁻¹
  = h = { return x → pure x                                    (AH-HANDLER)
        ; op₁(p₁, k₁) → k₁ ⟦e₁⟧⁻¹
        ; op₂(p₂, k₂) → pure ⟦e₂⟧⁻¹ }
    when directKontHandler_Ω(D_m,h)
```

For a session interpreter, `D_Σ` must show that each dispatch case realizes its elaborated action `elabΣ_D(a)`. Only `ok` advances the session, and the dispatcher must exclude `errMore` when `actionSessCap(s)≠id_Σ`.

```text
⟦ type H struct { ctx *sessionContext }
  func (h H) Dispatch(raw kont.Operation) (kont.Resumed, bool) {
    sop, ok := raw.(sessionDispatcher)
    if !ok { panic("unhandled") }
    return dispatchWait(h.ctx, sop), true
  } ⟧⁻¹
  = SessionInterpreter_Ω(D_Σ)                                  (AH-SESSION)
```

`SessionInterpreter_Ω(D_Σ)` provides target evidence. Typing a generic source handler still requires its own derivation of `Γ⊢h:Handler`. Wire encoding remains a separate effect.

```text
⟦ type D struct { ⟨fields⟩ }
  func (d D) Dispatch(raw kont.Operation) (kont.Resumed, error) {
    switch op := raw.(type) {
    case Op₁: ⟨impl₁⟩
    case Op₂: ⟨impl₂⟩
    }
  } ⟧⁻¹
  = d = { op₁(p₁) → ⟦impl₁⟧⁻¹
        ; op₂(p₂) → ⟦impl₂⟧⁻¹ }                              (AH-DISPATCHER)
```

Both host interfaces erase the payload type. Each requires the operation-specific witness `R` to recover that type.

### XI.10  Effect Discovery

To reconstruct a Go function's effect row `Δ`, inspect the operations it calls and the handlers around those calls.

| Go operation | Effect on the inferred row | Rule |
|---|---|---|
| `kont.Perform(op)` | Resolve `⟦op⟧⁻¹ = family::name` and include that qualified label in `Δ`. | `AD-PERFORM` |
| `zcall.Read`, `zcall.Write`, and other system calls | Include the corresponding `io::Read`, `io::Write`, or other declared I/O operation. | `AD-SYSCALL` |
| `d.Dispatch(op)` | Include every operation in `ops(d)`. | `AD-DISPATCH` |
| `iox.IsWouldBlock(err)`, `iox.IsMore(err)` | Both Go predicates are pure and leave `Δ` unchanged. | `AD-WOULDBLOCK`, `AD-MORE` |
| `sl.Lock`, `sl.Unlock` | Include `sync::SpinLock` and `sync::SpinUnlock`, respectively. | `AD-SYNC` |
| `pool.Get`, `pool.Put` | Include `buf::PoolGet` and `buf::PoolPut`, respectively. | `AD-POOL` |
| `kont.Handle(m,h)` | The direct handler requires `directKontHandler_Ω(D_m,h)` and leaves `Δ_out = ε`. | `AD-HANDLE` |
| `takt.Exec(d,m)` | Require `ExecRealization_Ω(D_m,d)`. The source computation retains its row `Δ_m`. | `AD-EXEC` |
| A call from `f` to `g` | The caller accounts for the callee's residual effects, `Δ_f ⊇ Δ_g \ handled_g`. | `AD-PROP` |

To recover the Boolean result of a test as well, check which errors the host can return. For an error matching both sentinels, `iox.IsMore(err)` is true and `isMore(fromError_Ω(err))` is false. Both tests still have an empty effect row. [Retry example](#retrying-a-blocked-dispatch)

Recover the ownership context `Θ` from both the Go value and its use. For example, a byte slice gives evidence of an owned registered buffer only when its provenance establishes that ownership.

| Go value and evidence | Koto representation |
|---|---|
| `iofd.FD`, `EventFD`, `TimerFD` | `R[Fd]`, `R[EventFd]`, `R[TimerFd]`, respectively |
| `uring.Uring`, `SQEContext`, `CQEView` | `R[Ring]`, `R[SQE[Ring]]`, `Shadow[Ring]`, respectively |
| Ordinary `[]byte` | `Bytes` |
| `[]byte` with provenance for an owned system-call buffer | `R[BufReg]` |
| Ordinary `iobuf.IoVec` with evidence for the backing storage's lifetime | `Shadow[IoVecReg]` |
| Owned system-call vector region with provenance | `R[IoVecReg]` |
| `uint64` used as a ring token | `R[Token[Ring]]` |

### XI.11  Verification Checklist

After deriving `Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'` from a Go program, check the obligations that apply to that derivation.

| Effects and composition | What to check |
|---|---|
| `V-EFFECTS`, `V-HANDLER` | Each operation in `Δ` has an enclosing handler or a declared residual frontier. A handler supplies a clause for each operation it claims to handle. |
| `V-SESSIONS`, `V-CTRL` | Check `dual(S_p) = S_q` for each pair of peers. Require `ctrl(sub) ⊑_Π ctrl(e)` when the policy declares that order. |
| `V-POLY`, `V-ELAB-DET` | Represent generic interfaces with `∀` and self-typed hosts with `∀<:`. A fixed focused input admits at most one elaboration. |
| `V-MONAD` | Check `LEFT-ID` for `bind` and `pure`, `RIGHT-ID` under `rightUnitAdmissible(m)`, and `ASSOC` under `assocAdmissible(m,f,g,χ,Φ)`. |
| `V-COMONAD`, `V-COMMAND`, `V-COEFFECT` | Check the comonad laws for `extract`, `duplicate`, and `extend`, associativity for co-Kleisli command composition, and preservation of satisfaction by `pullback` and `exprPullback`. |
| `V-MW-ALG`, `V-MW-SHALLOW`, `V-MW-NO-OWN` | Check the ordered monoid `(End(Handler),∘_L,MiddlewareIdentity)`. Each `AffineMiddleware` wrapper intercepts one frontier and runs the tail under `next`. Generic middleware has no implicit interpretation across layers. Each adapter must give its own correspondence law. |
| `V-ROUNDTRIP`, `V-REQ-BRIDGE` | Check the expression and requirement round trips below. |

```text
reify(reflect(ξ)) ↦* nf_E(ξ)
canonical(ξ) ⇒ nf_E(ξ) = ξ
reflectReq(quoteReq r) ≅ r
quoteReq(reflectReq χ) ≅ reqAtom[τ_c](λc:τ_c.needExpr(c,χ))
```

| Ownership and execution | What to check |
|---|---|
| `V-WB-OWN`, `V-CTRL-MORE` | A `wouldBlock` observation preserves ownership (`Θ' = Θ`). An `errMore` observation requires both `liveFrontier(e,r)` and `declaredAuthorityFlow(Θ,Θ')`. |
| `V-LINEAR`, `V-REL` | Consume or return each `x:R[κ] ∈ Θ` exactly once. An explicit release consumes exactly one matching capability. |
| `V-TERM-REL` | On a named finalization route, establish `finalizationRoute(ρ) ⟹ finalizationOnce(ρ,Θ,Θ')`. |
| `V-DISCARD` | Discarding `s` requires `discardAdmissible(s)`. A nonidentity discard requires both `sessionAbort(d;Σ,Θ,Φ,Π;Θ')` and the host witness `abortWitness_{Ω,𝓗}(d,x)`. |
| `V-BACKOFF`, `V-COALG` | Each `WouldBlock` retry names a yield or bounded backoff, preserves `Θ` and `Σ`, and records the outstanding obligation in `Φ`. The runner must preserve the one-step view of the suspension. |
| `V-ZERO-ALLOC` | For each path claimed to allocate nothing, supply escape and allocation evidence for that path under the chosen target profile `Ω`. |
