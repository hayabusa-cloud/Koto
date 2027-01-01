# Koto Metatheory

## What the logical relation must establish

The value and computation relations must cover every well-formed type and satisfy the source relator laws. CIU compares terms under closing substitutions and source evaluation contexts, using the observations an endpoint can produce. Its definition is independent of the logical relation. Step-indexed worlds, matched world steps, the later modality and context-indexed relational environments connect the two accounts.

The proof must establish the fundamental theorem and carry its result through CIU to adequacy for endpoint observations. Other obligations include the round trips for named policies and session-indexed compilation, preservation of residual policy behavior, composition and the stated finite completeness results. Equations involving continuations require their named admissibility premises. In particular, an observation of `wouldBlock` or `errMore` must remain distinguishable from `ok` and from the other outcome.

For the unrestricted recursive System F judgment, the fundamental theorem relates every typed term under two related value substitutions. Closed Unit clients give an independently defined finite-return observation in both the source and the erased evaluator. The proof counts ordinary and recursive calls. Effects, sessions, owned state and endpoint observations still require the corresponding worlds and adequacy arguments below. [Pure relation](../Proof/PureRelation.lean) · [Pure client observations](../Proof/CallbackClients.lean)

For the executable administrative kernel, [joint typing](../correspondence.md#comparing-implementations-at-each-type) relates two terms at each type while sharing a single resource and session transition. Projecting either side yields ordinary typing. Comparing a term with itself at equality recovers ordinary typing exactly. The [fundamental theorem](../Proof/KernelFundamental.lean) preserves this relation under closing substitution, surrounding frames and finite execution.

The [client experiment](../Proof/KernelClients.lean) uses ordinary typing and the evaluator alone. A caller can suspend, change method tables and continue from the same state. Checking each edited method against its original body suffices for every such caller when public sorts use equality and saved code stays available. This experiment observes the interpreter after each input, including internal steps. It covers the [method changes described here](../correspondence.md#changing-a-method-during-a-call). The full source CIU obligation below also quantifies over the remaining source types, evaluation contexts and observations.

For the administrative kernel, [`Joint.Cut.bounded`](../Proof/KernelReplacement.lean) places a typed pair in the greatest relation used by [sequencing](../Proof/KernelBind.lean) at every observation budget. Each related script has a common price. The proof of recursive method replacement proceeds by induction on script length, since a silent call leaves the price unchanged. It compares the two bodies inside the caller's stack under the original definitions. A handler can answer an operation even when the external gate would refuse it.

[`Replacement.fundamental`](../Proof/KernelExperiments.lean) carries an open comparison through closing substitutions, enclosing frames and two independently changing deployments. Each projected gate must be valid, and the two implementations must agree on observable requests and results. The [local criterion](../correspondence.md#which-method-changes-preserve-every-caller) justifies each family's changes. For arbitrary safe states in these families, `trials_iff` also reflects the observations back to the indexed relation. Consequently `Replacement.bind_iff` tests the suffix at precisely the paired returns reachable within budget once the first computations agree.

## IX  KEY IDENTITIES

```
bind (pure v) (λx. e)        = e[v/x]                        (LEFT-ID)
bind m pure                  ≅ m                          (RIGHT-ID)
  when rightUnitAdmissible(m)
assocAdmissible(m,f,g,χ,Φ)
  ⇒ bind (bind m f) g ≅ bind m (λx. bind (f x) g)         (ASSOC)
reify (reflect ξ)            ↦* nf_E(ξ)                   (ROUNDTRIP)
canonical(ξ)                 ⇒ nf_E(ξ)=ξ
reify(reflect(ExprReturnPolicy_{τ_e}(ξ)))
  ↦* ExprReturnPolicy_{τ_e}(nf_E(ξ))              (ROUNDTRIP-POLICY-RETURN)
reify(reflect(ExprYieldPolicy_{τ_e}(y,ξ)))
  ↦* ExprYieldPolicy_{τ_e}(y,nf_E(ξ))              (ROUNDTRIP-POLICY-YIELD)
reify(reflect(ExprBackoffPolicy_{τ_e}(b,ξ)))
  ↦* ExprBackoffPolicy_{τ_e}(b,nf_E(ξ))          (ROUNDTRIP-POLICY-BACKOFF)
defun (refun φ)              = nf_F(φ)                    (FRAME-ROUNDTRIP)
canonical(φ)                 ⇒ nf_F(φ)=φ
H:HostManifest_K ∧ WFHostManifest(H)
I_D∈{SessionPerformIR_D(op,v,ψ),SessionExprEffectIR_D(op,v,ψ)}
  ∧ checkedSessionErase_{Ω,H}(I_D,ψ)
  ⇒ ⟦emit_Ω(I_D)⟧⁻¹_{E,D,Ω}=⟦I_D⟧⁻¹_{E,D,Ω}
    ∧ transformer(D)=ψ                            (SESSION-IR-ROUNDTRIP-E)
H:HostManifest_K ∧ WFHostManifest(H)
checkedSessionErase_{Ω,H}(SessionBindFrameIR_D(f,ψ),ψ)
  ⇒ ⟦emit_Ω(SessionBindFrameIR_D(f,ψ))⟧⁻¹_{F,D,Ω}
       =⟦SessionBindFrameIR_D(f,ψ)⟧⁻¹_{F,D}
    ∧ transformer(D)=ψ                            (SESSION-IR-ROUNDTRIP-F)
D:J^Σ(a) ∧ targetable_Ω(D)
  ∧ action(D)=(op,p) ∧ transformer(D)=ψ
  ⇒ ⟦SessionPerformIR_D(op,sessionArgIR_Ω(op,p),ψ)⟧⁻¹_{E,D,Ω}
       =elabΣ_D(a) ≅ a                              (SESSION-IR-SOURCE)
dual(dual(S))                = S                          (DUAL-INV)
proj(G,p) = dual(proj(G,q))   for binary G with roles p,q
                                                          (PROJ-DUAL)
handle m with h ≅ deepFix(h,m)                            (DEEP-FIX)
ctrl(m) ⊑_Π ctrl(bind m f) when the selected Π declares
  the bind observation order                              (CTRL-MONO-Π)

extract (duplicate v)        = v                          (COMONAD-L)
extend v extract             = v                          (COMONAD-R)
extend (extend v f) g        = extend v (λw. g (extend w f))
                                                          (COMONAD-A)

(g ⋆_C f)(v)                 = g (extend v f)             (CMD-COMP)
extract ⋆_C f                = f                          (CMD-ID-L)
f ⋆_C extract                = f                          (CMD-ID-R)
h ⋆_C (g ⋆_C f)              = (h ⋆_C g) ⋆_C f           (CMD-ASSOC)

need(c, pullback(f, r))      = need(f(c), r)              (PULLBACK)
needExpr(c, exprPullback(f, χ)) = needExpr(f(c), χ)       (PULLBACK-E)
reflectReq (quoteReq r)      ≅ r                          (REQ-RQ)
quoteReq (reflectReq χ)      ≅ reqAtom[τ_c](λc:τ_c.needExpr(c,χ))
                                                           (REQ-QR-ATOM)

MiddlewareIdentity ∘_L m       = m                          (MW-ID-L)
m ∘_L MiddlewareIdentity       = m                          (MW-ID-R)
a ∘_L (b ∘_L c)              = (a ∘_L b) ∘_L c           (MW-ASSOC)
∃a,b. a ∘_L b ≠ b ∘_L a                                 (MW-NONCOMM)

elaborate(i) = p₁ ∧ elaborate(i) = p₂  ⟹  p₁ = p₂        (ELAB-DET)
dispatch(d,x) = h₁ ∧ dispatch(d,x) = h₂  ⟹  h₁ = h₂      (DISP-DET)
ctrl(step(s)) = wouldBlock ⟹ Θ'(step(s)) = Θ(step(s))    (WB-OWN)
ρ∈R_out ∧ q_out(ρ)=ctrl(step(s))=errMore
  ⟹ successorAuthority(ρ) ∧ ∃r. liveFrontier(step(s),r)
      ∧ declaredAuthorityFlow(Θ(step(s)),Θ'(step(s)))      (MORE-FLOW)
release(step(s), x:R[κ]) ⟹ Θ'(step(s)) = Θ(step(s)) \ {x} (REL-EXACT)
ρ∈R_out ∧ terminalCtrl(r,ctrl(localObs(next(s),r)),ρ,Π,Φ)
  ⟹ declaredAuthorityFlow(Θ(step(s)),Θ'(step(s)))          (TERM-FLOW)
openRunner_Μ(μ,n)=(slab_m,μ') ∧ n>0 ⟹ m≥n                  (MEM-SIZE)
openRunner_Μ(μ,0)=(slab_m,μ') ⟹ m>0                        (MEM-DEFAULT-POS)
μ ; c ⊢_Μ stepObserve(c, ExprPure(v)) ⇓ done(v,completed(c)) ; μ
                                                           (MEM-PURE-ID)
μ ; c ⊢_Μ stepObserve(c, 𝔈[perform op(p)])
  ⇓ suspend(pending^ψ(op,obs,k)) ; μ'
  ⟹ ∃slab_m. liveSlab(μ,slab_m)
      ∧ materialize_Μ(μ,slab_m,observe(c,p))=(obs,μ')       (MEM-VIEW)
```

While `liveSlab(μ,slab_m)` holds, every suspension of that runner reuses `slab_m` (`MEM-REUSE`). Draining the slab calls `closeRunner_Μ(μ,slab_m)` exactly once (`MEM-AFFINE`). Source scopes have their own lifetime law (`SCOPE-REL`). In `scopeOpen(a) ▷ scopeClose(a,x)`, the close consumes the matching token exactly once. A terminal path finalizes any remaining scope or bracket tokens with `releaseOnce`.

`LOCAL-ENV-PRES` describes what a suspension keeps. If observing the local operation produces the suspension below, it retains the operation `op`, its contextual observation `observe(c,p)`, the continuation `k`, and the whole session transition `suspSessCap(s)`.

```text
s = pending^ψ(op,observe(c,p),k)
coalg_susp(stepObserve(c, 𝔈[perform op(p)])) = suspend(s)
```

The three join equations hold for each witness `W_J : OutcomeJoinWitness_Π[τ_e]`.

```text
a ⊔ₒ ok = a                                             (JOIN-IDENT)
ok ⊔ₒ fail(e) = fail(e)                                 (JOIN-ABSORB)
(a ⊔ₒ b) ⊔ₒ c = a ⊔ₒ (b ⊔ₒ c)                        (JOIN-ASSOC)
```

The fundamental theorem at `T-JOIN` needs the selected payload operations to take related inputs to related results at the current world. It also needs related policy results for the mixed `wouldBlock` and `errMore` case. Every other pair of outcome constructors follows directly from the value relation for `Outcome`. Consider `λx:Unit. ()` and `λx:Unit. x`. Both return Unit in one call on every closed Unit value. A merge that tests whether the two callbacks have identical syntax and otherwise returns a fixed looping callback is associative, commutative and idempotent. Joining the first callback with itself returns a terminating callback. Replacing one operand by the second makes the resulting call diverge. [Exact criterion and source counterexample](../Proof/OutcomeJoin.lean)

```text
isNonFailure(o) ↔ ¬∃e. o = fail(e)                        (NF-CHAR)
isSemantic(o) ↔ isWouldBlock(o) ∨ isMore(o)               (SEM-CHAR)
isProgress(o) ↔ (o = ok) ∨ (o = errMore)                  (PROG-CHAR)
IsWouldBlock ∩ IsProgress = ∅                              (WB-PROG-DISJOINT)
selectedReturn(copyEngine_{ReturnPolicy,Ω}(dst,src),ReturnPolicy,side,o)
  ⟹ ctrl(copyEngine_{ReturnPolicy,Ω}(dst,src)) = o       (COPY-SELECT)
cqeCtrl(obs) = ok     ⟹  result(projectCQE(obs)) ≥ 0     (CQE-OK)
ReturnPolicy_{τ_e}(𝔈[perform iox::WouldBlock[τ](p)])
  ↦* pure (inr (p,wouldBlock))                            (POL-RET-STOP)
YieldPolicy_{τ_e}(y,𝔈[perform iox::WouldBlock[τ](p)])
  ↦* then (y()) (YieldPolicy_{τ_e}(y,k_𝔈 ()))             (POL-YIELD-DEEP)
BackoffPolicy_{τ_e}(b,𝔈[perform iox::WouldBlock[τ](p)])
  ↦* then (b()) (BackoffPolicy_{τ_e}(b,k_𝔈 ()))           (POL-BACKOFF-DEEP)
k_𝔈 = κ[𝔈]                 with answer type Unit
∀s. π₂(Backoff.next(s)) < 9/8 × Backoff.max               (BK-BOUND)
```

Equalities that mention handlers, `reflect`, or semantic predicates are observational equalities in the host semantics (`≅`), not literal syntax equality. Reify/reflect yields `nf_E(ξ)` and is definitionally equal to `ξ` only when `canonical(ξ)`.

Each runtime package must show how its operations satisfy the laws it uses. The notation guide defines ordered middleware composition, elaboration, dispatch, observable steps, resource rows, and the runner lifecycle. It also specifies which operations belong to `Meta_K`, `Proof_K`, and `Realization_K`. [Metatheoretic notation](../notation/meta.md)

### IX.1  Proof Method: Step-Indexed Kripke Logical Relation

A world records the information the proof may use at one step.

```text
w = (n, R, Θ, Σ, Μ, Φ) : World_K                         (LR-WORLD)
```

The index `n` counts the proof steps available for guarded reasoning. `R` records which roles the endpoints belong to, `Θ` records the resources they own, and `Σ` records their session frontiers. `Μ` represents runner memory up to what endpoints can observe. `Φ` records fairness assumptions and other temporal obligations.

| Notation | Meaning | Rule |
|---|---|---|
| `w ⪯ w'` | Extend a world with persistent evidence | `LR-FUT` |
| `w₁ ⊗ w₂` | Combine two worlds with disjoint ownership | `LR-SPLIT` |
| `▷P` | Delay a proposition by one proof step, written `Later_K(P)` | `LR-LATER` |
| `dropIndex(w)` | Take the predecessor of the index, keeping zero at zero | `LR-DROP` |
| `WorldStep_K(a,w,w')` | Move between worlds using the matched runtime steps named by `a` | `LR-WORLD-STEP` |

**Well-formed worlds (`LR-WF`).** `WF(w)` holds exactly when `n ≥ 0` and the following conditions hold. Every endpoint in `Θ` agrees with its role in `R`. The ownership fragment admits the splits allowed by its affine and linear types. The active session frontiers in `Σ` are dual-compatible. `Μ` records only runner behavior visible to endpoints. Each obligation in `Φ` concerns a subject in `R`, `Θ`, or `Σ`.

```text
(n,R,Θ,Σ,Μ,Φ) ⪯ (n,R',Θ,Σ,Μ,Φ') iff
  persistentExtension(R,R')
  ∧ persistentTemporalEvidenceExtension(Φ,Φ')
  ∧ pendingObligations(Φ')=pendingObligations(Φ).       (LR-FUT-DEF)
```

**Extending a world (`LR-MONO`).** A Kripke extension preserves well-formedness, the index, ownership and its lineage, the current sessions, and runner memory. Only persistent role or temporal evidence can grow. Discharging a pending obligation requires a separate rule. A runtime transition requires `WorldStep_K`.

When a consumer must work for every related input, test it at every remaining index and every persistent extension there. Write `w[j]` for the same runtime world with index `j`. If `P(u)` tests the consumer locally, its condition at `w` is `∀j≤worldIndex(w). ∀u⪰w[j]. P(u)`. This is the greatest predicate contained in `P` that is closed under both operations. A related input may first become available when the index falls *and* the evidence grows. [Checked example](../examples/indices.lean)

**Splitting a world (`LR-FRAME`).** In `w = w₁ ⊗ w₂`, each owned token belongs to exactly one fragment. The two fragments can share unrestricted values in `Γ`, compatible effect signatures in `Δ`, and ambient evidence in `χ` under their respective structural rules. This is the distinction in bunched logic between separating ownership and sharing assumptions.

```text
worldIndex(n,R,Θ,Σ,Μ,Φ)=n
runtimePart(n,R,Θ,Σ,Μ,Φ)=(R,Θ,Σ,Μ,Φ)

dropIndex(0,R,Θ,Σ,Μ,Φ)=(0,R,Θ,Σ,Μ,Φ)
dropIndex(n+1,R,Θ,Σ,Μ,Φ)=(n,R,Θ,Σ,Μ,Φ)

Later_K(P)(0,R,Θ,Σ,Μ,Φ)=true
Later_K(P)(n+1,R,Θ,Σ,Μ,Φ)=P(n,R,Θ,Σ,Μ,Φ)
▷P ≜ Later_K(P)

indexDownwardClosed(P) iff
  ∀n,m,R,Θ,Σ,Μ,Φ.
    n≤m ∧ P(m,R,Θ,Σ,Μ,Φ) ⇒ P(n,R,Θ,Σ,Μ,Φ)

kripkeMonotone(P) iff
  ∀w,w'. WF(w) ∧ WF(w') ∧ w⪯w' ∧ P(w) ⇒ P(w')

downwardClosed(P) iff indexDownwardClosed(P)

P∈Proposition_K ⇒ Later_K(P)∈Proposition_K

WorldStep_K(a,w,w') iff
  a∈MatchedVisibleStep_K
  ∧ WF(w) ∧ WF(w')
  ∧ correspondence(a)
  ∧ stepInput(a)=runtimePart(w)
  ∧ stepOutput(a)=runtimePart(w')
  ∧ worldIndex(w)=worldIndex(w')+1                         (LR-STEP)
```

`CorrespondingVisibleSteps_K` is inhabited only by a pair of named source, endpoint, or runner step derivations whose `stepInput` and `stepOutput` are the exact `R/Θ/Σ/Μ/Φ` tuples proved by those derivations. Thus `Later_K` changes no runtime plane and preserves both laws defining `Proposition_K`, while `WorldStep_K` changes a runtime plane only through the named matched steps carried by `a`. Both operations are total or relational at index zero: `Later_K(P)` is true there, and no `WorldStep_K` can have a negative successor index.

Fairness obligations are semantic proof obligations, not source capabilities:

```text
fair(Φ,r,κ) ∈ Φ
fair(Φ,r,κ) ∉ Θ

fair(Φ,r,κ) ∧ □enabled(r,κ) ∧ □¬canceled(r,κ) ∧ □¬finalized(r,κ)
  ⇒ ◇ obs(r,κ) ∈ {ok,errMore,fail(e)}                 (LR-FAIR)

fair(Φ,r,κ) ⊬ wouldBlock ↦ progress                     (LR-FAIR-NOPROG)
```

Fairness justifies only the named liveness step used in adequacy arguments over infinite executions. It never turns `wouldBlock` into progress by definition.

The canonical proof object for distributed Koto is a step-indexed Kripke logical relation:

```
  Val(τ) = {v | v is a closed source value of τ}
  Comp(C) = {m | m is a closed source computation of C}
  InstVal_K(ζ,τ) = Val(τ[relationTypeSubst(ζ)])
  InstComp_K(ζ,C) = Comp(C[relationTypeSubst(ζ)])

  ⟦τ⟧ᵛ_{ζ,w} ⊆ InstVal_K(ζ,τ) × InstVal_K(ζ,τ)
  ⟦Eff[τ]⟧ᶜ_{ζ,w} ⊆ InstComp_K(ζ,Eff[τ]) × InstComp_K(ζ,Eff[τ])
  (e₁,e₂)∈⟦τ⟧ᴷ_{ζ,w} iff
    (let x₁=e₁ in pure x₁, let x₂=e₂ in pure x₂)∈⟦Eff[τ]⟧ᶜ_{ζ,w}
      where x₁,x₂ are fresh
  ⟦C⟧ᴷ_{ζ,w} = ⟦C⟧ᶜ_{ζ,w}
```

The term relation ranges over closed, well-typed expressions at the instantiated type. Its value-type clause sequences evaluation before returning a value; it does not identify an unevaluated application with a value. Each `let` uses `T-LET` and `bindResult` with the original carriers. The value relation remains restricted to source values; compatibility of the two relations is a proof obligation of `LR-FUND`.

The unmarked `⟦τ⟧_w` and `⟦C⟧ᶜ_w` below suppress the fixed relational environment `ζ`.

Type variables use an admissible usage-indexed relational environment:

```text
relAdmissible(u,σ,R) iff
  (∃D_σ. D_σ : ·;· ⊢ σ valtype)
  ∧ use(σ)=u
  ∧ usageCompatible(u,R)
  ∧ ∀w∈World_K. R(w)⊆Val(σ)×Val(σ)
  ∧ ∀v₁,v₂∈Val(σ).
      (λw.(v₁,v₂)∈R(w)) ∈ Proposition_K

ζ(α)=(u,σ_α,R_α) where relAdmissible(u,σ_α,R_α)
⟦α⟧ᵛ_{ζ,w}=R_α(w)
Ξ_ζ = [α:u | ζ(α)=(u,σ_α,R_α)]

WFRelationEnv_K(ζ) iff
  ∀α∈dom(ζ).
    ζ(α)=(u,σ_α,R_α) ⇒ relAdmissible(u,σ_α,R_α)

relationTypeSubst(ζ) = [α↦σ_α | ζ(α)=(u,σ_α,R_α)]
relationUse(ζ,τ)=use(τ[relationTypeSubst(ζ)])
  when WFRelationEnv_K(ζ) ∧ ftv(τ)⊆dom(ζ).

reflEnv(ζ,τ) iff
  WFRelationEnv_K(ζ) ∧ ftv(τ)⊆dom(ζ)
  ∧ ∀α∈ftv(τ),w. WF(w) ∧ ζ(α)=(u,σ_α,R_α)
      ⇒ reflexive(R_α(w))
symEnv(ζ,τ) iff
  WFRelationEnv_K(ζ) ∧ ftv(τ)⊆dom(ζ)
  ∧ ∀α∈ftv(τ),w. WF(w) ∧ ζ(α)=(u,σ_α,R_α)
      ⇒ symmetric(R_α(w))
transEnv(ζ,τ) iff
  WFRelationEnv_K(ζ) ∧ ftv(τ)⊆dom(ζ)
  ∧ ∀α∈ftv(τ),w. WF(w) ∧ ζ(α)=(u,σ_α,R_α)
      ⇒ transitive(R_α(w))
```

Each relation binding is homogeneous over one closed source value type. Heterogeneous abstraction relations require a separately admitted extension; they are not premises of Koto's same-type contextual-equivalence theorem.

The ordinary value relation is structural and exhaustive:

```text
baseRel_K : Type_K × World_K ⇀ ℘(Term_K × Term_K)
interfaceRel_K : Type_K × World_K ⇀ ℘(Term_K × Term_K)
sourceRel_K : Type_K × RelationEnv_K × World_K
              ⇀ ℘(Term_K × Term_K)

⟦Unit⟧ᵛ_{ζ,w} = { ((),()) }
⟦Bool⟧ᵛ_{ζ,w} = { (true,true), (false,false) }
⟦Int|Bytes|Addr|Duration|HostError|StepIndex|Report⟧ᵛ_{ζ,w}
  = baseRel_K(type,w)
⟦⊥⟧ᵛ_{ζ,w} = ∅

(v₁,v₂)∈⟦τ₁×τ₂⟧ᵛ_{ζ,w}
  iff v₁=(a₁,b₁) ∧ v₂=(a₂,b₂)
    ∧ (a₁,a₂)∈⟦τ₁⟧ᵛ_{ζ,w} ∧ (b₁,b₂)∈⟦τ₂⟧ᵛ_{ζ,w}.
(v₁,v₂)∈⟦τ₁+τ₂⟧ᵛ_{ζ,w}
  iff both have the same injection and their payloads are related.

(f₁,f₂)∈⟦τ→σ⟧ᵛ_{ζ,w}
  iff ∀j≤worldIndex(w).∀w'⪰w[j].∀(a₁,a₂)∈⟦τ⟧ᵛ_{ζ,w'}.
        (f₁a₁,f₂a₂)∈⟦σ⟧ᴷ_{ζ,w'}.
(f₁,f₂)∈⟦τ⇒[Δ]T⟧ᵛ_{ζ,w}
  iff ∀j≤worldIndex(w).∀w'⪰w[j].∀(a₁,a₂)∈⟦τ⟧ᵛ_{ζ,w'}.
        (f₁a₁,f₂a₂)∈⟦T⟧ᴷ_{ζ,w'} with matching Δ frontiers.
(f₁,f₂)∈⟦τ⊸[Δ]T⟧ᵛ_{ζ,w}
  iff the preceding clause holds under paired affine authorities and each
      related application or discharge consumes both authorities once.

(o₁,o₂)∈⟦Outcome[τ_e]⟧ᵛ_{ζ,w}
  iff o₁=o₂∈{ok,wouldBlock,errMore}
    ∨ (o₁=fail(e₁) ∧ o₂=fail(e₂)
       ∧ (e₁,e₂)∈⟦τ_e⟧ᵛ_{ζ,w}).
(x₁,x₂)∈⟦R[κ]⟧ᵛ_{ζ,w}
  iff sameLineage_κ(x₁,x₂) and the paired `LR-FRAME` fragments own
      exactly those tokens; `⟦Shadow[κ]⟧` uses observation equality only.

I∈{Reader,Writer,Seeker,Op,PolicyAction,Effect}
  ⇒ ⟦I⟧ᵛ_{ζ,w}=interfaceRel_K(I,w),
     where related methods preserve source results, declared authority flow,
     and visible `Obs`.
⟦Resumed[τ]⟧ᵛ_{ζ,w} preserves ⟦τ⟧ᵛ_{ζ,w} and its usage.
⟦PolicyFrontier[τ_a,τ_e]⟧ᵛ relates equal constructors and related payloads.
⟦Frontier[τ_c,τ_a;Δ]⟧ᵛ and ⟦IndexedFrontier[τ_c,τ_a;Δ]⟧ᵛ relate
  completed payload/context pairs or pending suspension payloads through the
  modal clauses below.
```

For every other formed transparent carrier, use the modal clause below if one is given. Otherwise its source constructors and eliminators fix the relation `sourceRel_K(τ,ζ,w)` independently of any target profile or representation equality.

Every curried `baseRel_K`, `interfaceRel_K`, and `sourceRel_K` instance used above is `relAdmissible` at the usage of its formed source type. Thus primitive interpretation cannot depend on a target profile or break world monotonicity, step-index weakening, or ownership support.

```text
BaseRelCarrier_K =
  {Int,Bytes,Addr,Duration,HostError,StepIndex,Report}
InterfaceRelCarrier_K =
  {Reader,Writer,Seeker,Op,PolicyAction,Effect}

sourceRelatorLaws_K iff
  (∀τ∈BaseRelCarrier_K.
     (∀w∈World_K. baseRel_K(τ,w)↓)
     ∧ relAdmissible(use(τ),τ,λw.baseRel_K(τ,w)))
  ∧ (∀τ∈InterfaceRelCarrier_K.
       (∀w∈World_K. interfaceRel_K(τ,w)↓)
       ∧ relAdmissible(use(τ),τ,λw.interfaceRel_K(τ,w)))
  ∧ (∀τ,ζ.
       (WFRelationEnv_K(ζ)
        ∧ τ∈allFormedValueTypes
        ∧ ftv(τ)⊆dom(ζ)
        ∧ ∀w∈World_K. sourceRel_K(τ,ζ,w)↓)
       ⇒ relAdmissible(relationUse(ζ,τ),
            τ[relationTypeSubst(ζ)],λw.sourceRel_K(τ,ζ,w)))
  ∧ (∀A,ζ.
       (WFRelationEnv_K(ζ)
        ∧ A∈allFormedValueTypes
        ∧ ftv(A)⊆dom(ζ)
        ∧ ∀w∈World_K. EffRel(ζ,w,A)↓)
       ⇒ (∀w∈World_K.
              EffRel(ζ,w,A)
                ⊆ InstComp_K(ζ,Eff[A])×InstComp_K(ζ,Eff[A]))
          ∧ ∀m₁,m₂∈InstComp_K(ζ,Eff[A]).
              (λw.(m₁,m₂)∈EffRel(ζ,w,A))∈Proposition_K)
  ∧ (∀τ∈BaseRelCarrier_K,w. WF(w)
     ⇒ equivalence(baseRel_K(τ,w)))
  ∧ (∀τ∈InterfaceRelCarrier_K,w. WF(w)
       ⇒ equivalence(interfaceRel_K(τ,w)))
  ∧ (∀τ,ζ,w. WFRelationEnv_K(ζ) ∧ ftv(τ)⊆dom(ζ)
       ∧ sourceRel_K(τ,ζ,w)↓ ∧ WF(w)
       ⇒ (reflEnv(ζ,τ) ⇒ ∀ closed source values v : τ under Ξ_ζ.
             support(v[ζ;∅])⊆w ⇒ (v[ζ;∅],v[ζ;∅])∈sourceRel_K(τ,ζ,w))
         ∧ (symEnv(ζ,τ)   ⇒ symmetric(sourceRel_K(τ,ζ,w)))
         ∧ (reflEnv(ζ,τ) ∧ transEnv(ζ,τ)
              ⇒ transitive(sourceRel_K(τ,ζ,w))))
  ∧ (∀A,ζ,w. WFRelationEnv_K(ζ) ∧ ftv(A)⊆dom(ζ)
       ∧ EffRel(ζ,w,A)↓ ∧ WF(w)
       ⇒ (reflEnv(ζ,Eff[A]) ⇒ ∀ closed source computations m : Eff[A] under Ξ_ζ.
             support(m[ζ;∅])⊆w ⇒ (m[ζ;∅],m[ζ;∅])∈EffRel(ζ,w,A))
         ∧ (symEnv(ζ,Eff[A])   ⇒ symmetric(EffRel(ζ,w,A)))
         ∧ (reflEnv(ζ,Eff[A]) ∧ transEnv(ζ,Eff[A])
              ⇒ transitive(EffRel(ζ,w,A))))
```

Here “closed” means closed in term variables. Type the source under `Ξ_ζ` before applying the substitution. For example, let `σ = Unit → Unit` and interpret `α` at `σ` by relating all its closed values. The identity has type `σ → σ`. At `α → σ` it would have to return related callbacks even for one that returns and one that loops. A caller can apply the result to Unit and distinguish them. [Checked source typing and executions](../examples/indices.lean)

Two polymorphic values are related when their instantiations are related for every admissible choice of usage, type, and relation.

```text
(v₁,v₂)∈⟦∀α.τ⟧ᵛ_{ζ,w}
  iff ∀u∈Adm_{Ξ_ζ,·}(∀α.τ).∀σ,R. relAdmissible(u,σ,R) ⇒
      (v₁[σ],v₂[σ])∈⟦τ⟧ᴷ_{ζ[α↦(u,σ,R)],w}
```

For the F-bounded type `∀α<:F[α].τ`, consider only instantiations that satisfy `F` and relations that preserve its operations.

#### Recursive value types

Type conversion changes the judgment without taking a step. Suppose `x : μX.Bool`. By [unfolding](../typing.md#ii1--core) we can type `pure x : Eff[Bool]`. Even at index zero, the two values supplied for `x` must agree. Otherwise the same term returns `true` on one side and `false` on the other. The same issue arises at `μX.Bool × (Unit → SuspensionView[Unit,X;ε])`. The first field is visible even if the function in the second field loops whenever called. [Return examples](../Proof/RecursiveReturn.lean)

Interpret a recursive type by the greatest admissible relation preserved by its body. The inclusion and union below are pointwise over worlds.

```text
σ_μ = (μα.τ)[relationTypeSubst(ζ)]
u = use_{Ξ_ζ,·}(μα.τ)
F(R)(w) = ⟦τ⟧ᵛ_{ζ[α↦(u,σ_μ,R)],w}
⟦μα.τ⟧ᵛ_ζ = ⋃{R | relAdmissible(u,σ_μ,R) ∧ R ⊆ F(R)}
```

For each strictly positive body, prove that `F` preserves inclusion and admissibility, and that the displayed union preserves admissibility, including usage and ownership support. Write `S` for the union. Monotonicity gives `S ⊆ F(S)` and then `F(S) ⊆ F(F(S))`. Thus `F(S)` itself belongs to the union and `S = F(S)`. Substitution gives the same interpretation in both directions of `T-CONV-μ`, including inside another binder. [Fixed point](../Proof/RecursiveRelation.lean) · [Substitution and conversion](../Proof/RecursiveBodies.lean)

A pending operation exposes its current view immediately. A matched resume compares the successor at the smaller index specified by [the suspension rule](#suspensions). Unfolding the result type costs no further credit. The pointwise lifting `laterRel_K(R)(w) = {(v₁,v₂) | Later_K(λw'.(v₁,v₂)∈R(w'))(w)}` remains available for a relation admitted at a specified usage and type. Restrict the pairs to that carrier.

#### Computation types

The three computation types have the following interpretations. `LR-COMP` defines the relation for an effectful computation.

```text
⟦Eff[A]⟧ᶜ_{ζ,w} = EffRel_{ζ,w}(A)
(e₁,e₂)∈⟦Expr[A]⟧ᶜ_{ζ,w}
  iff (reflect e₁,reflect e₂)∈⟦Eff[A]⟧ᶜ_{ζ,w}.
(m₁,m₂)∈⟦Cont[τᵣ,A]⟧ᶜ_{ζ,w}
  iff ∀j≤worldIndex(w).∀w'⪰w[j].∀𝔈₁,𝔈₂.
        ContTestRel_K(ζ,w',𝔈₁,𝔈₂;τᵣ,A)
        ⇒ (reset 𝔈₁[m₁],reset 𝔈₂[m₂])∈EffRel_{ζ,w'}(τᵣ).
```

The continuation clause tests a computation by placing it in a typed source context. `ContTest_K(𝔈;R,A)` holds exactly when `𝔈` is a one-hole source evaluation context, `resetDelimited(𝔈)` holds, and the context has a derivation with hole type `Cont[R,A]` and result type `Cont[R,R]`. Two such contexts pass the relational test when every pair of related returned values gives related results at every remaining index and persistent extension.

```text
ContTestRel_K(ζ,w,𝔈₁,𝔈₂;R,A) iff
  ContTest_K(𝔈₁;R,A) ∧ ContTest_K(𝔈₂;R,A)
  ∧ ∀j≤worldIndex(w).∀w'⪰w[j].∀(v₁,v₂)∈⟦A⟧ᵛ_{ζ,w'}.
      (reset 𝔈₁[pure v₁],reset 𝔈₂[pure v₂])∈EffRel_{ζ,w'}(R).
```

A context derivation is a typing derivation with one computation premise left as its hole; it does not place a computation variable in `Γ`. Every plug above must be closed and well typed at the corresponding `ζ` instance, with the full compatible carriers required by `LR-CIU` and supported by its world. The test relation preserves those premises; it introduces no source function application or new runtime carrier. Compatibility and adequacy remain the `LR-FUND` and `LR-ADEQ` obligations.

A recursive interpretation needs the closure obligations above. A proof by induction on the index also needs to justify every dependency at the current index.

```text
allFormedValueTypes = {τ | ∃Ξ,Γ. Ξ;Γ ⊢ τ valtype}
allFormedComputationTypes = {C | ∃Ξ,Γ. Ξ;Γ ⊢ C comptype}

valueRelationExhaustive(V) iff
  ∀ζ,w. WFRelationEnv_K(ζ) ∧ WF(w)
    ⇒ dom(τ↦⟦τ⟧ᵛ_{ζ,w}) = {τ∈V | ftv(τ)⊆dom(ζ)}

computationRelationExhaustive(CS) iff
  ∀ζ,w. WFRelationEnv_K(ζ) ∧ WF(w)
    ⇒ dom(C↦⟦C⟧ᶜ_{ζ,w}) = {C∈CS | ftv(C)⊆dom(ζ)}
```

#### Contextual values

The logical relation is indexed by the [proof world](#ix1--proof-method-step-indexed-kripke-logical-relation). A program also has an ambient context `c : τ_c`. Its `StepIndex` and its observations of `c` belong to `χ`. For example, the proof world includes only runner memory `Μ` that affects endpoint observations. Internal queue indices and batch layouts stay in the runner.

**Views (`LR-VIEW`).** Two values are related at `View[τ_c,τ_a]` exactly when extraction, duplication, and every related coKleisli extension preserve related unrestricted contexts and one related focus on each side. Test each supplied extension at every remaining index and persistent extension of the proof world. Duplicating a view copies its context. Its nested view retains the original focus with the same usage.

**Requirements (`LR-REQ`).** Two requirements on `τ_c` are related at `w` exactly when `un(τ_c)` holds and they give the same Boolean answer on related contexts at every `w' ⪰ w[j]` with `j ≤ worldIndex(w)`.

**Checked and guarded values (`LR-GUARDED-FOCUS`).** Each of two related `Checked`, `CheckedExpr`, `Guarded`, or `GuardedExpr` values contains a related predicate and one related focus. A read-only `check` borrows the focus under `borrowχ`. A map transfers it once. With `intoView`, success puts the focus in the resulting view and failure returns it in the original carrier. The guarded forms also return a report. [Typing rules for contextual operations](../typing/coeffects.md#ii9--coeffects-comonads-and-commands)

**Forcing and relations.** To form `force(leq,r)`, establish `χ⊢monotone(leq,r)`. Testing the resulting requirement in `c` gives the same answer as testing `r` there. The second equation tests whether acceptance is preserved from `c` to `c'` when the preorder relates them.

```text
forcingHolds(force(leq,r),c) = need(c,r)
forcingMonotoneAt(force(leq,r),c,c')
  iff preorderHolds(leq,c,c') ⇒ (need(c,r) ⇒ need(c',r)).       (LR-FORCE)
```

For `rel = relate(leq,p) : Relation[τ_c,τ_a]`, the premise `χ⊢kripkeStepLaw(leq,p)` permits extension of the object context and weakening of the index. Delaying the relation makes its test true at zero. At the next index it tests the original relation at the preceding index. These equations define observations in the metatheory. In a source term, a contextual carrier can be used only through its declared operations.

```text
preorderHolds(leq,c,c') ∧ holds(rel,c,n,a) ⇒ holds(rel,c',n,a)
n≤m ∧ holds(rel,c,m,a) ⇒ holds(rel,c,n,a).                      (LR-REL)

holds(later rel,c,0,a) = true
holds(later rel,c,n+1,a) = holds(rel,c,n,a).                     (LR-LATER-REL)
```

#### Suspensions

Two values `s₁` and `s₂` of type `SuspensionView[τ_c,τ_a;Δ]` are related at `w` exactly when `τ_c` is unrestricted and one of the following cases holds.

- Both have completed, with related final contexts.
- Both are waiting for the same operation with session transition `ψ`. Their observations and one-shot continuations must be related. The continuations must have the same session transition, and the pair must satisfy `pendingSuccessor_K`.

```text
(∃c₁,c₂. s₁=completed(c₁) ∧ s₂=completed(c₂) ∧ (c₁,c₂)∈⟦τ_c⟧_w)
∨ (∃ψ,op,obs₁,obs₂,k₁,k₂.
    s₁=pending^ψ(op,obs₁,k₁) ∧ s₂=pending^ψ(op,obs₂,k₂)
    ∧ (obs₁,obs₂)∈⟦View[τ_c,param(op)]⟧_w
    ∧ (k₁,k₂)∈⟦(result(op)×τ_c)⊸[Δ]Frontier[τ_c,τ_a;Δ]⟧_w
    ∧ sessCap(k₁)=sessCap(k₂)
    ∧ pendingSuccessor_K(ψ,op,s₁,s₂,w))
```

At index zero the observer can see the pending operation and its view. At a positive index, match each permitted use of the suspension on either side. A resume supplies an answer and context. Ordinary discard requires an identity resource flow, an identity session action and an identity session tail. Exceptional discard uses the named terminal disposition. [Runner eliminations](../realization/runner.md#v3--affine-suspension)

```text
  pendingResume_K[τ_c,τ_a;Δ](ψ,op,s₁,s₂,(v₁,c₁),(v₂,c₂),a,w') iff
    ∃f₁,f₂.
      actionSessCap(s₁)=actionSessCap(s₂)=ψ
      ∧ (v₁,v₂)∈⟦result(op)⟧_{w'}
      ∧ (c₁,c₂)∈⟦τ_c⟧_{w'}
      ∧ leftStep(a) : resumeSusp(s₁,v₁,c₁)=f₁
      ∧ rightStep(a) : resumeSusp(s₂,v₂,c₂)=f₂
      ∧ (f₁,f₂)∈⟦Frontier[τ_c,τ_a;Δ]⟧_{w'}

  pendingDiscard_K(s₁,s₂,a) iff
    discardAdmissible(s₁) ∧ discardAdmissible(s₂)
    ∧ leftStep(a) : discard(s₁) ⇒ consumed(s₁) ∧ releaseFrames(s₁)
    ∧ rightStep(a) : discard(s₂) ⇒ consumed(s₂) ∧ releaseFrames(s₂)

  pendingAbort_K(ψ,s₁,s₂,a,w,w') iff
    ∃R,R',Θ,Θ',Σ,Σ',Μ,Μ',Φ,Φ',Π,P,E,
      d₁,d₂,ρ₁,ρ₂,o₁,o₂.
      runtimePart(w)=(R,Θ,Σ,Μ,Φ)
      ∧ runtimePart(w')=(R',Θ',Σ',Μ',Φ')
      ∧ Σ'=∅
      ∧ actionSessCap(s₁)=actionSessCap(s₂)=ψ
      ∧ leftStep(a) : discard_{d₁}(s₁)
            ⇒ consumed(s₁) ∧ releaseFrames(s₁)
      ∧ rightStep(a) : discard_{d₂}(s₂)
            ⇒ consumed(s₂) ∧ releaseFrames(s₂)
      ∧ ρ₁∈SessionAbortWitness(d₁;Σ,Θ,Φ,Π;Θ')
      ∧ ρ₂∈SessionAbortWitness(d₂;Σ,Θ,Φ,Π;Θ')
      ∧ o₁,o₂∈Obs[P,E]
      ∧ π_ctrl(o₁)=q_out(ρ₁)
      ∧ π_ctrl(o₂)=q_out(ρ₂)
      ∧ o₁ ≈_Obs^Π o₂

```

For `pendingSuccessor_K(ψ,op,s₁,s₂,w)`, take every positive index `j+1 ≤ worldIndex(w)` and every world `u ⪰ w[j+1]`. For each side `i∈{1,2}`, choose an actual finite runner step `D` consuming the fresh suspension `sᵢ` from `runtimePart(u)`. Write `w_D` for its recorded runtime output with `j` credits. A match is a pair `a` with `WorldStep_K(a,u,w_D)` whose step on side `i` is `D`. Choose `D` from the runner semantics before looking for a match. At index zero there are no successor tests.

- **Resume.** Fix the answer and context supplied to `D`. For every peer answer and context with `(v₁,v₂)∈⟦result(op)⟧_{w_D}` and `(c₁,c₂)∈⟦τ_c⟧_{w_D}`, there must be a match satisfying `pendingResume_K[τ_c,τ_a;Δ](ψ,op,s₁,s₂,(v₁,c₁),(v₂,c₂),a,w_D)`.
- **Ordinary discard.** There must be a match satisfying `pendingDiscard_K(s₁,s₂,a)`.
- **Exceptional discard.** There must be a match satisfying `pendingAbort_K(ψ,s₁,s₂,a,u,w_D)`, including its terminal observations and both disposition witnesses. These three obligations define `LR-SVIEW`.

For example, `Throw[Unit] ()` has answer type `⊥`. The runner can expose the operation with a session close in its saved frames. In a world with no terminal disposition, that suspension can remain pending. Replacing the saved close with an empty tail permits ordinary discard. The two tails have the same behavior on every possible answer to the exception. The open frames determine which disposal is legal.

In the finite open-frame fragment, a caller can install a new stack before spending its one use. Ordinary discard then depends on the operation paths in the saved source, including both arms of a branch. When every operation has an answer, a typed stack can test membership of any one word using a fresh end marker. A single path with mixed answer types retains all answerable requests and the first occurrence of each unanswerable one. For two branching callbacks the same discard decision can cover different sets of those words. With one unanswerable label and a shared sequence of answerable requests, the possible positions of the first withdrawal or a normal return characterize ordinary discard, with a separate compulsory disposition. For one withdrawal reason on different finite sequences, retain the prefixes at which a first withdrawal can occur and the furthest first withdrawal on each complete route. Normal return passes every withdrawal on its route. These observations characterize exactly what the same typed stacks can see by ordinary discard. With several withdrawal reasons, each path supplies one test per distinct reason and one for its end. For two discardable callbacks to agree, each test of each path in either callback must match a path in the other. Different old paths can witness different tests of one proposed path. A failed comparison produces a typed stack that distinguishes the callbacks. [Finite characterization](../Proof/MixedWithdrawal.lean)

The separate resume observation compares the actual interaction tree for each answer. Named terminal permissions are explicit inputs to this finite model. [Stack observations](../correspondence.md#discard-after-installing-another-handler) [Checked example](../examples/suspension.lean)

**Indexed suspensions (`LR-ISVIEW`).** At the same object index `j`, two indexed suspensions are related exactly when their underlying suspensions are related.

```text
(indexed(j,s₁),indexed(j,s₂)) ∈ ⟦IndexedSuspensionView[τ_c,τ_a;Δ]⟧_w
  iff (s₁,s₂)∈⟦SuspensionView[τ_c,τ_a;Δ]⟧_w.
```

To resume at `j = j' + 1`, `resumeIndexed` spends one object-level credit and gives the successor frontier index `j'`. The proof separately consumes one authorized `Later_K` step. A call to `resumeTo(leq,indexed(j,s),x,c')` also needs a pending suspension and an extending context `currentWorld(s) ⪯_C c'` (`LR-ISVIEW-MONO`). For example, resuming a pending operation at index one yields a frontier at zero. If it is still pending, a further resume has no reduction at that index. [Indexed resume and completion](../reduction.md#iii11--coeffects-comonads-and-commands)

**Checking completion (`LR-CHECK-COMPLETED`).** A pending suspension answers false. A completed one tests the relation in its final context at the saved object index. The check borrows the suspension and leaves its owner with the same resources.

```text
s=indexed(n,pending(s_p)) ⇒ ¬checkCompletedRelation(s,v,rel)
s=indexed(n,completed(c)) ⇒ (checkCompletedRelation(s,v,rel) iff holds(rel,c,n,v))
un(τ_a) ∧ borrowχ(s,Θ) ⇒ Θ_after=Θ.
```

**Located values (`LR-LOC`).** Two values are related at `Located_r[τ_a]` exactly when both inhabit role `r` and `(v₁,v₂) ∈ ⟦τ_a⟧_w`. Moving a value to a different role requires explicit delegation. [Role locality](../syntax.md#i1--value-types--τ)

#### Effectful computations

`LR-COMP` specifies when `(m₁,m₂) ∈ ⟦Eff[τ]⟧ᶜ_w`. Run the computations with related effect, ownership, session, runner-memory and temporal evidence (`Δ, Θ, Σ, Μ, Φ`). Each visible step must have a matching step in the other run. Match the session actions, keep the remaining ownership compatible, and relate the successor worlds. Returned values of type `τ` must be related.

For an endpoint observation in `Obs[P,E]`, compare progress using `≈_P`. The control components must agree on `ok`, `wouldBlock`, or `errMore`, or both be failures with related payloads. For example, even if two reads report the same byte count, `wouldBlock` on one and `errMore` on the other fail this test. Combining observations from different endpoints requires the admitted merge policy `Π`.

Endpoint preservation inside the relation:

```
(m₁,m₂) ∈ ⟦Eff[τ]⟧ᶜ_w
  ⟹ ∀ visible endpoint step r.
      localObs₁(r) ~ localObs₂(r)
      ∧ sessionObs_Π₁(r,peer) ~ sessionObs_Π₂(r,peer)
      ∧ Θ, Σ, Μ advance by the corresponding EP-* law.        (LR-EP)
```

Fundamental theorem / adequacy route:

```
D : J_K[e]
J_K[e] = Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
           ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
WF_K(J_K[e])        WFRelationEnv_K(ζ)
ftv(T)⊆dom(ζ)        WF(w)
γ₁ ~_{ζ,w}^{Γ|Θ} γ₂
──────────────────────────────────────────                  (LR-FUND)
(e[ζ;γ₁], e[ζ;γ₂]) ∈ ⟦T⟧ᴷ_{ζ,w}
```

For two closed terms of a closed type, adequacy requires both directions of the relation in every well-formed initial world supporting the terms. The CIU argument then compares observations in each closing context. [Adequacy obligation](properties.md#2--soundness)

The relation imposes three restrictions on what a program can obtain from its inputs.

- **Observing a future value (`PM-NO-CLAIR`).** A pure, total, uniform parametric function cannot extract the eventual answer from an arbitrary `SuspensionView`. Its proposed type is `∀τ_c,τ_a,Δ. SuspensionView[τ_c,τ_a;Δ] → τ_a`. Under `LR-SVIEW`, access to that answer requires a step through `▷`.
- **Owning a token (`PM-NO-CLONE`).** Start with disjoint ownership. After every execution step, each token has at most one independently usable owner. Count active values, suspended frames, and transfers in flight. A handoff consumes the sender's claim before the recipient can use it. A borrower who can neither dispose of the token nor transfer it independently adds no owner. Formally, from an admitted initial state, `reachable(C) ⇒ ∀t. ownerOccurrences(C,t) ≤ 1`.
- **Moving a value between roles (`PM-NO-COERCE`).** For `r ≠ r'`, converting `Located_r[τ_a]` to `Located_{r'}[τ_a]` requires explicit session delegation. Both `LR-LOC` and `EP-ROLE` treat that communication as observable.

A recursive function of type `R[κ] → R[κ] × R[κ]` can keep calling itself with its one input. Its type alone promises no returned pair. The prefix invariant also covers that infinite execution. A returning computation started with one token and no source of fresh ownership cannot return two independently usable occurrences of that token. An allocator may return a different token of the same kind.

### IX.1.1  Closure Lemmas, Compatibility, and CIU

The fundamental theorem `LR-FUND` is not primitive: it is the inductive consequence of (a) an environment relation, (b) one compatibility lemma per typing-rule shape, and (c) closure of the computation relation under bind, frame, and Kripke future. The CIU theorem then turns the relation into an equational tool. The clauses below are the stable proof-method ingredients; they introduce no source feature.

Logical environment relation:

```text
RelFrame_K(w,Θ,ω) iff
  WF(w)
  ∧ dom(ω)=dom(Θ)
  ∧ ∀x∈dom(Θ). WF(ω(x))
  ∧ ∀x∈dom(Θ). ∃w_rest. w=ω(x)⊗w_rest
  ∧ ∀x∈dom(Θ). ownership(ω(x))=Θ↾{x}
  ∧ ∀x≠y∈dom(Θ). ownership(ω(x))∩ownership(ω(y))=∅
  ∧ ⊗_{x∈dom(Θ)} ownership(ω(x))=Θ

γ₁ ~_{ζ,w}^{Γ|Θ} γ₂ iff
  WFRelationEnv_K(ζ)
  ∧ ⋃_{x∈dom(Γ)⊎dom(Θ)} ftv((Γ⊎Θ)(x))⊆dom(ζ)
  ∧ dom(γ₁)=dom(γ₂)=dom(Γ)⊎dom(Θ)
  ∧ ∀x∈dom(Γ).
      (γ₁(x),γ₂(x))∈⟦Γ(x)⟧_{ζ,w}
  ∧ ∃ω∈WorldFamily_K.
      RelFrame_K(w,Θ,ω)
      ∧ ∀x∈dom(Θ).
          (γ₁(x),γ₂(x))∈⟦Θ(x)⟧_{ζ,ω(x)}.     (LR-ENV)
```

Thus unrestricted bindings share `w`; each linear or located binding receives one exact disjoint world fragment, and the fragments recombine to all and only the authority in `Θ`.

Basic relational laws of `⟦·⟧_w` and `⟦Eff[·]⟧ᶜ_w`:

```text
Reflexivity under a pointwise reflexive relational environment:
  sourceRelatorLaws_K ∧ reflEnv(ζ,τ)
  ∧ v : τ closed in term variables under Ξ_ζ ∧ support(v[ζ;∅])⊆w
  ⟹ (v[ζ;∅],v[ζ;∅]) ∈ ⟦τ⟧_{ζ,w}.                                 (LR-REFL)

Symmetry under a pointwise symmetric relational environment:
  sourceRelatorLaws_K ∧ symEnv(ζ,τ)
  ⟹ ((v₁,v₂) ∈ ⟦τ⟧_w  ⟺  (v₂,v₁) ∈ ⟦τ⟧_w).                       (LR-SYM)

Transitivity under a pointwise reflexive-transitive relational environment:
  sourceRelatorLaws_K ∧ reflEnv(ζ,τ) ∧ transEnv(ζ,τ)
  ∧ (v₁,v₂),(v₂,v₃) ∈ ⟦τ⟧_w
  ⟹ (v₁,v₃) ∈ ⟦τ⟧_w.                                              (LR-TRANS)

World monotonicity:
  w ⪯ w'  ∧  (v₁,v₂) ∈ ⟦τ⟧_w  ⟹  (v₁,v₂) ∈ ⟦τ⟧_{w'}.              (LR-MONO-WORLD)

Step-credit antitonicity:
  n≤m ∧ (v₁,v₂)∈⟦τ⟧_{w[m]} ⟹ (v₁,v₂)∈⟦τ⟧_{w[n]}.                 (LR-ANTI-STEP)

Later closure:
  P_{τ,v₁,v₂}=λw'.(v₁,v₂)∈⟦τ⟧_{w'}
  P_{τ,v₁,v₂}∈Proposition_K    P_{τ,v₁,v₂}(w)
  ────────────────────────────────────────────────────────────────
  Later_K(P_{τ,v₁,v₂})(w)                                  (LR-LATER-CL)

Computation-indexed closure:
  sourceRelatorLaws_K ∧ reflEnv(ζ,C)
  ∧ m : C closed in term variables under Ξ_ζ ∧ support(m[ζ;∅])⊆w
  ⟹ (m[ζ;∅],m[ζ;∅]) ∈ ⟦C⟧ᶜ_{ζ,w}.                                (LR-CREFL)

  sourceRelatorLaws_K ∧ symEnv(ζ,C)
  ⟹ ((m₁,m₂) ∈ ⟦C⟧ᶜ_w  ⟺  (m₂,m₁) ∈ ⟦C⟧ᶜ_w).                     (LR-CSYM)

  sourceRelatorLaws_K ∧ reflEnv(ζ,C) ∧ transEnv(ζ,C)
  ∧ (m₁,m₂),(m₂,m₃) ∈ ⟦C⟧ᶜ_w
  ⟹ (m₁,m₃) ∈ ⟦C⟧ᶜ_w.                                             (LR-CTRANS)

  w ⪯ w' ∧ (m₁,m₂) ∈ ⟦C⟧ᶜ_w
  ⟹ (m₁,m₂) ∈ ⟦C⟧ᶜ_{w'}.                                         (LR-CMONO-WORLD)

  n≤m ∧ (m₁,m₂)∈⟦C⟧ᶜ_{w[m]}
  ⟹ (m₁,m₂)∈⟦C⟧ᶜ_{w[n]}.                                        (LR-CANTI-STEP)
```

The computation relation is closed under the following rules.

```text
postWorlds_w^σ(m₁,m₂) =
  {w' | ∃j≤worldIndex(w), w₀⪰w[j], v₁,v₂.
    ⟨m₁,m₂,w₀⟩ reaches ⟨pure v₁,pure v₂,w'⟩ by a finite return path}

Bind:
  (m₁,m₂) ∈ ⟦Eff[σ]⟧ᶜ_w
  Each return path yields (v₁,v₂)∈⟦σ⟧_{w'} at its own w'∈postWorlds_w^σ(m₁,m₂).
  At each such return, (e₁[v₁/x₁],e₂[v₂/x₂])∈⟦Eff[τ]⟧ᶜ_{w'}.
  kᵢ = λxᵢ.eᵢ     installing the frames preserves suspension and exit checks
  ──────────────────────────────────────────────────────────────── (LR-BIND)
  (bind m₁ k₁, bind m₂ k₂) ∈ ⟦Eff[τ]⟧ᶜ_w

Frame:
  (m₁,m₂) ∈ ⟦Eff[τ]⟧ᶜ_{w₁}    w = w₁ ⊗ w₂
  ──────────────────────────────────────────                       (LR-CFRAME)
  (m₁,m₂) ∈ ⟦Eff[τ]⟧ᶜ_w   under the unchanged w₂ fragment

Future:
  (m₁,m₂) ∈ ⟦Eff[τ]⟧ᶜ_w    w ⪯ w'
  ──────────────────────────────────────                           (LR-CFUT)
  (m₁,m₂) ∈ ⟦Eff[τ]⟧ᶜ_{w'}

Step:
  For each j≤worldIndex(w) and u⪰w[j], check both current observations,
  returns and pending obligations under LR-COMP after internal evaluation.
  For j>0, test every permitted visible step on either side at u.
  Each test needs a match a with WorldStep_K(a,u,w') and
  (m₁',m₂') ∈ ⟦Eff[τ]⟧ᶜ_{w'} for the two actual successors.
  ──────────────────────────────────────                           (LR-CSTEP)
  (m₁,m₂) ∈ ⟦Eff[τ]⟧ᶜ_w
```

A **return path** follows the operational rules up to the point where the continuation can receive the value. Allow finite internal reductions on either side that preserve the runtime world. They use no visible credit. Match each visible step by `WorldStep_K` and keep its actual output world. Include permitted resumptions and owner events before the return. A saved frame must still satisfy its capture and exit rules even if the computation never returns.

For example, `bind (pure true) (λx. pure x)` returns `true` without I/O. A surrounding bind must check its two bodies at that value. Comparing the bodies only after a visible transition would miss the return. [Exact criterion for the evaluator](../Proof/KernelBind.lean)

Choose each permitted step before choosing its match in `LR-CSTEP`. Include the input and policy tests required by its interface. The peer may match after finite internal work that preserves the runtime world. Keep the observation, divergence and disposition conditions of `LR-COMP` even when no visible action is possible.

For example, one saved frame echoes a Boolean answer. Another always returns `true`. After the caller answers `true`, their successors agree at every remaining depth. The caller can also answer `false`, which distinguishes the two frames in one visible step. [Checked frames and executions](../examples/indices.lean) · [One-step criterion for the evaluator](../Proof/KernelBind.lean)

At a **blocked frontier** (`LR-CWB`), compare progress as well as control, keep the pending obligation in `Φ` and check the residual computations at every permitted successor under `LR-COMP`. For example, two endpoints can both see `wouldBlock` while closing a session, then return opposite Booleans when the retry succeeds. The first observation stays `wouldBlock` in both histories. [Return and retry examples](../Proof/KernelReturns.lean)

`LR-COMPAT` has one case for each typing-rule shape. The table identifies the argument each case needs.

| Case | Source form and proof |
|---|---|
| `COMPAT-VAR`, `COMPAT-LAM` | Look up `x : τ` in the related environments. For `λx.e : τ → σ`, apply the induction hypothesis of `LR-FUND` to the body. |
| `COMPAT-IF` | Relate the evaluations of the conditions. At a matched return their Boolean literals agree, so use the hypothesis for the selected branch. For example, `if b then inl () else inr ()` at `Unit + Unit` distinguishes the two literals using the sum's own tags. |
| `COMPAT-CONV-μ` | Use the same-index equation for the recursive body, substitution and constructor congruence. Carry the related returns through the unchanged computation. |
| `COMPAT-APP`, `COMPAT-BIND` | Apply `LR-BIND` to `e₁ e₂ : σ` or to `bind e k : Eff[τ]`. |
| `COMPAT-OP`, `COMPAT-HANDLE` | For an operation in `Δ`, use §III.3. For a deep or shallow handler, use `RA-HLIN` and `LR-CFRAME`. |
| `COMPAT-POLICY` | Relate a named policy to its `Expr` image using `P-PRES-POLICY-STAGE`, `P-PRES-POLICY-SESSION`, and `P-PRES-POLICY-FRONTIER`. |
| `COMPAT-SESSION-IR` | For a proof-indexed session term, expression, or frame, use `WFHostManifest(H)`, `checkedSessionErase_{Ω,H}`, and `P-PRES-SESSION-SUSP`. |
| `COMPAT-STAGE` | Use `RT-RE` and `RT-ER` for `reify` and `reflect`. |
| `COMPAT-VIEW`, `COMPAT-REQ` | Use `LR-VIEW` to introduce or eliminate a view whose focus is in `Θ`. Use `LR-REQ` for a requirement. |
| `COMPAT-GUARD`, `COMPAT-SVIEW` | Use `LR-GUARDED-FOCUS` for checking, mapping, and `intoView` on `Checked` or `Guarded`. Introducing or eliminating a suspension view uses `LR-SVIEW` and `LR-CSTEP`. |
| `COMPAT-SEND`, `COMPAT-CLOSE`, `COMPAT-RECV` | Sending, selecting, and closing use `LR-EP` at the session frontier `Σ`. Receiving and offering also require `LR-CSTEP`. |
| `COMPAT-LOC`, `COMPAT-OBS`, `COMPAT-RUN` | Use `LR-LOC` for introducing or eliminating a located value, `LR-COMP` for returning or classifying an `Obs[P,E]`, and `S-RUN` for a runner step `μ;c ↦ μ';c'`. |

For `LR-FUND-PROOF`, proceed by structural induction on the typing derivation `D : J_K[e]`. Each case uses the compatibility lemma for its outermost rule. Under exactly the premises of `LR-FUND` above, including the well-formed world and relation environment, coverage of the free type variables, and related closing substitutions, the conclusion is `(e[ζ;γ₁], e[ζ;γ₂]) ∈ ⟦T⟧ᴷ_{ζ,w}`.

CIU equivalence:

```text
sourceBoundary(e) iff
  value(e) ∨ pureReturn(e) ∨ frontier_K(e)

e ⇓_{Obs[P,E]}^{r,Π} o iff
  ∃e_f. e↦*e_f
    ∧ sourceBoundary(e_f)
    ∧ localObs(e_f,r)=o ∈ Obs[P,E]
```

`LR-CIU-CTX` restricts `𝔈_cl` to the source evaluation contexts generated in §I.12. Plug the term into the context and close it before realization. Runner frames, expression-machine frames, configurations, and target frames belong to later stages. Paired observations use `SessPair_K` from §5 and require no parallel context constructor in the source.

```text
  D_i : Γ | Θ ⊢ e_i @ r : T | Δ ▷ Θ'
          ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π_s             for i∈{1,2}
  ftv(T) ∪ ⋃_{x∈dom(Γ)⊎dom(Θ)} ftv((Γ⊎Θ)(x)) = ∅

  e₁ ≈ciu e₂ iff
    ∀γ,𝔈_cl,τ_o,Δ_o,χ_o,Σ_o,Σ_o',Μ_o,Φ_o,P,E,Π_o.
      [ closing_K(γ;Γ|Θ)
        ∧ ∀i∈{1,2}.
            ∅ | · ⊢ 𝔈_cl[e_i[γ]] @ r : Eff[τ_o] | Δ_o ▷ ·
              ; χ_o ; (Σ_o⇒Σ_o') ; Μ_o ; Φ_o ; Π_o ]
      ⇒ ∀(i,j)∈{(1,2),(2,1)}. ∀o_i.
           𝔈_cl[e_i[γ]] ⇓_{Obs[P,E]}^{r,Π_o} o_i
           ⇒ ∃o_j. 𝔈_cl[e_j[γ]] ⇓_{Obs[P,E]}^{r,Π_o} o_j
                    ∧ o_i ≈_Obs^Π_o o_j.                           (LR-CIU)

CIU soundness:

  ∀γ. closing_K(γ;Γ|Θ) ⇒
    ∀w_init. WF(w_init) ∧ support(e₁[γ])∪support(e₂[γ])⊆w_init
      ⇒ ∀(i,j)∈{(1,2),(2,1)}.
           (e_i[γ],e_j[γ]) ∈ ⟦T⟧ᴷ_{∅,w_init}
  ⟹ e₁ ≈ciu e₂.                                                    (LR-CIU-SOUND)

Scoped reverse direction:

  (∀γ. closing_K(γ;Γ|Θ) ⇒ e₁[γ],e₂[γ]∈F_fin)
  ∧ ciuDefinable(T,F_fin) ∧ e₁≈ciu e₂
  ⟹ ∀γ. closing_K(γ;Γ|Θ) ⇒
       ∀w_init. WF(w_init) ∧ support(e₁[γ])∪support(e₂[γ])⊆w_init
         ⇒ (e₁[γ],e₂[γ]) ∈ ⟦T⟧ᴷ_{∅,w_init}.              (LR-CIU-COMP)
```

`LR-CIU-SOUND` uses `LR-CFRAME` and `LR-COMPAT`. After closing the terms, its premise ranges over every supported initial world, including every proof index for the same runtime state. The proof can choose an index large enough for the particular finite observation made by a closing context. This is also the quantifier used by [`P-ADEQ`](properties.md). Its converse requires `ciuDefinable(T,F_fin)`. At the closed type `T`, the finite logical relation must be biorthogonally closed, and a closing context must represent each observation that the argument needs.

Adequacy chain rebuilt from these lemmas:

```text
LR-FUND-PROOF at closed T with relation environment ∅
  ∧ (∀w_init. WF(w_init) ∧ support(e₁)∪support(e₂)⊆w_init
      ⇒ ∀(i,j)∈{(1,2),(2,1)}. (e_i,e_j)∈⟦T⟧ᴷ_{∅,w_init})
  ⇒ LR-CIU-SOUND                                                   (CIU step)
  ⇒ endpoint-control-aware barbed congruence                       (LR-OBS-CONG)
  ⇒ contextual equivalence                                         (LR-ADEQ)
```

For the finite endpoint language, Koto can calculate a sufficient observation depth from the programs. Count a successful poll as one round and observe the currently offered action or returned value after each test. Agreement through the smaller of the two maximum action depths decides agreement on every finite test. For every bound $n$, two well-typed endpoints can receive Unit $n$ times, close their session, and first reveal different results at round $n+1$. The host interpretation permits arbitrary legal replies and delivery of outstanding loan completions. The full calculus still requires its own context compatibility and adequacy proofs. [Finite-depth theorem](../Proof/ObservationDepth.lean) · [Host semantics](../Proof/EndpointBehavior.lean)

Each closure law has a specific limit.

| Law | What an application of the law preserves |
|---|---|
| `LR-BIND` (`NEG-BIND`) | Visible endpoint steps keep their order. |
| `LR-CFRAME` (`NEG-FRAME`) | Disjoint parts of `Θ` owned by different roles stay separate. |
| `LR-MONO-WORLD` (`NEG-WORLD`) | An obligation already discharged in `Φ` stays discharged. |
| `LR-ANTI-STEP` (`NEG-ANTI`) | Weakening the step index can only decrease or preserve proof credit `n`. |
| `LR-LATER-CL` (`NEG-LATER`) | Eliminating `▷` requires a named rule for a physical step, later credit, or time receipt. |
| `LR-CIU` (`NEG-CIU`) | Equivalence holds in exactly the contexts allowed by §§III–V. Those contexts exclude implicit cross-role coercion and endpoint cloning. |

### IX.2  Metatheory Surface: Soundness, Composability, Scoped Completeness

The [kernel](../kernel.md) combines local evaluation in the λ-calculus with linear session communication and algebraic effects and handlers. A runner interprets the operations through a comodel. Each endpoint sees the nonblocking observation `Obs[P,E]`. Values in `Γ` may be duplicated. Sending a representation of an endpoint, token, or buffer leaves its ownership obligations in force. Moving its authority to another role requires an explicit session step.

**Source preservation (`S-SRC-PRES`).** A source step preserves the result type and accounts for the change in ownership.

```text
Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'  ∧  e ↦ e'
⟹ ∃Θ''. declaredAuthorityFlow(Θ,Θ'')
     ∧ Γ | Θ'' ⊢ e' @ r : T | Δ ▷ Θ'
```

**Source progress (`S-SRC-PROG`).** Supply the values and resources named by a well-formed judgment, using a typed closing assignment `γ` in a compatible input world. For the resulting term `u = e[γ]`, the conclusion of `P-PROG` is

```text
value(u) ∨ pureReturn(u) ∨ (∃u'. u ↦ u') ∨ frontier_K(u)
```

For example, `wouldBlock` leaves evaluation suspended at a runner boundary. A claim of eventual progress must give the fairness assumptions in `Φ`, a persistent world refinement `w ⪯ w'`, and a subsequent runtime transition `WorldStep_K(a,w',w'')`. [Progress rule](properties.md#2--soundness)

**Endpoint observations (`S-OBS`).** Every realized visible step produces an `Obs[P,E]`. Its control component obeys the endpoint rules in §§VIII.1–10. Its progress component combines with other progress using the declared monoid operation `⊕_P`. [Endpoint control](sessions-outcomes.md#viii--endpoint-control-algebra)

**Runner realization (`S-RUN`).** If the initial runner memory represents the current resources, session state, and expression, the resulting memory must represent the resources and session state at the observed frontier.

```text
μ ~ abs(Θ,Σ,ξ)
∧ μ ; c ⊢_Μ stepObserve(c,ξ) ⇓ f ; μ'
⟹ ∃Θ_f,Σ_f. μ' ~ abs(Θ_f,Σ_f,f)
```

Composability is the preservation of the same judgments under the three canonical products:

```text
C-TERM := P-COMP-TERM
C-SESS := P-COMP-SESS over SessPair_K and ⊗_Σ / ⊗_Obs^Π
C-RUN  := P-COMP-RUN ∧ P-COMP-RUN-CTRL over ⊗_Μ / ⊗_Φ / ⊗_run / ⊗_R
```

The [formal properties](properties.md) give the defining premises and full conclusions. These aliases introduce no prose-level parallel, runner, temporal or observation operators.

Handler and middleware composition are admissible only when their operation footprints and frontier ownership respect §III.3, §III.4, §V.3, and §XII: deep handlers rewrap continuations; shallow handlers expose one frontier; generic handlers exclude `SessionOps` and `ioxControlOp`; only indexed session rules or dedicated policy rules may discharge those operation families.

The specification sets four distinct obligations for the finite fragments.

- **Equations (`K-EQ`).** In the finite first-order algebraic-effect fragment, derive semantic equalities using the handler, monad, and comonad laws and the admitted endpoint-control policies.
- **Expressiveness (`K-EXP`).** Embed every finite, well-formed first-order linear protocol over a finite declared signature `Σ_name`. The embedding may use effects, sessions, resources in `Θ`, and observations in `Obs[P,E]`.
- **Projection (`K-PROJ`).** For a finite, well-formed projectable global type `G`, each participant's `proj(G,r)` must be defined and satisfy duality wherever the protocol requires it.
- **Full abstraction (`K-FA-SCOPED`).** For the finite first-order linear guarded fragment, denotational equality must coincide with contextual equivalence. Higher-order handlers, changing participants, replication, and fair infinite services require their own logical preorders, may/must/fair tests, or temporal arguments.

The [completeness rules](properties.md#3--completeness-boundary) state the precise hypotheses. All four obligations retain the restrictions on future observation, ownership, and delegation described above. Runner memory belongs in `Μ` and cannot occur in `τ`, `Δ`, `Θ`, or `χ`. Endpoint observations keep both their payload and their control.

### IX.3  Observational Equivalence and Adequacy Checkpoints

Koto contextual equivalence observes endpoint-facing communication plus nonblocking control, not raw runner state:

```text
α ::= τ
    | r:send(c,v)
    | r:recv(c,v)
    | r:select(c,ℓ)
    | r:offer(c,ℓ)
    | r:close(c)
    | r:obs(c, Obs[P,E])
    | r:return(v, Obs[P,E])                                  (OBS-LABEL)
```

The following data are intentionally quotiented away: raw queue indices, ring layout, batching boundaries, private runner structs, and proof artifacts used only for guardedness. The observable boundary is endpoint-facing, control-aware, and runner-abstract.

Equivalence ladder:

```text
Endpoint-control Mealy bisimilarity
  ⇒ session-aware endpoint-control bisimulation
  ⇒ endpoint-control-aware barbed congruence
  ⇒ contextual equivalence.                                  (EQ-LADDER)
```

Endpoint-control Mealy states have the canonical coalgebraic shape:

```text
finite(Δ_a)
δ_M : X → I → Eff[Obs[P,E] × X] | Δ_a                       (EQ-MEALY)
```

where `δ_M` is the typed transition coalgebra, `X` is typed configuration state modulo administrative detail, `I` is the context observation demand, and `Δ_a` is the finite declared row of actions available to the machine.

Adequacy checkpoints:

```text
Denotational adequacy:
  denotational equality in the guarded effectful model
  ⟹ same observable Koto behavior.                            (ADEQ-DEN)

Bisimulation adequacy:
  x ∼OM y
  ⟹ x ≈barb^O y.                                             (ADEQ-BISIM)

Contextual soundness:
  x ≈barb^O y
  ⟹ x ≈ctx y.                                                (ADEQ-CTX)

Finite-fragment full abstraction:
  x,y ∈ F_fin
  ⟹ (⟦x⟧ = ⟦y⟧ ⇔ x ≈ctx y).                              (ADEQ-FA-FIN)
```

Here `F_fin` is exactly the fragment predicate declared by the [kernel in §4](../kernel.md#4--metatheoretic-contract) and restated in [§3 of the formal properties](properties.md#3--completeness-boundary). This checkpoint does not define a weakened or alternate fragment.

Outside `F_fin`, the canonical target is not one global symmetric theorem. Asynchronous protocols use equivalence modulo valid reordering; guarded infinite services use bisimulation-up-to and liveness-sensitive preorders; replication or dynamic participation use may/must/fair testing or refinement.
