# Koto Reduction

## Reading a reduction

A reduction tells how one term steps to the next. The rules below define substitution, function application, recursion, sequencing and congruence. For example, `bind (pure true) (λx. pure x) ↦ pure true` substitutes the returned value for `x`. Other rules describe what happens when a handler intercepts an operation, which effects remain pending under deep and shallow handlers, and how delimited control and staging interact with the runner. Each named policy must support both `reify` and `reflect`. An equation that depends on the continuation must state when it applies.

Session operations, `iox` control handlers, coeffect commands, and indexed observations have their own reductions. Every well-typed endpoint join must reduce under its policy. When source evaluation reaches an unhandled operation, it exposes the request. The runner rules describe how a suspended computation can resume. Every step must preserve the kernel judgment and its distinctions among effects, ownership, context, and runner memory. In particular, `ok`, `wouldBlock`, and `errMore` remain distinct. A rule must account for any coercion, resource transfer, scheduling decision, use of runner memory, or claim of completion.

## III  REDUCTION RULES  e ↦ e'

`aff(v)` is a typing-derivation annotation witnessing at-most-once placement of `v` in `Θ`; it is not a source constructor and has no independent step.

### III.0  Reduction Meta-Notation

| Judgment | What takes a step |
|---|---|
| `e ↦ e'` | A source term takes one step. |
| `e ↦_η e'` | A source step uses the explicit environment `η = ⟨Γ, Θ, Δ, χ, Σ, Μ, Φ, Π, r⟩`. |
| `e ↦* e'` | The source takes zero or more steps. |
| `ξ ↦_Expr ξ'` | A staged expression takes one step. |
| `μ ; c ⊢_Μ s ⇓ r ; μ'` | The runner realizes one step and returns a result and the updated memory. |
| `J_K[e] ↦K J_K[e']` | A step preserves the components of the full Koto judgment. |

A rule's premises include its side conditions `side(R)`. For example, `residualEffectsNamed(Δ,Δ')` requires compatible effect rows with a single signature for each retained label. The predicate `nf_K(e)` covers values, pure returns, and explicit frontiers. At `frontier_K(e)`, evaluation exposes an unhandled operation or another declared boundary.

`𝔈[e]` plugs term `e` into the hole of evaluation context `𝔈`. `resetDelimited(𝔈)` requires that no other reset intervene between the hole and its delimiter. The contexts `𝔈_d^op[e]` and `𝔈_s^op[e]` extend to a deep or shallow delimiter, respectively, without crossing a handler for `op`.

`↦` never allocates runner memory, consumes hidden ownership, advances a session frontier implicitly, or quotients endpoint control. Those changes are visible in `↦K` through `Θ`, `Σ`, `Μ`, `Φ`, and `Π`.

Evaluation contexts are deterministic and left-to-right. [§I.12 of the syntax](syntax.md) gives their single complete grammar. This section declares only the handler-delimited subsorts used below.

```text
𝔈_d^op = 𝔈_s^op =
  {𝔈 | 𝔈 contains neither an inner `handle - with h` with op∈ops(h)
                       nor an inner `handleShallow - with h_s` with op∈ops(h_s)}
```

To find the handler for `op`, start at the operation and work outward through the context `𝔈`. Pass over handlers for other operations and keep them in the captured context. Stop at the first handler with a clause for `op`. Both context definitions above use this same search. Their subscripts identify the kind of enclosing handler. On resumption, a deep handler is reinstalled around the captured code. A shallow handler resumes that code outside its delimiter.

`K-SOURCE` and `K-RUNNER` show how a source step and a runner step, respectively, appear in the full judgment.

```text
J_K[e] =
  Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
    ; χ ; Σ ; Μ ; Φ ; Π

e ↦ e'
Γ | Θ ⊢ e' @ r : T | Δ' ▷ Θ'
WF_K(Γ | Θ ⊢ e' @ r : T | Δ' ▷ Θ'
       ; χ ; Σ ; Μ ; Φ ; Π)
(Δ'=Δ ∨ residualEffectsNamed(Δ,Δ'))
ctrl(localObs(e',r))∈Ctrl[E]
─────────────────────────────────────────────────────────────── (K-SOURCE)
J_K[e] ↦K
  Γ | Θ ⊢ e' @ r : T | Δ' ▷ Θ'
    ; χ ; Σ ; Μ ; Φ ; Π

μ ; c ⊢_Μ stepObserve(c, ξ) ⇓ r_frontier ; μ'    value(c)
─────────────────────────────────────────────────────────────── (K-RUNNER)
J_K[𝔈[stepObserve(c, ξ)]] ↦K J_K[𝔈[frontier(r_frontier)]]
  where only Μ changes from μ to μ'

μ ; c ⊢_Μ stepObserveIndexed(c,n,ξ) ⇓ indexAt(n,f) ; μ'    value(c)    value(n)
─────────────────────────────────────────────────────────────── (K-RUNNER-INDEX)
J_K[𝔈[stepObserveIndexed(c,n,ξ)]] ↦K J_K[𝔈[indexAt(n,f)]]
  where only Μ changes from μ to μ'
```

In `K-SOURCE`, read the judgment on the right as the judgment for `e'` after one step. It keeps the same type, role, input and output resource rows, context, session transition, runner memory, temporal obligations, and policy. If the effect row changes, the rule must identify the effects that remain. The displayed premises give the whole rule. In particular, `WF_K` requires the resulting judgment to respect the distinctions among its components. [Well-formed judgments](metatheory/properties.md)

To apply `K-SOURCE`, first derive the typing of the reduct from the original derivation and the ordinary reduction. The rule takes that typing as a premise. Invoking it alone cannot establish [source preservation](metatheory/properties.md#2--soundness). At a runner step, the evaluation context identifies the active request. Its frames remain outside the suspension. The runner returns its result to that same hole, using the memory transition of the single observation even for an indexed request.

A source term is in normal form when it is a value, a pure return, or one of the frontiers listed below.

```text
nf_K(e) iff value(e) ∨ pureReturn(e) ∨ frontier_K(e)

frontier_K(e) iff
  e = 𝔈[perform op(v)] and op is unhandled in the active Δ-coverage
  ∨ e = 𝔈[shift (λk.e')] and 𝔈 has no enclosing reset
  ∨ e = ξ for some well-typed Expr representation ξ
  ∨ e = 𝔈[stepObserve(c,ξ)] and value(c)
  ∨ e = 𝔈[stepObserveIndexed(c,n,ξ)] and value(c) and value(n)
  ∨ e = 𝔈[resumeTo(leq,s,x,c')] and currentIndex(s) = 0
  ∨ e = match_o o {...} and o is not in Ctrl[E] normal form
```

An observation reaches the runner with a staged expression `ξ` in the active hole of the [evaluation context](syntax.md#i12--evaluation-contexts--𝔈). For example, `(stepObserve((),ξ),())` waits for the runner with the right operand saved. In `(e,stepObserve((),ξ))` the second operand can expose its observation only after `e` becomes a value. The context stays in place across the boundary. Only the runner rules below can supply the observation and update memory. [Progress for products](Proof/RunnerBoundary.lean)

No frontier invents `timeout`, `cancelled`, `closed`, or `finalized` as a top-level `Ctrl[E]` constructor.

### III.1  β-Reduction and Structural Substitution

```
(λx:τ. e) v                           ↦  e[v/x]        (β)
let x = v in e                         ↦  e[v/x]        (β-LET)
let (x,y) = (v₁,v₂) in e              ↦  e[v₁/x,v₂/y]  (β-LET-PAIR)
π₁ (v₁, v₂)                           ↦  v₁             (β-π₁)
π₂ (v₁, v₂)                           ↦  v₂             (β-π₂)
case (inl v) {inl x→e₁; inr y→e₂}    ↦  e₁[v/x]       (β-CASE-L)
case (inr v) {inl x→e₁; inr y→e₂}    ↦  e₂[v/y]       (β-CASE-R)
if true then e₁ else e₂               ↦  e₁             (β-IF-TRUE)
if false then e₁ else e₂              ↦  e₂             (β-IF-FALSE)
(Λα. v) [τ]                            ↦  v[τ/α]        (β-TYPE)
(Λα <: F[α]. v) [τ]                    ↦  v[τ/α]
  when Ξ;Γ ⊢ τ ⊧ F                                    (β-TYPE-F)
F = fix (λf. λx:σ. e)
F v                                    ↦  e[F/f, v/x]  (β-FIX)
```

All substitutions are capture-avoiding and respect linear variables in `Θ`. At a use typed by one of the four guarded `check` borrow rules, substitution projects the saved policy. For a constructed value the equations are

```text
check(x,c)[guardReq(r,v)/x]      = need(c,r)
check(x,c)[guardReqExpr(q,v)/x]  = needExpr(c,q)
check(x,c)[guardRule(h,v)/x]     = checkRule(c,h)
check(x,c)[guardRuleExpr(h,v)/x] = checkRuleExpr(c,h)
```

The guard fields are already values. The context argument is evaluated at the original inspection site. In a simultaneous substitution the other bindings also act on that argument. Substituting an owned name `y` for `x` transfers the borrow premise to `y`. Consuming uses receive the whole substituted value. For example, binding `x = guardReq(r,ballot)` in `let passed = check(x,c) in x` leaves `let passed = need(c,r) in guardReq(r,ballot)`. The guard test retains its result and the return carries the ballot once. [Borrow rules](typing/coeffects.md#ii9--coeffects-comonads-and-commands) · [Substitution proof](Proof/GuardRead.lean)

The two substitutions in `β-FIX` are simultaneous. Both replace variables with values, including when a use occurs under `Λ` or in `pure`. The recursive closure itself is a value. One application counts as one unfolding at its source site. Recursive type unfolding is the guarded meta-equality `≡_μ`; recursive session inspection uses `head_μ`. Neither introduces an undeclared source term or an unbounded eager reduction.

### III.2  Monad Laws

```
bind (pure v) (λx. e)                  ↦  e[v/x]         (M-LEFT)
rightUnitAdmissible(m)
────────────────────────────────────────────────────────  (M-RIGHT)
bind m pure                            ≅  m
assocAdmissible(m,f,g,χ,Φ)
────────────────────────────────────────────────────────  (M-ASSOC)
bind (bind m f) g                      ≅  bind m (λx. bind (f x) g)
map (pure v) f                         ↦  let x = f v in pure x
  where x is fresh                                      (M-MAP)
then (pure v) n                        ↦  n              (M-THEN)
```

`M-LEFT` substitutes the returned value directly into the scoped body. For example, `bind (pure true) (λx. pure fd)` steps to `pure fd` while the continuation owns `fd` under the resource premise of `T-BIND`.

`M-RIGHT` and `M-ASSOC` are conditional observational equations, not oriented source rewrites. Their witnesses exclude continuation-sensitive inspection or redirection of the moved return/continuation boundaries and preserve the same `Δ`, `Θ`, `χ`, `Σ`, `Μ`, `Φ`, `Obs`, and `Π` frontiers.

`M-MAP` evaluates the application before constructing `pure`; `pure (f v)` is not a term unless `f v` has already been replaced by its value. The same rules apply to the fixed-answer `Cont` sequencing rules in §II.6.

Administrative sequencing congruence:

```text
m ↦ m'
───────────────────────────────                         (M-BIND-CONG)
bind m f ↦ bind m' f

m ↦ m'
───────────────────────────────                         (M-MAP-CONG)
map m f ↦ map m' f

m ↦ m'
───────────────────────────────                         (M-THEN-CONG)
then m n ↦ then m' n
```

### III.3  Deep Effect Handling

```
handle (pure v) with {return x→eᵣ; …}
  ↦  eᵣ[v/x]                                            (H-RETURN)

handle 𝔈[perform op(v)] with h
  ↦  eᵢ[v/pᵢ, κ[handle 𝔈[□] with h]/kᵢ]                (H-PERFORM)
     where h = {…; op(pᵢ,kᵢ)→eᵢ; …}
     and 𝔈∈𝔈_d^op

κ[C] v ↦ C[pure v]                                      (H-RESUME)
```

The capture transfers the context at this occurrence into one affine claim. `H-RESUME` consumes it. The open derivation in [`T-CAPTURE`](typing.md#ii1--core) supplies the typing of the right-hand side under value substitution. If `op ∉ dom(h)`, it remains a residual effect frontier under the visible handler context:

```text
op ∉ dom(h)
─────────────────────────────────────────────────────────────── (H-FRONTIER)
frontier_K(handle 𝔈_d^op[perform op(v)] with h)
```

### III.4  Shallow Effect Handling

```
handleShallow (pure v) with {return x→eᵣ; …}
  ↦  eᵣ[v/x]                                            (HS-RETURN)

handleShallow 𝔈[perform op(v)] with h_s
  ↦  eᵢ[v/pᵢ, κ[𝔈]/kᵢ]                                 (HS-PERFORM)
     where h_s = {…; op(pᵢ,kᵢ)→eᵢ; …}
     and 𝔈∈𝔈_s^op
```

The deep-handler fixed point is a guarded Meta_K equation, not a source `fix` term. For a deep handler `h = {return x→eᵣ; opᵢ(pᵢ,kᵢ)→eᵢ}_{i∈I}`, define:

```text
deepStep(h) =
  { return x → eᵣ
  ; opᵢ(pᵢ,k_s) → eᵢ[reinstall(k_s,deepStep(h))/kᵢ] }_{i∈I}

reinstall(κ[C],h_s) = κ[handleShallow C[□] with h_s]
deepFix(h,m) = handleShallow m with deepStep(h)          (DEEP-FIX-EQ)
handle m with h ≅ deepFix(h,m)                           (DEEP-FIX)
```

Each recursive occurrence is guarded by capture at an operation frontier. The meta-operation `reinstall` moves the existing one-shot claim into the extended context. Its open derivation includes the added shallow delimiter, which determines the new result type, latent effects and residual session work. The delimiter holds the same handler definition. Its operation clauses are inspected at the next matching frontier. Invocation plugs the answer into the extended context once. Both sides of `DEEP-FIX` use the deep clause's interface, including its discard premise.

Uncovered shallow operations are residual frontiers, not hidden scheduler events:

```text
op ∉ dom(h_s)
─────────────────────────────────────────────────────────────── (HS-FRONTIER)
frontier_K(handleShallow 𝔈_s^op[perform op(v)] with h_s)
```

### III.5  Delimited Control

```
reset (pure v)                         ↦  pure v         (D-RESET)
reset 𝔈[shift (λk. e)]                ↦  e[κ[reset 𝔈[□]]/k]
                                                          (D-SHIFT)
     where resetDelimited(𝔈)
```

### III.6  Reify, Reflect, and Expr Bridge

The staging reductions are the source-facing rules of the [runner](realization/runner.md). They do not allocate `Μ`. Allocation appears only in the runner realization judgment.

```text
reify(pure v)               ↦ ExprPure(v)                       (R-PURE)
reify(bind m f)             ↦ ExprBind(ξ,defun(f))             (R-BIND)
reify(map m f)              ↦ ExprMap(ξ,MapFrame(f))           (R-MAP)
reify(then m n)             ↦ ExprThen(ξ,ξ')                   (R-THEN)
reify(perform op(v))        ↦ ExprEffect(op,v)                 (R-PERFORM)
  when op∉SessionOps
reify_D(a)                  ↦ ExprEffect^ψ(op,v)             (R-SESSION)
  when D derives a∈{send,recv,close,select_l,select_r},
       action(D)=(op,v), and transformer(D)=ψ
reify_D(elabΣ_D(a))         ↦ ExprEffect^ψ(op,v)       (R-SESSION-ADMIN)
  under the same certified non-Offer action derivation D
reify_D(offer_D)            ↦ OfferExpr_D                      (R-OFFER)
reify_D(elabΣ_D(offer_D))    ↦ OfferExpr_D                (R-OFFER-ADMIN)
reify(handle m with h)      ↦ ExprHandle(ξ,h)                  (R-HANDLE)
reify(handleShallow m with h_s) ↦ ExprHandleStep(ξ,h_s)        (R-HANDLE-S)
reify(ReturnPolicy_{τ_e}(m))
  ↦ ExprReturnPolicy_{τ_e}(ξ)                           (R-POLICY-RETURN)
reify(YieldPolicy_{τ_e}(y,m))
  ↦ ExprYieldPolicy_{τ_e}(y,ξ)                          (R-POLICY-YIELD)
reify(BackoffPolicy_{τ_e}(b,m))
  ↦ ExprBackoffPolicy_{τ_e}(b,ξ)                        (R-POLICY-BACKOFF)

reflect(ExprPure v)          ↦ pure v                           (F-PURE)
reflect(ExprBind(ξ,φ))      ↦ bind (reflect ξ) (refun φ)      (F-BIND)
reflect(ExprMap(ξ,MapFrame f)) ↦ map (reflect ξ) f           (F-MAP)
reflect(ExprThen(ξ,ξ'))    ↦ then (reflect ξ) (reflect ξ') (F-THEN)
reflect(ExprEffect(op,v))    ↦ perform op(v)                    (F-PERFORM)
  when op∉SessionOps
reflect(ExprEffect^ψ(op,v)) ↦ actionΣ(op,v,ψ)             (F-SESSION)
  when op∈SessionOps\{sess::Offer} and actionΣ(op,v,ψ)↓
reflect(OfferExpr_D)         ↦ offer_D                          (F-OFFER)
reflect(ExprHandle(ξ,h))   ↦ handle (reflect ξ) with h          (F-HANDLE)
reflect(ExprHandleStep(ξ,h_s))
  ↦ handleShallow (reflect ξ) with h_s                     (F-HANDLE-S)
reflect(ExprReturnPolicy_{τ_e}(ξ))
  ↦ ReturnPolicy_{τ_e}(reflect ξ)                     (F-POLICY-RETURN)
reflect(ExprYieldPolicy_{τ_e}(y,ξ))
  ↦ YieldPolicy_{τ_e}(y,reflect ξ)                    (F-POLICY-YIELD)
reflect(ExprBackoffPolicy_{τ_e}(b,ξ))
  ↦ BackoffPolicy_{τ_e}(b,reflect ξ)                  (F-POLICY-BACKOFF)
reflect(ExprUnwind(ξ,φ))  ↦ bind (reflect ξ) (refun φ)      (F-UNWIND)
```

`D`, `OfferExpr_D`, and `offer_D` are the proof-relevant §VII.3 forms. Their indices remain through source reduction and erase only at the runner boundary; target emission instead requires `checkedSessionErase_{Ω,𝓗}` from §VI.2. The policy clauses preserve the dedicated source forms instead of reconstructing a generic handler.

Each structural reification rule containing `m` has the finite premise `(D_m,m) ⇓_stage ξ`; `R-THEN` also requires `(D_n,n) ⇓_stage ξ'`. The subderivations retain their exact carriers. Staging evidence is defined in [§IV.0](realization/runner.md#iv0--staging-domains); it produces actual Expr nodes, never embeds an unevaluated `reify` call inside a constructor.

Roundtrips normalize representation and add no operational plane:

```text
reify (reflect ξ)   ↦* nf_E(ξ)                         (RT-RE)
canonical(ξ)        ⇒ nf_E(ξ)=ξ
reflect (reify m)   ≅  m                                (RT-ER)
```

`nf_E` is the canonical Expr normalizer. `≅` is observational equivalence over closing contexts and `Obs[P,E]`.

### III.7  Congruence

```
     e ↦ e'
───────────────                                          (CONG)
  𝔈[e] ↦ 𝔈[e']
```

The [notation ledger](notation.md) declares the `𝔈` sort. [§I.12 of the syntax](syntax.md) defines its grammar. The failure-payload set remains the distinct meta-variable `E`.

### III.8  Session-Effect Elaboration

Session syntax elaborates only under its §VII.3 derivation. The operation then reduces through handlers and `Σ`; elaboration only removes surface sugar.

```text
D:J^Σ(a), transformer(D)=ψ
──────────────────────────────────────────────────────────── (S-ELAB)
a ↦ elabΣ_D(a)
```

Session-progress reduction is the `↦K` lift of those operation steps:

```text
head_μ(Σ @ r) = !τ.S       v : τ       sessionCtrl(r,send(v))=ok
─────────────────────────────────────────────────────────────── (K-SEND)
J_K[perform^ψ sess::Send[τ](v)] ↦K J_K[pure ()] with Σ @ r := S

head_μ(Σ @ r) = ?τ.S       receive_Σ(r) = v : τ
sessionCtrl(r,recv)=ok
─────────────────────────────────────────────────────────────── (K-RECV)
J_K[perform^ψ sess::Recv[τ](())] ↦K J_K[pure v] with Σ @ r := S

head_μ(Σ @ r) = end       sessionCtrl(r,close)=ok
─────────────────────────────────────────────────────────────── (K-CLOSE)
J_K[perform^ψ sess::Close(())] ↦K J_K[pure ()] with Σ := Σ\{r}

head_μ(Σ @ r) = S₁ ⊕ S₂       sessionCtrl(r,select_l)=ok
─────────────────────────────────────────────────────────────── (K-SEL-L)
J_K[perform^ψ sess::SelectL(())] ↦K J_K[pure ()] with Σ @ r := S₁

head_μ(Σ @ r) = S₁ ⊕ S₂       sessionCtrl(r,select_r)=ok
─────────────────────────────────────────────────────────────── (K-SEL-R)
J_K[perform^ψ sess::SelectR(())] ↦K J_K[pure ()] with Σ @ r := S₂

head_μ(Σ @ p) = S₁ & S₂       branch_Σ(p) = l
sessionCtrl(p,offer)=ok
─────────────────────────────────────────────────────────────── (K-OFFER-L)
J_K[perform^ψₒ sess::Offer(())] ↦K J_K[pure (inl ())] with Σ @ p := S₁

head_μ(Σ @ p) = S₁ & S₂       branch_Σ(p) = r
sessionCtrl(p,offer)=ok
─────────────────────────────────────────────────────────────── (K-OFFER-R)
J_K[perform^ψₒ sess::Offer(())] ↦K J_K[pure (inr ())] with Σ @ p := S₂
```

```text
sessionCtrl(r,a) ∈ {wouldBlock,errMore} ∪ {fail(e) | e∈E}
─────────────────────────────────────────────────────────────── (K-SESS-FRONTIER)
Σ_after = Σ_before ∧ frontier_K(perform^ψ sess::a)
```

A target adapter that resumes on `errMore` is admissible for a session-bearing suspension only when `actionSessCap(s)=id_Σ`; otherwise its dispatcher profile must exclude `errMore`. No non-`ok` classification advances the role-local frontier.

Removing `r` records a closed role-local endpoint. It is a session-plane transition, not a `Ctrl[E]` constructor. `sess::Offer` carries `Unit` and returns the selected `Unit+Unit` branch. The branch computations remain in the source `bind`; they are never operation payload or runner memory.

### III.9  Endpoint-Control Reduction

The join rules below apply under the `OutcomeJoinWitness_Π[τ_e]` carried by `T-JOIN`.

```
match_o ok         {ok→e₁; wb→e₂; more→e₃; fail x→e₄}
  ↦  e₁                                                  (O-MATCH-OK)

match_o wouldBlock {ok→e₁; wb→e₂; more→e₃; fail x→e₄}
  ↦  e₂                                                  (O-MATCH-WB)

match_o errMore    {ok→e₁; wb→e₂; more→e₃; fail x→e₄}
  ↦  e₃                                                  (O-MATCH-MORE)

match_o (fail v)   {ok→e₁; wb→e₂; more→e₃; fail x→e₄}
  ↦  e₄[v/x]                                             (O-MATCH-FAIL)


ok ⊔ₒ ok                  ↦  ok                          (J-NIL)
ok ⊔ₒ wouldBlock           ↦  wouldBlock                  (J-BLOCK)
ok ⊔ₒ errMore              ↦  errMore                     (J-MORE)
wouldBlock ⊔ₒ wouldBlock    ↦  wouldBlock                  (J-WB-IDEM)
errMore ⊔ₒ errMore          ↦  errMore                     (J-MORE-IDEM)
wouldBlock ⊔ₒ errMore      ↦  liftMerge_{Π,τ_e}(wouldBlock,errMore)
                                                            (J-POLICY)
errMore ⊔ₒ wouldBlock      ↦  liftMerge_{Π,τ_e}(wouldBlock,errMore)
                                                            (J-POLICY-R)
o_nf ⊔ₒ (fail v)           ↦  fail v                      (J-FAIL)
  when o_nf ∈ {ok,wouldBlock,errMore}
(fail v) ⊔ₒ o_nf           ↦  fail v                      (J-FAIL-L)
  when o_nf ∈ {wouldBlock,errMore}
(fail v₁) ⊔ₒ (fail v₂)     ↦  fail (v₁ ⊔ₑ v₂)             (J-FAIL-MERGE)
  when v₁,v₂∈Val_K(τ_e)
  where `(⊑ₑ,⊔ₑ)` is supplied by `OutcomeJoinWitness_Π[τ_e]`
o ⊔ₒ ok                    ↦  o                           (J-IDENT)
a ⊔ₒ b                     =  b ⊔ₒ a                     (J-COMM)
```

`Π` is the active endpoint-control policy from §VIII.2. The base calculus fixes identity and nonfail failure absorption, but not a unique `wouldBlock` / `errMore` quotient. The oriented rules cover every ordered pair of closed canonical `Outcome[τ_e]` values. `J-COMM` remains an algebraic equality and is not needed to establish source progress.

Witness bridge:

```text
W_J:OutcomeJoinWitness_Π[τ_e]
x=merge_cf^Π(wouldBlock,errMore)
──────────────────────────────────────────────────────── (Π-LIFT)
liftMerge_{Π,τ_e}(wouldBlock,errMore)=
  | x                     if x∈{wouldBlock,errMore}
  | fail(strictPayload_Π) if x=fail_cf
```

No reduction infers the policy from time, scheduler status, cancellation, or close state. `Π_strict` instantiates `T-JOIN` only when `W_J` supplies a least `strictPayload_Π`; neither `Π` nor reduction may synthesize that payload.

### III.10  iox Semantic Effect Handling

```
y : Unit⇒[Δ_y]Eff[Unit]
b : Unit⇒[Δ_b]Eff[Unit]

ReturnPolicy_{τ_e}(𝔈[perform iox::WouldBlock[τ](p)])
  ↦ pure (inr (p,wouldBlock))                             (IOX-RETURN-WB)

ReturnPolicy_{τ_e}(𝔈[perform iox::More[τ](p)])
  ↦ pure (inr (p,errMore))                               (IOX-RETURN-MORE)

ReturnPolicy_{τ_e}(pure v)
  ↦ pure (inl v)                                         (IOX-RETURN-DONE)

k_𝔈 = κ[𝔈]                 with answer type Unit

YieldPolicy_{τ_e}(y,𝔈[perform iox::WouldBlock[τ](p)])
  ↦ then (y()) (YieldPolicy_{τ_e}(y,k_𝔈 ()))             (IOX-YIELD-WB)

YieldPolicy_{τ_e}(y,𝔈[perform iox::More[τ](p)])
  ↦ pure (inr (p,errMore))                                (IOX-YIELD-MORE)

YieldPolicy_{τ_e}(y,pure v)
  ↦ pure (inl v)                                          (IOX-YIELD-DONE)

BackoffPolicy_{τ_e}(b,𝔈[perform iox::WouldBlock[τ](p)])
  ↦ then (b()) (BackoffPolicy_{τ_e}(b,k_𝔈 ()))           (IOX-BACKOFF-WB)

BackoffPolicy_{τ_e}(b,𝔈[perform iox::More[τ](p)])
  ↦ pure (inr (p,errMore))                                (IOX-BACKOFF-MORE)

BackoffPolicy_{τ_e}(b,pure v)
  ↦ pure (inl v)                                          (IOX-BACKOFF-DONE)

PolicyCtx[-] ::= ReturnPolicy_{τ_e}(-)
              | YieldPolicy_{τ_e}(y,-)
              | BackoffPolicy_{τ_e}(b,-)
¬ioxControlOp(op)
────────────────────────────────────────────────────────────── (IOX-POLICY-FRONTIER)
frontier_K(PolicyCtx[𝔈[perform op(p)]])
```

Each stopping arm—both `ReturnPolicy` arms and the retry policies' `More` arms—satisfies `handlerExit(k,Θ_k,·)` and `sessCap(k)=id_Σ`; the unused continuation is discharged only at that enclosing affine handler boundary. Each retry-policy `WouldBlock` arm consumes the deep affine continuation exactly once and retains its residual `sessCap(k)` through the recursive policy term. `LIFT-POLICY` requires the stopped, resumed, and return outputs to satisfy `branchJoinΣ`. These dedicated rules implement `policyClauses` without invoking generic handler admission. Their recursive right-hand sides are the guarded policy characterization. `DEEP-FIX` remains restricted to source `handle` and cannot be instantiated over `ioxControlOp`.

`ReturnPolicy_{τ_e}` is a shallow stopping observer. `YieldPolicy_{τ_e}` and `BackoffPolicy_{τ_e}` are deep policy forms because their `WouldBlock` clauses resume under the same policy. All three operate only over visible operations:

```text
{iox::WouldBlock[τ_a],iox::More[τ_a]} = resolve(Σ_iox[τ_a]) ⊆ Δ
─────────────────────────────────────────────────────────────── (IOX-VISIBLE)
policy reduction preserves Δ-origin and quotients only through Π
```

`PolicyCtx` is a local `Meta_K` one-hole policy context. It does not add a source constructor or generic handler admission.

### III.11  Coeffects, Comonads, and Commands

The eliminator contractions below match value operands, including function values `f`. Non-value operands first reduce in the left-to-right contexts of §I.12; a constructor pattern is inspected only after its fields are values.

```
extract (observe(c, v))                  ↦  v                   (CV-EXTRACT)
duplicate (observe(c, v))                ↦  observe(c, observe(c, v))
                                                                (CV-DUPLICATE)
extend (observe(c, v)) f                 ↦  observe(c, f(observe(c, v)))
                                                                (CV-EXTEND)
need(c, reflectReq χ)                    ↦  needExpr(c, χ)     (CR-REFLECT)
need(c, pullback(f, r))                  ↦  need(f(c), r)      (CR-PULLBACK)
needExpr(c, reqTrue[τ_c])                ↦  true               (CR-TRUE)
needExpr(c, reqFalse[τ_c])               ↦  false              (CR-FALSE)
needExpr(c, reqAtom[τ_c](p))             ↦  p(c)               (CR-ATOM)
needExpr(c, reqAll(χ₁,…,χₙ))             ↦  ∧ᵢ needExpr(c, χᵢ) (CR-ALL)
needExpr(c, reqAny(χ₁,…,χₙ))             ↦  ∨ᵢ needExpr(c, χᵢ) (CR-ANY)
needExpr(c, reqNot χ)                    ↦  ¬ needExpr(c, χ)   (CR-NOT)
needExpr(c, exprPullback(f, χ))          ↦  needExpr(f(c), χ)  (CR-PULLBACK-E)
quoteReq r  ↦  reqAtom[τ_c](λc:τ_c. need(c,r))                (CR-QUOTE-ATOM)
  when r:Req[τ_c] is a closed total value and c is fresh
```

The atom takes an ambient value and tests the saved requirement with `need`. For example, testing the quotation of `reflectReq reqTrue[Unit]` at `()` returns `true` by function application, `CR-REFLECT` and `CR-TRUE`. Totality of the requirement supplies the atom's totality premise. The Go adapter stores its non-nil predicate directly. [Quotation and observation](Proof/RequirementQuote.lean)

Contextual eliminators reduce only after their context argument is explicit:

```text
checkTransition(leq, transition(c,c'))
  ↦  preorderHolds(leq,c,c')                                   (CT-CHECK)
checkInvariantTransition(leq,r,transition(c,c'))
  ↦  preorderHolds(leq,c,c') ∧ need(c,r) ∧ need(c',r)           (CT-INV)
```

`observe`, requirement constructors, `pullback`, `exprPullback`, `reflectReq`, `force`, `forceExpr`, `transition`, `relate`, `later`, `observeIndexed`, report constructors, rule constructors, and guarded-carrier constructors are canonical once their arguments are values. `Forcing`, `ForcingExpr`, and `Relation` are abstract carriers, not functions; their `Meta_K` observations are `forcingHolds`, `forcingMonotoneAt`, and `holds`.

Rule checking:

```text
checkRule(c, require(ℓ,r))               ↦  reportOK(1)
  where need(c,r) = true                                           (RULE-OK)

checkRule(c, require(ℓ,r))               ↦  reportErr(ℓ,1)
  where need(c,r) = false                                          (RULE-ERR)

checkRuleExpr(c, requireExpr(ℓ,χ))       ↦  reportOK(1)
  where needExpr(c,χ) = true                                       (RULE-E-OK)

checkRuleExpr(c, requireExpr(ℓ,χ))       ↦  reportErr(ℓ,1)
  where needExpr(c,χ) = false                                      (RULE-E-ERR)
```

Guarded carriers are eliminator-defined. `guardReq`, `guardRule`, `guardReqExpr`, and `guardRuleExpr` do not hide context; their eliminators re-run the named requirement or rule against the supplied context.

```text
check(guardReq(r,v), c)                  ↦  need(c,r)             (CHK-REQ)
check(guardReqExpr(χ,v), c)              ↦  needExpr(c,χ)         (CHK-REQ-E)

check(guardRule(rule,v), c)              ↦  checkRule(c,rule)     (CHK-RULE)
check(guardRuleExpr(rule,v), c)          ↦  checkRuleExpr(c,rule) (CHK-RULE-E)

intoView(guardReq(r,v), c) ↦ inr observe(c,v)
  where need(c,r)=true                                      (VIEW-REQ-OK)
intoView(guardReq(r,v), c) ↦ inl guardReq(r,v)
  where need(c,r)=false                                 (VIEW-REQ-REJECT)
intoView(guardReqExpr(χ,v), c) ↦ inr observe(c,v)
  where needExpr(c,χ)=true                               (VIEW-REQ-E-OK)
intoView(guardReqExpr(χ,v), c) ↦ inl guardReqExpr(χ,v)
  where needExpr(c,χ)=false                          (VIEW-REQ-E-REJECT)
intoView(guardRule(rule,v), c) ↦ (report,inr observe(c,v))
  where (report=checkRule(c,rule)) ∧ reportPass(report)       (VIEW-RULE-OK)
intoView(guardRule(rule,v), c) ↦ (report,inl guardRule(rule,v))
  where (report=checkRule(c,rule)) ∧ ¬reportPass(report)  (VIEW-RULE-REJECT)
intoView(guardRuleExpr(rule,v), c) ↦ (report,inr observe(c,v))
  where (report=checkRuleExpr(c,rule)) ∧ reportPass(report) (VIEW-RULE-E-OK)
intoView(guardRuleExpr(rule,v), c) ↦ (report,inl guardRuleExpr(rule,v))
  where (report=checkRuleExpr(c,rule)) ∧ ¬reportPass(report)
                                                        (VIEW-RULE-E-REJECT)

mapChecked(guardReq(r,v), f)             ↦  guardReq(r, f(v))     (MAP-CHK)
mapCheckedExpr(guardReqExpr(χ,v), f)     ↦  guardReqExpr(χ, f(v)) (MAP-CHK-E)
mapGuarded(guardRule(rule,v), f)         ↦  guardRule(rule, f(v)) (MAP-GRD)
mapGuardedExpr(guardRuleExpr(rule,v), f) ↦  guardRuleExpr(rule, f(v))
                                                                  (MAP-GRD-E)
```

Each `intoView` reduction consumes one original carrier. The successful branch transfers its focus to `View`; the rejected branch returns that carrier. Both branches therefore preserve `use(τ_a)` and cannot weaken or contract focused authority.

Indexed observation and resumption are runner-boundary rules. They are not ordinary source rewrites unless `Μ` supplies the finite witness:

```text
μ ; c ⊢_Μ stepObserve(c, ξ) ⇓ done(v,completed(c)) ; μ'
─────────────────────────────────────────────────────────────── (OBS-DONE)
stepObserve(c, ξ) ↦_η frontier(done(v,completed(c)))

μ ; c ⊢_Μ stepObserve(c, ξ) ⇓ suspend(pending^ψ(op,obs,k)) ; μ'
─────────────────────────────────────────────────────────────── (OBS-SUSP)
stepObserve(c, ξ) ↦_η frontier(suspend(pending^ψ(op,obs,k)))

stepObserveIndexed(c,n,ξ) ↦_η indexAt(n,r)
  where μ ; c ⊢_Μ stepObserve(c, ξ) ⇓ r ; μ'                    (OBS-IDX)

n > 0
preorderHolds(leq,currentWorld(s),c')
resumeTo(leq, indexed(n,pending(s)), resumed(a), c')
  ↦  indexAt(n-1, resumeSusp(s,a,c'))                            (RES-SUSP)

n = 0
─────────────────────────────────────────────────────────────── (RES-FRONTIER)
frontier_K(resumeTo(leq, indexed(n,s), x, c'))

checkCompletedRelation(indexed(n,completed(c)), v, rel)
  ↦  holds(rel,c,n,v)                                            (REL-DONE)

checkCompletedRelation(indexed(n,pending(s)), v, rel)
  ↦  false                                                       (REL-PENDING)
```

`frontier`, `indexed`, `completed`, `pending`, `resumed`, `indexAt`, and `resumeSusp` are notation for the realization carriers and refinements declared by the [runner](realization/runner.md). They do not add kernel syntax.

---
