# Koto Reify, Reflect, and Runner

## What the runner must preserve

The staging rules specify the domains of `reify` and `reflect` and their round trips after normalization. The machine rules explain how the trampoline processes frames and decodes or resumes suspensions, including indexed ones.

The stepwise evaluator can report a computation in progress. An [optimized worker](../metatheory/realization.md#what-may-an-optimized-worker-hide) that erases internal steps exposes source observations at stable points and keeps the clock and owner readable throughout. Admit the worker when a proved upper bound on uninterrupted internal work fits the budget. A [tighter budget](../metatheory/realization.md#can-a-few-calls-establish-the-bound) requires additional evidence. A pending source computation remains a valid evaluator state even when no such bound exists.

Resource transitions compose along a saved stack. To derive its session transition, apply the frames to the open computation in order. A handler delimiter preserves the resource row and interprets operations in its body. Installing a policy delimiter preserves both rows. A suspension records the resource transition, the session action, and the session transition for the action followed by the saved stack. Resumption is affine. Discard requires identity transitions or a named session abort under its stated premises.

At the runtime boundary, `stepObserve` uses `Μ` to produce a frontier. `routeEvidence(D_run,D_route)` combines the runner step and its routing evidence. Only `q_out : R_out → Ctrl[E]` projects that evidence to endpoint control. Ownership, scheduling and the basis for a terminal result remain explicit.

The [executable trampoline](../examples/trampoline.lean) gives a checked instance of this distinction for [open programs](../correspondence.md#open-programs-and-saved-work). It keeps the nearest frame at the head of the stack. A return consumes one frame. A request searches outward for the first matching handler. At a suspension, `saved` reconstructs the open continuation under a formal answer. At a return, `completed` recovers the declared output state together with the host's remaining loan obligations.

The same interpreter distinguishes a pending action from a parked question. An action can wait through any number of retries and host events. Its saved tail starts at the state reached by committing the action. A parked question needs a fresh resumption, a permitted answer and positive credit. A forwarded question restores the crossed policy delimiter in its original position. The [world check](../correspondence.md#when-a-world-check-can-be-erased) can be simplified when the requirement persists under extension.

Input observations can outlive the code that requested them. In the trampoline model, slot zero holds the parked operation’s observation. Slots one through `w` retain the `w` observations required by the argument. The provider supplies them in order. `Memory.launch_iff` relates this representation to [argument preparation](../correspondence.md#from-a-source-argument-to-a-running-endpoint). Missing or surplus observations prevent entry.

`Memory.mounted` preserves every supplied observation and the host’s obligations through execution. `Memory.handoff` takes the live cursor and a checked change of layout. The next worker can run just the remaining events while keeping each observation and its original world. The provider must keep the allocation live. Once the endpoint has returned and its loans have settled, `Memory.handBack_once` accounts for one return of the observations to the caller.

## IV  REIFY / REFLECT

### IV.0  Staging Domains

```text
(D,m) ⇓_stage ξ iff
  D derives m:Eff[τ] in the full kernel judgment
  ∧ reify_D(m) ↦* ξ by a finite derivation

ReifyDomain_K[Γ,Θ,r,τ,Δ,Θ',χ,(Σ₀⇒Σ₁),Μ,Φ,Π] =
  {(D,m) |
    D : Γ | Θ ⊢ m @ r : Eff[τ] | Δ ▷ Θ'
          ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
    ∧ ∃ξ. (D,m) ⇓_stage ξ}

ExprDomain_K[Γ,Θ,r,τ,Δ,Θ',χ,(Σ₀⇒Σ₁),Μ,Φ,Π] =
  {(D_ξ,ξ) |
    D_ξ : Γ | Θ ⊢ ξ @ r : Expr[τ] | Δ ▷ Θ'
            ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π}

total_reify_domain iff
  ∀(D,m)∈ReifyDomain_K[Γ,Θ,r,τ,Δ,Θ',χ,(Σ₀⇒Σ₁),Μ,Φ,Π].
    ∃(D_ξ,ξ)∈ExprDomain_K[Γ,Θ,r,τ,Δ,Θ',χ,(Σ₀⇒Σ₁),Μ,Φ,Π].
      reify_D(m) ↦* ξ

total_expr_domain iff
  ∀(D_ξ,ξ)∈ExprDomain_K[Γ,Θ,r,τ,Δ,Θ',χ,(Σ₀⇒Σ₁),Μ,Φ,Π].
    ∃(D,m)∈ReifyDomain_K[Γ,Θ,r,τ,Δ,Θ',χ,(Σ₀⇒Σ₁),Μ,Φ,Π].
      reflect_{D_ξ}(ξ) ↦* m
```

Staging evidence and source reduction are mutually inductive: only finite derivations are admitted. `T-REIFY` types a staging request; typing alone does not establish membership in `ReifyDomain_K`. Unrestricted recursion can prevent a request from producing any finite Expr representation.

`total_reify_domain` is the preservation obligation for this admitted domain, not a normalization claim for every typed computation. Ordinary and certified session operations, handlers, and named policies have the images below when their construction premises hold. Every completed Expr constructor has an `F-*` clause. Residual effects remain named, and both directions retain the exact resource, coeffect, session, runner, temporal, and policy carriers.

### IV.1  Reify: Cont → Expr  (Defunctionalization)

```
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
reify_D(offer_D)            ↦ OfferExpr_D                       (R-OFFER)
reify_D(elabΣ_D(offer_D))    ↦ OfferExpr_D                (R-OFFER-ADMIN)
reify(handle m with h)      ↦ ExprHandle(ξ,h)                  (R-HANDLE)
reify(handleShallow m with h_s) ↦ ExprHandleStep(ξ,h_s)        (R-HANDLE-S)
reify(ReturnPolicy_{τ_e}(m))
  ↦ ExprReturnPolicy_{τ_e}(ξ)                           (R-POLICY-RETURN)
reify(YieldPolicy_{τ_e}(y,m))
  ↦ ExprYieldPolicy_{τ_e}(y,ξ)                          (R-POLICY-YIELD)
reify(BackoffPolicy_{τ_e}(b,m))
  ↦ ExprBackoffPolicy_{τ_e}(b,ξ)                        (R-POLICY-BACKOFF)
```

Each row containing `m` requires `(D_m,m) ⇓_stage ξ`; `R-THEN` also requires `(D_n,n) ⇓_stage ξ'`. These are construction premises, not source terms inserted into Expr fields. Certified `R-*-ADMIN` clauses preserve the same session derivation after surface elaboration.

`ExprHandle` and `ExprHandleStep` are the typed deep and one-frontier representations. The three policy Expr forms are the typed images of the matching named policy computations. Their machine images are proof-indexed policy delimiters, not generic handler terms. Other forms reduce or elaborate before interpretation.

### IV.2  Reflect: Expr → Cont  (Refunctionalization)

```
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

In source execution, session proof indices remain through reification and erase only after the action enters the runner. Target emission has the separate `checkedSessionErase_{Ω,𝓗}` boundary of §VI.2. Ordinary `R-PERFORM` and `F-PERFORM` cannot forge an index.

### IV.3  Defunctionalization / Refunctionalization

```
defun(λx. let y=f x in pure y) = MapFrame(f), y fresh          (DF-MAP)
defun(λ_:τ. n)                  = ThenFrame(ξ)                   (DF-THEN)
  when un(τ) and a finite witness (D_n,n) ⇓_stage ξ is supplied
defun(λx. e)                    = BindFrame(λx. reify e)        (DF-BIND)
defun_unwind(λx. e)             = UnwindFrame(λx. reify e)      (DF-UNWIND)

refun(MapFrame(f))              = λx. let y=f x in pure y, y fresh (RF-MAP)
refun(BindFrame(λx. a))         = λx. reflect a                    (RF-BIND)
refun(ThenFrame(ξ))             = λ_. reflect ξ                    (RF-THEN)
refun(UnwindFrame(λx. a))       = λx. reflect a                    (RF-UNWIND)
```

`defun` and `refun` range only over continuation frames `φ_k`. `EffectFrame` is a suspension discriminator consumed by the machine and has no `refun` case. `DF-THEN` applies only to a constant continuation and never drops a computation. Use `DF-MAP` for its displayed shape, then `DF-THEN` when its witness is supplied; otherwise use `DF-BIND`. The fallback keeps `reify e` inside the function body and does not evaluate that body while constructing the frame.

### IV.4  Roundtrip Identities

```text
reify (reflect ξ)   ↦* nf_E(ξ)                          (RT-RE)
canonical(ξ)        ⇒ nf_E(ξ)=ξ
reflect (reify m)   ≅  m                                 (RT-ER)
refun(defun(f))     ≅  f                                 (RT-DF)
defun(refun(φ_k))   =  nf_F(φ_k)                       (RT-FD)
canonical(φ_k)      ⇒ nf_F(φ_k)=φ_k
```

Policy normalization is structural and preserves the named boundary:

```text
nf_E(ExprReturnPolicy_{τ_e}(ξ))
  = ExprReturnPolicy_{τ_e}(nf_E(ξ))
nf_E(ExprYieldPolicy_{τ_e}(y,ξ))
  = ExprYieldPolicy_{τ_e}(y,nf_E(ξ))
nf_E(ExprBackoffPolicy_{τ_e}(b,ξ))
  = ExprBackoffPolicy_{τ_e}(b,nf_E(ξ))
```

`nf_E` and `nf_F` canonicalize Expr and frame structure. Flattening bind chains and removing return identities require the same `assocAdmissible` and `rightUnitAdmissible` witnesses as the source laws; normalization cannot erase a handler, policy, effect, ownership, or session boundary. `=` denotes definitional equality only after canonicalization. `≅` denotes observational equivalence: every closing handler/result context observes the same pure result, the same suspended operation boundary, and the same continuation behavior up to α-equivalence.

---

## V  TRAMPOLINE MACHINE

```text
HandlerDelimiter_K ::= DeepDelimiter_D(h) | ShallowDelimiter_D(h_s)
PolicyDelimiter_K ::=
    ReturnPolicyDelimiter_D[τ_e]
  | YieldPolicyDelimiter_D[τ_e](y)
  | BackoffPolicyDelimiter_D[τ_e](b)
EffectDelimiter_K ::= HandlerDelimiter_K ⊎ PolicyDelimiter_K
Control_E = {a_E∈Term_K | a_E has a full derivation at Expr[τ] for some τ}
State = ⟨a_E,σ⟩     a_E∈Control_E     σ ∈ (φ_k ⊎ EffectDelimiter_K)*
MachineAnswer_K ::= Value(v) | Suspend^ψ(op,v,k)
⟨a_E,σ⟩ ⇓ a is defined only for a∈MachineAnswer_K

frameCap(DeepDelimiter_D(h))=frameCap(ShallowDelimiter_D(h_s))=id_Θ
frameCap(pd)=id_Θ for every pd∈PolicyDelimiter_K
sessCap(pd)=policyBoundarySess(D)=id_{out(transformer(D))}
  for every pd created by D

stackCap([])=id_Θ
stackCap(sf::σ)=frameCap(sf);stackCap(σ)
cap(k_σ)=stackCap(σ)
stackCap(σ₁++σ₂)=stackCap(σ₁);stackCap(σ₂)
  when the resource transitions compose

plugStack(ξ,[])=ξ
plugStack(ξ,φ::σ)=plugStack(ExprBind(ξ,φ),σ)       when φ∈φ_k
plugStack(ξ,DeepDelimiter_D(h)::σ)=plugStack(ExprHandle(ξ,h),σ)
plugStack(ξ,ShallowDelimiter_D(h_s)::σ)=plugStack(ExprHandleStep(ξ,h_s),σ)
plugStack(ξ,ReturnPolicyDelimiter_D[τ_e]::σ)
  =plugStack(ExprReturnPolicy_{τ_e}(ξ),σ)
plugStack(ξ,YieldPolicyDelimiter_D[τ_e](y)::σ)
  =plugStack(ExprYieldPolicy_{τ_e}(y,ξ),σ)
plugStack(ξ,BackoffPolicyDelimiter_D[τ_e](b)::σ)
  =plugStack(ExprBackoffPolicy_{τ_e}(b,ξ),σ)
k_σ=κ[plugStack(□,σ)]
run(k_σ,a)=plugStack(ExprPure(a),σ)
reflected(k_σ) a ↦ reflect(run(k_σ,a))
observed(k_σ) (a,c') ↦ stepObserve(c',run(k_σ,a))
```

A delimiter retains the `LIFT-HANDLE` or `LIFT-POLICY` derivation that created it. Let `D` type the open expression supplied to a stack. Write `frameDeriv(D,sf)` for the staged typing rule of the corresponding `plugStack` case with `D` as its body premise. For an ordinary frame, apply `T-EXPR-BIND`. For a handler, apply the deep or shallow handler rule to the actual body, specializing the stored clauses at its matching operation cuts. For a named policy, apply its stored rule with its stop and retry premises. Each application must type-check. The conclusion types the wrapped expression and retains its local operations for the next frame.

```text
plugDeriv(D,[]) = D
plugDeriv(D,sf::σ) = plugDeriv(frameDeriv(D,sf),σ)
plugDeriv(D,σ₁++σ₂) = plugDeriv(plugDeriv(D,σ₁),σ₂)

D_a derives ExprPure(a) at the capture's input, with a fresh formal answer a
stackSessCap(σ) = transformer(plugDeriv(D_a,σ))
stackSessCap([]) = id_Σ
sessCap(k_σ) = stackSessCap(σ)
```

The answer, its binding and the ambient frontiers come from `T-CAPTURE`. Keep the answer symbolic, including at an empty answer type. A handler can select a branch before resuming the next frame. Reading the session trace after applying the delimiter puts that selection where the peer sees it. Installing a policy preserves its output frontier and emits no session action. The interpreted body accounts for any session actions taken under it. Reflecting a resumption or moving it into an observation transfers its one-shot claim. The derivations are proof evidence. [Stack composition](../metatheory/properties.md#saved-stacks) · [Checked session criterion](../correspondence.md#session-order-across-a-handler)

### V.1  Transitions  ⟨a_E, σ⟩ ⇒ ⟨a_E', σ'⟩

```text
a_E∈Control_E     a_E is not a completed Expr representation
a_E ↦ a_E'
─────────────────────────────────────────────────────── (TM-ADMIN)
⟨a_E,σ⟩ ⇒ ⟨a_E',σ⟩

⟨ExprPure(v),[]⟩ ⇓ Value(v)                               (TM-DONE)
⟨ExprPure(v),DeepDelimiter_D(h)::σ⟩
  ⇒ ⟨reify(h.return(v)),σ⟩                          (TM-RETURN-DEEP)
⟨ExprPure(v),ShallowDelimiter_D(h_s)::σ⟩
  ⇒ ⟨reify(h_s.return(v)),σ⟩                     (TM-RETURN-SHALLOW)
⟨ExprPure(v),ReturnPolicyDelimiter_D[τ_e]::σ⟩
  ⇒ ⟨ExprPure(inl v),σ⟩                           (TM-RETURN-POLICY)
⟨ExprPure(v),YieldPolicyDelimiter_D[τ_e](y)::σ⟩
  ⇒ ⟨ExprPure(inl v),σ⟩                     (TM-RETURN-POLICY-YIELD)
⟨ExprPure(v),BackoffPolicyDelimiter_D[τ_e](b)::σ⟩
  ⇒ ⟨ExprPure(inl v),σ⟩                   (TM-RETURN-POLICY-BACKOFF)
⟨ExprPure(v),φ::σ⟩ ⇒ ⟨apply(φ,v),σ⟩ when φ∈φ_k    (TM-APPLY)
⟨ExprBind(ξ,φ),σ⟩ ⇒ ⟨ξ,φ::σ⟩                         (TM-BIND)
⟨ExprMap(ξ,φ),σ⟩ ⇒ ⟨ξ,φ::σ⟩                           (TM-MAP)
⟨ExprThen(ξ,ξ'),σ⟩ ⇒ ⟨ξ,ThenFrame(ξ')::σ⟩             (TM-THEN)
⟨ExprUnwind(ξ,φ),σ⟩ ⇒ ⟨ξ,φ::σ⟩                       (TM-UNWIND)

splitHandler(op,σ)=(σ_i,DeepDelimiter_D(h),σ_o)
k_d=reflected(k_{σ_i++[DeepDelimiter_D(h)]})
────────────────────────────────────────────────────── (TM-HANDLE-DEEP)
⟨ExprEffect(op,p),σ⟩ ⇒ ⟨reify(h.op(p,k_d)),σ_o⟩

splitHandler(op,σ)=(σ_i,ShallowDelimiter_D(h_s),σ_o)
k_s=reflected(k_{σ_i})
────────────────────────────────────────────────────── (TM-HANDLE-SHALLOW)
⟨ExprEffect(op,p),σ⟩ ⇒ ⟨reify(h_s.op(p,k_s)),σ_o⟩

splitPolicy(iox::WouldBlock[τ],σ)
  =(σ_i,ReturnPolicyDelimiter_D[τ_e],σ_o)
stackCap(σ_i)=id_Θ     stackSessCap(σ_i)=id_Σ
────────────────────────────────────────────────────── (TM-POLICY-RETURN-WB)
⟨ExprEffect(iox::WouldBlock[τ],p),σ⟩
  ⇒ ⟨ExprPure(inr (p,wouldBlock)),σ_o⟩

splitPolicy(iox::More[τ],σ)
  =(σ_i,ReturnPolicyDelimiter_D[τ_e],σ_o)
stackCap(σ_i)=id_Θ     stackSessCap(σ_i)=id_Σ
──────────────────────────────────────────────────── (TM-POLICY-RETURN-MORE)
⟨ExprEffect(iox::More[τ],p),σ⟩
  ⇒ ⟨ExprPure(inr (p,errMore)),σ_o⟩

pd=YieldPolicyDelimiter_D[τ_e](y)
splitPolicy(iox::WouldBlock[τ],σ)=(σ_i,pd,σ_o)
stackCap(σ_i)=id_Θ
k_p=reflected(k_{σ_i++[pd]})
────────────────────────────────────────────────────── (TM-POLICY-YIELD-WB)
⟨ExprEffect(iox::WouldBlock[τ],p),σ⟩
  ⇒ ⟨reify(then (y()) (k_p ())),σ_o⟩

splitPolicy(iox::More[τ],σ)
  =(σ_i,YieldPolicyDelimiter_D[τ_e](y),σ_o)
stackCap(σ_i)=id_Θ     stackSessCap(σ_i)=id_Σ
──────────────────────────────────────────────────── (TM-POLICY-YIELD-MORE)
⟨ExprEffect(iox::More[τ],p),σ⟩
  ⇒ ⟨ExprPure(inr (p,errMore)),σ_o⟩

pd=BackoffPolicyDelimiter_D[τ_e](b)
splitPolicy(iox::WouldBlock[τ],σ)=(σ_i,pd,σ_o)
stackCap(σ_i)=id_Θ
k_p=reflected(k_{σ_i++[pd]})
──────────────────────────────────────────────────── (TM-POLICY-BACKOFF-WB)
⟨ExprEffect(iox::WouldBlock[τ],p),σ⟩
  ⇒ ⟨reify(then (b()) (k_p ())),σ_o⟩

splitPolicy(iox::More[τ],σ)
  =(σ_i,BackoffPolicyDelimiter_D[τ_e](b),σ_o)
stackCap(σ_i)=id_Θ     stackSessCap(σ_i)=id_Σ
─────────────────────────────────────────────────── (TM-POLICY-BACKOFF-MORE)
⟨ExprEffect(iox::More[τ],p),σ⟩
  ⇒ ⟨ExprPure(inr (p,errMore)),σ_o⟩

opStep(op,v,Θ₀,Θ₁)
stackCap(σ):Θ₁⇒Θ₂
noEffectDelimiter(op,σ)
────────────────────────────────────────────────────── (TM-SUSPEND)
⟨ExprEffect(op,v),σ⟩ ⇓ Suspend^id_Σ(op,v,k_σ)
  with suspCap(Suspend^id_Σ(op,v,k_σ))=Θ₀⇒Θ₂

op∈SessionOps ∧ opStep(op,v,Θ₀,Θ₁)
stackCap(σ):Θ₁⇒Θ₂
noEffectDelimiter(op,σ)
────────────────────────────────────────────────────── (TM-SUSPEND-Σ)
⟨ExprEffect^ψ(op,v),σ⟩ ⇓ Suspend^ψ(op,v,k_σ)
  with suspCap(Suspend^ψ(op,v,k_σ))=Θ₀⇒Θ₂
       ∧ actionSessCap(Suspend^ψ(op,v,k_σ))=ψ
       ∧ suspSessCap(Suspend^ψ(op,v,k_σ))=ψ;stackSessCap(σ)

D derives the corresponding typed handler representation
────────────────────────────────────────────────────── (TM-HANDLE)
⟨ExprHandle(ξ,h),σ⟩ ⇒ ⟨ξ,DeepDelimiter_D(h)::σ⟩

D derives the corresponding typed shallow-handler representation
────────────────────────────────────────────────────── (TM-HANDLE-S)
⟨ExprHandleStep(ξ,h_s),σ⟩ ⇒ ⟨ξ,ShallowDelimiter_D(h_s)::σ⟩

D derives the corresponding `T-EXPR-POLICY-RETURN` representation
────────────────────────────────────────────────────── (TM-POLICY-RETURN)
⟨ExprReturnPolicy_{τ_e}(ξ),σ⟩
  ⇒ ⟨ξ,ReturnPolicyDelimiter_D[τ_e]::σ⟩

D derives the corresponding `T-EXPR-POLICY-YIELD` representation
────────────────────────────────────────────────────── (TM-POLICY-YIELD)
⟨ExprYieldPolicy_{τ_e}(y,ξ),σ⟩
  ⇒ ⟨ξ,YieldPolicyDelimiter_D[τ_e](y)::σ⟩

D derives the corresponding `T-EXPR-POLICY-BACKOFF` representation
────────────────────────────────────────────────────── (TM-POLICY-BACKOFF)
⟨ExprBackoffPolicy_{τ_e}(b,ξ),σ⟩
  ⇒ ⟨ξ,BackoffPolicyDelimiter_D[τ_e](b)::σ⟩
```

The operation's `opStep` and the stored continuation's `stackCap` compose into the whole suspension's `suspCap`. The session transformer `ψ` likewise belongs to the whole suspension. The stored continuation begins after the operation and therefore carries only `stackSessCap(σ)`. In particular, an empty stored stack has `sessCap(k_[])=id_Σ` while a session suspension still carries its nonidentity action transformer through `actionSessCap` and its composite through `suspSessCap`.

### V.2  Frame Application

```
apply(BindFrame(λx. a), v)     =  a[v/x]                   (A-BIND)
apply(MapFrame(f), v)          =  reify(let x=f v in pure x)
  where x is fresh                                      (A-MAP)
apply(ThenFrame(ξ'), v)        =  ξ'                     (A-THEN)
apply(UnwindFrame(λx. a), v)   =  a[v/x]                   (A-UNWIND)
```

`apply` is defined only on `φ_k`; `EffectFrame` is eliminated by suspension. Its result is in `Control_E`, not necessarily a completed `ξ`. `TM-ADMIN` evaluates the source application or staging request before an Expr transition uses its result. These steps allocate no runner memory and retain the frame's declared resource and session transformers. A diverging application produces no finite machine answer.

### V.3  Affine Suspension

```text
s = Suspend^ψ(op,v,k_σ) allocates fresh affine authority s
resume(s,a) ⇒ consumed(s) ∧ run(k_σ,a)                  (TM-RESUME)

discardAdmissible(s)
─────────────────────────────────────────────────────── (TM-DISCARD-ID)
discard(s) ⇒ consumed(s) ∧ releaseFrames(s)

suspCap(s)=Θᵢ⇒Θₒ
actionSessCap(s)=ψ
suspSessCap(s)=Σᵢ⇒Σₒ
sessionAbort(d;Σᵢ,Θᵢ,Φ,Π;Θ')
─────────────────────────────────────────────────────── (TM-DISCARD-ABORT)
discard_d(s) ⇒ consumed(s) ∧ releaseFrames(s)

consumed(s) ⇒ resume(s,a) undefined
              ∧ discard(s) idempotent when discardAdmissible(s)
              ∧ discard_d(s) idempotent for the same d        (TM-AFFINE)
```

Every suspension exits through one resume, an identity resource/action/tail discard, or a named terminal session-abort disposition. Releasing target frame storage never consumes source `Θ` or `Σ`; those planes change only through the displayed identity or `SessionAbortWitness`. No frame chain may be abandoned or invoked twice.

### V.4  Effect-Delimiter Correspondence

```text
reflect(run(k_{σ_i++[DeepDelimiter_D(h)]},a))
  ↦* handle (reflect(run(k_{σ_i},a))) with h             (TM-DEEP-TAIL)

reflect(run(k_{σ_i},a))
  = raw shallow continuation                              (TM-SHALLOW-TAIL)

reflect(run(k_{σ_i++[ReturnPolicyDelimiter_D[τ_e]]},a))
  ↦* ReturnPolicy_{τ_e}(reflect(run(k_{σ_i},a)))       (TM-POLICY-TAIL-RETURN)

reflect(run(k_{σ_i++[YieldPolicyDelimiter_D[τ_e](y)]},a))
  ↦* YieldPolicy_{τ_e}(y,reflect(run(k_{σ_i},a)))       (TM-POLICY-TAIL-YIELD)

reflect(run(k_{σ_i++[BackoffPolicyDelimiter_D[τ_e](b)]},a))
  ↦* BackoffPolicy_{τ_e}(b,reflect(run(k_{σ_i},a)))   (TM-POLICY-TAIL-BACKOFF)
```

The nearest matching delimiter is removed before its clause runs. A deep continuation reinstalls that delimiter; a shallow continuation does not. The retry-policy `wouldBlock` continuation reinstalls its policy delimiter; every stopping policy arm removes only an identity resource/session prefix, as required by its source derivation. When no effect delimiter matches, `TM-SUSPEND` retains the entire mixed stack in `k_σ`, so every unhandled wrapper and the outer stack survive resumption. Generic delimiters cannot match `SessionOps` or `ioxControlOp`; indexed session actions and named iox policies therefore retain their dedicated semantics.

### V.5  Suspension Observation Coalgebra

For ambient context `τ_c`, result type `τ_a`, and visible row `Δ`, the contextual state is explicit in both completion branches. `stepObserve` exposes one Expr boundary as a finite, row-indexed frontier:

```text
SuspensionView[τ_c,τ_a;Δ] =
  completed(τ_c)
  + pending^ψ(op,obs,k) where
      op∈dom(Δ)
      ∧ obs:View[τ_c,param(op)]
      ∧ ψ:Σ₀⇒Σ₁
      ∧ k:(result(op)×τ_c) ⊸[Δ] Frontier[τ_c,τ_a;Δ]

Frontier[τ_c,τ_a;Δ] =
  done(τ_a, {s:SuspensionView[τ_c,τ_a;Δ] | completed(s)})
  + suspend({s:SuspensionView[τ_c,τ_a;Δ] | pending(s)})

coalg_susp[τ_c,τ_a;Δ] : Frontier[τ_c,τ_a;Δ]
  → (τ_a × {s | completed(s)}) + {s | pending(s)}

⟨ξ,[]⟩ ⇒* ⟨ExprPure(v),[]⟩
───────────────────────────────────────────────────────────── (SV-DONE)
stepObserve(c,ξ) = done(v,completed(c))

⟨ξ,[]⟩ ⇒* ⟨ExprEffect(op,p),σ⟩     noEffectDelimiter(op,σ)
───────────────────────────────────────────────────────────── (SV-SUSPEND)
stepObserve(c,ξ)
  = suspend(pending^id_Σ(op,observe(c,p),observed(k_σ)))

⟨ξ,[]⟩ ⇒* ⟨ExprEffect^ψ(op,p),σ⟩   noEffectDelimiter(op,σ)
───────────────────────────────────────────────────────────── (SV-SUSPEND-Σ)
stepObserve(c,ξ)
  = suspend(pending^ψ(op,observe(c,p),observed(k_σ)))

indexAt(n,done(a,s_c))   = doneAt(a,indexed(n,s_c))          (SV-INDEX-DONE)
indexAt(n,suspend(s_p))  = suspendAt(indexed(n,s_p))         (SV-INDEX-SUSPEND)

stepObserveIndexed(c,n,ξ)
  = indexAt(n,stepObserve(c,ξ))                              (SV-INDEX)

pending(s)     currentIndex(indexed(j+1,s))=j+1
preorderHolds(leq,currentWorld(s),c')
R=suspendedResult(s)     resumePayload_R(x)=a
resumeSusp(s,a,c')=f
─────────────────────────────────────────────────────────── (SV-RESUME-TO)
resumeTo(leq,indexed(j+1,s),x,c') ↦ indexAt(j,f)
```

`resumePayload_R` is the checked eliminator supplied by the indexed boundary witness; `resumeSusp` invokes the stored affine continuation once. There is no reduction at index zero or at a non-extension world. The stored continuation carries its post-action resource transformer `cap(k)=stackCap(σ)` and session transformer `sessCap(k)=stackSessCap(σ)`. The enclosing pending suspension retains the complete operation-plus-tail resource transformer `suspCap(s)` and the action-plus-tail session transformer `suspSessCap(s)=ψ;sessCap(k)`.

Host pair decoding is an explicit target boundary. The completed state is retained because it carries the final ambient context required by `checkCompletedRelation`:

```text
decodePair(a,s) = done(a,s)    when completed(s)
decodePair(z,s) = suspend(s)   when pending(s)

decodeIndexed(a,s) = doneAt(a,s) when completed(s)
decodeIndexed(z,s) = suspendAt(s) when pending(s)
```

Each suspended branch ignores the host zero placeholder `z`; neither decoder interprets it as a completed `τ_a`.

The coalgebra reveals one observable suspension step together with the precise ambient context that justified the observation. Policy still lives outside this carrier: `cove` exposes the step; `takt` chooses what to do next; `Μ` only materializes the finite frontier witness that lets the runner observe that step. Equivalently, `stepObserve` stays on the semantic "pattern" side, while the runner-supplied frontier witness belongs to the "matter" side of the run. The transition from `coalg_susp` to `⊢_Μ` is therefore a realization boundary, not an enrichment of source syntax.

The local/environment bridge preserves the triple `(op, observe(c,p), k)`: `op` remains effect-row evidence in `Δ`, `observe(c,p)` remains ambient context evidence in `χ`, and `k` carries the explicit next environment parameter `τ_c`. A runner may materialize the visible frontier, but it cannot derive `op` from `χ`, derive `χ` from `op`, or update `τ_c` except through the continuation argument already exposed by the coalgebra.

### V.6  Runner Realization Boundary

The [finite observation model](../examples/trampoline.lean) gives one implementation for a runner with a single pending computation. `Memory.store` writes the world and payload to the first slot of a nonempty slab. The operation, saved frames, generation and credit stay in the cursor. A running cursor ignores stale observations. `Memory.realizes` recovers the source result for every finite schedule. `Memory.preservation` recovers the typed frontier and host after a successful prefix.

In this model a runner can drain once its program returns and no borrower remains. `Memory.returned` recovers the result and the remaining handles. `Memory.drain_once` shows that draining the resulting closed state cannot release the slab again. The allocation identity and capacity are fixed for the run. A provider must supply disjoint storage to simultaneous runners. The proof treats a slot as a mathematical value and gives no byte bound for a payload.

The suspension coalgebra is still semantic: it exposes the operation label, the ambient view, and the tail continuation. A concrete runner may materialize that frontier through finite observation memory, but this is a second judgment layered over the coalgebra rather than a change to `Δ`, `Θ`, or the modal plane.

```text
frontier ::= done(v,completed(c)) | suspend(pending^ψ(op,obs,k))

configuredFrontierRequest(μ,q) ∧ q∈ℕ
openRunner_Μ(μ,q)=(slab_m,μ')
────────────────────────────────────────────────────────── (MR-OPEN)
μ ⊢_Μ open(q) ⇓ slab_m ; μ'

stepObserve(c,ξ)=done(v,completed(c))
────────────────────────────────────────────────────────── (MR-DONE)
μ ; c ⊢_Μ stepObserve(c,ξ) ⇓ done(v,completed(c)) ; μ

coalg_susp(stepObserve(c,ξ)) = suspend(pending^ψ(op,observe(c,p),k))
liveSlab(μ,slab_m)
materialize_Μ(μ,slab_m,observe(c,p))=(obs,μ')
liveSlab(μ',slab_m)
────────────────────────────────────────────────────────── (MR-SUSPEND)
μ ; c ⊢_Μ stepObserve(c,ξ) ⇓ suspend(pending^ψ(op,obs,k)) ; μ'

D_run : μ ; c ⊢_Μ stepObserve(c,ξ) ⇓ f ; μ'
D_route : routedFrontier(f,readOnly(Θ),Φ,Π)
────────────────────────────────────────────────────────── (MR-ROUTE)
routeEvidence(D_run,D_route) : R_out

liveSlab(μ,slab_m)     closeRunner_Μ(μ,slab_m)=μ'
────────────────────────────────────────────────────────── (MR-CLOSE)
μ ⊢_Μ drain(slab_m) ⇓ μ'

μ ; c ⊢_Μ stepObserve(c,ξ) ⇓ f ; μ'
──────────────────────────────────────────────────────────── (MR-INDEX)
μ ; c ⊢_Μ stepObserveIndexed(c,n,ξ) ⇓ indexAt(n,f) ; μ'
```

`MR-OPEN` occurs exactly once per runner: `q=0` selects the provider default and `q>0` requests capacity. Every suspension reuses the same live slab. `MR-CLOSE` occurs only at runner drain and is idempotent at the host boundary; individual operation completion or failure does not release the slab. `materialize_Μ` changes only the finite observation witness. The operation label, ambient observation, and continuation remain those given by `coalg_susp`, so `Μ` refines realization rather than source typing. `MR-ROUTE` is the only formation bridge from a realized frontier to `R_out`. `D_route` carries the named lineage, retry, terminality, and finalization proofs required by `Φ` and `Π`; it cannot be reconstructed from `Ctrl[E]`. This is the categorical shape we want: the coalgebra gives the semantic frontier, while the runner judgment chooses one concrete finite witness for a causal observation of that frontier. Resource/finalization laws stay with the runner boundary; effect rows, capabilities, and modalities stay in the source term.

---
