# Koto Sessions and Endpoint Control

## Session progress and endpoint control

Duality and projection determine the actions expected at each role. Lifting a session to a transformer must preserve duality at each frontier. Stopping a policy continuation requires `sessCap(k) = id_Σ`. Resuming it preserves `sessCap(k)`. All arms of a policy must admit a common session result through `branchJoinΣ`. A terminal session disposition must be named.

An endpoint observation pairs a payload with control, `Obs[P,E] = P × Ctrl[E]`. A source join that preserves payloads requires an `OutcomeJoinWitness_Π`. The ordering, propagation, host mapping, backoff and copy rules below must preserve semantic behavior and keep `ok`, `wouldBlock` and `errMore` distinct.

## VII  SESSION DUALITY & PROJECTION

### VII.1  Duality and Local Well-Formedness

`V` contains the session variables in scope. Payload formation uses the ambient value-type context: `formed(τ)` abbreviates `Ξ;Γ ⊢ τ valtype`. Adding a session variable to `V` does not add a value-type variable to `Ξ`.

```text
dual(!τ.S)=?τ.dual(S) (DL-SEND)
dual(?τ.S)=!τ.dual(S) (DL-RECV)
dual(S₁⊕S₂)=dual(S₁)&dual(S₂) (DL-SELECT)
dual(S₁&S₂)=dual(S₁)⊕dual(S₂) (DL-OFFER)
dual(end)=end (DL-END)
dual(μα.S)=μα.dual(S) (DL-REC)
dual(α)=α (DL-VAR)

guarded_S(α,S) iff every free α lies below !, ?, ⊕, or &
guarded_G(α,G) iff every free α lies below communication or choice

V ⊢ₛ end (S-WF-END)
α∈V ⟹ V ⊢ₛ α (S-WF-VAR)
formed(τ) ∧ V⊢ₛS ⟹ V⊢ₛ !τ.S ∧ V⊢ₛ ?τ.S (S-WF-COMM)
V⊢ₛS₁ ∧ V⊢ₛS₂ ⟹ V⊢ₛS₁⊕S₂ ∧ V⊢ₛS₁&S₂ (S-WF-BRANCH)
V,α⊢ₛS ∧ guarded_S(α,S) ⟹ V⊢ₛμα.S (S-WF-REC)

WF_S(S) iff ·⊢ₛS
session(Σ) iff finite(dom(Σ)) ∧ ∀r∈dom(Σ).WF_S(Σ(r))
head_μ(μα.S)=head_μ(S[μα.S/α])     head_μ(S)=S otherwise
```

`S-WF-REC` checks every nested binder in its inherited scope. Each binder's guard must occur inside its own body, before the corresponding free recurrence; a communication before that binder does not guard its body. Shadowed occurrences belong to the nearest binder.

The `DL-*` equations recurse on scoped bodies `V ⊢ₛ S`; closed endpoint claims require `WF_S(S)`. Duality is involutive modulo guarded unfolding: `WF_S(S) ⇒ dual(dual(S)) ≡_μ S`. `head_μ` is used only on `WF_S` inputs.

### VII.2  Endpoint Projection  proj(G, r)

```text
proj(p→q:τ.G, r) = (EP-COMM)
  | !τ.proj(G,r)              if r=p
  | ?τ.proj(G,r)              if r=q
  | proj(G,r)                 if r∉{p,q}

proj(p→q:{l₁:G₁, l₂:G₂}, x) = (EP-CHOICE)
  | proj(G₁,x) ⊕ proj(G₂,x)  if x=p
  | proj(G₁,x) & proj(G₂,x)  if x=q
  | merge(proj(G₁,x),proj(G₂,x)) if x∉{p,q}

proj(end,r)=end (EP-END)
proj(μα.G,r) = (EP-REC)
  | μα.proj(G,r)  if r∈roles(G) ∧ guarded_S(α,proj(G,r))
  | end           if r∉roles(G)
  | ⊥             otherwise
proj(α,r)=α (EP-VAR)

merge(S,S)=S (EP-MERGE)
merge(S₁,S₂)=⊥ if S₁≠S₂ (EP-FAIL)

V ⊢ₚ end (EP-WF-END)
α∈V ⟹ V ⊢ₚ α (EP-WF-VAR)
V,α⊢ₚG ∧ guarded_G(α,G) ⟹ V⊢ₚμα.G (EP-WF-REC)
p≠q ∧ formed(τ) ∧ V⊢ₚG ⟹ V⊢ₚp→q:τ.G (EP-WF-COMM)

p≠q ∧ l₁≠l₂ ∧ V⊢ₚG₁ ∧ V⊢ₚG₂
∧ ∀x∉{p,q}.proj(G₁,x)=proj(G₂,x)
⟹ V⊢ₚp→q:{l₁:G₁,l₂:G₂} (EP-WF-CHOICE)

WF_projectable(G) iff finiteSyntax(G) ∧ ·⊢ₚG
  ∧ ∀r∈roles(G).WF_S(proj(G,r)) (EP-WF)
```

Projection is a partial meta-function. `⊥` rejects a choreography; it is not a session type admitted by `WF_S` and never becomes endpoint control.

### VII.3  Session-Transformer Lift

```text
J^Σ(e) = Γ | Θ ⊢ e @ r : T | Δ ▷ Θ' ; Σ₀⇒Σ₁
Σ ∈ Role ⇀_fin S     session(Σ₀)     session(Σ₁)
SessionOps = {sess::Send[τ],sess::Recv[τ],sess::Close,
              sess::SelectL,sess::SelectR,sess::Offer}
sessionFree(Δ) iff dom(Δ)∩SessionOps=∅
closeStep(Σ,r)=Σ\{r} ∧ r∉dom(closeStep(Σ,r))

mergeFrontier(absent,absent)=absent
mergeFrontier(S,S)=S
mergeFrontier(x,y)=⊥ otherwise

branchJoinΣ({Σᵢ}ᵢ∈I,Σ') iff
  ∀r. fold(mergeFrontier,{lookup(Σᵢ,r)|i∈I})=lookup(Σ',r)
    ∧ lookup(Σ',r)≠⊥
```

`sessionFlow(D,op,v,Θ,Θ')` holds exactly when `D` derives `J^Σ(a)` with `action(D) = (op,v)` and residual `Θ'`, delegation accounts for each occurrence of `R[κ]` once, and `opStep(op,v,Θ',Θ')` holds. For `Send[T]`, the resource leaves the role in the payload `v`. For `Recv[T]`, it enters `Result(op)` and awaits binding by `bindResult`.

`Σ₀⇒Σ₁` is proof relevant even when endpoints match. Only `id_Σ` may be omitted; `close` removes its role.

A session derivation describes how its role responds to each admissible input. To observe a closed instance, supply a closing assignment γ and a typed initial world ω. At a receive or offer the continuation gets the actual payload or label. A local computation can also return, take an internal step, or expose a request to its handler. The source reduction and the named environment determine those steps. Record each committed session action at role r, including the communicated value, before projecting it to a type.

```text
R_r(D,γ,ω; u,a,ω')     finite execution returning a in ω' after word u
I_r(D,γ,ω; z)          execution with infinitely many committed r-actions z

R_r(pure v,γ,ω; u,a,ω') ⇔ u=ε ∧ a=v[γ] ∧ ω'=ω
R_r(bind m (λx.e),γ,ω; w,b,ω₂) ⇔
  ∃u,v,a,ω₁. w=u·v ∧ R_r(m,γ,ω; u,a,ω₁)
    ∧ R_r(e,γ[x↦a],ω₁; v,b,ω₂)                         (DT-SEQ)
I_r(bind m (λx.e),γ,ω; z) ⇔ I_r(m,γ,ω; z)
  ∨ ∃u,a,ω₁,z'. z=u·z' ∧ R_r(m,γ,ω; u,a,ω₁)
    ∧ I_r(e,γ[x↦a],ω₁; z')
```

Here the term in a trace judgment stands for its derivation. The intermediate world carries the ownership, session state, contextual evidence and other declared assumptions at the cut. Binding a resource uses `bindResult`. `LIFT-STRICT` iterates this rule. A conditional follows its evaluated guard. An offer prefixes the selected branch with the peer's actual label. An unrestricted closure returns a value immediately. A session-neutral computation can suspend or diverge. Its identity frontier records the lack of session movement. A successful empty word requires a return derivation. Pending operations and named terminal dispositions retain their own evidence.

The projected language contains the finite returning and productive infinite observations of that instance. Erase payload values only after they have selected every dependent continuation.

```text
SessionAction_K ::= !τ | ?τ | ⊕l | ⊕r | &l | &r | close
SessionTrace_K = νX. 1 + SessionAction_K × X
TraceLanguage_K = ℘(SessionTrace_K)
trace_r(D,γ,ω) =
  {project(u)·✓ | ∃a,ω'. R_r(D,γ,ω; u,a,ω')}
  ∪ {project(z) | I_r(D,γ,ω; z)}

dualAct(!τ)=?τ        dualAct(?τ)=!τ
dualAct(⊕l)=&l        dualAct(&l)=⊕l
dualAct(⊕r)=&r        dualAct(&r)=⊕r
dualAct(close)=close                                            (DT-ACTION)
dualTrace(✓)=✓
dualTrace(a·t)=dualAct(a)·dualTrace(t)                          (DT-TRACE)
dualLanguage(L,L') ⇔ L'={dualTrace(t) | t∈L}                    (DT-LANGUAGE)

frontierDual(Σ,r,Σ',r') ⇔
  (r∈dom(Σ) ∧ r'∈dom(Σ') ∧ dual(Σ@r)=Σ'@r')
  ∨ (r∉dom(Σ) ∧ r'∉dom(Σ'))
```

For guarded recursion, unfold the typed body with its arguments and continue at the actual answer. A productive execution witnesses each infinite projection. For an already exact, positive language equation `F_tr` in which every recursive occurrence lies under an action, its greatest fixed point is `gfix(F_tr)=⋃{L | L⊆F_tr(L)}`. Using that equation for a source program requires both inclusions with the execution observations above.

#### Pairing two session derivations

_Composing_ two roles checks what can happen together. Start at every paired closing assignment and world permitted by their shared contract. Compare residuals after each jointly reachable prefix, retaining actual payloads, delegated authority and FIFO order where the transport witness has queues. At the logical session boundary the checks are as follows.

- Each enabled output must have a matching input of the same kind, value or label at the peer. Follow each such match and check its successor pair. A receiving branch which the sender never selects needs no joint step.
- At a stable pair, either both roles return at their declared exit frontiers or they admit a complementary session step. A logical close consumes each endpoint once. A role at `end` still owes its close.
- Internal choices and answers to independent non-session requests must preserve the relation for every case the contract permits. Administrative work may precede a match. A waiting, diverging or exceptional execution must satisfy its declared outcome and progress assumptions in Π and Φ. Any asynchronous implementation must justify how its ordered sends, deliveries and close realize these logical matches. Retries alone commit no session action.

Call the largest residual relation satisfying these clauses _peerCompatible_. For the same admissible pairs of closed instances define

```text
compatibleTransformer_{r,r'}(D,D') ⇔
  frontierDual(in(ψ),r,in(ψ'),r') ∧ frontierDual(out(ψ),r,out(ψ'),r')
  ∧ ∀paired instances. peerCompatible(D at r,D' at r')            (DT-PAIR)
dualTransformer_{r,r'}(D,D') ⇔
  frontierDual(in(ψ),r,in(ψ'),r') ∧ frontierDual(out(ψ),r,out(ψ'),r')
  ∧ ∀paired instances. dualLanguage(trace_r(D,γ,ω),trace_{r'}(D',γ',ω'))
                                                                 (DT-TRANSFORMER)
where ψ=transformer(D) and ψ'=transformer(D')
```

An application may additionally require exact projected languages or a relation on returned values. For example, a sender that always selects left can pair with a peer that offers both labels. A server that promises to echo the received label must also establish that its reply equals its input. Factoring the echo through a Boolean return gives the same two traces as placing the reply in each offer branch. Independent concatenation would invent two more.

For finite binary choices and Boolean messages, a typed peer for a prescribed word can be constructed from the declared entry and exit. An input arm outside that word still has to reach the same exit. Every finite protocol can run to close, so a closed peer can exercise every successful local path. A live exit can rule out an otherwise legal path. The resulting test for equivalence compares the path and return value on exactly the words for which a peer exists. [Checked fragment](../correspondence.md#which-conversations-can-a-typed-peer-observe)

When a component will be followed by another component, the peer may continue through the cut. Its observable words can then include paths that no peer could exercise while stopping there. In the finite binary fragment, two implementations are interchangeable in every typed continuation exactly when they have the same local word and returned value pairs. To test this, finish the residual protocol and return the original answer. Comparing that one continuation against all closing peers suffices. The entry and residual determine the cut in the complete word. [Composition theorem](../Proof/SessionComposition.lean)

#### Lifting the source typing rules

In a sequence, the session state produced by one term must be the state expected by the next. The composed transformer runs from the first input to the last output.

```text
ψᵢ:Σᵢ₋₁⇒Σᵢ (1≤i≤n)     out(ψᵢ)=in(ψᵢ₊₁) (1≤i<n)
─────────────────────────────────────────────────── (LIFT-STRICT)
(ψ₁;…;ψₙ):Σ₀⇒Σₙ
```

- **Branches (`LIFT-BRANCH`).** All branches start at the same session state. Their outputs must admit a common result `branchJoinΣ({Σᵢ'},Σ')`.
- **Pure terms (`LIFT-PURE`).** Values, pure contextual primitives, and operations outside `SessionOps` preserve the session state (`id_Σ`).
- **Session actions (`LIFT-SESSION`).** Only the session rules in §II.5 type an operation in `SessionOps`. Its administrative `perform` is ineligible for `T-PERFORM` and `T-EXPR-EFFECT`. Reification retains the action's proof index. For `Offer`, it produces a certified `ExprBind` with a `branchJoinΣ` witness.
- **Closures (`LIFT-CLOSURE`).** Storing an unrestricted closure requires `sessionFree(Δ)`. An affine continuation with a nonidentity session transformer carries `sessCap(k)=Σᵢ⇒Σₒ` and cannot be stored. Constructing a recursive function value preserves the current session state.
- **Staging (`LIFT-STAGE`).** Both `reify` and `reflect` preserve `ψ`. Each nonidentity frame carries `frameCap(φ)=Θᵢ⇒Θₒ` and `sessCap(φ)=Σᵢ⇒Σₒ` and cannot be stored. A named policy's staged body and captured frames retain `ψ`. Its delimiter records the identity `id_{out(ψ)}` because installing it performs no session action.
- **Handlers (`LIFT-HANDLE`).** The trace premise `D_h` derives the interpreted body. For a return use the return clause. At a matching operation type the operation clause with the single claim given by `T-CAPTURE` at that cut. Its actions occur in clause order, including any before the resume. A shallow resume runs the saved body. A deep resume reinstalls the handler around it. An unmatched request retains the handler on its reply continuation and remains visible to outer handlers. The [handler reductions](../reduction.md) determine these cases. Recursive uses retain their guardedness premises. A clause resumes once, exits by `handlerExit` with `cap(k)=·⇒·` and `sessCap(k)=id_Σ`, or supplies a named terminal `sessionAbort(d;Σ,Θ,Φ,Π;Θ')`. Clause outputs satisfy `branchJoinΣ`.
- **Policies (`LIFT-POLICY`).** The premise `D_p` checks the whole named policy after substituting `k`. A stopping arm may use only the identity-tail `handlerExit` just described. A retry arm consumes `k` once and preserves `sessCap(k)`. The return and operation clauses share an input and must satisfy `branchJoinΣ` at the output. In the staged policy the body frames and the derivation retain `transformer(D)`. Its `PolicyDelimiter_D` records `policyBoundarySess(D)=id_{out(transformer(D))}`.

For example, suppose a clause selects left, resumes once, and the saved code selects right. The peer sees left then right, even if both selections return to the same session state. For fixed pre-resume actions that return to the captured state, the [protocol criterion](../Proof/ProtocolOrbit.lean) decides when a suffix after the saved code can reproduce every legal finite peer trace and its final state.

For a recursive call, check the body with the typed argument `x:σ`. `LIFT-FIX` requires either guarded session recursion or a finite recursion bound, and the unfolded body must have the claimed transformer.

```text
sessionFixAdmissible(fix(λf.λx:σ.e),ψ:Σ₀⇒Σ₁) iff
  (guardedBySessionRecursor(f,e,μα.S) ∨ ∃N∈ℕ. recursionBound(e,N))
  ∧ bodyTransformer(e[f↦fix(λf.λx:σ.e)])=ψ
```

Exceptional session termination is proof relevant and cannot be inferred from `fail(e)` or affine discard:

```text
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

SessionAbortWitness(d;Σ,Θ,Φ,Π;Θ') ≠ ∅
─────────────────────────────────────────────────────── (SESSION-ABORT)
sessionAbort(d;Σ,Θ,Φ,Π;Θ')
```

Each member of `TerminalSessionDispositionWitness_K(d,Σ)` has exactly the role-indexed proof family defined in the [meta-notation tables](../notation/meta.md). Its domain is `dom(Σ)`. Each role proof has use count one and output `absent`. Distinct role proofs have disjoint session authority and the aggregate output is empty. This adds no `aborted` constructor to `S` or `Ctrl[E]`. Target lowering under the same explicit manifest additionally requires `abortWitness_{Ω,𝓗}(d,x)` for the concrete terminal host failure. A failure with neither unchanged `Σ` nor this witness is not a session exit.

Typed session elaboration is proof relevant:

```text
D : J^Σ(a) with transformer ψ

elabΣ_D(send[τ] v) = perform^ψ sess::Send[τ](v)
elabΣ_D(recv[τ])   = perform^ψ sess::Recv[τ](())
elabΣ_D(close)     = perform^ψ sess::Close(())
elabΣ_D(select_l)  = perform^ψ sess::SelectL(())
elabΣ_D(select_r)  = perform^ψ sess::SelectR(())
elabΣ_D(offer {l→e₁;r→e₂}) =
  bind (perform^ψₒ sess::Offer(()))
    (λb. case b {inl x→elabΣ_{D₁}(e₁);inr y→elabΣ_{D₂}(e₂)})
  where branchJoinΣ({out(D₁),out(D₂)},out(D))

Dynamics(a,D)=Dynamics(elabΣ_D(a)).                 (SESSION-ELAB)
```

Only the session derivation introduces the proof index on `perform^ψ`. `T-PERFORM` supplies no such index. Both `Suspend^ψ` and `pending^ψ` carry it. The target may erase it after recording the action's session step, `actionSessCap(s) = ψ`, and the whole suspension's transition, `suspSessCap(s) = ψ;sessCap(k)`.

```text
Γ|Θ⊢ExprEffect^ψ(op,v):Expr[τ₂]|{op}▷Θ';Σ₀⇒Σ₁
  iff op∈SessionOps\{sess::Offer} ∧ D derives the corresponding §II.5 action,
      sessionFlow(D,op,v,Θ,Θ') ∧ transformer(D)=ψ:Σ₀⇒Σ₁.
                                                        (T-EXPR-SESSION)

offer_D ≜ offer {l→e₁;r→e₂}
D:Γ|Θ⊢offer_D@r:Eff[τ]|Δ▷Θ';ψ:Σ₀⇒Σ₁
OfferExpr_D = ExprBind(ExprEffect^ψₒ(sess::Offer,()),
  BindFrame^ψᵇ(λb.reify(case b {inl x→e₁;inr y→e₂})))
  where ψᵇ carries both branches, branchJoinΣ, and
        frameCap(BindFrame^ψᵇ)=Θ⇒Θ'
──────────────────────────────────────────────── (T-EXPR-OFFER)
Γ|Θ⊢OfferExpr_D@r:Expr[τ]|Δ▷Θ';ψ:Σ₀⇒Σ₁
```

Reflection and Offer require their proof indices; control or storage cannot hide session advancement.

---

## VIII  ENDPOINT CONTROL ALGEBRA

### VIII.1  Carrier & Ordering

```
Obs[P,E]  = P × Ctrl[E]
Ctrl[E]   = { ok, wouldBlock, errMore } ∪ { fail(e) | e ∈ E }
step : X → I → T(Obs[P,E] × X)
```

Given a runner or protocol state `X` and a request for an observation `I`, a step produces both an observation and a successor state through the effect interface `T`. The observation records quantitative progress in the monoid `P` and qualitative control in `Ctrl[E]`. A Go `(count, error)` result exposes these two components.

When only control flow matters, take the control component and apply `π_cf`. All failures then have the same classification.

```text
Ctrl_cf  = { ok, wouldBlock, errMore, fail_cf }

π_cf : Ctrl[E] → Ctrl_cf
π_cf(ok)         = ok
π_cf(wouldBlock) = wouldBlock
π_cf(errMore)    = errMore
π_cf(fail(e))    = fail_cf      for all e ∈ E

fail_cf = [fail(e)]π_cf

∀⊑_cf admitted:
  ok ⊑_cf wouldBlock
  ok ⊑_cf errMore
  wouldBlock ⊑_cf fail_cf
  errMore ⊑_cf fail_cf
```

The choice of policy determines whether `wouldBlock` and `errMore` have a relative order. To reason about which failure occurred, keep the payload in `Ctrl[E]`. When `(E, ⊑ₑ, ⊔ₑ)` is a join-semilattice, the lifted order satisfies `fail(e₁) ⊑ fail(e₂) iff e₁ ⊑ₑ e₂`.

### VIII.2  Quotient Join  ⊔_cf^Π

```
o∈Ctrl_cf; o_nf∈Ctrl_cf\{fail_cf}

ok ⊔_cf^Π ok = ok                              (O-NIL)
ok ⊔_cf^Π wouldBlock = wouldBlock              (O-BLOCK)
ok ⊔_cf^Π errMore = errMore                    (O-MORE)
wouldBlock ⊔_cf^Π errMore = merge_cf^Π(wouldBlock,errMore)
                                                  (O-POLICY)
o ⊔_cf^Π fail_cf = fail_cf                     (O-FAIL-CF)
o ⊔_cf^Π o = o                                 (O-IDEM)
```

### VIII.2.1  Endpoint-Control Merge Policy  Π

```
Π = (⊑_Π,merge_cf^Π)                            (O-POLICY-KIND)

lub_⊑Π(A)=x iff (∀a∈A.a⊑_Πx) ∧ ∀y.((∀a∈A.a⊑_Πy)⇒x⊑_Πy)

⊑_base ⊆ ⊑_Π
admitted_Π(merge_cf^Π(wouldBlock,errMore)=x) iff
  lub_⊑Π({wouldBlock,errMore})=x

Π_strict:   merge_cf^Π(wouldBlock,errMore)=fail_cf
Π_progress: merge_cf^Π(wouldBlock,errMore)=errMore; wouldBlock⊑_ΠerrMore
Π_defer:    merge_cf^Π(wouldBlock,errMore)=wouldBlock; errMore⊑_ΠwouldBlock

carrier(Π_strict,Π_progress,Π_defer)=Ctrl_cf
merge_cf^Π ⊬ synthesize(fail(e))
fail_cf ⊬ terminalPolicy(r,e,Π,Φ)
```

### VIII.2.2  Payload Join and Source Witness

```
Val_K(τ_e) =
  {v | value(v) ∧ ∃r. ∅ | · ⊢ v @ r : τ_e | ε ▷ ·}

OutcomeJoinCarrier_Π[E] iff
  ∃⊑ₑ,⊔ₑ.
    ⊑ₑ:E×E→Bool ∧ ⊔ₑ:E×E→E
    ∧ total(⊔ₑ)
    ∧ ∀a,b,c∈E.
        a⊔ₑa=a ∧ a⊔ₑb=b⊔ₑa
        ∧ (a⊔ₑb)⊔ₑc=a⊔ₑ(b⊔ₑc)
        ∧ (a⊑ₑb ⇔ a⊔ₑb=b)
    ∧ ∃x:Ctrl_cf. admitted_Π(merge_cf^Π(wouldBlock,errMore)=x)
       ∧ (x∈{wouldBlock,errMore}
          ∨ (x=fail_cf ∧ ∃s∈E. strictPayload_Π=s ∧ ∀e∈E.s⊑ₑe))

payloadJoin(Π,E) iff Π selects an instance of OutcomeJoinCarrier_Π[E]
liftMerge_{Π,τ_e} = liftMerge_{Π,Val_K(τ_e)}

W_E:OutcomeJoinCarrier_Π[E]:
e₁,e₂∈E ⇒ fail(e₁) ⊔ₒ^Π fail(e₂)=fail(e₁⊔ₑe₂)
                                                   (O-FAIL-PAYLOAD)
wouldBlock ⊔ₒ^Π errMore = liftMerge_{Π,E}(wouldBlock,errMore)
                                                   (O-LIFT-POLICY)
x=merge_cf^Π(wouldBlock,errMore):
liftMerge_{Π,E}(wouldBlock,errMore)=
  | x if x∈{wouldBlock,errMore} | fail(strictPayload_Π) if x=fail_cf
a,b∈Ctrl[E] ⇒ a ⊔ₒ^Π b = b ⊔ₒ^Π a                (O-COMM)
a,b,c∈Ctrl[E] ⇒
  (a ⊔ₒ^Π b) ⊔ₒ^Π c = a ⊔ₒ^Π (b ⊔ₒ^Π c)        (O-ASSOC)
a∈Ctrl[E] ⇒ a ⊔ₒ^Π a = a                         (O-IDEM-PAYLOAD)
a∈Ctrl[E] ⇒ a ⊔ₒ^Π ok = a                        (O-IDENT)
e∈E ∧ o_nf∈{ok,wouldBlock,errMore}
  ⇒ o_nf ⊔ₒ^Π fail(e) = fail(e)                  (O-FAIL)
```

`⊔_cf^Π` is total. Generic `⊔ₒ^Π` requires `W_E`; source `⊔ₒ` uses the type-indexed instance `W_J` without identifying Object_K with either Meta_K join.

For the source rule, `W_J : OutcomeJoinWitness_Π[τ_e]` names the payload algebra selected by the policy declaration. At a closed type its carrier is `Val_K(τ_e)`. For an open type the declaration supplies the algebra at each admitted closing type substitution. Reduction and compilation use the same selection. Two algebras on Boolean errors, for example conjunction and disjunction, can both satisfy the algebraic laws and give different answers. Resolve `W_J` at the instantiated payload type of each join before erasing that type. Implementations may share a selection across instances when the resulting joins agree for the observations of every permitted continuation. A specialized join needs no runtime type argument.

Policy admission for the source also checks what a caller can observe. Fix any admissible instantiation and proof world. Let `R` be the value relation for the payload at that world. Write `⊔₁` and `⊔₂` for the selected payload merges in the two executions, and `m₁` and `m₂` for their results on `wouldBlock` joined with `errMore`. The two obligations are

```text
a R a′ ∧ b R b′  ⇒  (a ⊔₁ b) R (a′ ⊔₂ b′)
(m₁, m₂) ∈ ⟦Outcome[τ_e]⟧ᵛ
```

Under a common strict policy the second obligation relates the two least payloads. Under a common progress or defer policy both executions select the same nonfailure constructor. These two tests are necessary and sufficient for the entire outcome join to preserve related inputs. With a change of representation, they also characterize preservation of the aggregate of every finite batch of reports. A batch of two exhibits any failure. [Join and batch theorems](../Proof/OutcomeJoin.lean)

### VIII.3  Predicate Lattice

Each predicate selects a set of endpoint controls. Inclusion orders these sets, with the empty set at the bottom. For example, `errMore` satisfies both `isProgress` and `isSemantic`. A blocked operation satisfies only the second of those two predicates.

| Control | `isWouldBlock` | `isMore` | `isSemantic` | `isNonFailure` | `isProgress` |
|---|---|---|---|---|---|
| `ok` | No | No | No | Yes | Yes |
| `wouldBlock` | Yes | No | Yes | Yes | No |
| `errMore` | No | Yes | Yes | Yes | Yes |
| `fail(e)` | No | No | No | No | No |

At a Go boundary, apply this table after `fromError_Ω` has selected one control from the raw error. [Go outcome mapping](../realization/compilation.md#vi8--endpoint-control-compilation)

```text
isWouldBlock(o) = (o = wouldBlock)                        (P-WB)
isMore(o)       = (o = errMore)                           (P-MORE)
isSemantic(o)   = isWouldBlock(o) ∨ isMore(o)             (P-SEM)
isNonFailure(o) = ¬∃e. o = fail(e)                        (P-NF)
isProgress(o)   = (o = ok) ∨ (o = errMore)                (P-CTRL-PROG)

Inclusion:
  IsWouldBlock ⊆ IsSemantic ⊆ IsNonFailure               (P-INC-WB)
  IsMore ⊆ IsSemantic ⊆ IsNonFailure                     (P-INC-MORE)
  IsMore ⊆ IsProgress ⊆ IsNonFailure                     (P-INC-PROG)
  IsWouldBlock ∩ IsProgress = ∅                           (P-DISJOINT)

Obs-level live-frontier laws:
  q_out(ρ)=errMore ∧ localObs(e,r)=(p,errMore)
    ⟹ successorAuthority(ρ) ∧ liveFrontier(e,r)          (P-MORE-LIVE)
  errMore ⊬ p > 0                                           (P-MORE-NO-BYTE)
  localObs(e,r)=(p,errMore) ⟹ ¬terminalOk(e,r)           (P-MORE-NONTERM)
```

For a read that reports `(0, errMore)`, `isProgress` is true and the byte count is zero. The control describes a live operation with a successor. Read the payload `p` to find out how many bytes this observation delivered.

### VIII.4  Endpoint-Control Propagation

```
ctrl(pure v)             = ok                             (CP-PURE)
ctrl(bind m (λx. e))     =                                (CP-BIND)
  | ctrl(e[v/x]) if ctrl(m) = ok  ∧  m ↦* pure v
  | ctrl(m)      otherwise
ctrl(then m n)           =                                (CP-THEN)
  | ctrl(n)      if ctrl(m) = ok
  | ctrl(m)      otherwise
ctrl(handle m with h)    =                                (CP-HANDLE)
  | ctrl(eᵣ[v/x])          if m ↦* pure v
  | ctrl(eᵢ[v/pᵢ, k/kᵢ])  if m ↦* 𝔈[perform op(v)]
ctrl(perform op(v))      = ⊥                              (CP-PERFORM)
```

### VIII.5  Three-Tier Mapping

The readiness policy selects how the runner responds to the observed control.

| Observation | Response |
|---|---|
| `ok` | **Strike / Complete.** Return directly. |
| `errMore` | **Strike / Continue.** A successor is live. Inspect `P` separately for the amount of progress. |
| `wouldBlock` on local contention | **Spin.** Use a hardware pause through `spin.Pause` or `spin.Wait`. |
| `wouldBlock` while waiting for external I/O | **Adapt.** Use software backoff through `iox.Backoff`. |
| `fail(e)` | **Failure.** Treat the failure as terminal only when `terminalPolicy` permits it. |

### VIII.6  Policy Algebra

```
PolicyAction = { Return, Retry }

Ctrl_sem = {wouldBlock,errMore} ⊂ Ctrl[E]
SemanticPolicy = (Op × Ctrl_sem) → PolicyAction × Effect

P_io(op,o) = (action(P_io,op,o), yield(P_io,op))

Op = { CopyRead, CopyWrite, CopyWriterTo, CopyReaderFrom,
       TeeReaderRead, TeeReaderSideWrite,
       TeeWriterPrimaryWrite, TeeWriterTeeWrite }

ReturnPolicy(op)  = (wouldBlock → (Return,noEffect),
                     errMore → (Return,noEffect))               (POL-RET)
YieldPolicy(op)   = (wouldBlock → (Retry,Gosched),
                     errMore → (Return,noEffect))
                                                                (POL-YIELD)
YieldOnWriteWB(op) =                                           (POL-WRITE)
  | (wouldBlock → (Retry,Gosched))   if isWriteOp(op)
  | (wouldBlock → (Return,noEffect)) if isReadOp(op)
  | (errMore → (Return,noEffect))    always

isWriteOp(op) = op ∈ {CopyWrite, CopyWriterTo, CopyReaderFrom,
                       TeeReaderSideWrite, TeeWriterPrimaryWrite,
                       TeeWriterTeeWrite}
isReadOp(op)  = op ∈ {CopyRead, TeeReaderRead}
```

For an unrestricted accumulator type `τ_a`, the three policies have the following clauses. The yield callback has type `y : Unit⇒[Δ_y]Eff[Unit]` and the backoff callback has type `b : Unit⇒[Δ_b]Eff[Unit]`.

```text
  policyClauses(ReturnPolicy_{τ_e}) =
    { iox::WouldBlock[τ_a](p,k) → pure (inr (p,wouldBlock))
    ; iox::More[τ_a](p,k)       → pure (inr (p,errMore))
    ; return x                → pure (inl x) }                 (POL-SH-RET)

  policyClauses(YieldPolicy_{τ_e}) =
    { iox::WouldBlock[τ_a](p,k) → then (y()) (k ())
    ; iox::More[τ_a](p,k)       → pure (inr (p,errMore))
    ; return x                → pure (inl x) }                 (POL-DEEP-YIELD)

  policyClauses(BackoffPolicy_{τ_e}) =
    { iox::WouldBlock[τ_a](p,k) → then (b()) (k ())
    ; iox::More[τ_a](p,k)       → pure (inr (p,errMore))
    ; return x                → pure (inl x) }                 (POL-DEEP-BACKOFF)
```

A clause that stops may discharge its unused affine continuation through `handlerExit` only when `sessCap(k) = id_Σ`. A retry clause calls `k ()` once on `wouldBlock` and retains its saved session transition. On `errMore`, it returns the live frontier. `LIFT-POLICY` checks that the branches agree on their resulting session state through `branchJoinΣ`.

`T-POLICY-RETURN`, `T-POLICY-YIELD`, and `T-POLICY-BACKOFF` are the only typing rules for these forms. Applying a policy to `m` installs its clauses through its own reduction rules. The two retry policies use guarded recursion in those rules. `DEEP-FIX` applies only to a generic source `handle`, and generic direct and staged handlers exclude `ioxControlOp`. The rules keep computations out of `Γ`, expose callback effects in `Δ_y` or `Δ_b`, and require explicit scheduling assumptions. Any proof that a retry makes progress or is fair must supply its premises in `Φ`.

### VIII.7  Backoff Coalgebra

```
F : S → S × Duration

S = {seed} ∪ {block(n,i) | n ≥ 1 ∧ 0 ≤ i < n}
active(seed) = block(1,0)
active(block(n,i)) = block(n,i)

next : S → S × Duration
next(s) =
  let block(n,i) = active(s) in
  let d₀ = min(base × n, max) in
  let d = jitter(d₀) in
  | (block(n+1,0), d)    if i+1 ≥ n     (advance block)
  | (block(n,i+1), d)    otherwise      (step within block)

base = 500µs                            (DefaultBackoffBase)
max  = 100ms                            (DefaultBackoffMax)

jitter(d₀) = d₀ + d₀ × (prng() % 256 - 128) / 1024
```

Unfolding the coalgebra `(S, next)` gives a stream of sleep durations. The base delay grows with the block number up to `max`. Jitter varies the individual durations within the bounds below.

```text
  unfold : S → Stream[Duration]
  unfold(s) = let (s', d) = next(s) in d :: unfold(s')

Laws:
  d₀(s) = min(base × n(active(s)), max)                  (BK-CAP)
  ∀s. 7/8 × d₀(s) ≤ π₂(next(s)) < 9/8 × d₀(s)           (BK-JITTER)
  ∀s. π₂(next(s)) < 9/8 × max                           (BK-BOUNDED)
  next(seed) = (block(2,0), jitter(base))                (BK-INIT)
  reset(s) = seed                                        (BK-RESET)
```

### VIII.8  Copy Engine

```
copyEngine_{P_io} : Writer × Reader × (Unit + Seeker)
                    → Eff[Int × Outcome[HostError]]
copyEngine_{P_io,Ω} : Writer × Reader
                      → Eff[Int × Outcome[HostError]]

P_io : SemanticPolicy
P_io ∉ Planes_K

EOF, ErrShortWrite, ErrNoSeeker : HostError

seekCap_Ω : Reader → Unit + Seeker
buf_Ω : Bytes, |buf_Ω| > 0
read_Ω  : Reader × Bytes → Int × Outcome[HostError]
write_Ω : Writer × Bytes → Int × Outcome[HostError]
seekCurrent_Ω : Seeker × Int → Int × Outcome[HostError]

read_Ω(src,b)=(n,o)  ⟹ 0 ≤ n ≤ |b|
write_Ω(dst,b)=(n,o) ⟹ 0 ≤ n ≤ |b|

fromCopyError_Ω(nil) = ok
fromCopyError_Ω(e) = wouldBlock if e = iox.ErrWouldBlock
                     | errMore if e = iox.ErrMore
                     | fail(e) otherwise

copyRollbackSemantic_Ω(e) iff
  fromError_Ω(e) ∈ {wouldBlock,errMore}

copyRollbackRequired_Ω(o) iff
  o ∈ {wouldBlock,errMore}
  ∨ ∃e. o=fail(e) ∧ copyRollbackSemantic_Ω(e)

returnAfterRollback(seekCap,b,off,o) =
  if off = |b| then pure (off,o)
  else case seekCap {
    inl _ → pure (off,fail ErrNoSeeker)
  ; inr s → let (_,o_s) = seekCurrent_Ω(s,off-|b|) in
             match_o o_s {
               ok     → pure (off,o)
             ; wb     → pure (off,wouldBlock)
             ; more   → pure (off,errMore)
             ; fail x → pure (off,fail x) } }

writeAll_{P_io}(dst,seekCap,b,off) =
  if off = |b| then pure (off,ok)
  else
    let (n,o_w) = write_Ω(dst,b[off:]) in
    let off' = off+n in
    match_o o_w {
      ok     → if n = 0 then pure (off',fail ErrShortWrite)
               else writeAll_{P_io}(dst,seekCap,b,off')
      wb     → if action(P_io,CopyWrite,wb)=Retry
               then (then (yield(P_io,CopyWrite)())
                          (writeAll_{P_io}(dst,seekCap,b,off')))
               else returnAfterRollback(seekCap,b,off',wouldBlock)
      more   → if action(P_io,CopyWrite,more)=Retry
               then (then (yield(P_io,CopyWrite)())
                          (writeAll_{P_io}(dst,seekCap,b,off')))
               else returnAfterRollback(seekCap,b,off',errMore)
      fail x → if copyRollbackSemantic_Ω(x)
               then returnAfterRollback(seekCap,b,off',fail x)
               else pure (off',fail x)
    }

copyEngine_{P_io}(dst, src, seekCap) =
  let (n, o_r) = read_Ω(src, buf_Ω) in
  if n = 0 then
    match_o o_r {
      ok     → pure (0, ok)                              (CP-ZERO-CASE)
      wb     → if action(P_io,CopyRead,wb)=Retry
               then (then (yield(P_io,CopyRead)())
                          (copyEngine_{P_io}(dst,src,seekCap)))
               else pure (0, wouldBlock)
      more   → if action(P_io,CopyRead,more)=Retry
               then (then (yield(P_io,CopyRead)())
                          (copyEngine_{P_io}(dst,src,seekCap)))
               else pure (0, errMore)
      fail x → if x = EOF then pure (0, ok)
               else pure (0, fail x)
    }
  else
    let (nw, o_w) = writeAll_{P_io}(dst,seekCap,buf_Ω[:n],0) in
    match_o o_w {
      wb     → pure (nw, wouldBlock)
      more   → pure (nw, errMore)
      fail x → pure (nw, fail x)
      ok     → match_o o_r {
        ok     → bind (copyEngine_{P_io}(dst,src,seekCap))
                      (λ(m,o). pure (nw+m, o))
        wb     → if action(P_io,CopyRead,wb)=Retry
                 then (then (yield(P_io,CopyRead)())
                            (bind (copyEngine_{P_io}(dst,src,seekCap))
                              (λ(m,o). pure (nw+m,o))))
                 else pure (nw, wouldBlock)
        more   → if action(P_io,CopyRead,more)=Retry
                 then (then (yield(P_io,CopyRead)())
                            (bind (copyEngine_{P_io}(dst,src,seekCap))
                              (λ(m,o). pure (nw+m,o))))
                 else pure (nw, errMore)
        fail x → if x = EOF then pure (nw, ok)
                 else pure (nw, fail x)
      }
    }

copyEngine_{P_io,Ω}(dst,src) =
  copyEngine_{P_io}(dst,src,seekCap_Ω(src))
```

`read_Ω`, `write_Ω`, and `seekCurrent_Ω` preserve the exact host count or offset; `seekCurrent_Ω` is current-relative. The read/write result bounds are host-interface contract premises in `Ω`, not invented endpoint failures. `fromCopyError_Ω` performs identity-sensitive classification on the raw error slot. The wrapped-error bridge `fromError_Ω` is used only by `copyRollbackSemantic_Ω` to preserve the host's data-integrity rollback rule; it does not change the returned wrapped error into semantic endpoint control. `buf_Ω` names either a supplied nonempty buffer or a target-local fixed buffer together with its lifetime, allocation, and payload-preservation witness. These are checked Meta_K adapter bindings with declared latent rows, not hidden source primitives.

`writeAll_{P_io}` and `copyEngine_{P_io}` are control-interpreter equations. They elaborate through `E-FIX` only after Ω lowers each adapter to declared operations with visible effect rows: `writeAll` passes the next offset to `self`, while `copyEngine` uses a unit thunk and calls `self ()`. Neither places an `Eff` computation in `Γ`. The surface `copy dst src` remains the operation sugar from §I.13 and is interpreted by this policy-aware slow-path engine. A target `WriterTo` or `ReaderFrom` dispatch remains a separate checked target path and enters correspondence only through `fastPathCorresponds_Ω`. `seekCap_Ω` is the checked target adapter from `(CC-SEEK-CAP)`; it cannot become a source coercion or create a kernel plane.

The policies give the slow copy path three observable behaviors.

- **Return (`CP-RET`).** Under `ReturnPolicy`, the engine behaves as the policy-aware slow copy that returns a semantic observation without retrying.
- **Yield (`CP-YIELD`).** Under `YieldPolicy`, the engine retries `wouldBlock` on either side and returns `errMore` as a live frontier.
- **Yield on write (`CP-WRITE-YIELD`).** Under `YieldOnWriteWB`, the engine retries a write-side `wouldBlock` and returns a read-side `wouldBlock`.

```text
  read_Ω(src,buf_Ω) = (0,ok) → stop copying, return (written,ok)
                                                         (CP-ZERO-STOP)
  read_Ω(src,buf_Ω) = (n,fail EOF) ∧ n>0
    → write all n bytes, then return (written,ok)
                                                         (CP-EOF-ABSORB)
  write error dominates read ErrWouldBlock/ErrMore under
  write-dominant merge policies:
    writeErr ⊔ₒ readSemantic = writeErr
      if readSemantic ∈ {wouldBlock, errMore}            (CP-WRITE-DOM)
```

### VIII.9  Semantic Preservation

These rules apply to any invocation `ι` of `Copy`, `CopyN`, `CopyBuffer`, `Tee`, `TeeReader`, or `TeeWriter`, including a checked instantiation for profile `Ω`. Under `ReturnPolicy`, `selectedReturn(ι,ReturnPolicy,side,o)` means that the chosen observation on that side is `o`. The engine returns without retrying or encountering a later observation that takes precedence under `Π`.

```text
  selectedReturn(ι,ReturnPolicy,side,o)
    ⟹ ctrl(ι) = o                                        (SP-SELECT)

  selectedReturn(ι,ReturnPolicy,read,wouldBlock)
    ⟹ ι returns wouldBlock                                (SP-WB)
  selectedReturn(ι,ReturnPolicy,read,errMore)
    ⟹ ι returns errMore                                   (SP-MORE)
  selectedReturn(ι,ReturnPolicy,write,wouldBlock)
    ⟹ ι returns wouldBlock                                (SP-WRITE-WB)

```

**SP-RETRY.** For any policy `P_io`, when `action(P_io,op,o) = Retry`, consume the observation only through `yield(P_io,op)()`. Preserve `Θ` and `Σ`, retain the progress and fairness obligation in `Φ`, and observe a distinct successor frontier. A later success belongs to that successor.

**SP-UNWRAP.** An invocation that returns `wouldBlock` or `errMore` must return the original sentinel directly.

**SP-FASTPATH.** Using `WriterTo` or `ReaderFrom` to bypass the ordinary copy loop requires evidence that both paths report the same endpoint control.

```text
fastPathCorresponds_Ω(src,dst)
  ⟹ ctrl(copyFastPath src dst) = ctrl(copySlowPath src dst)
```

On a partial write for which rollback is required, rewind the source by the unwritten byte count. This rule also covers a wrapped semantic error classified as `fail(e)`. A source with no seeker yields `ErrNoSeeker`.

```text
  write_Ω(dst, buf_Ω[:n]) = (nw, o_w)
  ∧ copyRollbackRequired_Ω(o_w) ∧ nw < n
  ∧ seekCap_Ω(src) = inr s
  ⟹ seekCurrent_Ω(s, -(n-nw))                            (SP-ROLLBACK)
  write_Ω(dst, buf_Ω[:n]) = (nw, o_w)
  ∧ copyRollbackRequired_Ω(o_w) ∧ nw < n
  ∧ seekCap_Ω(src) = inl ()
  ⟹ fail(ErrNoSeeker)                                    (SP-NOSEEKER)
```

### VIII.10  Endpoint-Control Preservation

Endpoint-local control observations are exact. Policies may aggregate observations, but they may not silently rewrite what a role observed.

```
sessionTerminalAt(r,Σ) iff
  r∉dom(Σ) ∨ head_μ(Σ@r)=end

localObs(ι, r) = (p_r, c_r) ∈ Obs[P,E]                    (EP-LOCAL)
peer≠r ∧ localObs(ι,peer)=(p_peer,c_peer) ∈ Obs[P,E] (EP-PEER)

sessionObs_Π(ι, r, peer) =
  (p_r ⊕_P p_peer, c_r ⊔ₒ^Π c_peer)                       (EP-AGGR)
  defined only if payloadJoin(Π,E)

π_ctrl(localObs(ι,r)) = c_r                                (EP-EXACT)

c_r=wouldBlock ⟹ Θ'=Θ                                 (EP-WB-OWN)
c_r=wouldBlock ⟹ Σ'=Σ                                  (EP-WB-SESS)
q_out(ρ)=c_r=errMore ⟹ successorAuthority(ρ) ∧ liveFrontier(ι,r)
  ∧ ¬terminalOk(ι,r)
  ∧ declaredAuthorityFlow(Θ,Θ')
  ∧ (Σ'=Σ ∨ ∃a. sessionStep(Σ,r,a,Σ'))            (EP-MORE-FLOW)
c_r=fail(e) ∧ terminalPolicy(r,e,Π,Φ)
  ⟹ terminal(r)
    ∧ declaredAuthorityFlow(Θ,Θ')
    ∧ ((Σ'=Σ ∧ sessionTerminalAt(r,Σ))
       ∨ (Σ'=∅ ∧ ∃d.sessionAbort(d;Σ,Θ,Φ,Π;Θ')))     (EP-FAIL-TERM)
c_r=fail(e) ∧ ¬terminalPolicy(r,e,Π,Φ)
  ⟹ recoverableFailure(r,e,Π,Φ)
    ∧ declaredAuthorityFlow(Θ,Θ')
    ∧ roleSlice(Θ',r)=roleSlice(Θ,r) ∧ Σ'=Σ       (EP-FAIL-RECOVER)

transport(r → r', endpoint) requires an explicit session step
  p → q : τ . G
or explicit delegation; no pure rule coerces Located_r[τ_a] to
Located_{r'}[τ_a].                                       (EP-ROLE)
```

`EP-LOCAL` is exact; `EP-AGGR` is observer-only and cannot rewrite either local projection.

Concrete runner refinements:

```
pending(tok) = susp₁ ∧ pending(tok) = susp₂ ⟹ susp₁ = susp₂ (EP-TOK-AFF)

q_out(ρ)=errMore ⟹ successorAuthority(ρ)                 (EP-MORE-LIN)
```

The operation signature and runtime route must justify the successor's authority. If they cannot, the runner must reject the new suspension or give it a fresh token. Reusing an old route requires its own evidence. At most one ownership claim can authorize the endpoint at each step.

---
