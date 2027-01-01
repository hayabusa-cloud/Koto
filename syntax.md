# Koto Syntax

## Reading the grammar

The grammar distinguishes values from computations and local session types from global protocols. It defines effects, constraints, terms, handlers, and the expressions, frames, and contexts used by the runner. Each named policy has one expression form.

To write a file for `koto check`, start with the [executable source grammar](compiler.md#source-language). The grammar here also covers terms used in the metatheory.

A contextual form either constructs a value, eliminates it with a named operation, or exposes an explicit execution boundary. Its ambient data is unrestricted and its focus keeps its original usage. For example, a `View` with a linear handle at its focus still carries the obligation to use that handle exactly once.

Expand auxiliary forms and ordinary abbreviations before typing. For example, `ask[τ]` stands for `perform cove::Ask[τ](())`. A session action has its own typing rule. To elaborate `send[τ] v`, first check that the role can send a `τ` at its current session state. The resulting derivation supplies the transition attached to the operation. [Sugar](#i13--sugar) · [Session typing](typing.md#ii5--sessions)

## I  SYNTAX (DNF)

### I.1  Value Types  τ

```
τ ::= Unit                                              (VT-UNIT)
    | Bool                                               (VT-BOOL)
    | Int                                                (VT-INT)
    | Bytes                                              (VT-BYTES)
    | Addr                                               (VT-ADDR)
    | Duration                                           (VT-DUR)
    | HostError                                          (VT-HOST-ERROR)
    | τ₁ → τ₂                                           (VT-FUN)
    | τ ⇒[Δ] T                                          (VT-KLEISLI-FUN)
    | τ ⊸[Δ] T                                          (VT-AFFINE-FUN)
    | τ₁ × τ₂                                           (VT-PROD)
    | τ₁ + τ₂                                           (VT-SUM)
    | ∀α. τ                                              (VT-FORALL)
    | ∀α <: F[α]. τ                                     (VT-FORALL-F)
    | μα. τ                                              (VT-REC)
    | α                                                  (VT-VAR)
    | Outcome[τ]                                         (VT-OUTCOME)
    | View[τ₁, τ₂]                                       (VT-VIEW)
    | Req[τ]                                             (VT-REQ)
    | ReqExpr[τ]                                         (VT-REQ-EXPR)
    | World[τ]                                           (VT-WORLD)
    | StepIndex                                          (VT-STEP-INDEX)
    | Preorder[τ]                                        (VT-PREORDER)
    | Transition[τ]                                      (VT-TRANSITION)
    | Forcing[τ]                                         (VT-FORCING)
    | ForcingExpr[τ]                                     (VT-FORCING-EXPR)
    | Relation[τ₁, τ₂]                                   (VT-REL)
    | IndexedView[τ₁, τ₂]                                (VT-IVIEW)
    | Rule[τ]                                            (VT-RULE)
    | RuleExpr[τ]                                        (VT-RULE-EXPR)
    | Report                                             (VT-REPORT)
    | Checked[τ₁, τ₂]                                    (VT-CHECKED)
    | CheckedExpr[τ₁, τ₂]                                (VT-CHECKED-EXPR)
    | Guarded[τ₁, τ₂]                                    (VT-GUARDED)
    | GuardedExpr[τ₁, τ₂]                                (VT-GUARDED-EXPR)
    | SuspensionView[τ₁, τ₂; Δ]                          (VT-SVIEW)
    | IndexedSuspensionView[τ₁, τ₂; Δ]                   (VT-ISVIEW)
    | Frontier[τ₁, τ₂; Δ]                                (VT-FRONTIER)
    | IndexedFrontier[τ₁, τ₂; Δ]                         (VT-IFRONTIER)
    | PolicyFrontier[τ₁, τ₂]                             (VT-POLICY-FRONTIER)
    | Resumed[τ]                                         (VT-RESUMED)
    | Reader                                             (VT-READER)
    | Writer                                             (VT-WRITER)
    | Seeker                                             (VT-SEEKER)
    | Op                                                 (VT-OPDESC)
    | PolicyAction                                       (VT-POLICY-ACTION)
    | Effect                                             (VT-POLICY-EFFECT)
    | Shadow[κ]                                           (VT-SHADOW)
    | R[κ]                                                (VT-RESOURCE)
    | ⊥                                                  (VT-BOTTOM)
```

```
κ ::= Fd                                                 (K-FD)
    | Sock                                                (K-SOCK)
    | Ring                                                (K-RING)
    | EventFd                                             (K-EVENTFD)
    | TimerFd                                             (K-TIMERFD)
    | BufReg                                              (K-BUFREG)
    | IoVecReg                                            (K-IOVECREG)
    | CQEBuf                                              (K-CQEBUF)
    | Token[κ]                                            (K-TOKEN)
    | SQE[κ]                                              (K-SQE)
```

| Form | Structural law |
|------|----------------|
| `Addr`, `Duration` | `Γ ⊢ v : τ` |
| `Resumed[τ]` | typed resumption payload; host erasure carries no extra authority |
| `Reader`, `Writer`, `Seeker` | copy-engine interface carriers |
| `Op`, `PolicyAction`, `Effect` | policy-schema carriers; not effect rows |
| `Shadow[κ]` | weakening + contraction admissible |
| `R[κ]` | `Θ`-linear; no `Γ` structural rule |
| `Outcome[τ_e]` | `un(τ_e) ⇒ ok,wouldBlock,errMore : Outcome[τ_e]`; `un(τ_e) ∧ v:τ_e ⇒ fail v : Outcome[τ_e]` |
| `τ_e` | type index; not a semantic plane |

The auxiliary types have source formation rules independent of the target profile. The first clause below requires a formation derivation. The second requires every such derivation to be independent of `Ω`.

```text
targetIndependentSourceFormation(a) iff
  (∃Ξ,Γ,D. D : Ξ;Γ ⊢ a valtype)
  ∧ ∀Ξ,Γ,D,Ω:TargetProfile_K.
      D : Ξ;Γ ⊢ a valtype ⇒ Ω∉FV(D)

Aux_K = { Resumed[τ], Reader, Writer, Seeker, Op, PolicyAction, Effect }
```

**AUX-CARRIER.** Each member of `Aux_K` is a declared abstract source interface or a carrier for a policy schema. Each satisfies `targetIndependentSourceFormation(a)`. To use a host value at one of these types, elaborate it with `auxElab_Ω` before source typing. These types add no kernel plane, ownership, runner memory, endpoint-control constructor, or implicit scheduling authority.

**AUX-LOCATED.** In the metatheory, `Located_r[τ_a]` denotes a value of type `τ_a` in a judgment at role `r`. Only the judgment supplies the role index. The source grammar has no corresponding type constructor.

The source language defines resource kinds independently of the target. For every well-formed kind `κ`, both `Token[κ]` and `SQE[κ]` are well-formed types. To compile `R[κ]`, a target profile `Ω` must establish `resourceInstantiable_Ω(κ)`. To compile `Shadow[κ]`, it must establish `shadowable_Ω(κ)`. Each target table has entries for exactly the kinds that meet its condition.

### I.2  Computation Types  C

```
C ::= Eff[τ]                                            (C-EFF)
    | Cont[R, τ]                                         (C-CONT)
    | Expr[τ]                                            (C-EXPR)
```

The grammars for values and computations refer to each other. A pure function has no latent computation. For a function of type `τ ⇒[Δ] T`, `Δ` lists the effects a call may perform. The function can be reused. The affine form `τ ⊸[Δ] T` allows at most one use.

`Cont[R,τ]` fixes one answer type `R` while returning `τ` to its delimited context. Its return and sequencing rules are the fixed-answer instances in [§II.6](typing.md#ii6--delimited-control); `reset` produces `Eff[R]`.

```text
T ::= τ | C
u ::= U | A | L
U ⊔ A = A     U ⊔ L = L     A ⊔ L = L

F_val[τ̄] ∈ {
  View[τ₁,τ₂], Req[τ], ReqExpr[τ], World[τ], Preorder[τ],
  Transition[τ], Forcing[τ], ForcingExpr[τ], Relation[τ₁,τ₂],
  IndexedView[τ₁,τ₂], Rule[τ], RuleExpr[τ], Checked[τ₁,τ₂],
  CheckedExpr[τ₁,τ₂], Guarded[τ₁,τ₂], GuardedExpr[τ₁,τ₂], Resumed[τ]
}
F_row[τ₁,τ₂;Δ] ∈ {
  SuspensionView[τ₁,τ₂;Δ], IndexedSuspensionView[τ₁,τ₂;Δ],
  Frontier[τ₁,τ₂;Δ], IndexedFrontier[τ₁,τ₂;Δ]
}

use(Unit|Bool|Int|Bytes|Addr|Duration|HostError|StepIndex|Report|⊥|Shadow[κ]) = U
use(Reader|Writer|Seeker|Op|PolicyAction|Effect) = U
use(τ₁→τ₂) = U       use(τ⇒[Δ]T) = U       use(τ⊸[Δ]T) = A
use(R[κ]) = L        use(Resumed[τ]) = use(τ)
use(τ₁×τ₂) = use(τ₁+τ₂) = use(τ₁) ⊔ use(τ₂)
use(Outcome[τ]) = U if un(τ); otherwise Outcome[τ] is ill formed
use(PolicyFrontier[τ₁,τ₂]) = use(τ₁) ⊔ use(τ₂)
use(SuspensionView[τ₁,τ₂;Δ]) = use(IndexedSuspensionView[τ₁,τ₂;Δ])
  = A
use(Frontier[τ₁,τ₂;Δ]) = use(IndexedFrontier[τ₁,τ₂;Δ])
  = A ⊔ use(τ₂)
use(View[τ₁,τ₂]) = use(IndexedView[τ₁,τ₂]) = use(τ₂)
use(Checked[τ₁,τ₂]) = use(CheckedExpr[τ₁,τ₂]) = use(τ₂)
use(Guarded[τ₁,τ₂]) = use(GuardedExpr[τ₁,τ₂]) = use(τ₂)
use(Req[τ] | ReqExpr[τ] | World[τ] | Preorder[τ] | Transition[τ]) = U
use(Forcing[τ] | ForcingExpr[τ] | Rule[τ] | RuleExpr[τ]) = U
use(Relation[τ₁,τ₂]) = U

Ξ ::= · | Ξ,α:u | Ξ,α:u⊧F
use_Ξ(α) = u when α:u ∈ Ξ or α:u⊧F ∈ Ξ
use_Ξ extends the displayed equations homomorphically through free variables;
use_{Ξ,Γ}(τ)=use_Ξ(τ) for non-quantified τ.

𝒬 ::= ∀α.τ | ∀α<:F[α].τ

Adm_{Ξ,Γ}(∀α.τ) =
  {u∈{U,A,L} | form_{Ξ,α:u;Γ}(τ)}
Adm_{Ξ,Γ}(∀α<:F[α].τ) =
  {u∈{U,A,L} | Ξ,α:u;Γ ⊢ F[α] family
               ∧ form_{Ξ,α:u⊧F;Γ}(τ)}

usageInvariant_{Ξ,Γ}(𝒬) iff
  Adm_{Ξ,Γ}(𝒬)≠∅
  ∧ ∃u_body∈{U,A,L}.
      ∀u∈Adm_{Ξ,Γ}(𝒬). bodyUse_{Ξ,Γ}(𝒬,u)=u_body

bodyUse_{Ξ,Γ}(∀α.τ,u) = use_{Ξ,α:u;Γ}(τ)
bodyUse_{Ξ,Γ}(∀α<:F[α].τ,u) = use_{Ξ,α:u⊧F;Γ}(τ)
admitUse_{Ξ,Γ}(𝒬,u) iff
  usageInvariant_{Ξ,Γ}(𝒬) ∧ u∈Adm_{Ξ,Γ}(𝒬)
use_{Ξ,Γ}(𝒬)=u_body iff
  usageInvariant_{Ξ,Γ}(𝒬)
  ∧ ∀u∈Adm_{Ξ,Γ}(𝒬). bodyUse_{Ξ,Γ}(𝒬,u)=u_body

RecAdm_{Ξ,Γ}(α,τ) =
  {u∈{U,A,L} | form_{Ξ,α:u;Γ}(τ) ∧ use_{Ξ,α:u;Γ}(τ)=u}
use_{Ξ,Γ}(μα.τ) = min_{U≤A≤L} RecAdm_{Ξ,Γ}(α,τ)
  when α is guarded and RecAdm_{Ξ,Γ}(α,τ)≠∅

un(τ) iff use(τ)=U     aff(τ) iff use(τ)=A     lin(τ) iff use(τ)=L
pairwiseDisjoint(un,aff,lin)
Γ ::= · | Γ,x:τ       only if un(τ)
Θ ::= · | Θ,x:τ       only if aff(τ) ∨ lin(τ)

guarded(α,τ) iff every free α in τ is strictly positive,
  lies below SuspensionView or IndexedSuspensionView,
  and occurs in no function domain or constraint-family index.

```

`RecAdm` selects the least formed self-consistent usage. `Ξ` is a formation-only type-variable usage context, not a Koto plane; quantifier elaboration erases it after checking. An affine resumption may be consumed once or discharged by its enclosing handler boundary. It may never be contracted, and ordinary source weakening cannot discard it. `Resumed[τ]` preserves the usage class of `τ`. Contextual carriers are not uniformly transparent: formation requires their ambient `τ₁` to be unrestricted, predicate and proof carriers have usage `U`, and value-bearing carriers own exactly their focused `τ₂` usage.

### I.3  Session Types  S

```
S ::= !τ.S                                              (S-SEND)
    | ?τ.S                                               (S-RECV)
    | S₁ ⊕ S₂                                           (S-SELECT)
    | S₁ & S₂                                            (S-OFFER)
    | end                                                (S-END)
    | μα. S                                              (S-REC)
    | α                                                  (S-VAR)
```

Recursive binders are taken modulo α-equivalence. All substitution, duality, and projection rules are capture-avoiding.

Session variables are distinct from the value-type variables in `τ`, even when both are written `α`. Session binding and substitution act only on session positions; payload types use the value-type formation context.

### I.4  Effect Rows  Δ

```
Δ ::= ε                                                 (Δ-EMPTY)
    | Δ, op : τ ⇝ σ                                     (Δ-EXT)
    | ρ                                                  (Δ-RVAR)
```

Canonical operation identity is qualified:

```text
opid ::= family::name
resolve_Δ(name,τ⇝σ)=family::name iff
  exactlyOne(family::name:τ⇝σ ∈ Δ)
```

Short names inside `Σ_family` declarations are surface abbreviations. They resolve before typing; handler footprints and residual rows contain only `opid` values. An absent or ambiguous short name is rejected. `rowOf(Σ_family) ⊆ Δ` and `Σ_family ∉ Planes_K`: a named effect signature is declaration-only meta-notation and never denotes the session frontier `Σ`.

`Δ` tracks operation availability and handler coverage only. It does not encode ownership of linear capabilities. Ownership of `R[κ]` is threaded separately by the resource judgment `Θ ▷ Θ'`.

Handler forwarding is represented by residual row structure: a handler footprint `O(h)` interprets only the operations it names, while unhandled algebraic, scoped, or higher-order operations remain in the residual row variable `ρ`. Scoped delimiters that behave like resources elaborate to explicit `Δ` operations plus `Θ`/`Μ` lifecycle witnesses; they are not additional source modalities, ambient `χ` evidence, or hidden runner memory. Parameterized algebraic-theory readings of scoped operations, fork/wait lineage, dynamic thread names, and labelled-poset observations elaborate to named `Δ` operations plus `χ`/`Φ`/`Obs` witnesses. They do not add hidden scheduler state, source modalities, endpoint-control constructors, or runner memory.

### I.5  Global Types  G

```
G ::= p → q : τ . G                                     (G-COMM)
    | p → q : { l₁: G₁, l₂: G₂ }                       (G-CHOICE)
    | μα. G                                              (G-REC)
    | α                                                  (G-VAR)
    | end                                                (G-END)
```

Surface n-ary labeled choices elaborate to this canonical core (or an equivalent normalized branch family) before projection.

### I.6  Constraints  K

```
K ::= OpF[α, τ]                                         (K-OP)
    | HandlerF[α, τ]                                    (K-HANDLER)
    | DispatcherF[α]                                     (K-DISPATCHER)
    | BackendF[α]                                        (K-BACKEND)
    | Ambient                                            (K-AMBIENT)
    | Focus                                              (K-FOCUS)
```

Meta-judgment: `Γ ⊢ σ ⊧ F` means that `σ` satisfies the constraint family `F`. The binder syntax `∀α <: F[α]. τ` is bounded quantification by family satisfaction, not a general ambient subtyping lattice.

The primary host-language instantiations are self-typed families such as `HandlerF[α,τ]`, `DispatcherF[α]`, and `BackendF[α]`. Use plain System F (`∀α. τ`) when the implementation is uniform in `α`; use F-bounded quantification (`∀α <: F[α]. τ`) when the implementation must stay inside a checked operational family across specialization and compilation.

### I.7  Terms  e

```
e ::= x                                                 (E-VAR)
    | λx:τ. e                                            (E-ABS)
    | e₁ e₂                                             (E-APP)
    | (e₁, e₂)                                          (E-PAIR)
    | π₁ e                                               (E-PROJ1)
    | π₂ e                                               (E-PROJ2)
    | inl e                                              (E-INL)
    | inr e                                              (E-INR)
    | case e { inl x → e₁ ; inr y → e₂ }               (E-CASE)
    | if e then e₁ else e₂                              (E-IF)
    | let x = e₁ in e₂                                  (E-LET)
    | let (x,y) = e₁ in e₂                              (E-LET-PAIR)
    | fix (λf. λx:σ. e)                                  (E-FIX)
    | pure v                                             (E-PURE)
    | bind m (λx. e)                                     (E-BIND)
    | map m f                                            (E-MAP)
    | then m n                                           (E-THEN)
    | perform op(v)                                      (E-PERFORM)
    | handle e with h                                    (E-HANDLE)
    | handleShallow e with h_s                           (E-HANDLE-S)
    | ReturnPolicy_{τ_e}(e)                              (E-POLICY-RETURN)
    | YieldPolicy_{τ_e}(v,e)                             (E-POLICY-YIELD)
    | BackoffPolicy_{τ_e}(v,e)                           (E-POLICY-BACKOFF)
    | shift (λk. e)                                      (E-SHIFT)
    | reset e                                            (E-RESET)
    | reify e                                            (E-REIFY)
    | reflect e                                          (E-REFLECT)
    | ξ                                                  (E-EXPR-STATE)
    | observe(e₁, e₂)                                    (E-OBSERVE)
    | extract e                                          (E-EXTRACT)
    | duplicate e                                        (E-DUPLICATE)
    | extend e₁ e₂                                       (E-EXTEND)
    | need(e₁, e₂)                                       (E-NEED)
    | needExpr(e₁, e₂)                                   (E-NEED-EXPR)
    | reqTrue[τ_c]                                       (E-REQ-TRUE)
    | reqFalse[τ_c]                                      (E-REQ-FALSE)
    | reqAtom[τ_c](e)                                    (E-REQ-ATOM)
    | reqAll(e₁,…,eₙ)                                   (E-REQ-ALL)
    | reqAny(e₁,…,eₙ)                                   (E-REQ-ANY)
    | reqNot e                                           (E-REQ-NOT)
    | pullback(e₁, e₂)                                   (E-PULLBACK)
    | exprPullback(e₁, e₂)                               (E-PULLBACK-EXPR)
    | force(e₁, e₂)                                      (E-FORCE)
    | forceExpr(e₁, e₂)                                  (E-FORCE-EXPR)
    | transition(e₁, e₂)                                 (E-TRANSITION)
    | checkTransition(e₁, e₂)                            (E-CHECK-TRANSITION)
    | checkInvariantTransition(e₁, e₂, e₃)               (E-CHECK-INVARIANT-TRANSITION)
    | relate(e₁, e₂)                                     (E-RELATE)
    | later e                                            (E-LATER)
    | observeIndexed(e₁, e₂, e₃)                         (E-OBSERVE-INDEXED)
    | require(ℓ, e)                                      (E-REQUIRE)
    | requireExpr(ℓ, e)                                  (E-REQUIRE-EXPR)
    | checkRule(e₁, e₂)                                  (E-CHECK-RULE)
    | checkRuleExpr(e₁, e₂)                              (E-CHECK-RULE-EXPR)
    | guardReq(e₁, e₂)                                   (E-GUARD-REQ)
    | guardReqExpr(e₁, e₂)                               (E-GUARD-REQ-EXPR)
    | guardRule(e₁, e₂)                                  (E-GUARD-RULE)
    | guardRuleExpr(e₁, e₂)                              (E-GUARD-RULE-EXPR)
    | check(e₁, e₂)                                      (E-CHECK)
    | intoView(e₁, e₂)                                   (E-INTO-VIEW)
    | reportOK e                                         (E-REPORT-OK)
    | reportErr(ℓ, e)                                    (E-REPORT-ERR)
    | mapChecked(e₁, e₂)                                 (E-MAP-CHECKED)
    | mapCheckedExpr(e₁, e₂)                             (E-MAP-CHECKED-EXPR)
    | mapGuarded(e₁, e₂)                                 (E-MAP-GUARDED)
    | mapGuardedExpr(e₁, e₂)                             (E-MAP-GUARDED-EXPR)
    | reflectReq e                                       (E-REFLECT-REQ)
    | quoteReq e                                         (E-QUOTE-REQ)
    | stepObserve(e₁, e₂)                                (E-STEP-OBS)
    | stepObserveIndexed(e₁, e₂, e₃)                     (E-STEP-OBS-INDEXED)
    | resumeTo(e₁, e₂, e₃, e₄)                           (E-RESUME-TO)
    | checkCompletedRelation(e₁, e₂, e₃)                 (E-CHECK-COMPLETED-REL)
    | Λα. v                                              (E-TABS)
    | Λα <: F[α]. v                                      (E-TABS-F)
    | e [τ]                                              (E-TAPP)
    | send[τ] v                                          (E-SEND)
    | recv[τ]                                            (E-RECV)
    | close                                              (E-CLOSE)
    | select_l                                           (E-SEL-L)
    | select_r                                           (E-SEL-R)
    | offer { l → e₁ ; r → e₂ }                         (E-OFFER)
    | ok                                                 (E-OK)
    | wouldBlock                                         (E-WB)
    | errMore                                            (E-MORE)
    | fail e                                             (E-FAIL)
    | e₁ ⊔ₒ e₂                                          (E-JOIN)
    | match_o e {ok→e₁; wb→e₂; more→e₃; fail x→e₄}    (E-MATCH-O)
```

`fix (λf. λx:σ. e)` is a recursive function value. Both binders scope over `e`, with distinct names. Calling the function starts its body. A recursive computation uses the thunk `fix (λself. λ_:Unit. m)` and calls `self ()` inside `m`. The guarded deep-handler equation `deepFix` lives at Meta_K.

The three policy forms are named source computations with dedicated typing, dynamics, and compilation rules. `policyClauses` exposes their fixed clause families at `Meta_K`; it does not elaborate them through `E-HANDLE` or `E-HANDLE-S`.

### I.8  Values  v

```
v ::= x                                                 (V-VAR)
    | ()                                                (V-UNIT)
    | true                                               (V-TRUE)
    | false                                              (V-FALSE)
    | n                                                  (V-INT)
    | λx:τ. e                                            (V-ABS)
    | fix (λf. λx:σ. e)                                  (V-FIX)
    | (v₁, v₂)                                          (V-PAIR)
    | inl v                                              (V-INL)
    | inr v                                              (V-INR)
    | ok                                                 (V-OK)
    | wouldBlock                                         (V-WB)
    | errMore                                            (V-MORE)
    | fail v                                             (V-FAIL)
    | Λα. v                                              (V-TABS)
    | Λα <: F[α]. v                                      (V-TABS-F)
    | vχ                                                 (V-COEFFECT-CTOR)

vχ ::= observe(v₁,v₂)
     | reqTrue[τ_c] | reqFalse[τ_c] | reqAtom[τ_c](v)
     | reqAll(v₁,…,vₙ) | reqAny(v₁,…,vₙ) | reqNot v
     | pullback(v₁,v₂) | exprPullback(v₁,v₂) | reflectReq v
     | force(v₁,v₂) | forceExpr(v₁,v₂) | transition(v₁,v₂)
     | relate(v₁,v₂) | later v | observeIndexed(v₁,v₂,v₃)
     | reportOK v | reportErr(ℓ,v)
     | require(ℓ,v) | requireExpr(ℓ,v)
     | guardReq(v₁,v₂) | guardReqExpr(v₁,v₂)
     | guardRule(v₁,v₂) | guardRuleExpr(v₁,v₂)
```

The term and value grammars are mutually defined: every `v` is an `e`. `vχ` contains only abstract contextual data constructors. `extract`, `duplicate`, `extend`, `need`, `needExpr`, `quoteReq`, transition checks, rule checks, guarded-carrier checks/views/maps, and completed-relation checks are named eliminators and are not values. `Forcing` and `Relation` constructors do not become function values; their observations use the declared `Meta_K` helpers. `stepObserve`, `stepObserveIndexed`, and `resumeTo` are explicit runner-frontier forms and are not values. `aff(v)` is a typing-derivation annotation. Reduction writes `κ[C]` for the single claim on an evaluation context transferred at a typed capture. Both forms belong to the derivation. Programs use the clause binder `k` to resume the saved work.

```text
explicit_frontier_form(e) iff
  e=stepObserve(c,ξ)
  ∨ e=stepObserveIndexed(c,n,ξ)
  ∨ e=resumeTo(leq,s,x,c')
```

### I.9  Handlers

```
h ::= { return x → eᵣ ; op₁(p₁, k₁) → e₁ ; … }       (H-DEEP)
h_s ::= { return x → eᵣ ; op₁(p₁, k₁) → e₁ ; … }     (H-SHALLOW)
```

Well-formed handlers have exactly one `return` clause and at most one clause per handled operation. Deep handlers re-wrap the continuation under the same handler; shallow handlers receive the raw one-step continuation. The typing distinction appears in §II.3.

### I.10  Expr-world Terms  ξ

```
ξ ::= ExprPure(v)                                       (Ξ-PURE)
    | ExprBind(ξ, φ)                                     (Ξ-BIND)
    | ExprMap(ξ, φ)                                      (Ξ-MAP)
    | ExprThen(ξ, ξ')                                    (Ξ-THEN)
    | ExprEffect(op, v)                                  (Ξ-EFFECT)
    | ExprHandle(ξ, h)                                  (Ξ-HANDLE)
    | ExprHandleStep(ξ, h_s)                           (Ξ-HANDLE-S)
    | ExprReturnPolicy_{τ_e}(ξ)                         (Ξ-POLICY-RETURN)
    | ExprYieldPolicy_{τ_e}(v,ξ)                        (Ξ-POLICY-YIELD)
    | ExprBackoffPolicy_{τ_e}(v,ξ)                      (Ξ-POLICY-BACKOFF)
    | ExprUnwind(ξ, φ)                                   (Ξ-UNWIND)
```

`E-EXPR-STATE` lets a well-typed representation `ξ` appear as a source result of type `Expr[τ]`. Of the three kinds of source normal form, a top-level `ξ` belongs only to the frontier case. Source reduction stops there. The Expr machine or its runner determines what happens next. [Expr machine](realization/runner.md#v--trampoline-machine)

Each of the three named source policies has exactly one first-order `Expr` form. That form installs the corresponding typed policy delimiter in the machine. These forms represent only those three policies. Generic handlers have their own representation.

When elaborating a session action, the checker can record its session transition on an `ExprEffect` and the continuation's transition on a `BindFrame`.

```text
ExprEffect^ψ(op,v) ≜ ExprEffect(op,v) carrying ψ:Σ₀⇒Σ₁
BindFrame^ψ(f)     ≜ BindFrame(f) carrying the checked residual transformer
```

Only a session typing derivation can supply these annotations. Before erasing them, the compiler must record the session transitions of the pending action and of the whole suspension. [Compilation requirements](realization/compilation.md#what-emission-requires)

### I.11  Frames  φ

```
φ ::= BindFrame(f)                                      (Φ-BIND)
    | MapFrame(g)                                        (Φ-MAP)
    | ThenFrame(ξ)                                       (Φ-THEN)
    | UnwindFrame(u)                                     (Φ-UNWIND)
    | EffectFrame(op, v)                                 (Φ-EFFECT)
```

```text
φ_k ::= BindFrame(f) | MapFrame(g) | ThenFrame(ξ) | UnwindFrame(u)
φ_s ::= EffectFrame(op,v)
```

`defun` and `refun` range only over continuation frames `φ_k`. `EffectFrame` is a machine suspension discriminator consumed by the trampoline; it is never refunctionalized as an ordinary continuation frame.

### I.12  Evaluation Contexts  𝔈

```text
𝔈 ::= [] | 𝔈 e | v 𝔈 | (𝔈,e) | (v,𝔈) | π₁ 𝔈 | π₂ 𝔈
    | inl 𝔈 | inr 𝔈 | case 𝔈 {inl x→e₁; inr y→e₂}
    | if 𝔈 then e₁ else e₂ | let x=𝔈 in e | let (x,y)=𝔈 in e
    | bind 𝔈 (λx.e) | map 𝔈 f | then 𝔈 n
    | handle 𝔈 with h | handleShallow 𝔈 with h_s
    | ReturnPolicy_{τ_e}(𝔈) | YieldPolicy_{τ_e}(v,𝔈)
    | BackoffPolicy_{τ_e}(v,𝔈)
    | reset 𝔈 | reify 𝔈 | reflect 𝔈
    | observe(𝔈,e) | observe(v,𝔈)
    | extract 𝔈 | duplicate 𝔈 | extend 𝔈 e | extend v 𝔈
    | need(𝔈,e) | need(v,𝔈) | needExpr(𝔈,e) | needExpr(v,𝔈)
    | reqAtom[τ_c](𝔈) | reqNot 𝔈
    | reqAll(v₁,…,vᵢ₋₁,𝔈,eᵢ₊₁,…,eₙ)
    | reqAny(v₁,…,vᵢ₋₁,𝔈,eᵢ₊₁,…,eₙ)
    | pullback(𝔈,e) | pullback(v,𝔈)
    | exprPullback(𝔈,e) | exprPullback(v,𝔈)
    | force(𝔈,e) | force(v,𝔈) | forceExpr(𝔈,e) | forceExpr(v,𝔈)
    | transition(𝔈,e) | transition(v,𝔈)
    | checkTransition(𝔈,e) | checkTransition(v,𝔈)
    | checkInvariantTransition(𝔈,e,e)
    | checkInvariantTransition(v,𝔈,e)
    | checkInvariantTransition(v,v,𝔈)
    | relate(𝔈,e) | relate(v,𝔈) | later 𝔈
    | observeIndexed(𝔈,e,e) | observeIndexed(v,𝔈,e)
    | observeIndexed(v,v,𝔈)
    | require(ℓ,𝔈) | requireExpr(ℓ,𝔈)
    | checkRule(𝔈,e) | checkRule(v,𝔈)
    | checkRuleExpr(𝔈,e) | checkRuleExpr(v,𝔈)
    | guardReq(𝔈,e) | guardReq(v,𝔈)
    | guardReqExpr(𝔈,e) | guardReqExpr(v,𝔈)
    | guardRule(𝔈,e) | guardRule(v,𝔈)
    | guardRuleExpr(𝔈,e) | guardRuleExpr(v,𝔈)
    | check(𝔈,e) | check(v,𝔈) | intoView(𝔈,e) | intoView(v,𝔈)
    | reportOK 𝔈 | reportErr(ℓ,𝔈)
    | mapChecked(𝔈,e) | mapChecked(v,𝔈)
    | mapCheckedExpr(𝔈,e) | mapCheckedExpr(v,𝔈)
    | mapGuarded(𝔈,e) | mapGuarded(v,𝔈)
    | mapGuardedExpr(𝔈,e) | mapGuardedExpr(v,𝔈)
    | reflectReq 𝔈 | quoteReq 𝔈
    | stepObserve(𝔈,e) | stepObserve(v,𝔈)
    | stepObserveIndexed(𝔈,e,e) | stepObserveIndexed(v,𝔈,e)
    | stepObserveIndexed(v,v,𝔈)
    | resumeTo(𝔈,e,e,e) | resumeTo(v,𝔈,e,e)
    | resumeTo(v,v,𝔈,e) | resumeTo(v,v,v,𝔈)
    | checkCompletedRelation(𝔈,e,e)
    | checkCompletedRelation(v,𝔈,e)
    | checkCompletedRelation(v,v,𝔈)
    | 𝔈 [τ] | send[τ] 𝔈 | fail 𝔈 | 𝔈 ⊔ₒ e | v ⊔ₒ 𝔈
    | match_o 𝔈 {ok→e₁; wb→e₂; more→e₃; fail x→e₄}
```

### I.13  Sugar

```
D:J^Σ(a), transformer(D)=ψ:
elabΣ_D(send[τ] v)=perform^ψ sess::Send[τ](v)          (SUGAR-SEND)
elabΣ_D(recv[τ])  =perform^ψ sess::Recv[τ](())         (SUGAR-RECV)
elabΣ_D(close)    =perform^ψ sess::Close(())           (SUGAR-CLOSE)
elabΣ_D(select_l) =perform^ψ sess::SelectL(())         (SUGAR-SEL-L)
elabΣ_D(select_r) =perform^ψ sess::SelectR(())         (SUGAR-SEL-R)

isWouldBlock(o) ≡ match_o o {ok→false; wb→true;  more→false; fail _→false}
                                                          (SUGAR-IS-WB)
isMore(o)       ≡ match_o o {ok→false; wb→false; more→true;  fail _→false}
                                                          (SUGAR-IS-MORE)
isSemantic(o)   ≡ match_o o {ok→false; wb→true;  more→true;  fail _→false}
                                                          (SUGAR-IS-SEM)
isNonFailure(o) ≡ match_o o {ok→true;  wb→true;  more→true;  fail _→false}
                                                          (SUGAR-IS-NF)
isProgress(o)   ≡ match_o o {ok→true;  wb→false; more→true;  fail _→false}
                                                          (SUGAR-IS-PROG)

copy dst src     ≡ perform copy::Copy(dst, src)           (SUGAR-COPY)
copyN dst src n  ≡ perform copy::CopyN(dst, src, n)       (SUGAR-COPYN)
ask[τ]           ≡ perform cove::Ask[τ](())               (SUGAR-ASK)
Cmd[τ₁,τ₂,τ₃]   ≡ View[τ₁,τ₂] → τ₃                       (SUGAR-CMD)
PolicyFrontier[τ₁,τ₂]
  ≡ τ₁ + (τ₁ × Outcome[τ₂])                               (SUGAR-POLICY-FRONTIER)
```

`elabΣ_D` is the checked proof-indexed session elaboration, not ordinary source equality; it is available only after the specialized session typing derivation. `PolicyFrontier[τ₁,τ₂]` is a named structural carrier; it requires `un(τ₂)` and introduces no independent constructors.

### I.14  Effect Signatures

The [effect signatures](syntax/effects.md) give each operation's type and specify the ownership it consumes, returns or delegates.
