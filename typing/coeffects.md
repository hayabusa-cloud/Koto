# Koto Coeffect Typing

These rules extend the [core typing rules](../typing.md) to contextual operations.

This file is the ordered §II.9 continuation of the Koto typing surface. It
separates contextual and runner-boundary typing from the core declarative rules
without introducing an alternate typing judgment.

## Typing a contextual operation

An operation on a contextual value is pure except for `cove::Ask`. Its
ambient data must be unrestricted. Reading or transforming its focus must
respect the focus's exact usage. An affine suspension can be consumed or
borrowed for a read whose lifetime ends before the reference escapes.

The rules below cover requirements, commands, forcing, world transitions,
step indices, guarded values, and observations at a runner boundary.
Observing or resuming a suspension must preserve both `actionSessCap` and
`suspSessCap`. Runner memory belongs to the realization. Effects, ownership
and contextual evidence keep their separate roles in the judgment.

## II.9  Coeffects, Comonads, and Commands

These rules stay pure once context is explicit. The only effectful contextual
primitive is `ask[τ_c]`, typed by `perform cove::Ask[τ_c](())`.
Formation supplies `ambientForm_{Ξ,Γ}(τ_c)`, so contextual structure may
duplicate or discard only the ambient context. A carrier containing focused
`τ_a` owns exactly `use(τ_a)` and therefore threads `Θ` whenever
`aff(τ_a) ∨ lin(τ_a)`.

```
  Γ ⊢ c : τ_c | ε     Γ | Θ ⊢ v : τ_a | ε ▷ Θ'
────────────────────────────────────────────            (T-OBSERVE)
  Γ | Θ ⊢ observe(c, v) : View[τ_c, τ_a] | ε ▷ Θ'


  Γ | Θ ⊢ v : View[τ_c, τ_a] | ε ▷ Θ'
────────────────────────────────────────────            (T-EXTRACT)
  Γ | Θ ⊢ extract v : τ_a | ε ▷ Θ'


  Γ | Θ ⊢ v : View[τ_c, τ_a] | ε ▷ Θ'
────────────────────────────────────────────            (T-DUPLICATE)
  Γ | Θ ⊢ duplicate v : View[τ_c, View[τ_c, τ_a]] | ε ▷ Θ'


  Γ | Θ ⊢ v : View[τ_c, τ_a] | ε ▷ Θ'
  Γ ⊢ f : View[τ_c, τ_a]→τ_b | ε
────────────────────────────────────────────   (T-EXTEND)
  Γ | Θ ⊢ extend v f : View[τ_c, τ_b] | ε ▷ Θ'


────────────────────────   (T-REQ-TRUE)
  Γ ⊢ reqTrue[τ_c] : ReqExpr[τ_c] | ε


────────────────────────   (T-REQ-FALSE)
  Γ ⊢ reqFalse[τ_c] : ReqExpr[τ_c] | ε


  Γ ⊢ p : τ_c→Bool | ε     total(p)
────────────────────────   (T-REQ-ATOM)
  Γ ⊢ reqAtom[τ_c](p) : ReqExpr[τ_c] | ε


  Γ ⊢ χ₁ : ReqExpr[τ_c] | ε   …   Γ ⊢ χₙ : ReqExpr[τ_c] | ε
────────────────────────   (T-REQ-ALL)
  Γ ⊢ reqAll(χ₁,…,χₙ) : ReqExpr[τ_c] | ε


  Γ ⊢ χ₁ : ReqExpr[τ_c] | ε   …   Γ ⊢ χₙ : ReqExpr[τ_c] | ε
────────────────────────   (T-REQ-ANY)
  Γ ⊢ reqAny(χ₁,…,χₙ) : ReqExpr[τ_c] | ε


  Γ ⊢ χ : ReqExpr[τ_c] | ε
────────────────────────   (T-REQ-NOT)
  Γ ⊢ reqNot χ : ReqExpr[τ_c] | ε


  Γ ⊢ χ : ReqExpr[τ_c] | ε
────────────────────────   (T-REFLECT-REQ)
  Γ ⊢ reflectReq χ : Req[τ_c] | ε


  Γ ⊢ r : Req[τ_c] | ε
────────────────────────   (T-QUOTE-REQ)
  Γ ⊢ quoteReq r : ReqExpr[τ_c] | ε


  Γ ⊢ c : τ_c | ε     Γ ⊢ r : Req[τ_c] | ε
────────────────────────   (T-NEED)
  Γ ⊢ need(c, r) : Bool | ε


  Γ ⊢ c : τ_c | ε     Γ ⊢ χ : ReqExpr[τ_c] | ε
────────────────────────   (T-NEED-EXPR)
  Γ ⊢ needExpr(c, χ) : Bool | ε


  Γ ⊢ f : τ_c'→τ_c | ε     total(f)     Γ ⊢ r : Req[τ_c] | ε
────────────────────────   (T-PULLBACK)
  Γ ⊢ pullback(f, r) : Req[τ_c'] | ε


  Γ ⊢ f : τ_c'→τ_c | ε     total(f)     Γ ⊢ χ : ReqExpr[τ_c] | ε
────────────────────────   (T-PULLBACK-EXPR)
  Γ ⊢ exprPullback(f, χ) : ReqExpr[τ_c'] | ε


  Γ ⊢ leq : Preorder[τ_c] | ε     Γ ⊢ r : Req[τ_c] | ε
  χ⊢monotone(leq,r)
────────────────────────   (T-FORCE)
  Γ ⊢ force(leq, r) : Forcing[τ_c] | ε


  Γ ⊢ leq : Preorder[τ_c] | ε     Γ ⊢ q : ReqExpr[τ_c] | ε
  χ⊢monotone(leq,q)
────────────────────────   (T-FORCE-EXPR)
  Γ ⊢ forceExpr(leq, q) : ForcingExpr[τ_c] | ε


  Γ ⊢ c : τ_c | ε     Γ ⊢ c' : τ_c | ε
────────────────────────   (T-TRANSITION)
  Γ ⊢ transition(c,c') : Transition[τ_c] | ε


  Γ ⊢ leq : Preorder[τ_c] | ε     Γ ⊢ t : Transition[τ_c] | ε
────────────────────────   (T-CHECK-TRANSITION)
  Γ ⊢ checkTransition(leq,t) : Bool | ε


  Γ ⊢ leq : Preorder[τ_c] | ε     Γ ⊢ r : Req[τ_c] | ε     Γ ⊢ t : Transition[τ_c] | ε
────────────────────────   (T-CHECK-INVARIANT-TRANSITION)
  Γ ⊢ checkInvariantTransition(leq,r,t) : Bool | ε


  Γ ⊢ leq : Preorder[τ_c] | ε     Γ ⊢ p : τ_c×StepIndex×τ_a→Bool | ε
  total(p)     χ⊢kripkeStepLaw(leq,p)
────────────────────────   (T-REL)
  Γ ⊢ relate(leq, p) : Relation[τ_c,τ_a] | ε


  Γ ⊢ rel : Relation[τ_c,τ_a] | ε
────────────────────────   (T-LATER)
  Γ ⊢ later rel : Relation[τ_c,τ_a] | ε


  Γ ⊢ c : τ_c | ε     Γ ⊢ n : StepIndex | ε
  Γ | Θ ⊢ v : τ_a | ε ▷ Θ'
────────────────────────────────────────────   (T-INDEXED-VIEW)
  Γ | Θ ⊢ observeIndexed(c,n,v) : IndexedView[τ_c,τ_a] | ε ▷ Θ'


  Γ ⊢ n : Int | ε
────────────────────────   (T-REPORT-OK)
  Γ ⊢ reportOK n : Report | ε


  Γ ⊢ n : Int | ε     ℓ∈RuleLabel_K
────────────────────────   (T-REPORT-ERR)
  Γ ⊢ reportErr(ℓ, n) : Report | ε


  Γ ⊢ r : Req[τ_c] | ε     ℓ∈RuleLabel_K
────────────────────────   (T-REQUIRE)
  Γ ⊢ require(ℓ, r) : Rule[τ_c] | ε


  Γ ⊢ χ : ReqExpr[τ_c] | ε     ℓ∈RuleLabel_K
────────────────────────   (T-REQUIRE-EXPR)
  Γ ⊢ requireExpr(ℓ, χ) : RuleExpr[τ_c] | ε


  Γ ⊢ c : τ_c | ε     Γ ⊢ rule : Rule[τ_c] | ε
────────────────────────   (T-CHECK-RULE)
  Γ ⊢ checkRule(c, rule) : Report | ε


  Γ ⊢ c : τ_c | ε     Γ ⊢ rule : RuleExpr[τ_c] | ε
────────────────────────   (T-CHECK-RULE-EXPR)
  Γ ⊢ checkRuleExpr(c, rule) : Report | ε


  Γ ⊢ r : Req[τ_c] | ε     Γ | Θ ⊢ v : τ_a | ε ▷ Θ'
────────────────────────────────────────────   (T-GUARD-REQ)
  Γ | Θ ⊢ guardReq(r, v) : Checked[τ_c, τ_a] | ε ▷ Θ'


  Γ ⊢ χ : ReqExpr[τ_c] | ε     Γ | Θ ⊢ v : τ_a | ε ▷ Θ'
────────────────────────────────────────────   (T-GUARD-REQ-EXPR)
  Γ | Θ ⊢ guardReqExpr(χ, v) : CheckedExpr[τ_c, τ_a] | ε ▷ Θ'


  Γ ⊢ rule : Rule[τ_c] | ε     Γ | Θ ⊢ v : τ_a | ε ▷ Θ'
────────────────────────────────────────────   (T-GUARD-RULE)
  Γ | Θ ⊢ guardRule(rule, v) : Guarded[τ_c, τ_a] | ε ▷ Θ'


  Γ ⊢ rule : RuleExpr[τ_c] | ε     Γ | Θ ⊢ v : τ_a | ε ▷ Θ'
────────────────────────────────────────────   (T-GUARD-RULE-EXPR)
  Γ | Θ ⊢ guardRuleExpr(rule, v) : GuardedExpr[τ_c, τ_a] | ε ▷ Θ'


  Γ ⊢ x : Checked[τ_c, τ_a] | ε     Γ ⊢ c : τ_c | ε     un(τ_a)
────────────────────────   (T-CHECK-CHECKED)
  Γ ⊢ check(x, c) : Bool | ε


  Γ ⊢ x : CheckedExpr[τ_c, τ_a] | ε     Γ ⊢ c : τ_c | ε     un(τ_a)
────────────────────────   (T-CHECK-CHECKED-EXPR)
  Γ ⊢ check(x, c) : Bool | ε


  Γ ⊢ x : Guarded[τ_c, τ_a] | ε     Γ ⊢ c : τ_c | ε     un(τ_a)
────────────────────────   (T-CHECK-GUARDED)
  Γ ⊢ check(x, c) : Report | ε


  Γ ⊢ x : GuardedExpr[τ_c, τ_a] | ε     Γ ⊢ c : τ_c | ε     un(τ_a)
────────────────────────   (T-CHECK-GUARDED-EXPR)
  Γ ⊢ check(x, c) : Report | ε


  x:Checked[τ_c,τ_a] ∈ Θ     borrowχ(x,Θ)     Γ ⊢ c : τ_c | ε
────────────────────────────────────────────────────────   (T-CHECK-CHECKED-BORROW)
  Γ | Θ ⊢ check(x, c) : Bool | ε ▷ Θ


  x:CheckedExpr[τ_c,τ_a] ∈ Θ     borrowχ(x,Θ)     Γ ⊢ c : τ_c | ε
────────────────────────────────────────────────────────   (T-CHECK-CHECKED-EXPR-BORROW)
  Γ | Θ ⊢ check(x, c) : Bool | ε ▷ Θ


  x:Guarded[τ_c,τ_a] ∈ Θ     borrowχ(x,Θ)     Γ ⊢ c : τ_c | ε
────────────────────────────────────────────────────────   (T-CHECK-GUARDED-BORROW)
  Γ | Θ ⊢ check(x, c) : Report | ε ▷ Θ


  x:GuardedExpr[τ_c,τ_a] ∈ Θ     borrowχ(x,Θ)     Γ ⊢ c : τ_c | ε
────────────────────────────────────────────────────────   (T-CHECK-GUARDED-EXPR-BORROW)
  Γ | Θ ⊢ check(x, c) : Report | ε ▷ Θ


  Γ | Θ ⊢ x : Checked[τ_c, τ_a] | ε ▷ Θ'     Γ ⊢ c : τ_c | ε
────────────────────────────────────────────────────   (T-INTO-VIEW-CHECKED)
  Γ | Θ ⊢ intoView(x, c) : Checked[τ_c,τ_a] + View[τ_c,τ_a] | ε ▷ Θ'


  Γ | Θ ⊢ x : CheckedExpr[τ_c, τ_a] | ε ▷ Θ'     Γ ⊢ c : τ_c | ε
────────────────────────────────────────────────────   (T-INTO-VIEW-CHECKED-EXPR)
  Γ | Θ ⊢ intoView(x, c) : CheckedExpr[τ_c,τ_a] + View[τ_c,τ_a] | ε ▷ Θ'


  Γ | Θ ⊢ x : Guarded[τ_c, τ_a] | ε ▷ Θ'     Γ ⊢ c : τ_c | ε
────────────────────────────────────────────────────   (T-INTO-VIEW-GUARDED)
  Γ | Θ ⊢ intoView(x, c)
    : Report × (Guarded[τ_c,τ_a] + View[τ_c,τ_a]) | ε ▷ Θ'


  Γ | Θ ⊢ x : GuardedExpr[τ_c, τ_a] | ε ▷ Θ'     Γ ⊢ c : τ_c | ε
────────────────────────────────────────────────────   (T-INTO-VIEW-GUARDED-EXPR)
  Γ | Θ ⊢ intoView(x, c)
    : Report × (GuardedExpr[τ_c,τ_a] + View[τ_c,τ_a]) | ε ▷ Θ'


  Γ | Θ ⊢ x : Checked[τ_c, τ_a] | ε ▷ Θ'     Γ ⊢ f : τ_a→τ_b | ε
────────────────────────────────────────────────────   (T-MAP-CHECKED)
  Γ | Θ ⊢ mapChecked(x, f) : Checked[τ_c, τ_b] | ε ▷ Θ'


  Γ | Θ ⊢ x : CheckedExpr[τ_c, τ_a] | ε ▷ Θ'     Γ ⊢ f : τ_a→τ_b | ε
────────────────────────────────────────────────────   (T-MAP-CHECKED-EXPR)
  Γ | Θ ⊢ mapCheckedExpr(x, f) : CheckedExpr[τ_c, τ_b] | ε ▷ Θ'


  Γ | Θ ⊢ x : Guarded[τ_c, τ_a] | ε ▷ Θ'     Γ ⊢ f : τ_a→τ_b | ε
────────────────────────────────────────────────────   (T-MAP-GUARDED)
  Γ | Θ ⊢ mapGuarded(x, f) : Guarded[τ_c, τ_b] | ε ▷ Θ'


  Γ | Θ ⊢ x : GuardedExpr[τ_c, τ_a] | ε ▷ Θ'     Γ ⊢ f : τ_a→τ_b | ε
────────────────────────────────────────────────────   (T-MAP-GUARDED-EXPR)
  Γ | Θ ⊢ mapGuardedExpr(x, f) : GuardedExpr[τ_c, τ_b] | ε ▷ Θ'


  Γ ⊢ c : τ_c | ε
  Γ | Θ ⊢ ξ : Expr[τ_a] | Δ ▷ Θ' ; Σ₀⇒Σ₁
───────────────────────────────────────────────────   (T-OBS-SUSP)
  Γ | Θ ⊢ stepObserve(c, ξ) : Frontier[τ_c,τ_a;Δ] | Δ ▷ Θ'
    ; Σ₀⇒Σ₁


  Γ ⊢ c : τ_c | ε     Γ ⊢ n : StepIndex | ε
  Γ | Θ ⊢ ξ : Expr[τ_a] | Δ ▷ Θ' ; Σ₀⇒Σ₁
───────────────────────────────────────────────────   (T-OBS-SUSP-I)
  Γ | Θ ⊢ stepObserveIndexed(c,n,ξ) : IndexedFrontier[τ_c,τ_a;Δ]
    | Δ ▷ Θ'
    ; Σ₀⇒Σ₁


  pending(s)     τ_r = suspendedResult(s)
  actionSessCap(s)=ψ
  suspSessCap(s)=Σᵢ⇒Σₒ
  currentIndex(s)>0
  preorderHolds(leq,currentWorld(s),c')
  Γ | Θ_s ⊢ s : IndexedSuspensionView[τ_c,τ_a;Δ_k] | Δ_s ▷ Θ_s'
  Γ | Θ_x ⊢ x : Resumed[τ_r] | Δ_x ▷ Θ_x'
  Γ ⊢ leq : Preorder[τ_c] | ε     Γ ⊢ c' : τ_c | ε
────────────────────────────────────────────────────   (T-RESUME-TO)
  Γ | Θ_s⊗Θ_x ⊢ resumeTo(leq,s,x,c') : IndexedFrontier[τ_c,τ_a;Δ_k]
    | Δ_s∪Δ_x∪Δ_k ▷ Θ_s'⊗Θ_x'
    ; Σᵢ⇒Σₒ
```

Before emitting `resumeTo`, the elaborator must establish that the
suspension has a step available (`currentIndex(s)>0`, recorded in `Φ`) and
that the new world extends the current one under `leq`
(`preorderHolds(leq,currentWorld(s),c')`, witnessed in `χ`). At the host
boundary, `resumePayload_R` consumes the indexed wrapper. Erasing it to
`kont.Resumed` requires a checked witness for the result type `τ_r`.

```text
  s:IndexedSuspensionView[τ_c,τ_a;Δ] ∈ Θ     borrowχ(s,Θ)     un(τ_a)
  Γ ⊢ v : τ_a | ε     Γ ⊢ rel : Relation[τ_c,τ_a] | ε
───────────────────────────────────────────────────   (T-CHECK-COMPLETED-REL)
  Γ | Θ ⊢ checkCompletedRelation(s,v,rel) : Bool | ε ▷ Θ
```

`borrowχ(x:τ,Θ)` is a non-escaping read-only use: it cannot resume, discard,
consume, store, return, or duplicate `x`, so the authority remains in `Θ`.
When substitution supplies a constructed guard at a borrowed `check`, the
rule reads the guard's policy. A named rule returns its complete report.
[Substitution at a guard inspection](../reduction.md#iii1--β-reduction-and-structural-substitution)
Every consuming contextual rule above transfers exactly one focused value into
its result. In particular, each `intoView` branch has usage `use(τ_a)`:

```text
use(Checked[τ_c,τ_a] + View[τ_c,τ_a]) = use(τ_a)
use(CheckedExpr[τ_c,τ_a] + View[τ_c,τ_a]) = use(τ_a)
use(Report × (Guarded[τ_c,τ_a] + View[τ_c,τ_a])) = use(τ_a)
use(Report × (GuardedExpr[τ_c,τ_a] + View[τ_c,τ_a])) = use(τ_a)
```

Success transfers the focus to `View`; failure returns the original guarded
carrier. Neither branch weakens or contracts focused authority.

Contextual commands are exactly the coKleisli arrows of `View`:

```
Γ ⊢ f : Cmd[τ_c,τ_a,τ_b] | ε    iff    Γ ⊢ f : View[τ_c,τ_a] → τ_b | ε
```
