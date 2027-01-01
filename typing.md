# Koto Typing

## Reading the typing rules

Read `Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'` as follows. At role `r`, the term `e` uses the values in `Γ` and resources in `Θ` and has type `T`. Its possible effects appear in `Δ`, and `Θ'` records which resources remain available afterward. Each compact rule expands to the source projection of `J_K`. Session rules also state the transition on `Σ`. The rules cover type formation, values and computations, F-bounded polymorphism, effects and handlers, staging, delimited control, sessions, expressions and their frames.

Combining two endpoint outcomes requires a witness `OutcomeJoinWitness_Π[τ_e]` for the chosen policy. Only the dedicated rules can handle session operations and `iox` control operations. Each named policy has a typed `Expr` form. A policy may stop a continuation only if the saved code leaves the session unchanged (`sessCap(k) = id_Σ`). Suppose role `r` has reached `end` and the saved code still owes a `close`. Closing removes `r` from the session, so the identity test fails. A policy must preserve the recorded session transition of every continuation it resumes. [Session close](#ii5--sessions)

At the runner boundary, `Μ` describes the memory used to realize a step. The types record what the next action does to the session (`actionSessCap`) and what the whole suspension does (`suspSessCap`). Effects, ownership, context and runner memory each have their own place in the judgment. A typing rule must say when it converts a value, transfers ownership, assumes a scheduling decision, uses runner memory, or relies on an operation having finished. [Typing contextual operations](typing/coeffects.md)

## II  TYPING RULES

`Γ` carries unrestricted variables. `Θ` carries affine or linear bindings, including one-shot resumptions and owned resources. A rule may omit `@ r` when the surrounding derivation fixes the role. The shorter `Γ ⊢ e : T | Δ` has empty resource rows on both sides. Runner memory `Μ` enters when the runner executes an `Expr` step. [Runner rules](realization/runner.md)

### II.0  Typing Meta-Notation

**Types.** `Ξ;Γ ⊢ τ valtype` forms a value type, `Ξ;Γ ⊢ C comptype` a computation type, and `Ξ;Γ ⊢ T type` either. `Ξ;Γ ⊢ T ≡_μ T' type` compares types under guarded unfolding. `Ξ;Γ ⊢ F[σ] family` forms a constraint family, and `Ξ;Γ ⊢ σ ⊧ F` asserts that `σ` satisfies it. With an empty `Ξ`, the latter reads `Γ ⊢ σ ⊧ F`. It tests the named constraint. The corresponding formation judgments for sessions, global protocols, and resource kinds are `Γ ⊢ S session`, `Γ ⊢ G global`, and `Γ ⊢ κ kind`.

**Effects and ownership.** `Θ₁ ⊗ Θ₂` requires disjoint ownership. `Δ₁ ⊔ Δ₂` combines compatible effect rows. For example, in a `let`, `bindResult` places the new binding in `Γ` or `Θ` according to its usage. At a branch, `branchJoinΘ` checks that each arm leaves the same resources, up to order, and `branchJoinΣ` checks that the arms agree on each role's session state. The [typing notation](notation.md#reading-a-typing-rule) also gives the premises for an operation step, a handler join, and a local session step.

**Handlers and frames.** Read the first two judgments below as handling the operations in `O`, with input type `τ`, result type `τ'`, and handler effects `Δ_h`. The third types a frame that takes a `τ` and produces a `σ` under `Δ`.

```text
Γ ⊢ h : Handler[τ,τ'] handles O | Δ_h
Γ ⊢ h_s : ShallowHandler[τ,τ'] handles O | Δ_h
Γ ⊢ φ : Frame[τ,σ] | Δ
```

Both generic handlers require `∀op∈O. resourceNeutral(op) ∧ op∉SessionOps ∧ ¬ioxControlOp(op)`. Session operations use their indexed `Σ` derivations. Only the dedicated policy forms handle `Σ_iox`. Each operation occurrence supplies its own saved context. Its open typing derivation gives the effects of resumption, the ownership transition and the session work. At a `reset`, `capturedRowReset` gives the least effect row for that code. [Handler and capture notation](notation/meta.md#signature-and-handler-families)

**Suspensions.** To check a discard, read the resource transition of the whole suspension and the session transitions of both the pending action and its continuation. Ordinary discard requires all three to be identities. A session abort instead needs a witness for its named disposition and resource transition. [Suspension notation](notation.md#reading-a-suspended-operation)

`T-J-K` extends a source derivation `D` to the full judgment. The session transition must agree with `D`, and `χ` and `Φ` must cover the modal and temporal premises used in `D`.

```text
D : Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
modalFootprint(D) = ⋃{χ_R | R∈D ∧ χ_R∈side(R) ∧ modal(χ_R)}
temporalFootprint(D) = ⋃{Φ_R | R∈D ∧ Φ_R∈side(R) ∧ temporal(Φ_R)}
sessionSide(D,Σ) iff transformer(D)=Σ
modalSide(D,χ) iff modal(χ) ∧ modalFootprint(D)⊆χ
temporalSide(D,Φ) iff temporal(Φ) ∧ temporalFootprint(D)⊆Φ
WF_K(Γ | Θ ⊢ e @ r : T | Δ ▷ Θ' ; χ ; Σ ; Μ ; Φ ; Π)
sessionSide(D,Σ) ∧ modalSide(D,χ) ∧ temporalSide(D,Φ)
──────────────────────── (T-J-K)
Γ | Θ ⊢ e @ r : T | Δ ▷ Θ' ; χ ; Σ ; Μ ; Φ ; Π
```

The footprint operators are `Meta_K`; the three side-evidence predicates are `Proof_K`. Each is a projection of `D`, never evidence synthesized from an unrelated row.

`T-J-K` does not move `Μ` into source typing. Type notation is total over the syntax grammar:

```text
Ξ ::= · | Ξ,α:u | Ξ,α:u⊧F
κ rkind ::= Fd | Sock | Ring | EventFd | TimerFd | BufReg | IoVecReg
              | CQEBuf | Token[κ] | SQE[κ]

form_{Ξ,Γ}(base) = true
  for base ∈ {Unit,Bool,Int,Bytes,Addr,Duration,HostError,StepIndex,Report,
              Reader,Writer,Seeker,Op,PolicyAction,Effect,⊥}
form_{Ξ,Γ}(α) = (α:u ∈ Ξ ∨ ∃F.α:u⊧F ∈ Ξ)
form_{Ξ,Γ}(Shadow[κ]) = form_{Ξ,Γ}(R[κ]) = (κ rkind)
form_{Ξ,Γ}(τ₁×τ₂ | τ₁+τ₂ | τ₁→τ₂)
  = form_{Ξ,Γ}(τ₁) ∧ form_{Ξ,Γ}(τ₂)
form_{Ξ,Γ}(τ⇒[Δ]T | τ⊸[Δ]T)
  = form_{Ξ,Γ}(τ) ∧ form_{Ξ,Γ}(T) ∧ row(Δ)
form_{Ξ,Γ}(Outcome[τ]) = form_{Ξ,Γ}(τ) ∧ un(τ)
form_{Ξ,Γ}(PolicyFrontier[τ₁,τ₂])
  = form_{Ξ,Γ}(τ₁) ∧ form_{Ξ,Γ}(τ₂) ∧ un(τ₂)
ambientForm_{Ξ,Γ}(τ_c) = form_{Ξ,Γ}(τ_c) ∧ un(τ_c)
form_{Ξ,Γ}(View[τ_c,τ_a] | IndexedView[τ_c,τ_a]
             | Checked[τ_c,τ_a] | CheckedExpr[τ_c,τ_a]
             | Guarded[τ_c,τ_a] | GuardedExpr[τ_c,τ_a])
  = ambientForm_{Ξ,Γ}(τ_c) ∧ form_{Ξ,Γ}(τ_a)
form_{Ξ,Γ}(Req[τ_c] | ReqExpr[τ_c] | World[τ_c] | Preorder[τ_c]
             | Transition[τ_c] | Forcing[τ_c] | ForcingExpr[τ_c]
             | Rule[τ_c] | RuleExpr[τ_c])
  = ambientForm_{Ξ,Γ}(τ_c)
form_{Ξ,Γ}(Relation[τ_c,τ_a])
  = ambientForm_{Ξ,Γ}(τ_c) ∧ form_{Ξ,Γ}(τ_a)
form_{Ξ,Γ}(Resumed[τ]) = form_{Ξ,Γ}(τ)
form_{Ξ,Γ}(F_row[τ_c,τ_a;Δ])
  = ambientForm_{Ξ,Γ}(τ_c) ∧ form_{Ξ,Γ}(τ_a) ∧ row(Δ)
form_{Ξ,Γ}(∀α.τ) = usageInvariant_{Ξ,Γ}(∀α.τ)
form_{Ξ,Γ}(∀α<:F[α].τ) = usageInvariant_{Ξ,Γ}(∀α<:F[α].τ)
form_{Ξ,Γ}(μα.τ) = guarded(α,τ) ∧ RecAdm_{Ξ,Γ}(α,τ)≠∅
form_{Ξ,Γ}(Eff[τ] | Expr[τ]) = form_{Ξ,Γ}(τ)
form_{Ξ,Γ}(Cont[R,τ]) = form_{Ξ,Γ}(R) ∧ form_{Ξ,Γ}(τ)

Ξ;Γ ⊢ τ valtype iff form_{Ξ,Γ}(τ)
Ξ;Γ ⊢ C comptype iff form_{Ξ,Γ}(C)
Ξ;Γ ⊢ T type iff T is a formed value or computation type.
Ξ;Γ ⊢ OpF[σ,τ] family iff form_{Ξ,Γ}(σ) ∧ form_{Ξ,Γ}(τ)
Ξ;Γ ⊢ HandlerF[σ,τ] family iff form_{Ξ,Γ}(σ) ∧ form_{Ξ,Γ}(τ)
Ξ;Γ ⊢ DispatcherF[σ] family iff form_{Ξ,Γ}(σ)
Ξ;Γ ⊢ BackendF[σ] family iff form_{Ξ,Γ}(σ)
Ξ;Γ ⊢ Ambient family
Ξ;Γ ⊢ Focus family
Γ ⊢ τ type abbreviates ·;Γ ⊢ τ valtype.

unfold_μ(μα.τ)=τ[μα.τ/α]
μα.τ ≡_μ unfold_μ(μα.τ)
≡_μ is the least symmetric, transitive constructor congruence generated by
guarded unfolding and preserving formation and usage.
v:Resumed[R] ⟹ resumePayload_R(v)↓ : R with use(resumePayload_R(v))=use(R)
```

`bindResult` routes `un` values to `Γ` and `lin∨aff` values to `Θ`. Every name introduced for a premise is fresh for the surrounding judgment. On leaving its scope, the outgoing resource row must omit that name. A linear value may cross the boundary through a typed result, stored capture or declared ownership transfer. A release consumes it. A local affine continuation can also leave through its declared `handlerExit`. `ambientForm_{Ξ,Γ}` makes the first index of every contextual carrier duplicable and discardable; carrier usage is determined by owned focused data, not by a predicate-only type index. `F_val` names an exact constructor domain only and is not a uniform formation or transparency rule. `handlerExit` may erase only its local affine continuation. `Ξ` is formation-only; all substitutions are capture-avoiding.

```text
Γ: exchange/weakening/contraction.                              (T-Γ-STRUCT)
Θ: exchange, unchanged framing, declared consume/return/release.  (T-Θ-STRUCT)
Δ: exchange + row extension + residual forwarding.               (T-Δ-STRUCT)
χ,Σ,Μ,Φ,Π: side carriers of J_K, not hidden source inputs.       (T-SIDE)
```

A caller may keep a disjoint row of resources while a subterm runs. Choose bound names fresh for that row. The derivation must leave its authority untouched, including in saved continuations and pending operations.

```text
D : Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'     Θ_f disjoint from the names and authority used by D
───────────────────────────────────────────────────────────────────── (T-Θ-FRAME)
    Γ | Θ⊗Θ_f ⊢ e @ r : T | Δ ▷ Θ'⊗Θ_f
```

For example, `π₁ (x, ())` can use an owned handle `x` while the unit leaves a second handle `y` with the caller. After projection, `T-LVAR` accounts for `x` and `T-Θ-FRAME` carries `y` through unchanged. The frame contributes no effects, capture, or session work. Both rows retain the same frame, so the rule cannot discard a handle. [Resource framing](Proof/ResourceFrame.lean)

### II.1  Core

```
                                                        (T-UNIT)
────────────────────────
Γ | Θ ⊢ () : Unit | ε ▷ Θ


b∈{true,false}                                         (T-BOOL)
────────────────────────
Γ | Θ ⊢ b : Bool | ε ▷ Θ


n∈ℤ                                                    (T-INT)
────────────────────────
Γ | Θ ⊢ n : Int | ε ▷ Θ


un(τ)                                                  (T-PVAR)
────────────────────────
Γ, x:τ | Θ ⊢ x : τ | ε ▷ Θ


lin(τ) ∨ aff(τ)                                       (T-LVAR)
────────────────────────
Γ | x:τ ⊢ x : τ | ε ▷ ·


bindResult(Γ,·,x:τ₁) ⇓ Γ_x | Θ_x
Γ_x | Θ_x ⊢ e : τ₂ | ε ▷ ·
────────────────────────────────────────             (T-ABS-V)
Γ | · ⊢ λx:τ₁. e : τ₁→τ₂ | ε ▷ ·


bindResult(Γ,·,x:τ₁) ⇓ Γ_x | Θ_x
Γ_x | Θ_x ⊢ e : T | Δ ▷ ·     sessionFree(Δ)
────────────────────────────────────────             (T-ABS-C)
Γ | · ⊢ λx:τ₁. e : τ₁⇒[Δ]T | ε ▷ ·


Γ | · ⊢ v : τ⇒[Δ]T | ε ▷ ·     affineIntro(site,v,τ,Δ,T)
──────────────────────────────────────────────────── (T-AFF-ANN)
Γ | · ⊢ aff(v) : τ⊸[Δ]T | ε ▷ ·


Γ | Θ₁ ⊢ e₁ : τ₁→τ₂ | Δ₁ ▷ Θ₁'     Γ | Θ₂ ⊢ e₂ : τ₁ | Δ₂ ▷ Θ₂'
────────────────────────────────────────────────────────────── (T-APP)
Γ | Θ₁⊗Θ₂ ⊢ e₁ e₂ : τ₂ | Δ₁∪Δ₂ ▷ Θ₁'⊗Θ₂'


Γ | Θ₁ ⊢ e₁ : τ₁⇒[Δ_f]T | Δ₁ ▷ Θ₁'
Γ | Θ₂ ⊢ e₂ : τ₁ | Δ₂ ▷ Θ₂'
────────────────────────────────────────────────────────────── (T-APP-C)
Γ | Θ₁⊗Θ₂ ⊢ e₁ e₂ : T | Δ₁∪Δ₂∪Δ_f ▷ Θ₁'⊗Θ₂'


Θ_k = k:τ₁⊸[Δ_k]T     cap(k)=Θ_req⇒Θ_ret     sessCap(k)=Σᵢ⇒Σₒ
Γ | Θ_v ⊢ v : τ₁ | Δ_v ▷ Θ_req
────────────────────────────────────────────────────────────── (T-RESUME)
Γ | Θ_v⊗Θ_k ⊢ k v : T | Δ_v∪Δ_k ▷ Θ_ret ; Σᵢ⇒Σₒ


Γ | Θ₁ ⊢ e₁ : τ₁ | Δ₁ ▷ Θ₁'     Γ | Θ₂ ⊢ e₂ : τ₂ | Δ₂ ▷ Θ₂'
────────────────────────   (T-PAIR)
Γ | Θ₁⊗Θ₂ ⊢ (e₁,e₂) : τ₁×τ₂ | Δ₁∪Δ₂ ▷ Θ₁'⊗Θ₂'


Γ | Θ ⊢ e : τ₁×τ₂ | Δ ▷ Θ'     un(τ₂)
──────────────────────────────────── (T-PROJ₁)
Γ | Θ ⊢ π₁ e : τ₁ | Δ ▷ Θ'


Γ | Θ ⊢ e : τ₁×τ₂ | Δ ▷ Θ'     un(τ₁)
──────────────────────────────────── (T-PROJ₂)
Γ | Θ ⊢ π₂ e : τ₂ | Δ ▷ Θ'


Γ | Θ ⊢ e : τ₁ | Δ ▷ Θ'
────────────────────────             (T-INL)
Γ | Θ ⊢ inl e : τ₁+τ₂ | Δ ▷ Θ'


Γ | Θ ⊢ e : τ₂ | Δ ▷ Θ'
────────────────────────             (T-INR)
Γ | Θ ⊢ inr e : τ₁+τ₂ | Δ ▷ Θ'


Γ | Θ ⊢ e : τ₁+τ₂ | Δ ▷ Θ'
bindResult(Γ,Θ',x:τ₁) ⇓ Γ_x | Θ_x
bindResult(Γ,Θ',y:τ₂) ⇓ Γ_y | Θ_y
Γ_x | Θ_x ⊢ e₁ : T | Δ₁ ▷ Θ₁''
Γ_y | Θ_y ⊢ e₂ : T | Δ₂ ▷ Θ₂''
x∉dom(Θ₁'')     y∉dom(Θ₂'')
branchJoinΘ({Θ₁'',Θ₂''},Θ'')
────────────────────────────────────────────────────── (T-CASE)
Γ | Θ ⊢ case e {inl x→e₁; inr y→e₂} : T | Δ∪Δ₁∪Δ₂ ▷ Θ''


Γ | Θ ⊢ c : Bool | Δ_c ▷ Θ_c
Γ | Θ_c ⊢ e₁ : T | Δ₁ ▷ Θ₁     Γ | Θ_c ⊢ e₂ : T | Δ₂ ▷ Θ₂
branchJoinΘ({Θ₁,Θ₂},Θ')
────────────────────────────────────────────────────── (T-IF)
Γ | Θ ⊢ if c then e₁ else e₂ : T | Δ_c∪Δ₁∪Δ₂ ▷ Θ'


Γ | Θ₀ ⊢ e₁ : τ₁ | Δ₁ ▷ Θ₁
bindResult(Γ,Θ₁,x:τ₁) ⇓ Γ_x | Θ_x
Γ_x | Θ_x⊗Θ₂ ⊢ e₂ : T | Δ₂ ▷ Θ₂'
x∉dom(Θ₂')
──────────────────────── (T-LET)
Γ | Θ₀⊗Θ₂ ⊢ let x = e₁ in e₂ : T | Δ₁∪Δ₂ ▷ Θ₂'


Γ | Θ₀ ⊢ e₁ : τ₁×τ₂ | Δ₁ ▷ Θ₁
bindResult(Γ,Θ₁,x:τ₁) ⇓ Γ_x | Θ_x
bindResult(Γ_x,Θ_x,y:τ₂) ⇓ Γ_xy | Θ_xy
Γ_xy | Θ_xy⊗Θ₂ ⊢ e₂ : T | Δ₂ ▷ Θ₂'
{x,y}∩dom(Θ₂')=∅
────────────────────────────────────────────────────── (T-LET-PAIR)
Γ | Θ₀⊗Θ₂ ⊢ let (x,y)=e₁ in e₂ : T | Δ₁∪Δ₂ ▷ Θ₂'


κ = σ→τ  or  κ = σ⇒[Δ]T
Γ, f:κ | · ⊢ λx:σ. e : κ | ε ▷ ·     by T-ABS-V or T-ABS-C
───────────────────────────────────────────────────────── (T-FIX)
Γ | · ⊢ fix (λf. λx:σ. e) : κ | ε ▷ ·

Ξ;Γ | Θ ⊢ e : T | Δ ▷ Θ'     Ξ;Γ ⊢ T ≡_μ T' type
────────────────────────────────────────────  (T-CONV-μ)
Ξ;Γ | Θ ⊢ e : T' | Δ ▷ Θ'
```

The recursive name is an unrestricted function and its closure captures only `Γ`. The ordinary abstraction premise checks the argument's usage, latent effects and session restriction. For a recursive computation choose `κ = Unit⇒[Δ]Eff[σ]` and apply the function to `()`. Effects in `Δ` become observable on application. The same construction at `Unit→τ` expresses a partial pure computation returning `τ`.

`T-AFF-ANN` annotates an already typed ordinary function at a designated affine introduction site. Capturing a running computation uses the following rule. Here `C` is the saved evaluation context, with its hole in computation position. `D` is its open typing derivation.

```text
a fresh     bindResult(Γ,Θᵢ,a:A) ⇓ Γₐ | Θₐ
D : Γₐ | Θₐ ⊢ C[pure a] @ r : Eff[B] | Δ_C ▷ Θₒ ; ψ_C
────────────────────────────────────────────────────────── (T-CAPTURE)
κ[C] : A⊸[Δ_C]Eff[B]     cap(κ[C])=θ_C:Θᵢ⇒Θₒ     sessCap(κ[C])=ψ_C
```

Read the conclusion as the type of the one affine claim transferred by an actual capture. Read the resource transformer `θ_C` from `D`. Start with the hole `pure a` and apply the typing rule for each enclosing frame, from the hole to the delimiter. An ordinary frame threads the residual resources and session proof into the next frame. A crossed handler uses its checked interface, removes its handled operations and accounts for its return and operation clauses. Branches use the existing row and session joins. Use the principal residual row where the fragment admits one. In a deep capture the last frame reinstalls the matching handler; in a shallow capture the prefix ends immediately inside it. Frames outside the matching delimiter belong to the caller.

Every free affine binding used by the frames must appear in the open derivation. The capture moves those frames out of the active evaluation context. The clause acquires one claim, the affine `k` of `T-RESUME`. The rule's resource split accounts separately for that claim and the incoming row required to resume it. Substitution of its internal value `κ[C]` preserves that single binding. Applying it spends the claim and plugs the supplied value into the hole. Checking under a fresh `a` works even for `A=⊥`. Equality of the boundary session states alone cannot justify discarding the frames.

### II.2  Monadic

```
  Γ | Θ ⊢ v : τ | ε ▷ Θ'
───────────────────                                      (T-PURE)
  Γ | Θ ⊢ pure v : Eff[τ] | ε ▷ Θ'


  Γ | Θ₀ ⊢ m @ r : Eff[τ₁] | Δ ▷ Θ₁ ; ψ₁:Σ₀⇒Σ₁
  bindResult(Γ,Θ₁,x:τ₁) ⇓ Γ_x | Θ_x
  Γ_x | Θ_x⊗Θ₂ ⊢ e @ r : Eff[τ₂] | Δ' ▷ Θ₂' ; ψ₂:Σ₁⇒Σ₂
  x∉dom(Θ₂')
────────────────────────     (T-BIND)
  Γ | Θ₀⊗Θ₂ ⊢ bind m (λx. e) @ r : Eff[τ₂] | Δ∪Δ' ▷ Θ₂'
    ; (ψ₁;ψ₂):Σ₀⇒Σ₂


  Γ | Θ ⊢ m : Eff[τ₁] | Δ ▷ Θ'     Γ ⊢ f : τ₁→τ₂ | ε
────────────────────────             (T-MAP)
  Γ | Θ ⊢ map m f : Eff[τ₂] | Δ ▷ Θ'


  Γ | Θ₀ ⊢ m : Eff[τ₁] | Δ ▷ Θ₁     Γ | Θ₁⊗Θ₂ ⊢ n : Eff[τ₂] | Δ' ▷ Θ₂'
  un(τ₁)
────────────────────────             (T-THEN)
  Γ | Θ₀⊗Θ₂ ⊢ then m n : Eff[τ₂] | Δ∪Δ' ▷ Θ₂'
```

### II.3  Effects

```
  op : τ₁⇝τ₂ ∈ Δ     op∉SessionOps     Γ | Θ ⊢ v : τ₁ | ε ▷ Θ_v
  opStep(op,v,Θ_v,Θ_op)
────────────────────────         (T-PERFORM)
  Γ | Θ ⊢ perform op(v) : Eff[τ₂] | {op} ▷ Θ_op


  ops(h) = {op₁,…,opₙ}
  ∀i. resourceNeutral(opᵢ) ∧ opᵢ∉SessionOps ∧ ¬ioxControlOp(opᵢ)
  D_m : Γ | · ⊢ m : Eff[τ] | Δ∪{op₁,…,opₙ} ▷ ·
  un(τ)     bindResult(Γ,·,x:τ) ⇓ Γ_x | ·
  Γ_x | · ⊢ eᵣ : Eff[τ'] | Δ' ▷ ·
  ∀i. un(param(opᵢ)) ∧ un(result(opᵢ))
  Γ ⊢ h : Handler[τ,τ'] handles ops(h) | Δ'
  ∀(i,𝔈)∈cuts(D_m,h). Dᵢ(handle 𝔈[□] with h,τ')
────────────────────────────────────────────────────────────── (T-HANDLE)
  Γ | · ⊢ handle m with h : Eff[τ'] | Δ∪Δ' ▷ ·


  ops(h_s) = {op₁,…,opₙ}
  ∀i. resourceNeutral(opᵢ) ∧ opᵢ∉SessionOps ∧ ¬ioxControlOp(opᵢ)
  D_m : Γ | · ⊢ m : Eff[τ] | Δ∪{op₁,…,opₙ} ▷ ·
  un(τ)     bindResult(Γ,·,x:τ) ⇓ Γ_x | ·
  Γ_x | · ⊢ eᵣ : Eff[τ'] | Δ' ▷ ·
  ∀i. un(param(opᵢ)) ∧ un(result(opᵢ))
  Γ ⊢ h_s : ShallowHandler[τ,τ'] handles ops(h_s) | Δ'
  ∀(i,𝔈)∈cuts(D_m,h_s). Dᵢ(𝔈,τ)
────────────────────────────────────────────────────────────── (T-HANDLE-S)
  Γ | · ⊢ handleShallow m with h_s : Eff[τ'] | Δ∪Δ' ▷ ·

  deep kᵢ : result(opᵢ)⊸[Δ_kᵢ]Eff[τ']
  shallow kᵢ : result(opᵢ)⊸[Δ_kᵢ]Eff[τ]
```

In both handler rules, `Δ` contains the input effects left unhandled and `Δ'` contains the effects of the clauses. Both appear in the result. A deep continuation resumes under the handler and returns its result type `τ'`. A shallow continuation resumes the rest of the computation and returns `τ`.

The handler judgment checks each declared clause with a symbolic continuation at the indicated type and retains the obligations from its uses and exits. `cuts(D_m,h)` ranges over typed exposures of a handled operation to its nearest matching delimiter, including forwarding through inner delimiters. At each occurrence, `Dᵢ(C,B)` instantiates the following clause premises with the open derivation of the actual frames. A call through an abstract component must establish these premises for the captures its interface permits. An effect name alone supplies no frame typing. For reinstallation, use the assumed handler interface at the frame, then discharge its return and clause premises under that interface. Recursive uses also satisfy the existing recursion premises.

```text
κ[C] : result(opᵢ)⊸[Δ_C]Eff[B]     cap(kᵢ)=cap(κ[C])=·⇒·
kᵢ : result(opᵢ)⊸[Δ_C]Eff[B]      sessCap(kᵢ)=sessCap(κ[C])
Γ,pᵢ:param(opᵢ) | kᵢ ⊢ eᵢ : Eff[τ'] | Δ' ▷ Θᵢ
handlerExit(kᵢ,Θᵢ,·)              kᵢ∈dom(Θᵢ) ⇒ sessCap(kᵢ)=id_Σ
```

`B` is the deep or shallow resumption result shown in the rules. These generic rules require empty resource boundaries. A resume spends the claim with its actual transition. A clause that ends a session must supply the separate named terminal disposition in `LIFT-HANDLE`. All returning clause paths satisfy the same result and session join.

A generic handler can discharge only resource-neutral operations. A resource operation needs its declared transition `opStep`, a session operation needs its indexed session rule, and an `ioxControlOp` needs a named `Σ_iox` policy.

### II.4  Staging

```
  Γ | Θ ⊢ m : Eff[τ] | Δ ▷ Θ'
──────────────────────                                   (T-REIFY)
  Γ | Θ ⊢ reify m : Expr[τ] | Δ ▷ Θ'


  Γ | Θ ⊢ e : Expr[τ] | Δ ▷ Θ'
──────────────────────                                   (T-REFLECT)
  Γ | Θ ⊢ reflect e : Eff[τ] | Δ ▷ Θ'


  Γ | Θ ⊢ v : τ | ε ▷ Θ'
──────────────────────                                   (T-EXPR-PURE)
  Γ | Θ ⊢ ExprPure(v) : Expr[τ] | ε ▷ Θ'


  Γ | Θ ⊢ ξ : Expr[τ₁] | Δ ▷ Θᵢ     Γ ⊢ φ : Frame[τ₁,τ₂] | Δ'
  φ∈φ_k     frameCap(φ)=Θᵢ⇒Θₒ
────────────────────────────────────────  (T-EXPR-BIND)
  Γ | Θ ⊢ ExprBind(ξ,φ) : Expr[τ₂] | Δ∪Δ' ▷ Θₒ


  Γ | Θ ⊢ ξ : Expr[τ₁] | Δ ▷ Θᵢ     Γ ⊢ φ : Frame[τ₁,τ₂] | Δ'
  φ∈φ_k     frameCap(φ)=Θᵢ⇒Θₒ
────────────────────────────────────────  (T-EXPR-UNWIND)
  Γ | Θ ⊢ ExprUnwind(ξ,φ) : Expr[τ₂] | Δ∪Δ' ▷ Θₒ


  Γ | Θ ⊢ ξ : Expr[τ₁] | Δ ▷ Θ'     Γ ⊢ f : τ₁→τ₂ | ε
────────────────────────────────────────  (T-EXPR-MAP)
  Γ | Θ ⊢ ExprMap(ξ,MapFrame(f)) : Expr[τ₂] | Δ ▷ Θ'


  Γ | Θ ⊢ ξ : Expr[τ₁] | Δ ▷ Θᵢ     Γ | Θᵢ ⊢ ξ' : Expr[τ₂] | Δ' ▷ Θₒ
  un(τ₁)
────────────────────────────────────────  (T-EXPR-THEN)
  Γ | Θ ⊢ ExprThen(ξ,ξ') : Expr[τ₂] | Δ∪Δ' ▷ Θₒ


  op:τ₁⇝τ₂∈Δ     op∉SessionOps     Γ | Θ ⊢ v:τ₁ | ε ▷ Θ_v
  opStep(op,v,Θ_v,Θ_op)
────────────────────────────────────────  (T-EXPR-EFFECT)
  Γ | Θ ⊢ ExprEffect(op,v) : Expr[τ₂] | {op} ▷ Θ_op


  Γ | · ⊢ ξ : Expr[τ] | Δ∪O ▷ ·
  Γ ⊢ h : Handler[τ,τ'] handles O | Δ'
  D_h : Γ | · ⊢ handle (reflect ξ) with h : Eff[τ'] | Δ∪Δ' ▷ ·
  ruleName(D_h)=T-HANDLE
  ∀op∈O. resourceNeutral(op) ∧ op∉SessionOps ∧ ¬ioxControlOp(op)
─────────────────────────────────────────────────────────────  (T-EXPR-HANDLE)
  Γ | · ⊢ ExprHandle(ξ,h) : Expr[τ'] | Δ∪Δ' ▷ ·


  Γ | · ⊢ ξ : Expr[τ] | Δ∪O ▷ ·
  Γ ⊢ h_s : ShallowHandler[τ,τ'] handles O | Δ'
  D_s : Γ | · ⊢ handleShallow (reflect ξ) with h_s : Eff[τ'] | Δ∪Δ' ▷ ·
  ruleName(D_s)=T-HANDLE-S
  ∀op∈O. resourceNeutral(op) ∧ op∉SessionOps ∧ ¬ioxControlOp(op)
─────────────────────────────────────────────────────────  (T-EXPR-HANDLE-S)
  Γ | · ⊢ ExprHandleStep(ξ,h_s) : Expr[τ'] | Δ∪Δ' ▷ ·


  Γ ⊢ ξ : Expr[τ] | Δ∪{iox::WouldBlock[τ],iox::More[τ]}
  D_R : Γ ⊢ ReturnPolicy_{τ_e}(reflect ξ)
          : Eff[PolicyFrontier[τ,τ_e]] | Δ
  ruleName(D_R)=T-POLICY-RETURN     transformer(D_R)=ψ
─────────────────────────────────────────────────────────  (T-EXPR-POLICY-RETURN)
  Γ ⊢ ExprReturnPolicy_{τ_e}(ξ)
        : Expr[PolicyFrontier[τ,τ_e]] | Δ ; ψ


  Γ ⊢ ξ : Expr[τ] | Δ∪{iox::WouldBlock[τ],iox::More[τ]}
  Γ ⊢ y : Unit⇒[Δ_y]Eff[Unit] | ε
  D_Y : Γ ⊢ YieldPolicy_{τ_e}(y,reflect ξ)
          : Eff[PolicyFrontier[τ,τ_e]] | Δ∪Δ_y
  ruleName(D_Y)=T-POLICY-YIELD     transformer(D_Y)=ψ
─────────────────────────────────────────────────────────  (T-EXPR-POLICY-YIELD)
  Γ ⊢ ExprYieldPolicy_{τ_e}(y,ξ)
        : Expr[PolicyFrontier[τ,τ_e]] | Δ∪Δ_y ; ψ


  Γ ⊢ ξ : Expr[τ] | Δ∪{iox::WouldBlock[τ],iox::More[τ]}
  Γ ⊢ b : Unit⇒[Δ_b]Eff[Unit] | ε
  D_B : Γ ⊢ BackoffPolicy_{τ_e}(b,reflect ξ)
          : Eff[PolicyFrontier[τ,τ_e]] | Δ∪Δ_b
  ruleName(D_B)=T-POLICY-BACKOFF     transformer(D_B)=ψ
─────────────────────────────────────────────────────────  (T-EXPR-POLICY-BACKOFF)
  Γ ⊢ ExprBackoffPolicy_{τ_e}(b,ξ)
        : Expr[PolicyFrontier[τ,τ_e]] | Δ∪Δ_b ; ψ
```

The three `T-EXPR-POLICY-*` rules are the only staged admissions over `Σ_iox`. Their `D_R`, `D_Y`, or `D_B` premise reuses the exact source policy derivation after `T-REFLECT`; it therefore carries the same stopped-tail `cap`/`sessCap`, retry, residual-row, and `LIFT-POLICY` obligations without creating a generic handler derivation. `LIFT-STAGE` preserves `ψ` on the staged body and frames; the installed policy delimiter has session cap `id_{out(ψ)}`.

Frame judgments are syntactic proof objects. Their support transformer is mandatory and includes captured authority; it is not runner ownership:

```text
f = λx. a     bindResult(Γ,Θᵢ,x:τ₁)⇓Γ_x|Θ_x     Γ_x|Θ_x⊢a:Expr[τ₂]|Δ▷Θₒ
x∉dom(Θₒ)
⇒ Γ⊢BindFrame(f):Frame[τ₁,τ₂]|Δ
   ∧ frameCap(BindFrame(f))=Θᵢ⇒Θₒ

Γ⊢f:τ₁→τ₂|ε
⇒ Γ⊢MapFrame(f):Frame[τ₁,τ₂]|ε
   ∧ ∀Θ.frameCap(MapFrame(f))=Θ⇒Θ

un(τ₁) ∧ Γ|Θᵢ⊢ξ:Expr[τ₂]|Δ▷Θₒ
⇒ Γ⊢ThenFrame(ξ):Frame[τ₁,τ₂]|Δ
   ∧ frameCap(ThenFrame(ξ))=Θᵢ⇒Θₒ

u = λx. a     bindResult(Γ,Θᵢ,x:τ₁)⇓Γ_x|Θ_x     Γ_x|Θ_x⊢a:Expr[τ₂]|Δ▷Θₒ
x∉dom(Θₒ)
⇒ Γ⊢UnwindFrame(u):Frame[τ₁,τ₂]|Δ
   ∧ frameCap(UnwindFrame(u))=Θᵢ⇒Θₒ

op:τ₁⇝τ₂∈Δ ∧ op∉SessionOps ∧ Γ|Θ⊢v:τ₁|ε▷Θ_v
∧ opStep(op,v,Θ_v,Θ_op)
⇒ Γ⊢EffectFrame(op,v):φ_s[τ₂]|{op}
   ∧ frameCap(EffectFrame(op,v))=Θ⇒Θ_op
```

The binder in a bind or unwind frame scopes the body `a`. Check that body at the incoming resource row and session state. For instance, `bind (pure true) (λb. bind close (λ_. pure b))` saves a close and returns the supplied Boolean afterward. Its body changes the session from `end` to the empty session. Typing the binder as a reusable function would require a session-free body under `T-ABS-C`. When a frame uses an ordinary function `g`, write the body as `g x` with a fresh `x`. [Frame application](realization/runner.md#v2--frame-application) · [Composition proof](examples/suspension.lean)

`EffectFrame` is not in `Frame` and is never refunctionalized. Session-indexed frames additionally carry the proof-relevant `sessCap` of §VII.3.

### II.5  Sessions

```
  head_μ(Σ@r) = !τ.S     Γ | Θ ⊢ v : τ | ε ▷ Θ'
──────────────────────                                   (T-SEND)
  Γ | Θ ⊢ send[τ] v @r : Eff[Unit] | {sess::Send[τ]} ▷ Θ'
    ; Σ⇒Σ[r↦S]


  head_μ(Σ@r) = ?τ.S
──────────────────────                                   (T-RECV)
  Γ | Θ ⊢ recv[τ] @r : Eff[τ] | {sess::Recv[τ]} ▷ Θ
    ; Σ⇒Σ[r↦S]


  head_μ(Σ@r) = end
──────────────────────                                   (T-CLOSE)
  Γ | Θ ⊢ close @r : Eff[Unit] | {sess::Close} ▷ Θ
    ; Σ⇒Σ\{r}


  head_μ(Σ@r) = S₁&S₂
  Γ | Θ ⊢ e₁ @r : Eff[τ] | Δ₁ ▷ Θ₁' ; Σ[r↦S₁]⇒Σ₁'
  Γ | Θ ⊢ e₂ @r : Eff[τ] | Δ₂ ▷ Θ₂' ; Σ[r↦S₂]⇒Σ₂'
  branchJoinΘ({Θ₁',Θ₂'},Θ') ∧ branchJoinΣ({Σ₁',Σ₂'},Σ')
──────────────────────────────────────────────           (T-OFFER)
  Γ | Θ ⊢ offer {l→e₁; r→e₂} @r : Eff[τ]
    | {sess::Offer}∪Δ₁∪Δ₂ ▷ Θ' ; Σ⇒Σ'


  head_μ(Σ@r) = S₁⊕S₂
──────────────────────────                               (T-SEL-L)
  Γ | Θ ⊢ select_l @r : Eff[Unit] | {sess::SelectL} ▷ Θ
    ; Σ⇒Σ[r↦S₁]


  head_μ(Σ@r) = S₁⊕S₂
──────────────────────────                               (T-SEL-R)
  Γ | Θ ⊢ select_r @r : Eff[Unit] | {sess::SelectR} ▷ Θ
    ; Σ⇒Σ[r↦S₂]
```

### II.6  Delimited Control

The four monadic rules in §II.2 have fixed-answer instances:

```text
Ξ;Γ ⊢ R valtype
T-CONT-X = T-X with each computation result Eff[σ] replaced by Cont[R,σ]
  for X∈{PURE,BIND,MAP,THEN}.
```

This is a rule schema, not a type equality or coercion. One `R` is fixed through each instance; value types, effect rows, ownership, session transformers, and side conditions are unchanged. In particular, `pure v` inhabits `Cont[R,τ]`, and bind composes two computations with the same answer type. There is no implicit conversion between `Eff[τ]` and `Cont[R,τ]`.

```
  resetDelimited(𝔈)     Δ_k=capturedRowReset(Γ,r,𝔈,τ₁,R)
  cap(k)=cap(κ[reset 𝔈[□]])=·⇒·
  κ[reset 𝔈[□]] : τ₁⊸[Δ_k]Eff[R]     sessCap(k)=sessCap(κ[reset 𝔈[□]])
  Γ | k:τ₁⊸[Δ_k]Eff[R] ⊢ e : Eff[R] | Δ ▷ Θ_e
  k∈dom(Θ_e) ⇒ sessCap(k)=id_Σ
  handlerExit(k,Θ_e,·)
────────────────────────────────────────                 (T-SHIFT)
  Γ | · ⊢ shift (λk. e) : Cont[R,τ₁] | Δ ▷ ·


  Γ | · ⊢ m : Cont[τ,τ] | Δ ▷ ·
──────────────────────                                   (T-RESET)
  Γ | · ⊢ reset m : Eff[τ] | Δ ▷ ·
```

In `T-SHIFT`, `𝔈` is the context from the shift site to its nearest enclosing reset. The `resetDelimited` premise excludes an inner delimiter, and `capturedRowReset` supplies the least latent row of the captured affine continuation.

The surrounding reset fixes `R`. The substituted continuation in `D-SHIFT` is `κ[reset 𝔈[□]]`, whose result is `Eff[R]`. The shift body must produce that same result. It may resume once, or discharge an unused identity-session continuation through `handlerExit`. The rule grants no weakening or duplication of captured linear authority.

### II.7  F-Bounded Polymorphism

```text
∀u∈Adm_{Ξ,Γ}(∀α.τ). Ξ,α:u;Γ | · ⊢ v : τ | ε ▷ ·
usageInvariant_{Ξ,Γ}(∀α.τ)
───────────────────────────────────────────────       (T-TABS)
Ξ;Γ | · ⊢ Λα. v : ∀α.τ | ε ▷ ·


Ξ;Γ | Θ ⊢ e : ∀α.τ | Δ ▷ Θ'     Ξ;Γ ⊢ σ valtype
admitUse_{Ξ,Γ}(∀α.τ,use_{Ξ,Γ}(σ))
───────────────────────────────────────────────       (T-TAPP)
Ξ;Γ | Θ ⊢ e [σ] : τ[σ/α] | Δ ▷ Θ'


∀u∈Adm_{Ξ,Γ}(∀α<:F[α].τ). Ξ,α:u⊧F;Γ | · ⊢ v : τ | ε ▷ ·
usageInvariant_{Ξ,Γ}(∀α<:F[α].τ)
───────────────────────────────────────────────────── (T-TABS-F)
Ξ;Γ | · ⊢ Λα <: F[α].v : ∀α <: F[α].τ | ε ▷ ·


Ξ;Γ | Θ ⊢ e : ∀α <: F[α].τ | Δ ▷ Θ'
Ξ;Γ ⊢ σ valtype     Ξ;Γ ⊢ σ ⊧ F
admitUse_{Ξ,Γ}(∀α<:F[α].τ,use_{Ξ,Γ}(σ))
───────────────────────────────────────────────────── (T-TAPP-F)
Ξ;Γ | Θ ⊢ e [σ] : τ[σ/α] | Δ ▷ Θ'
```

The constraint `α:u⊧F` belongs to the type-formation context `Ξ`. A type argument must satisfy the named family. This rule introduces no general subtyping relation.

### II.8  Endpoint Control & Systems

```
  un(τ_e)                                                (T-OK)
───────────────────────
  Γ ⊢ ok : Outcome[τ_e] | ε


  un(τ_e)                                                (T-WB)
────────────────────────
  Γ ⊢ wouldBlock : Outcome[τ_e] | ε


  un(τ_e)                                                (T-EMORE)
────────────────────────
  Γ ⊢ errMore : Outcome[τ_e] | ε


  Γ ⊢ e : τ_e | Δ     un(τ_e)
───────────────────────                                  (T-FAIL)
  Γ ⊢ fail e : Outcome[τ_e] | Δ


  W_J : OutcomeJoinWitness_Π[τ_e]
  Γ ⊢ e₁ : Outcome[τ_e] | Δ₁     Γ ⊢ e₂ : Outcome[τ_e] | Δ₂
─────────────────────────────────────────────────────── (T-JOIN)
  Γ ⊢ e₁ ⊔ₒ e₂ : Outcome[τ_e] | Δ₁∪Δ₂


  Γ ⊢ e : Outcome[τ_e] | Δ
  Γ ⊢ e₁ : τ | Δ₁     Γ ⊢ e₂ : τ | Δ₂
  Γ ⊢ e₃ : τ | Δ₃     Γ, x:τ_e ⊢ e₄ : τ | Δ₄
────────────────────────           (T-MATCH-O)
  Γ ⊢ match_o e {ok→e₁; wb→e₂; more→e₃; fail x→e₄}
    : τ | Δ∪Δ₁∪Δ₂∪Δ₃∪Δ₄


  Γ ⊢ m : Eff[τ] | Δ∪{iox::WouldBlock[τ],iox::More[τ]}
  un(τ) ∧ un(τ_e)
  cap(k_w)=·⇒· ∧ cap(k_m)=·⇒·
  sessCap(k_w)=id_Σ ∧ sessCap(k_m)=id_Σ
  Γ,p:τ | k_w:Unit⊸[Δ]Eff[τ] ⊢ pure (inr (p,wouldBlock))
    : Eff[PolicyFrontier[τ,τ_e]] | ε ▷ k_w:Unit⊸[Δ]Eff[τ]
  Γ,p:τ | k_m:Unit⊸[Δ]Eff[τ] ⊢ pure (inr (p,errMore))
    : Eff[PolicyFrontier[τ,τ_e]] | ε ▷ k_m:Unit⊸[Δ]Eff[τ]
  Γ,x:τ | · ⊢ pure (inl x) : Eff[PolicyFrontier[τ,τ_e]] | ε ▷ ·
  handlerExit(k_w,k_w:Unit⊸[Δ]Eff[τ],·)
  handlerExit(k_m,k_m:Unit⊸[Δ]Eff[τ],·)
───────────────────────────────────────────────           (T-POLICY-RETURN)
  Γ ⊢ ReturnPolicy_{τ_e}(m) : Eff[PolicyFrontier[τ,τ_e]] | Δ


  Γ ⊢ m : Eff[τ] | Δ∪{iox::WouldBlock[τ],iox::More[τ]}
  Γ ⊢ y : Unit⇒[Δ_y]Eff[Unit] | ε     un(τ) ∧ un(τ_e)
  Δ_P=Δ∪Δ_y     cap(k_w)=·⇒· ∧ cap(k_m)=·⇒·
  sessCap(k_w)=ψ_w ∧ sessCap(k_m)=id_Σ
  Γ,p:τ | k_w:Unit⊸[Δ_P]Eff[PolicyFrontier[τ,τ_e]]
    ⊢ then (y()) (k_w ()) : Eff[PolicyFrontier[τ,τ_e]] | Δ_P ▷ ·
  Γ,p:τ | k_m:Unit⊸[Δ_P]Eff[PolicyFrontier[τ,τ_e]]
    ⊢ pure (inr (p,errMore)) : Eff[PolicyFrontier[τ,τ_e]] | ε
      ▷ k_m:Unit⊸[Δ_P]Eff[PolicyFrontier[τ,τ_e]]
  Γ,x:τ | · ⊢ pure (inl x) : Eff[PolicyFrontier[τ,τ_e]] | ε ▷ ·
  handlerExit(k_m,k_m:Unit⊸[Δ_P]Eff[PolicyFrontier[τ,τ_e]],·)
──────────────────────────────────────────────────────── (T-POLICY-YIELD)
  Γ ⊢ YieldPolicy_{τ_e}(y,m) : Eff[PolicyFrontier[τ,τ_e]] | Δ∪Δ_y


  Γ ⊢ m : Eff[τ] | Δ∪{iox::WouldBlock[τ],iox::More[τ]}
  Γ ⊢ b : Unit⇒[Δ_b]Eff[Unit] | ε     un(τ) ∧ un(τ_e)
  Δ_P=Δ∪Δ_b     cap(k_w)=·⇒· ∧ cap(k_m)=·⇒·
  sessCap(k_w)=ψ_w ∧ sessCap(k_m)=id_Σ
  Γ,p:τ | k_w:Unit⊸[Δ_P]Eff[PolicyFrontier[τ,τ_e]]
    ⊢ then (b()) (k_w ()) : Eff[PolicyFrontier[τ,τ_e]] | Δ_P ▷ ·
  Γ,p:τ | k_m:Unit⊸[Δ_P]Eff[PolicyFrontier[τ,τ_e]]
    ⊢ pure (inr (p,errMore)) : Eff[PolicyFrontier[τ,τ_e]] | ε
      ▷ k_m:Unit⊸[Δ_P]Eff[PolicyFrontier[τ,τ_e]]
  Γ,x:τ | · ⊢ pure (inl x) : Eff[PolicyFrontier[τ,τ_e]] | ε ▷ ·
  handlerExit(k_m,k_m:Unit⊸[Δ_P]Eff[PolicyFrontier[τ,τ_e]],·)
─────────────────────────────────────────────────────── (T-POLICY-BACKOFF)
  Γ ⊢ BackoffPolicy_{τ_e}(b,m) : Eff[PolicyFrontier[τ,τ_e]] | Δ∪Δ_b
```

The enclosing judgment fixes `Π`. At `T-JOIN` its witness identifies the payload operation used by `J-FAIL-MERGE`. A policy admitted for source use must preserve the payload relation at each admitted type instantiation. A judgment at an abstract type must have the corresponding policy evidence. Knowing only that its payload is unrestricted does not supply a merge. The class join on `Ctrl_cf` forgets failure payloads. [Policy admission](metatheory/sessions-outcomes.md#viii22--payload-join-and-source-witness)

The four outcome introductions require `un(τ_e)`, exactly matching `form_{Ξ,Γ}(Outcome[τ_e])`. No outcome constructor can therefore derive an ill-formed payload index.

`T-POLICY-RETURN`, `T-POLICY-YIELD`, and `T-POLICY-BACKOFF` are the dedicated source-typing rules that discharge `Σ_iox`. Every generic direct or staged handler admission excludes `ioxControlOp`. The premises of `T-POLICY-RETURN` type the clauses in `policyClauses(ReturnPolicy_{τ_e})`, the shallow policy that stops. Each stopped arm discharges its unused affine continuation only when its residual session transformer is `id_Σ`.

The [retry-policy definitions](metatheory/sessions-outcomes.md) consume the deep continuation once in the `wouldBlock` arm and discharge it in the `errMore` arm. `LIFT-POLICY` retains `ψ_w` on resumption and requires `branchJoinΣ` across the return and operation clauses. The policy delimiter itself carries only `id_{out(ψ)}`. Their dedicated policy reductions recurse directly. `DEEP-FIX` remains restricted to source `handle`. No `Eff` computation is bound in `Γ`, and named policy forms do not elaborate through a generic handler rule before typing.

## Companion Typing Surface

The [coeffect typing rules](typing/coeffects.md) define §II.9, including contextual commands, comonad operations and observations at the runner boundary.
