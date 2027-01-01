# Koto Shallow-Handler Guardrails

These rules specialize the [handler requirements](guardrails.md) to shallow handlers and middleware.

## What a shallow handler may resume

A shallow handler intercepts one operation. Its clause may resume the remaining computation at most once. On resumption, the computation continues outside that handler. This distinction matters when the continuation owns a buffer or must close a session.

## IX.5  Shallow Handler Discipline

Koto provides both `handle` and `handleShallow` in §§III.3–4. The guarded equation `deepFix(h,m) = handleShallow m with deepStep(h)` (`DEEP-FIX`) characterizes deep handling in the metatheory. The shallow form matches the single runtime transition in `LR-SVIEW` and `LR-CSTEP`, the single frontier that `takt.AdvanceSuspension` exposes per `perform`, and the ownership recorded in `Θ`. Section XII gives this correspondence for `AffineMiddleware`. Middleware that calls its continuation several times needs a separate proof to claim a source interpretation.

### Intercepting one operation

```text
handleShallow 𝔈[perform op(v)] with h_s
  ↦ eᵢ[v/pᵢ, κ[𝔈]/kᵢ]                                     (HS-PERFORM)

uses(kᵢ, eᵢ) ≤ 1                                             (SH-K-LIN)
```

The clause receives the affine continuation `kᵢ`. Calling it twice would duplicate the captured resources in `Θ`. `DEEP-FIX` can create a fresh continuation when it reaches another operation (`SH-K-NEG`).

`HS-PERFORM` exposes one frontier for the resumed step. `HS-RETURN` exposes one final frontier. Classifying either produces an observation in `Obs[P,E]`. An operation outside the handler remains visible.

```text
frontier_K(m)
¬∃op∈dom(h_s),v,𝔈_s^op. m = 𝔈_s^op[perform op(v)]
─────────────────────────────────────────────────────────────  (SH-FRONT)
frontier_K(handleShallow m with h_s)

pending(s) ∧ resume(s : SuspensionView[τ_c,τ_a;Δ],a,c')
  ≅ resumeSusp(s,a,c') : Frontier[τ_c,τ_a;Δ]                 (SH-SVIEW)
```

The two sides of `SH-SVIEW` use the same named resume transition in `LR-SVIEW` and expose at most one successor frontier. Aborting the session consumes the suspension without producing a successor. It requires its own `SessionAbortWitness` even if the runner has already reported `fail(e)`.

### Composing handlers

Two shallow handlers can exchange places when their operation sets are disjoint, their return clauses, clause effects, and observations commute, and their continuations share no linear capture.

```text
commuteShallow(h₁,h₂) iff
  O(h₁) ∩ O(h₂) = ∅
  ∧ commute(returnClauses,clauseEffects,observations)(h₁,h₂)
  ∧ noSharedLinearCapture(h₁,h₂)

commuteShallow(h₁,h₂)
─────────────────────────────────────────────────────────────────
  handleShallow (handleShallow m h₁) h₂
    ≅ handleShallow (handleShallow m h₂) h₁                   (SH-DISJ)
```

When both handlers cover an operation, the inner handler intercepts it (`SH-SHADOW`). Treating a finite chain as a deep handler requires a uniform correspondence proof for the claimed inputs (`SH-NO-DEEP-CHAIN`). A chain and a deep handler can agree on `pure v` by `HS-RETURN` and `DEEP-FIX-EQ`. Agreement on that input establishes only that case. The same proof requirement applies when a compiler, middleware chain, or adapter rewrites the chain as source `handle` (`SH-NO-DEEP-RW`).

### Handling endpoint control

The generic derivations `T-HANDLE`, `T-HANDLE-S`, `T-EXPR-HANDLE`, and `T-EXPR-HANDLE-S` all obey the following exclusions. Session operations use their indexed rules in `Σ`. Operations in the `iox` row use dedicated policies.

```text
ioxControlOp(op)     genericHandlerRule(D)
─────────────────────────────────────────────────  (SH-IOX-ADMIT)
op ∉ genericHandlerOps(D)

op∈SessionOps        genericHandlerRule(D)
─────────────────────────────────────────────────  (SH-SESSION-ADMIT)
op ∉ genericHandlerOps(D)
```

For a policy on `Σ_iox[τ_a] = {WouldBlock[τ_a], More[τ_a]}`, `SH-OBS` requires `HS-PERFORM` and `HS-RETURN` to obey §§VIII.1–10. A named clause may classify an `ok` step as `ok`, `wouldBlock`, `errMore`, or `fail e`. For the current observation, `wouldBlock`, `errMore`, and `fail e` each retain their incoming classification. After a yield, backoff, or resume, a *later* step may report `ok`.

Explicit forwarding is the identity for shallow composition.

```text
id_shallow ∘ h_s ≅ h_s ≅ h_s ∘ id_shallow
ReturnPolicy_{τ_e} ≢ id_shallow
```

**SH-POL.** The only shallow source policy over `Σ_iox` is `T-POLICY-RETURN`. Its `ReturnPolicy_{τ_e}` stops and discharges the intercepted affine continuation. `T-POLICY-YIELD` and `T-POLICY-BACKOFF` can intercept again by recursing in their `wouldBlock` arms. Each retry consumes one continuation and observes a successor step. The exclusion in `SH-IOX-ADMIT` also applies to generic handlers used in `DEEP-FIX`. The corresponding `T-EXPR-POLICY-*` forms install only a `PolicyDelimiter_K`. An unrelated residual operation retains that delimiter in its saved continuation under `P-PRES-POLICY-FRONTIER`.

**SH-POL-Σ.** The installed delimiter has the identity session transformer `sessCap(pd)=id_{out(transformer(D))}`. The staged body and its captured frames carry every nonidentity session step.

### Resuming the tail

In `HS-PERFORM`, the intercepted clause receives `kᵢ = κ[𝔈]`. The body of this continuation runs outside `h_s` (`SH-TAIL`). If the handler encounters an operation it does not handle, the handler stays around the pending computation.

```text
op' ∉ O(h_s)
─────────────────────────────────────────────────────────────
frontier_K(handleShallow 𝔈'[perform op'(w)] with h_s)         (SH-TAIL-FRONT)
```

Intercepting operations again throughout the resumed tail requires source `handle`, characterized by `DEEP-FIX` in the metatheory (`SH-TAIL-NEG`).

### Closing contexts and the logical relation

```text
D_i : Γ | Θ ⊢ e_i @ r : Eff[τ] | Δ ▷ Θ'
        ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π_s                    for i∈{1,2}
closing_K(γ;Γ|Θ)
𝔈_cl ::= 𝔈 where 𝔈 is generated by §I.12
∃τ_o,Δ_o,χ_o,Σ_o,Σ_o',Μ_o,Φ_o,Π_o.
  ∀i∈{1,2}.
    ∅ | · ⊢ handleShallow 𝔈_cl[e_i[γ]] with h_s @ r
      : Eff[τ_o] | Δ_o ▷ ·
      ; χ_o ; (Σ_o⇒Σ_o') ; Μ_o ; Φ_o ; Π_o
─────────────────────────────────────────────────────────────────  (SH-CIU)
handleShallow 𝔈_cl[·] with h_s is a well-typed source closing use
quantified by LR-CIU.
```

`T-HANDLE-S` checks the operations a handler covers and the effects that remain on the whole wrapped term. If either wrapped term fails the closing judgment, the context falls outside `SH-CIU`. Membership of operations in a row chosen for the hole cannot decide that check on its own. There is no global premise `O ⊆ Δ_h` (`SH-CIU-NEG`).

For shallow handlers, the `COMPAT-HANDLE` case of the logical relation is

```text
(m₁,m₂) ∈ ⟦Eff[τ]⟧ᶜ_w
(h_s,h_s') is a related pair of shallow handlers over O ⊆ Δ
───────────────────────────────────────────────────────────  (LR-SHANDLE)
(handleShallow m₁ h_s, handleShallow m₂ h_s') ∈ ⟦Eff[τ']⟧ᶜ_w
```

**LR-SHANDLE-DEF.** For every pair of related parameters and every pair of related continuations satisfying `SH-K-LIN`, the corresponding clause bodies must be related by `LR-COMP` at a successor world `w'` with `WorldStep_K(a,w,w')` for some action `a`. For deep handlers, take the fixed-point closure of `LR-SHANDLE` under `DEEP-FIX` (`LR-DHANDLE`).

The restrictions on implementations are collected under `SH-NEG`.

| Rule | Requirement |
|---|---|
| `SH-NO-DEEP` | A deep interpretation of composed shallow handlers must justify the correspondence under `DEEP-FIX`. |
| `SH-NO-CLONE` | Apply `SH-K-LIN` to the captured continuation. Producing two independently usable copies would violate its affine type. |
| `SH-NO-OUTCOME-COLLAPSE` | A shallow rewrite must keep `wouldBlock` distinct from both `ok` and `errMore`. |
| `SH-NO-CROSS-ROLE` | Apply each handler at its own endpoint. Crossing a role boundary requires session communication. |
| `SH-NO-MIDDLEWARE-DEEP` | Composing `AffineMiddleware` gives the shallow correspondence in `MW-NOT-DEEP`. `HostOnlyMiddleware` has no implicit source interpretation. A compiler must preserve these semantics without inserting `handle`. |

These conditions also govern refinements of `takt.AdvanceSuspension`, `step.View.Resume` in `code.hybscloud.com/cove/step`, and the `iox` policies.
