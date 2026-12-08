# Koto Middleware and Shallow Handlers

## What middleware composition preserves

Wrapping a handler has a definite order. Composition and the identity
wrapper form a monoid on `Handler`. The source correspondence with a shallow
handler applies to `AffineMiddleware`, where the wrapper calls the next handler
at most once per event and prevents that handler from escaping. The sections below
derive the layer invariants, the roles of `iox`, `kont`, `cove` and `takt`, and
the conditions for a coKleisli interpretation.

## XII  MIDDLEWARE AND SHALLOW HANDLERS

Each wrapper takes a handler and returns a handler. This makes composition
order visible even before considering which wrappers have a source-level
interpretation. [Design rationale](../notes/design.md)

### XII.1  Canonical shape

```
Middleware     = Handler → Handler
MiddlewareIdentity   : Middleware,  MiddlewareIdentity(h) = h
(m₁ ∘_L m₂)(h) = m₁(m₂(h))                                      (MW-LCOMP)

AffineMiddleware =
  {m ∈ Middleware |
     ∀event,next. callsNext(m,event,next) ≤ 1
     ∧ noEscape(next,m,event)}

HostOnlyMiddleware = Middleware \ AffineMiddleware
MultiCallMiddleware =
  {m ∈ HostOnlyMiddleware | ∃event,next. callsNext(m,event,next) > 1}
```

`(End(Handler), ∘_L, MiddlewareIdentity)` is the endomorphism monoid on `Handler`.
Per-event constructors `mk_E : (Handler → (τ_E → Unit)) → Middleware`
are named singletons in this monoid.

### XII.2  Affine shallow-handler correspondence

For each event the wrapper receives the next handler and chooses how often
to call it. Effects issued by the tail of `next` pass outside this wrapper.

```
wrap(next)(event) = body(event, next)                           (MW-WRAP)
```

In the affine fragment the source continuation `k` can be used at most once.
Resuming it runs the tail outside the shallow handler `h_m`.

```text
m ∈ AffineMiddleware
───────────────────────────────────────────────────────────────
lift_Ω(m)(do op; k) ≅ h_m(op, λv. k v)                         (MW-SHALLOW)

m ∈ AffineMiddleware
callsNext(m,event,next) = 1
───────────────────────────────────────────────────────────────
preserves(lift_Ω(m), SuspensionView[τ_c,τ_a;Δ])                (MW-FRONTIER)
```

A zero-call affine branch produces no successor suspension and remains subject
to the declared endpoint-control and terminality obligations.

The following is the limit of the correspondence with deep handlers.

```text
notDerivable(
  m ∈ AffineMiddleware
  → ∀x. handleShallow x with lift_Ω(m)
          ≅ deepFix(lift_Ω(m),x))                              (MW-NOT-DEEP)

```

`MW-NOT-DEEP` concerns a claim about *every* input. The two interpretations
can agree on a return-only input. A particular fragment may admit its own
correspondence proof. For `m ∈ HostOnlyMiddleware`, a source interpretation
requires an explicit source calculus and a proof relating it to the wrapper
(`MW-HOST-ONLY`).

A multi-call wrapper may remain valid host code. It must separately prove that
repeated `next` calls duplicate no `Θ` capability, `Σ` endpoint, affine
continuation, or runner-owned token.

### XII.3  Algebra laws

```
(ML-ID-L)    MiddlewareIdentity ∘_L m          ≡ m
(ML-ID-R)    m ∘_L MiddlewareIdentity          ≡ m
(ML-ASSOC)   (a ∘_L b) ∘_L c                ≡ a ∘_L (b ∘_L c)
(ML-CHAIN)   (a ∘_L b ∘_L c)(h)             ≡ a(b(c(h)))
(ML-RIGHT)   (outer ∘_L m)(h)                   ≡ outer(m(h))
(ML-DISJOINT) commuteMW(m_E,m_F)
              ⇒ m_E ∘_L m_F            ≡ m_F ∘_L m_E
```

`commuteMW(m_E,m_F)` witnesses disjoint event clauses, commuting return
behavior, commuting captured-state effects, equal observations in both orders,
and no shared linear capture. `E ≠ F` alone does not establish commutation.

When a `handlerFunc` field is nil, the event goes directly to `next`
(`ML-DELEGATE`). An affine wrapper preserves the one-step `SuspensionView`
unless it returns a terminal result (`ML-FRONTIER`).

### XII.4  Layer invariants

The runtime lends `HandleData` a byte view for the current call. A wrapper
may read the view during that call. Retaining it beyond the call or claiming
it as a registered buffer would violate `MW-BUF-VIEW`.

```text
lifetime(buf) ⊆ current handler call
middlewareOwns(buf) = false
buf ∉ R[BufReg]
```

Endpoint progress, `wouldBlock`, `errMore`, and terminal signals pass through
a wrapper unchanged. Reclassifying a result requires an explicit `iox`
adapter with a declared law for `Ctrl` and `Π` (`MW-IOX-PT`, `MW-NO-IOX`).

A wrapper passes `kont.Suspension` and `cove.SuspensionView` through as
suspensions (`MW-KONT-PT`). Reifying or materializing a suspension belongs
outside the wrapper (`MW-NO-KONT`), as does interpreting its ambient context
(`MW-NO-COVE`). The runtime retains responsibility for dispatch, submission,
and polling (`MW-NO-TAKT`).

### XII.5  Relation to iox / kont / cove / takt

An affine wrapper corresponds to a shallow handler for its event row
`Δ_mw` under [the conditions above](#xii2--affine-shallow-handler-correspondence).
A host-only wrapper still composes in the same order.

| Package | Role when the wrapper calls `next` |
|---|---|
| `kont` | Represents the continuation of the handler chain. |
| `cove` | Carries the ambient context with that continuation. |
| `takt` | Advances the resulting suspension. |
| `iox` | Classifies the progress and control observed at the endpoint. |

The law `pairwiseDisjoint(Δ,Θ,χ,Μ)` matters here. An operation and its
handler belong to `Δ`, a linear capability to `Θ`, and an environmental
requirement or observation to `χ`. The runner's finite memory `Μ` records
what it has observed. The following sequence shows where each package acts.

```
runtime ─event▶ Apply(h, m_outer, …, m_inner) ─wrap▶ wrap(next) ─▶
  cove.SuspensionView[⟦τ_c⟧_T, ⟦τ_a⟧_T] ─▶
  μ ; c ⊢_Μ stepObserve(c, ξ) ⇓ r ; μ'
  ─▶ takt.AdvanceSuspension ─▶ iox-classified endpoint control
```

`stepObserve` and `cove.SuspensionView` expose the semantic frontier.
`takt.CompletionMemory` and its implementations merely materialize the finite
completion-observation slab that lets the runner observe that frontier.
The relation is a run-realization action on that frontier, not a fourth
source-language effect discipline.

### XII.6  Conditional coKleisli reading

When `m ∈ AffineMiddleware` is also contextual and natural in the carried
environment, treat `Handler` as `W τ_a → τ_b` in `coKl(W)` for
`W τ_a = (Conn, Ctx, τ_a)`. Then `lift_Ω(m)` acts on coKleisli arrows without
propagating through `extend`: the affine tail `k : W τ_a → τ_b` runs under the
original `W`. A multi-call or context-sensitive wrapper has no such reading
without a separate naturality and duplication proof.

### XII.7  Why affine shallow is the default correspondence

- Deep re-entry is outside the one-frontier host default and requires a
  separate compilation and cost proof.
- Shallow handlers match `takt.AdvanceSuspension`'s one-observation-per-step
  discipline and `cove.SuspensionView.Resume`'s single-frontier semantics.
- Deep handling uses source `handle`; `deepFix` is its guarded Meta_K
  characterization, not the default runner shape.
- Affine wrappers preserve the one-frontier correspondence while remaining
  elements of the ordered endomorphism monoid.
- Contextual affine wrappers preserve the `cove.View` reading without
  per-layer lifting.
