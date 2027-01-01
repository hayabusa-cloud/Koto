# Koto Coeffects and Runtime Observation

## From a requirement to an observation

A requirement is a total predicate on the ambient context. The rules define how to quote an atom, combine requirements, test satisfaction and observe a contextual value. Its ambient data is unrestricted and its focus keeps the same usage.

At the runner boundary, `stepObserve` uses memory `Μ` to produce a frontier. The map `q_out : R_out → Ctrl[E]` determines what control the endpoint may observe from the resulting evidence. `CQE-NEG-MORE` and `CQE-TERM-OK` state the proof obligations for the corresponding completion cases. This evidence must respect the separation of effects, ownership, requirements and runner memory, with explicit grounds for scheduling and terminality.

### I.15  Coeffect Syntax, Commands, and Satisfaction

```
χ ::= reqTrue[τ_c]                                          (Q-TRUE)
    | reqFalse[τ_c]                                         (Q-FALSE)
    | reqAtom[τ_c](p)                                       (Q-ATOM)
    | reqAll(χ₁,…,χₙ)                                     (Q-ALL)
    | reqAny(χ₁,…,χₙ)                                     (Q-ANY)
    | reqNot χ                                            (Q-NOT)
    | exprPullback(f, χ)                                  (Q-PULLBACK)

Req[τ_c]         = {r:τ_c→Bool | total(r)}
Cmd[τ_c,τ_a,τ_b] ≡ View[τ_c,τ_a] → τ_b                  (coKleisli)
```

Here `τ_c` is the ambient context and `τ_a` is the focused value.

| Form | What it represents |
|---|---|
| `ReqExpr[τ_c]` | A requirement written with the Boolean operations and pullback in the grammar above. |
| `Rule[τ_c]`, `RuleExpr[τ_c]`, `Report` | A rule names a requirement in functional or expression form. Checking it produces a report of success or the first failure. |
| `View[τ_c,τ_a]`, `IndexedView[τ_c,τ_a]` | A comonadic observation of the focus in its context. The indexed form also carries a `StepIndex`, the finite depth of a guarded proof. |
| `Checked[τ_c,τ_a]`, `CheckedExpr[τ_c,τ_a]` | Access to the focus depends on a requirement on the context. The second form stores that requirement as an expression. |
| `Guarded[τ_c,τ_a]`, `GuardedExpr[τ_c,τ_a]` | Access depends on a named rule. The second form uses its expression representation. |
| `World[τ_c]`, `Preorder[τ_c]`, `Transition[τ_c]` | The context can serve as a Kripke world. The preorder tests extensions with a reflexive, transitive relation `τ_c × τ_c → Bool`. A transition proposes a pair of worlds to check against it. |
| `Forcing[τ_c]`, `ForcingExpr[τ_c]` | Pair a requirement (`Req` or `ReqExpr`) with a preorder as evidence for monotone forcing. |
| `Relation[τ_c,τ_a]` | A predicate `τ_c × StepIndex × τ_a → Bool` that respects world extension and the step-index laws. |
| `SuspensionView[τ_c,τ_a;Δ]`, `IndexedSuspensionView[τ_c,τ_a;Δ]` | A completed contextual state or a pending suspension. A pending suspension keeps its continuation's latent effect row `Δ`, its current action's session step `actionSessCap(s)`, and the full transition `suspSessCap(s)`. The indexed form adds a `StepIndex`. |
| `Frontier[τ_c,τ_a;Δ]` | Either `done(value,completed-state)` or `suspend(pending-state)`. |

```text
reflectReq : ReqExpr[τ_c] → Req[τ_c]
quoteReq   : Req[τ_c] → ReqExpr[τ_c]
resumeTo   : (leq:Preorder[τ_c]) × (s:IndexedSuspensionView[τ_c,τ_a;Δ])
             × Resumed[suspendedResult(s)] × τ_c
             → IndexedFrontier[τ_c,τ_a;Δ]
checkTransition : Preorder[τ_c] × Transition[τ_c] → Bool
checkInvariantTransition : Preorder[τ_c] × Req[τ_c] × Transition[τ_c] → Bool
checkCompletedRelation : IndexedSuspensionView[τ_c,τ_a;Δ] × τ_a × Relation[τ_c,τ_a] → Bool
reportPass : Report → Bool
reportPass(reportOK n) = true
reportPass(reportErr(ℓ,n)) = false

intoView : Checked[τ_c,τ_a]
           × τ_c → Checked[τ_c,τ_a] + View[τ_c,τ_a]
intoView : CheckedExpr[τ_c,τ_a]
           × τ_c → CheckedExpr[τ_c,τ_a] + View[τ_c,τ_a]
intoView : Guarded[τ_c,τ_a]
           × τ_c → Report × (Guarded[τ_c,τ_a] + View[τ_c,τ_a])
intoView : GuardedExpr[τ_c,τ_a]
           × τ_c → Report × (GuardedExpr[τ_c,τ_a] + View[τ_c,τ_a])

c ⊨ reflectReq χ    iff    needExpr(c, χ) = true
c ⊨ pullback(f, r)  iff    f(c) ⊨ r
```

`suspendedResult(s)` is defined only for a pending suspension. `checkCompletedRelation` returns `false` for a pending suspension. For a completed one it checks the relation at the saved final context and index.

`require(ℓ, r)` names a requirement as a `Rule[τ_c]`, and `requireExpr(ℓ, χ)` names its expression as a `RuleExpr[τ_c]`. `checkRule(c, rule)` returns a `Report`. To guard a value with a requirement, use `guardReq(r, v)` to construct `Checked[τ_c,τ_a]`. For a named rule, `guardRule(rule, v)` constructs `Guarded[τ_c,τ_a]`.

Context and focus obey separate structural laws:

```text
form_{Ξ,Γ}(View[τ_c,τ_a] | IndexedView[τ_c,τ_a]
       | Checked[τ_c,τ_a] | CheckedExpr[τ_c,τ_a]
       | Guarded[τ_c,τ_a] | GuardedExpr[τ_c,τ_a])
  ⇒ ambientForm_{Ξ,Γ}(τ_c) ⇒ un(τ_c)
form_{Ξ,Γ}(Req[τ_c] | ReqExpr[τ_c] | World[τ_c] | Preorder[τ_c]
       | Transition[τ_c] | Forcing[τ_c] | ForcingExpr[τ_c]
       | Rule[τ_c] | RuleExpr[τ_c])
  ⇒ ambientForm_{Ξ,Γ}(τ_c) ⇒ un(τ_c)
form_{Ξ,Γ}(Relation[τ_c,τ_a])
  ⇒ ambientForm_{Ξ,Γ}(τ_c) ⇒ un(τ_c)
form_{Ξ,Γ}(F_row[τ_c,τ_a;Δ])
  ⇒ ambientForm_{Ξ,Γ}(τ_c) ⇒ un(τ_c)

use(View[τ_c,τ_a]) = use(IndexedView[τ_c,τ_a]) = use(τ_a)
use(Checked[τ_c,τ_a]) = use(CheckedExpr[τ_c,τ_a]) = use(τ_a)
use(Guarded[τ_c,τ_a]) = use(GuardedExpr[τ_c,τ_a]) = use(τ_a)

use(Req[τ_c]) = use(ReqExpr[τ_c]) = use(World[τ_c]) = U
use(Preorder[τ_c]) = use(Transition[τ_c]) = U
use(Forcing[τ_c]) = use(ForcingExpr[τ_c]) = U
use(Relation[τ_c,τ_a]) = use(Rule[τ_c]) = use(RuleExpr[τ_c]) = U

intoView(x,c) = inr observe(c,v)  ⇒ use(observe(c,v))=use(τ_a)
intoView(x,c) = inl x             ⇒ use(x)=use(τ_a)
```

The last two lines are branch obligations. Exactly one branch survives; no `intoView` result replaces an owned focus with `Unit`. Contextual duplication therefore duplicates only unrestricted `τ_c`, while focused affine or linear authority remains subject to `Θ`.

`cove` carries observations, requirements, checked and guarded values, rules and reports. Its `expr` package represents requirement trees. A tree projects to a predicate when building a rule or guard. `step.View` pairs context with a suspension. `world.Frontier` binds one preorder and a point to the indexed trace. See the [Go translation and its admission conditions](compilation.md#vi11--contextual-compilation). `takt` owns dispatch and backend execution. `iox` classifies progress and errors.

`quoteReq` is lossy quotation into the explicit requirement fragment. A native `ReqExpr` retains its Boolean/pullback structure, but after `reflectReq` crosses to closure form, quotation can recover only an extensionally equal atom.

```text
nil_host ∉ Req[τ_c]
NilReqAsTrue_Ω(nil_host) = reflectReq(reqTrue[τ_c])

forcingHolds(force(leq,r),c) = need(c,r)
forcingHolds(forceExpr(leq,q),c) = needExpr(c,q)
forcingMonotoneAt(force(leq,r),c,c')
  iff preorderHolds(leq,c,c') ⇒ (need(c,r) ⇒ need(c',r))
forcingMonotoneAt(forceExpr(leq,q),c,c')
  iff preorderHolds(leq,c,c') ⇒ (needExpr(c,q) ⇒ needExpr(c',q))

holds(relate(leq,p),c,n,v) = p(c,n,v)
holds(later rel,c,0,v) = true
holds(later rel,c,n+1,v) = holds(rel,c,n,v)
```

A nil predicate and an unset tree are invalid. A host profile may explicitly select `NilReqAsTrue_Ω` at an optional input and apply `cove.OrDefault(r, cove.True[C]())` before quotation. `preorderHolds`, `forcingHolds`, `forcingMonotoneAt` and `holds` are `Meta_K` observations. Ordinary source application of a `Preorder`, `Forcing`, `ForcingExpr` or `Relation` carrier remains ill-typed.

`World`, `StepIndex`, `Preorder`, `Transition`, `Forcing`, `ForcingExpr`, `Relation`, `IndexedView`, and `IndexedSuspensionView` are first-class χ/LR witnesses for step-indexed Kripke reasoning. They refine `Req`, `ReqExpr`, `View`, and `SuspensionView`; they do not create a new source plane and do not move runner realization into χ or turn realization memory `Μ` into source-owned state.

This section is the explicit modal/coeffect plane. It is distinct from both effect tracking in `Δ` and owned capability threading in `Θ`. Absolute or relative modal notation is surface syntax only when it elaborates into these carriers or proves a preservation theorem for `Δ`, `Θ`, `χ`, and `stepObserve`; it is not a core resource grammar extension.

Modality admission law:

```text
Admitted source modalities = { View, Req, ReqExpr, SuspensionView }
Admitted Kripke witnesses = { World, StepIndex, Preorder, Transition, Forcing,
                              ForcingExpr, Relation, IndexedView,
                              IndexedSuspensionView }
Located role information   = judgmental index `@ r`, not a free type former
Runner memory              = realization witness `Μ`, not a modality
```

Any proposed additional source modality must conservatively elaborate into this set or come with a separate preservation theorem against `Δ`, `Θ`, `χ`, and `stepObserve`. In the active Koto core, `View` observes context, `Req` / `ReqExpr` states host admissibility, and `SuspensionView` is the only guarded frontier-observation modality.

The Koto formal account therefore factors into three source-language tracking planes plus one realization-only runner stratum:

- `Δ` answers which operations may occur and therefore which handlers must cover the computation.
- `Θ → Θ'` answers which linear authorities are owned before and after the step.
- modal/coeffect carriers inside `τ` answer which ambient context is required or observed.
- `Μ` answers which finite runner-local medium materializes one concrete observation of that already-typed step.

Local computation and environment context interact only through the explicit observation frontier:

```text
local(e) = Δ
env(e)   = χ
bridge(e,c) admissible
  iff coalg_susp(stepObserve(c, reify e)) exposes (op, observe(c,p), k)
realize(e,c,μ) = μ ; c ⊢_Μ stepObserve(c, reify e) ⇓ frontier ; μ'
```

Thus an operation in `Δ` may ask what the computation does, while `χ` says which ambient context makes that observation meaningful. The two sides are dual but not mutually derivable: no handler coverage proof creates ambient context, no environment requirement performs an operation, and no runner memory witness changes either source plane. (LOCAL-ENV)

Only the first three belong to source typing. Concrete runner media stay outside that surface. In particular, `takt.CompletionMemory` and its concrete built-ins are not rows, not user-owned capabilities, and not ambient requirements; they are operational witnesses that materialize finite observation space for a run.

Canonical separation law:

```text
Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
```

is canonical only when CBPV polarity and Koto indices remain separated: `τ` classifies values and modal observations; `Eff`/`Cont`/`Expr` classify computations; `Δ` classifies operation visibility; `Θ ▷ Θ'` classifies pre/post owned authority; `χ` classifies ambient requirements; `Σ` classifies session frontier; `Μ` classifies runner realization; `Φ` classifies fairness; `@ r` classifies role locality. Translations among handlers, monadic reflection, and delimited control are explicit elaborations, not definitional equalities, unless they preserve all of these indices. (CANON-SEP)

Context-dependent control law:

```text
ctrlctx(op)  implies  proof(op) mentions ambient continuation κ
```

If a control effect or reifier may inspect, capture, or redirect the current continuation, plain bind/homomorphism congruence is not an admissible proof rule for that operation. Its handler, reflection, or reification rule must carry the ambient continuation/homomorphism explicitly. This changes proof obligations only; it does not add a source modality, effect-row class, ownership token, role type former, or runner-memory witness. (CTRL-CTX)

Relator adequacy law:

```text
relatorAdeq(T,Σ,R,e₁,e₂)
  ⇒ e₁ ≈ctx e₂
     ∧ preserves(T,Σ,R)
     ∧ notDerivable(e₁ = e₂)
```

Relator, logical-relation, proof-transfer, structure-relatedness, structure-identity/indiscernibility/local-univalence, or algebra-homomorphism adequacy may discharge a handler/reflection/control proof obligation only as semantic evidence that the operation signature, algebraic laws, equality/transport witness, and Koto indices are preserved. It is proof evidence only; it does not add a source modality, effect-row class, ownership token, role type former, hidden coercion, hidden object/meta promotion, definitional equality, or runner-memory witness. (REL-ADEQ)

Bounded decision law:

```text
decide_F(J, r, k)  proves  admissible_F(J @ r, k), not global completeness
```

Cut elimination, proof-search automata, focalization/defocalization procedures, focusing-phase normalization, inhabitation/unification solvers, reachability procedures, algorithmic typing procedures, type/effect/session inference procedures, `k`-multiparty compatibility, and semantic-subtyping procedures are admissibility evidence only inside the declared finite fragment `F`, role locality `r`, and operational bound `k`. Any reachability, decidability, inhabitation, unification, focalization, focused-context completeness, cost-bound synthesis, algorithmic typing, type/effect/session inference, completeness, interpolation, confluence, critical-pair/joinability, proof-reduction termination, rewriting-induction, or bisimilarity-characterization claim must also name its model class and proof or search measure. Such claims do not create implicit coercions, endpoint cloning, cross-role typing, complete inference for richer fragments, or any new source modality. (BDEC)

Level/coherence law:

```text
level_F(m, i, c)  proves  coherent_F(m, i, c), not implicit lift(i)
```

Universe levels, well-founded level-order witnesses, level-expression algebra, stratified judgment levels, universe-level judgments, internally indexed universe levels, displacement levels, displacement-algebra witnesses, bounded first-class level constraints, level-indexed products, smallness/resizing boundaries, impredicativity witnesses, local-smallness witnesses, inner/outer level separation, object/meta conversion boundaries, strict/fibrant equality boundaries, exo-type fibrancy/cofibrancy/sharpness boundaries, cumulative inductive universes, universe-instance variance, modal modes, stage/layer levels, usage grades, erasure annotations, displayed/dependency levels, clock levels, positive/negative value-computation polarity, focus/inversion phase structure, size/ordinal productivity structure, directed path variance/orientation structure, allocation-region universe witnesses, resource-indexed cost universes, cubical interval/composition/filling witnesses, cartesian/linear decoding operations, modality-injectivity witnesses, and higher-coherence fillers are admissible only when the mode/stage/layer/context/grade/erasure/clock/index/ variance/orientation/allocation-region/cost/decoding, level-order witness, successor/supremum/equality-constraint solver, universe-level judgment witness, internal-level-universe witness, constraint-indexed product, level-indexed product witness, type-code lift, cumulativity witness, inductive-cumulativity witness, universe-instance substitution witness, universe-variance witness, smallness witness, local-smallness index, large-structure boundary, resizing-axiom declaration, impredicativity witness, inner/outer boundary witness, object/meta conversion witness, strict/fibrant boundary witness, cofibrant-exo function-extensionality witness, exo-nat cofibrancy/sharpness witness, exo-inductive closure witness, staged quotation/splicing conservativity witness, equality-reflection boundary declaration, size-indexed termination witness, size-erasure witness, first-class-level-normalization witness, level-primitive-erasure witness, higher-rank size-polymorphism witness, size-preserving coinduction witness, level-bound check, stratified judgment rule, displacement operation, displacement-algebra witness, polarity-shift witness, phase-order witness, allocation-region invariant, floating-level restriction, reindexing/substitution/cost-bound synthesis/ decoding/extraction operation, and coherence theorem are named. Such evidence refines Γ, χ, or Φ; it does not create implicit coercions, endpoint movement, ownership tokens, runner-memory witnesses, runtime allocation state, implicit resizing, global smallness, large-to-small coercions, implicit object/meta promotion, implicit universe lifting, hidden cumulative subtyping, inductive constructor promotion, strict-to-fibrant coercions, fibrant-to-strict coercions, hidden equality reflection, global UIP, global function extensionality, global cofibrant-exo function extensionality, hidden exo-to-fibrant promotion, hidden cofibrant-to-fibrant promotion, endpoint `Ctrl` constructors, or definitional equality between levels. (LEVEL)

Model/canonicity law:

```text
model_F(M, T)  proves  sound_F(T, M), not T = M
```

Initiality witnesses, syntactic categories, CwF/GAT presentations, GAT two-sortification/strict-coreflection witnesses, QIIT encodings, groupoid-CwF set-truncation/coherence witnesses, equational/logical frameworks, partiality/delay-monad quotient witnesses, weak-bisimilarity quotient witnesses, countable-choice boundary witnesses, strictified syntax, internal languages, presheaf models, universe-category interpretations, simplicial/cartesian cubical-set interpretations, Artin gluing, sconing, logical relations, operational-game/strategy/full-abstraction witnesses, parametricity structures, focalization/defocalization witnesses, focused-context completeness witnesses, proof-transfer frameworks, observational-equality witnesses, strict/non-fibrant equality witnesses, setoid/quotient presentation witnesses, univalent-parametric transport witnesses, structure-identity/indiscernibility/local-univalence witnesses, structure-relatedness/equivalence-transport witnesses, computability structures, univalence/pointed-univalence witnesses, cofibrant/sharp exo-type model witnesses, pCuIC/PCUIC soundness witnesses, verified typechecker witnesses, certified erasure/extraction witnesses, mechanized artifacts, and canonicity/normalization proofs are semantic proof evidence over the declared kernel partition. Such evidence may discharge adequacy, simulation, normalization, canonicity, or translation obligations; it does not add source syntax, source modalities, ownership tokens, runner-memory witnesses, endpoint `Ctrl` constructors, hidden coercions, hidden equality reflection, or definitional equality without a named Koto rule. (MODEL)

Elaboration seal law:

```text
elab_F(s) ⇒ e  proves  admissible_F(s ⇒ e), not s = e
```

Surface effect syntax, open-union membership, row/label evidence, explicit subtyping/coercion evidence, positive/negative polarity annotations, focus/inversion phase witnesses, focalization evidence, focused-context witnesses, positive-dependency restrictions, bidirectional checking/synthesis modes, algorithmic typing derivations, type/effect/session-inference evidence, refinement-reconstruction witnesses, and operational instruction representations are admitted only by explicit elaboration preserving `τ`, `Δ`, `Θ ▷ Θ'`, `χ`, `Σ`, `Μ`, `Φ`, and `@ r`. Elaboration is proof evidence; it does not add a source modality, effect-row class, ownership token, role type former, runner-memory witness, implicit coercion, or definitional equality. (ELAB)

Flat and structural coeffects are both interpretations of the `χ` plane:

```text
χ_flat        = whole-context requirement over τ_c
χ_structural  = per-variable / per-role requirement over Γ
```

Their semantics may use indexed or structural indexed comonadic evidence. Structural coeffect splitting/merging is a comonoid-style proof/elaboration discipline over context shape, not a new source modality, effect row, ownership token, or runner-memory witness.

### I.16  CQE-to-Control Bridge

```
projectCQE : Shadow[Ring] → CQEView

cqeCtrl(obs) =
  | ok              if result(projectCQE(obs)) ≥ 0
                     ∧ ¬(IORING_CQE_F_MORE ∈ flags(projectCQE(obs)))
  | errMore         if result(projectCQE(obs)) ≥ 0
                     ∧ IORING_CQE_F_MORE ∈ flags(projectCQE(obs))        (CQE-MORE)
  | wouldBlock      if result(projectCQE(obs)) = -EAGAIN
                     ∧ ¬(IORING_CQE_F_MORE ∈ flags(projectCQE(obs))) (CQE-AGAIN)
  | fail(errno)     if result(projectCQE(obs)) < 0
                     ∧ (result(projectCQE(obs)) ≠ -EAGAIN
                        ∨ IORING_CQE_F_MORE ∈ flags(projectCQE(obs)))    (CQE-FAIL)

cqeValue(obs) =
  | result(projectCQE(obs)) if result(projectCQE(obs)) ≥ 0
  | 0               otherwise

errno(obs)    = -result(projectCQE(obs)) if result(projectCQE(obs)) < 0

result(projectCQE(obs)) < 0
∧ IORING_CQE_F_MORE ∈ flags(projectCQE(obs))
⟹ cqeCtrl(obs)=fail(errno(obs))
  ∧ temporalRoute(moreEvidence(obs),Φ)                    (CQE-NEG-MORE)

terminalCQE(r,token,obs,ρ,Π,Φ) iff
  matchedPending(token,obs)
  ∧ IORING_CQE_F_MORE ∉ flags(projectCQE(obs))
  ∧ q_out(ρ)=cqeCtrl(obs)
  ∧ terminalCtrl(r,cqeCtrl(obs),ρ,Π,Φ)

matchedPending(token,obs)
q_out(ρ)=cqeCtrl(obs)=ok
completedFrontierEvidence(ρ,Π,Φ)
───────────────────────────────────────────────  (CQE-TERM-OK)
terminalCQE(r,token,obs,ρ,Π,Φ)
```

Negative `MORE` retains its flag only as explicit `Φ` route evidence; it does not become `errMore`, progress, or terminality. `terminalCQE` is disjoint from `MORE` and cannot be formed directly from `Shadow[Ring]`: it requires matching runner evidence and the role-local terminal predicate. The bridge remains observational and transfers no ring or token ownership; persistence and retirement follow the enclosing `Θ → Θ'` law.

### I.17  Runner-Boundary Observation Memory  Μ  (Meta)

Source typing stops at `Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'`. When a typed computation is realized by a concrete runner, we attach a separate meta-level observation judgment (given operationally in §V.5):

```text
μ ; c ⊢_Μ stepObserve(c, ξ) ⇓ r ; μ'
```

Here `μ` ranges over runner-memory states, `c` over ambient runner context, and `r` over realized step frontiers. `Μ` is therefore a property of run realization, not a new source-language type former.

```
Memory ∉ τ                                                (M-NOT-TYPE)
Memory ∉ Δ                                                (M-NOT-ROW)
Memory ∉ Θ                                                (M-NOT-CAP)
Memory ∉ χ                                                (M-NOT-MODAL)

openRunner_Μ(μ,n)=(slab_m,μ') ∧ n>0 ⟹ m≥n           (M-OPEN)
openRunner_Μ(μ,0)=(slab_m,μ') ⟹ m>0                 (M-DEFAULT-POS)
liveSlab(μ,slab_m)
─────────────────────────────────────────────────────────────── (M-MATERIALIZE)
materialize_Μ(μ,slab_m,observe(c,p))=(obs,μ')
closeRunner_Μ(μ,slab_m)=μ'                               (M-CLOSE)
```

`Μ` records where the runner stores observations and when it returns that storage. The runner acquires a slab with `openRunner_Μ`, reuses it through `materialize_Μ` and returns it at most once with `closeRunner_Μ`. The choice of storage leaves the computation (`kont`), result classification (`iox`) and context (`cove`) unchanged.

In Go, `takt.NewLoop` asks its `takt.CompletionMemory` provider for one buffer. With `takt.WithMaxCompletions(n)`, the loop calls `CompletionBuf(takt.WithSize(n))`. The provider may return more than `n` slots. The loop passes only `slab[:n:n]` to `Backend.Poll`, so the extra storage cannot increase the requested batch size. With no explicit limit, `CompletionBuf()` supplies the default buffer and its length sets the limit.

`Loop.Drain` calls `Release` once with the original slice, including any extra slots. The I/O owner remains responsible for [outstanding requests and loans](lifetime.md).

---
