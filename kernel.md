# Koto Formal System

<a id="rule"></a>

Koto's central judgment describes a term at one role. It records the term's type,
the operations it may perform, the resources it consumes or returns, and the
session steps it may take. Context, runner memory, temporal obligations,
endpoint observations, and control policy each have a distinct place in the
judgment or its interpretation.

A target implementation must preserve the behavior specified by that judgment.
Any coercion, ownership transfer, scheduling decision, use of runner memory, or
claim that an operation has finished must have an explicit justification.
Soundness and consistency are obligations for the calculus as a whole.
Completeness is required only for the finite fragment `F_fin`, and extensions
must be conservative over the core. The [metatheoretic contract](#4--metatheoretic-contract)
states these obligations. [Checked results and their scope](correspondence.md)

## 0  Principal Kernel

The kernel is designed to express these distinctions with as few primitives
as possible. Its judgment for term `e` at role `r` is

```text
J_K =
  Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
    ; χ ; Σ ; Μ ; Φ ; Π
```

An endpoint observes two things about a step. The first component records
progress in `P`. The second says how the operation stands. A failure
carries a value from `E`.

```text
Obs[P,E] = P × Ctrl[E]
Ctrl[E] = {ok, wouldBlock, errMore} ∪ {fail(e) | e ∈ E}
```

For example, a sender can write one ballot byte and then wait for its
receipt. In that poll it reports `(1, wouldBlock)`. A later poll can
receive the receipt and report `(0, ok)`. Here `P` counts the ballot
bytes moved in each poll. [Ballot and receipt](examples/lobby/README.md#waiting-for-a-receipt)

How does the runner justify the control result it reports?

```text
R_out = runnerTemporalEvidence(readOnly(Θ), Μ, Φ, Π)
q_out : R_out → Ctrl[E]

D_run : μ ; c ⊢_Μ stepObserve(c, ξ) ⇓ f ; μ'
D_route : routedFrontier(f, readOnly(Θ), Φ, Π)
routeEvidence(D_run,D_route) : R_out
```

`D_run` records how the runner reached frontier `f`. A second derivation,
`D_route`, explains how that frontier meets the temporal and policy
requirements. Together they form `routeEvidence(D_run,D_route) : R_out`.
The endpoint sees the control result that `q_out` assigns to this evidence.

Evidence about readiness, a still-live request, completion, failure,
cancellation, timeout, close, or finalization must come from `readOnly(Θ)`,
`Μ`, `Φ`, and `Π`. The runner may inspect `Θ` only to justify a retry,
trace a completion to its request, or establish finalization. Ownership
stays with the source. Constructing this evidence adds neither source
syntax nor a control outcome.

The core calculus `K_core` combines the typed functions and polymorphic values
of System F with the distinction between values and computations from
call-by-push-value. Computations can perform and handle algebraic operations.
Linear types track resources, local session types track each role's protocol,
and coeffects describe what a term needs or observes in its context. A runner
realizes a step only at `stepObserve`. Endpoints report nonblocking outcomes
explicitly.

| Part of the judgment | What it records |
|---|---|
| `Γ` | Values the term may reuse |
| `Δ` | Operations the term may perform and which ones its handlers cover |
| `Θ` | Resources the role owns and must account for |
| `χ` | Contextual requirements, observations, and their modal or Kripke witnesses |
| `Σ₀⇒Σ₁` | The role's session state before and after the term |
| `Μ` | Evidence about the memory used by this runner step |
| `Φ` | Temporal obligations, including fairness and liveness |
| `Obs` | The payload and control visible to an endpoint |
| `Π` | The policy for combining endpoint control observations |

`Planes_K` is the set of these components. The tuple `Λ_K` specifies their
order in the metatheory.

```text
Planes_K = {Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π}
Λ_K(Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π) = ⟨Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π⟩
```

The predicate `canonicalLevel` requires the components to appear in the
declared order, be explicit, and retain their distinct meanings.

```text
canonicalLevel(Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π) iff
  Λ_K(Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π) = ⟨Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π⟩
  ∧ explicit(Γ,Δ,Θ,χ,Σ,Μ,Φ,Obs,Π)
  ∧ noCollapse(Δ,Θ,χ,Μ,Σ,Φ,Obs,Π)
```

In the schematic judgment, `Σ` stands for the checked session transformer.
Within a rule, a single frontier denotes the current state or its identity
transformer. A rule that changes the state must show both frontiers.

These distinctions matter even for a single read. Its signature belongs in
`Δ`, its owned handle in `Θ`, and any requirement on the caller's environment
in `χ`. The runner records the read in `Μ`. A fairness assumption in `Φ` can
help justify a later step. The current observation still reports the outcome
the endpoint received. The role's protocol in `Σ` determines its available
session actions. Its policy in `Π` determines how to combine their control
observations.

```text
ok ≠ wouldBlock
ok ≠ errMore
wouldBlock ≠ errMore
```

An endpoint outcome alone cannot reconstruct the runner evidence that
produced it. Going back from an outcome to its evidence requires a named
route witness. Possessing that evidence gives the runner no ownership of a
source resource. [Impossibility laws](metatheory/properties.md#6--parametricity-and-impossibility)

---

## 1  Source and Realization

The source judgment records what the term may do and which resources it leaves.

```text
Γ | Θ ⊢ e @ r : T | Δ ▷ Θ'
```

The runner judgment records the frontier reached in one observation and
the memory that remains afterward.

```text
μ ; c ⊢_Μ stepObserve(c, reify e) ⇓ frontier ; μ'
```

The Hoare triple `{P}_r e {Q}_Π` expresses a verification obligation for
role `r`. Read the precondition and postcondition using the kernel
judgment `J_K`, the endpoint observation `Obs[P,E]`, and the policy `Π`
for combining control results. [HOARE](#observing-an-execution)

---

## 2  Kernel Laws

### Source terms and their environment

- **CUT.** When eliminating a cut, bind, or handler, give the rule and name the
  effects that remain. Reassociating context-dependent effects or preemptive
  computations also requires the relevant bind or scheduler-interleaving condition.
- **LINEAR.** Consume, return, or release each token in `Θ` exactly once.
- **EFFECT.** The row `Δ` lists operations and tells which ones a handler covers.
  Ownership belongs to `Θ` and runner memory to `Μ`.
- **MODAL.** Give explicit witnesses in `χ` for `View`, `Req`, `ReqExpr`,
  `SuspensionView`, `World`, `StepIndex`, `Relation`, `Forcing`,
  `Transition`, and `Later`.
- **LOCAL-ENV.** Read `Δ` for the operations a term requests and `χ` for what
  it requires or observes in its environment. At the source boundary,
  `stepObserve` observes one step and `coalg_susp` exposes the resulting
  suspension. The runner judgment `μ ; c ⊢_Μ` describes one execution
  of that observation.
- **INDEXED.** Step indices, relations, `Later`, physical-step modalities,
  later credits, and time receipts refine only `χ` and `Φ`. Spending or
  weakening proof credit requires a named rule. A change to ownership,
  session state, or runner memory, or a claim of endpoint progress, requires
  an execution step. The credit itself belongs to the proof.
- **SESSION.** The frontier `Σ` describes the protocol from one role's
  perspective. A conversion between roles requires an explicit rule.

### Observing an execution

- **HOARE.** Read `{P} e {Q}` using the kernel judgment and `Obs[P,E]`. On
  `wouldBlock`, ownership and the session frontier stay in place and `Q`
  remains to be shown. On `errMore`, only a stated postcondition for this
  step or live frontier can be discharged. Terminal success requires distinct
  evidence. Trace specifications and predicate transformers refine these proof
  obligations. The endpoint rules govern outcomes, route memory, and terminality.
- **RUNNER.** The memory `Μ` records one concrete observation. For a multishot
  request or subscription, record how each live completion relates to its
  request. Claims of source permission, ownership, progress, or terminality
  need the corresponding evidence beyond the runner's memory.
- **OUTCOME.** Each observation has type `Obs[P,E] = P × Ctrl[E]`. A handler
  rule that merges outcomes must state its policy `Π` explicitly. Sessions
  and temporal assumptions carry their own meanings. Runner and temporal
  evidence reach endpoint control only through `q_out : R_out → Ctrl[E]`.
- **FAIR.** Record temporal and liveness obligations in `Φ`. Fairness leaves
  a reported `wouldBlock` or `errMore` intact. A later report of progress
  or completion requires a new observation.

**NO-COLLAPSE** expresses the distinctions the preceding laws rely on.

```text
pairwiseDisjoint(Δ,Θ,χ,Μ) ∧ policyIndependent(Π,Σ,Φ)
∧ ok ≠ wouldBlock ∧ ok ≠ errMore ∧ wouldBlock ≠ errMore
```

### Using evidence from another system

- **VERIFY.** For a verification result, record the artifact, specification,
  property class, model or semantics, method, toolchain, assumptions, and
  fragment or bound. This applies to model checking, program logics, theorem
  proving, compiler correctness, and verified systems. A named refinement or
  correspondence theorem must justify any broader claim, including global
  correctness. Account for coercions, ownership, runner memory, scheduler
  fairness, and terminality. Source syntax and control constructors require
  their own rules.
- **TRACE.** Name the observation domain when using traces, refinements,
  tests, monitors, automata, open maps, event structures, interaction trees,
  games, quantitative results, or full abstraction. This evidence refines
  `Obs[P,E]` and `Φ`. It uses the existing controls and must expose any
  assumptions about scheduling, ownership, runner memory, or terminality.
- **FLOW.** Place security labels, trust changes, release policies, and
  declassification sites in `Δ`, `χ`, or `Φ`. Make any change of role,
  coercion, ownership, runner memory, or terminality explicit, and use the
  existing endpoint outcomes.
- **BOUNDED.** For a result about proof search, inference, synthesis,
  confluence, monitorability, model checking, completeness, or decidability,
  state the finite fragment, model class, measure, property, and bound to
  which it applies.
- **LEVEL.** Universe levels, modes, grades, erasure, display, clocks,
  polarity, focusing, size, allocation regions, costs, categories with families,
  cubical structure, and modalities require explicit witnesses in `Γ`, `χ`,
  or `Φ`. Coercions, ownership, runner memory, terminality, runtime allocation
  state, equality reflection, resizing, and endpoint outcomes each need
  justification independent of a level shift.
- **MODEL.** Initiality, syntactic categories, semantic models, institutions,
  open maps, big-step, pretty-big-step and coinductive semantics, interaction
  trees, logical relations, games, mechanized artifacts, and proofs of
  canonicity or normalization supply evidence over the existing planes.
  Extending the syntax or planes, introducing a coercion, ownership, runner
  memory, or terminality, or claiming equality reflection or definitional
  equality requires an explicit Koto rule.
- **ELAB.** Elaborate surface syntax, rows, capabilities, explicit coercions,
  structural records, polarity annotations, bidirectional modes, algorithmic
  derivations, inference evidence, and reconstruction witnesses into the
  kernel. Any claimed definitional equality needs its own justification.

---

## 3  Admission Test

The conservativity theorem uses `admissible_K(X)` for a proposed rule,
theorem, proof method, runtime frontier, or result from another theory.
It holds exactly when the following requirements are met.

Identify the part of the judgment that `X` concerns
(`∅ ≠ planeRoute(X) ⊆ Planes_K`). The extension must be conservative over
`K_core`. It must preserve well-formedness (`WF_K`), endpoint locality,
linear ownership, and handler coverage. Show how it accounts for every
coercion, ownership change, scheduling decision, use of runner memory,
and claim of completion.

Effects, ownership, context, and runner memory must remain distinct
(`pairwiseDisjoint(Δ,Θ,χ,Μ)`). The control policy must remain independent
of session state and temporal obligations (`policyIndependent(Π,Σ,Φ)`).
Endpoints still observe `Obs[P,E] = P × Ctrl[E]`. The runner reports control
through `q_out : R_out → Ctrl[E]`. In particular, `ok`, `wouldBlock`,
and `errMore` must remain pairwise distinct.

The extension must preserve each of the following properties under its
stated premises. Their statements are in the [metatheory](metatheory/properties.md).

| What must continue to hold | Properties |
|---|---|
| A step preserves the full judgment and source typing. A contextual value retains its focus's usage. | `P-PRES-CARRIER`, `P-PRES-SRC`, `P-COEFFECT-FOCUS` |
| Framing, binding, joining branches or handler clauses, and appending saved stacks account for their resources. | `P-FRAME`, `P-CUT-BIND`, `P-BRANCH-JOIN`, `P-HANDLER-JOIN`, `P-STACK-APPEND` |
| Suspending an operation, elaborating a session action, or staging a policy preserves its resource and session obligations. | `P-PRES-RESOURCE-SUSP`, `P-PRES-SESSION-ELAB`, `P-PRES-SESSION-SUSP`, `P-PRES-POLICY-STAGE`, `P-PRES-POLICY-SESSION`, `P-PRES-POLICY-FRONTIER` |
| Leaving a handler or discarding a suspension accounts for the remaining work, including any terminal abort. | `P-HANDLER-EXIT-ID`, `P-DISCARD-ID`, `P-DISCARD-ID-INV`, `P-DISCARD-ABORT` |
| Typed outcome joins reduce on closed inputs. Progress holds for a closed instance with its input resources supplied. | `P-JOIN-TOTAL`, `P-PROG` |
| Runner steps preserve the judgment. Endpoint observations, their control projections, and any equivalence between schedules retain their stated evidence. | `P-PRES-RUN`, `P-OBS`, `P-RUN-CTRL`, `P-RUN-SCHED-QUOT` |
| Verification evidence meets its admission conditions, successful checking yields a declarative derivation, and the logical relation satisfies its fundamental and adequacy properties. | `P-VERIFY-ADM`, `P-ALG-SOUND`, `P-FUND`, `P-ADEQ` |
| The extension preserves conservativity and consistency. | `P-CONS-EXT`, `P-CONSIST` |
| Terms, sessions, runner steps, runner control, and endpoint observations compose under their respective hypotheses. | `P-COMP-TERM`, `P-COMP-SESS`, `P-COMP-RUN`, `P-COMP-RUN-CTRL`, `P-COMP-OUT` |
| The restrictions on extracting suspended values, duplicating ownership, and coercing between roles still hold. Runner memory alone supplies no source type, effect, resource, or contextual requirement. | `P-NO-CLAIR`, `P-NO-CLONE`, `P-NO-COERCE`, `P-NO-MEM-SRC` |
| Control alone cannot reconstruct a payload or its runner history. Projecting away a payload can lose information, and runner evidence grants no ownership. | `P-NO-CTRL-EXPAND`, `P-NO-OBS-COLLAPSE`, `P-NO-CTRL-LINEAGE`, `P-NO-ROUT-OWN` |
| Moving from a blocked result to a live result or success, or from a live result to success, requires the corresponding successor evidence. | `P-NO-WB-OK`, `P-NO-WB-MORE`, `P-NO-MORE-OK` |

A formal verification claim must identify the artifact, its specification,
the class of properties checked, the model or semantics, the method and
toolchain, the assumptions, and the fragment or bound. A completeness claim
must identify the fragment, class of models, measure, and bound. A claim of
both kinds must supply both sets of evidence.

Classifying runtime frontiers can help establish these conditions. Any use
of that classification still needs to account for ownership, scheduling,
runner memory, and terminality and to use the declared syntax and `Ctrl`
constructors.

---

## 4  Metatheoretic Contract

`sound_K(J_K)` holds exactly when the judgment is well formed (`WF_K(J_K)`),
its components remain distinct (`noCollapse(Δ,Θ,χ,Μ,Σ,Φ,Obs,Π)`), and all
the following obligations have proofs.

- A step preserves the whole judgment, both in the source and when the runner
  realizes it (`P-PRES-CARRIER`, `P-PRES-SRC`, `P-PRES-RUN`).
- Each realized observation belongs to `Obs[P,E]`, and its control agrees
  with the runner evidence (`P-OBS`, `P-RUN-CTRL`). Treating two schedules
  as equivalent requires the safety and policy premises of `P-RUN-SCHED-QUOT`.
- A well-typed term supplied with its typed inputs satisfies the progress
  alternatives in `P-PROG`.
- Each successful check elaborates to a declarative derivation
  (`P-ALG-SOUND`). The logical relation satisfies its fundamental theorem
  (`P-FUND`) and adequacy (`P-ADEQ`).

Soundness ranges over all well-formed derivations. An admitted checking or
elaboration procedure must account explicitly for coercions, ownership, handler
coverage, runner memory, and terminality. It uses the declared endpoint controls.

Algorithmic completeness asks whether every finite declarative output is an
admissible instance of the synthesized principal judgment scheme. Execution
properties use a typed closing assignment for the term's input resources.
For normalization, apply the finite bounds to the expression after closing.

The finite fragment is

```text
F_fin = { e | ∃D_e,J_e,N,Θ,Θ',r,T,Δ,χ,Σ₀,Σ₁,Μ,Φ,Π.
  D_e : J_e
  ∧ N∈ℕ
  ∧ J_e = ∅ | Θ ⊢ e @ r : T | Δ ▷ Θ'
              ; χ ; (Σ₀⇒Σ₁) ; Μ ; Φ ; Π
  ∧ WF_K(J_e)
  ∧ firstOrder(D_e)
  ∧ finitelyBranching(e)
  ∧ guardedOnlyThrough_fin(D_e,N)
  ∧ recursionBound(e,N) }
```

`complete_K(F_fin)` holds exactly when there are proofs of normalization (`P-NORM-FIN`),
equational and projection completeness (`P-EQ-COMP-FIN`, `P-PROJ-COMP-FIN`),
algorithmic completeness (`P-ALG-COMP-FIN`), and full abstraction
(`P-FA-FIN`), each under its own hypotheses.
[Finite-fragment statements](metatheory/properties.md#3--completeness-boundary)

`conservative_K(admissibleExtensions)` holds exactly when
`admissibleExtensions = {X | admissible_K(X)}` and `P-CONS-EXT` has a
proof. The theorem states that every core-language proposition derivable
with an admissible extension was already derivable in the core.
`consistent_K(J_K)` holds exactly when `WF_K(J_K)` and a proof of
`P-CONSIST` are both available.
[Conservativity and consistency](metatheory/properties.md#4--conservativity-and-consistency)

Higher-order handlers, recursive services, changing sets of roles, unbounded
proof search, and fair infinite runs each need an argument appropriate to the
claim, such as adequacy, simulation, a testing preorder, liveness, or
refinement. The completeness obligations above apply only within their bounds.

---

<a id="5--finished-rule-surface"></a>

## 5  Specification closure

The certificate below uses `koto_rules_complete_K` to collect the requirements
for the kernel and its [companion chapters](#6--companion-load-order).
It holds when each chapter meets its requirements and the rules satisfy the
conditions in this section. Every active definition and reference must resolve
within the specification. Auxiliary forms must elaborate before typing. Each
rule must use the declared planes and account for any coercion, ownership
transfer, scheduling decision, use of runner memory, or claim of completion.

Ordinary continuation frames carry resource and session transformers.
A saved stack composes resource transitions and derives its session
transformer by applying its frames to the open computation. A handler
delimiter preserves the resource row and interprets its body's operations.
Installing a policy delimiter preserves both rows. A suspension records its resource transformer,
the session action, and the session transformer of the whole suspension. The
rules require `P-HANDLER-EXIT-ID`. For every disposition and every choice of
`Σ, Θ, Φ, Π, Θ′`, a session abort is admissible exactly when the corresponding
`SessionAbortWitness` exists. The [property definitions](metatheory/properties.md)
give the precise transformer equations.

```text
closure_certificate_K(𝓗,Ω) iff
  koto_rules_complete_K
  ∧ 𝓗 : HostManifest_K
  ∧ WFHostManifest(𝓗)
  ∧ ∀⟨D,e⟩∈compilerDomain(Ω,𝓗).
      ∃g:Target_K.
        checkedEmission_Ω(⟦e⟧_C^D,𝓗,g)
        ∧ g∈recognizedGo(Ω,𝓗)
        ∧ ⟦g⟧⁻¹ ≅ e
```

For a well-formed host manifest, the certificate requires a checked emission
for each source derivation in the compiler domain. The Go recognizer must
accept the result, and its inverse must be equivalent to the source term.
`closure_certificate_K` is a Boolean predicate at the proof level. Claims
about a particular compiler artifact or a mechanized proof require separate
evidence.

---

## 6  Companion Load Order

The kernel fixes the judgment and its laws. Each chapter below develops a
part of that definition. Use the table to find the rules for a particular
question or read the chapters in order for the full specification.

| Order | File | Scope |
|-------|------|-------|
| 1 | [notation.md](notation.md) | Mathematical notation ledger and entrypoint for [notation/target.md](notation/target.md) |
| 1a | [notation/meta.md](notation/meta.md) | Handler, session, proof, observation, runner-helper, and equivalence meta-notation companion |
| 1b | [notation/target.md](notation/target.md) | How to read target mappings and which abbreviations the rules exclude |
| 2 | [syntax.md](syntax.md) | Core value/computation/session/effect/term grammar |
| 2a | [syntax/effects.md](syntax/effects.md) | Which resources each operation consumes, returns, or delegates |
| 3 | [realization/coeffects.md](realization/coeffects.md) | Coeffects, command satisfaction, CQE bridge, runner-boundary memory |
| 4 | [typing.md](typing.md) | Core declarative typing rules and ordered §II entrypoint |
| 5 | [typing/coeffects.md](typing/coeffects.md) | §II.9 coeffect, comonad, command, and contextual runner typing rules |
| 6 | [reduction.md](reduction.md) | Reduction rules |
| 7 | [realization/runner.md](realization/runner.md) | Reify/reflect and trampoline/runner realization |
| 8 | [realization/compilation.md](realization/compilation.md) | Koto-to-target compilation |
| 9 | [metatheory/sessions-outcomes.md](metatheory/sessions-outcomes.md) | Session duality/projection and endpoint-control algebra |
| 10 | [metatheory/logical-relations.md](metatheory/logical-relations.md) | Identities, logical relation, CIU, soundness, adequacy |
| 11 | [metatheory/guardrails.md](metatheory/guardrails.md) | Which assumptions a proof must state, including proofs about shallow handlers |
| 11a | [metatheory/shallow-handlers.md](metatheory/shallow-handlers.md) | When a shallow handler may resume or discard a suspension, and how middleware realizes it |
| 12 | [realization/abstraction.md](realization/abstraction.md) | Reasoning protocol and target-to-Koto abstraction entrypoint for [realization/proactor.md](realization/proactor.md) |
| 12a | [realization/proactor.md](realization/proactor.md) | Proactor inverse, submit disposition, and completion-memory abstraction |
| 13 | [realization/middleware.md](realization/middleware.md) | Ordered middleware algebra and guarded affine shallow-handler correspondence |
| 14 | [metatheory/properties.md](metatheory/properties.md) | Cross-companion soundness, scoped completeness, conservativity, consistency, composability, adequacy, and extension admissibility |
| 15 | [reasoning.md](rules/workflow/reasoning.md) | When to use Koto and what evidence a derivation needs |
| 16 | [operational-support.md](rules/workflow/operational-support.md) | How to use an external result or check a Koto model against its implementation |

---

<a id="7--operational-support-closure"></a>

## 7  Applying the kernel

The [operational guidance](rules/workflow/operational-support.md) explains how
to apply an external result, describe a target in Koto, and check that the
target satisfies its model. The kernel defines the semantics used in each case.

---

## 8  Reading Discipline

Read a rule in a companion chapter together with the kernel judgment it
refines. Notes explain design choices. References supply evidence for them.

An interpretation that adds a source plane or a `Ctrl` constructor needs a
proof that it passes the [admission test](#3--admission-test). The same
requirement applies if a reading assumes an implicit coercion or scheduler,
gives the runner ownership of a source fact, or claims completeness beyond
the stated fragment.
