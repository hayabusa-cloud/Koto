# Koto Formal Guardrails

## Applying a result to Koto

Identify which kernel components a result describes and the law it supports.
For example, a result about handler linearity must account for the captured
continuation's usage. A result about message order must respect the session
frontier. A progress claim needs its temporal and scheduling assumptions.
The clauses below give the corresponding obligations for effects, context,
control, runtime scheduling and mechanized proofs. The [shallow-handler
rules](shallow-handlers.md) also apply when a handler intercepts one operation.

### IX.4  Research-Audit Guardrails

New semantic mechanisms enter only through the admission test and these
plane-specific obligations:

#### Handler-linearity (`RA-HLIN`)

A handler for a linear payload must preserve the split of `Θ`, the
continuation's at-most-once usage, and the difference between resuming under
a deep handler and resuming outside a shallow one.

#### Effect-handler routing (`RA-HAND`)

An operation declares its demand in `Δ`. A handler either handles that
operation or forwards it. A law, machine, or translation can supply temporal
evidence in `Φ`, observations in `Obs`, or evidence about runner memory in
`Μ`. Ownership in `Θ`, context in `χ`, policy in `Π`, endpoint control,
and terminality each require their own justification.

#### Message order (`RA-MSG`)

A session frontier `Σ` records causal order and the protocol state at each
role. To identify two asynchronous executions that reorder messages, give
the equivalence that permits the reordering. A single global total order
would impose an additional assumption.

#### Temporal progress (`RA-LIVE`)

State what must eventually happen and under which assumptions in `χ`.
A liveness argument needs a witness in `Φ` and `Obs`, such as a ranking,
timer, coinductive argument, fair simulation, fair test, or fair termination
proof. Observing `wouldBlock` leaves that obligation open.

#### Effect/coeffect separation (`RA-EC`)

An effect row `Δ` specifies what the program can do. A coeffect `χ`
specifies what it requires from its context. Recording a step in runner
memory `Μ` supplies neither kind of evidence.

#### Coeffect-context routing (`RA-COEFF`)

Express coeffects, modalities, grades, views, requirements, worlds, forcing,
pullbacks, and context-dependent premises for bind in `χ`, with the
necessary evidence in `Γ` and `Φ`. An interaction that uses effects,
resources, runner memory, observations, or a control policy must identify
its witness in `Δ`, `Θ`, `Μ`, `Obs`, or `Π`. Contextual evidence alone
cannot advance `Σ`, supply hidden control, or establish terminality.

#### Continuation-control routing (`RA-CONT`)

Describe continuations, delimiters, continuation-passing style,
defunctionalization, resumptions, and typed control in `Γ`, `Δ`, `Μ`, or
`Φ`. Record whether a continuation is one-shot, affine, linear, or
multi-shot. A named interaction may also need evidence in `Θ`, `χ`,
`Obs`, or `Π`. Capturing a continuation alone grants no ownership,
fairness, or memory and establishes no session transition, endpoint control,
or terminal result.

#### Runtime scheduling (`RA-RUN`)

Parallel scheduling, batching, load balancing, and determinism policies
refine the runner or its comodel. They may change the runner memory `Μ`
and temporal assumptions `Φ`. Source type `τ` and the admitted modalities
are fixed by the calculus.

#### Mechanized proof boundary (`RA-MECH`)

A proof artifact, ghost state, invariant, certificate, or verified compiler
can justify a relation or a compilation step. Using any of them as a source
value requires explicit reflection into an admitted Koto type.

#### Capability boundary (`RA-CAP`)

Capability calculi, Rust-style borrowing, and linear functional languages
help explain the separation between `Γ` and `Θ`. Weakening or contracting
an `R[κ]` handle, or moving it between roles, still requires an explicit
Koto rule.

#### Bounded-search boundary (`RA-BND`)

A claim about what a procedure can decide, synthesize, or check must name
the fragment, the class of models, the measure, and the bound. For example,
a bound on queue depth says how much a queue can hold. A result about
deadlock must also say which programs and schedules the procedure considers.

The same requirement applies to the following families of claims.

- **Proof search and typing.** Identify the search space for inhabitation,
  unification, reachability, cost-bound synthesis, algorithmic typing, and
  type, effect, or session inference. State the scope of focalization,
  defocalization, focusing-phase normalization, completeness (including
  completeness for focused contexts), interpolation, rewriting induction,
  separation or BI proof search, and characterizations of bisimilarity.
- **Equations and reduction.** Give the bounds for confluence, joinability
  of critical pairs, and termination of proof reduction. They also apply
  when checking equations of parameterized algebraic theories, fork/wait
  laws, or completeness for labelled partial orders.
- **Monitors and histories.** Scope claims about monitorability, synthesis
  and checking of runtime monitors, compilation and checking of dataflow
  monitors, and extraction and checking of flat finite-state monitors. The
  same applies to solving or checking prophecy variables, consistency of
  history variables, future-dependent linearization, and logical atomicity.
- **Protocol lifetimes.** Specify the bounds for credit windows, buffer
  demand, and flow control. For cancellation, deadlines, and shutdown,
  cover the claimed timeout branches, quiescence and finalization,
  end-of-stream and close delimiters, half-close compatibility, shutdown
  branches, and terminal handshakes. For a renewable subscription, identify
  its generations, rearm points, renewal conditions, epoch fences, and the
  observations the procedure can rule out as stale.
- **Delivery and progress.** For batches, cover drain order, coalescing,
  per-route permutations, stability, and any claim that several observations
  are atomic. For short transfers, cover the delivered prefix, remaining
  bytes, retry suffix, and whether count and control are observed atomically.
  For a zero count with `errMore`, distinguish a control yield or empty
  observation from byte progress. Specify whether payload is optional and
  how the policy bounds repeated empty yields.
- **Buffers and readiness.** For incremental buffer use, cover buffer-local
  continuation, buffer ID history, partial consumption, the distinct request
  and buffer frontiers, and release. For a zero-copy notification, distinguish
  the completion from the notification that permits release. For a socket
  nonempty hint, identify the readiness observation and the evidence that
  would establish terminality.

Undecidability and complexity results constrain proof automation. Richer
fragments need their own completeness arguments. Source effects, scheduling,
and endpoint controls keep their existing definitions.

#### Level/coherence boundary (`RA-LEVEL`)

Represent levels and coherence assumptions explicitly in `Γ`, `χ`, or
`Φ`. State what the evidence justifies in the proposed derivation.

- **Universes and levels.** Specify the universe hierarchy, well-founded
  level order, algebra of level expressions, and stratification of judgments.
  Make internally indexed universes, bounded first-class level constraints,
  displacement and its algebra, and constraint- or level-indexed products
  explicit. Evidence can justify solving order, successor, supremum, and
  equality constraints, normalizing first-class levels, erasing level
  primitives, and checking stratified judgments and level bounds.
- **Lifting, size, and cumulativity.** Identify the witnesses for lifting
  type codes, cumulative inductive universes, and substitution or variance
  of universe instances. State smallness and local-smallness indices,
  large-structure boundaries, any resizing axiom, impredicativity, and the
  separation between inner and outer levels. For size- or ordinal-indexed
  productivity, account for termination, size erasure, higher-rank size
  polymorphism, and size-preserving coinduction.
- **Stages, modes, and dependency.** Give the modes, stages and layers, usage
  grades, erasure annotations, displayed or dependent structure, and clock
  variables used. Specify conversions between object and meta levels, the
  conservativity of quotation and splicing, and any equality-reflection
  assumption. For polarized values and computations, record shifts and the
  order of focusing and inversion phases. Give the reindexing, substitution,
  displacement, extraction, and normalization evidence the argument uses.
- **Equality and geometry.** Specify strict and fibrant equality, fibrancy,
  cofibrancy, or sharpness for exo-types, function extensionality for
  cofibrant exo-types, cofibrancy or sharpness of exo-naturals, and any
  closure result for exo-inductive types. Give witnesses for directed paths,
  variance and orientation, cubical intervals, composition and filling, horn
  fillers, higher coherence, cartesian or linear decoding, modality
  injectivity, and functoriality as applicable.
- **Resources and costs.** An allocation-region or resource-indexed cost
  universe can support a region invariant or a synthesized cost bound.
  Identify any restriction on floating levels and the decoding used in the
  argument. Actual allocations, runtime memory, ownership, and movement of
  an endpoint between roles need their own evidence.

Moving a term or type between levels requires an explicit rule. This includes resizing,
global smallness, large-to-small coercions, object-to-meta promotion, universe
lifting, cumulative subtyping, and promoting an inductive constructor.
The same applies to coercions in either direction between strict and fibrant
types and to promoting an exo-type or a cofibrant type to a fibrant type.
A local witness for extensionality does not grant global function
extensionality, including the cofibrant-exo case. Equality reflection,
global uniqueness of identity proofs (UIP), definitional equality between
levels, and new endpoint controls likewise require separate justification.

#### Model/canonicity boundary (`RA-MODEL`)

A semantic model supplies evidence about the existing kernel. Identify the
specific adequacy, simulation, normalization, canonicity, or translation
obligation it discharges, together with the assumptions used in the proof.

- **Presentations of a theory.** This applies to initiality, syntactic
  categories, categories with families (CwFs), generalized algebraic theories
  (GATs), GAT two-sortification and strict coreflection, quotient
  inductive-inductive encodings, and set truncation or coherence for groupoid
  CwFs. Record the relevant equational or logical framework, strictification,
  internal language, presheaf model, and conservativity result.
- **Reduction, equality, and interpretation.** Identify the proof of
  confluence, subject reduction, termination of proof reduction, or
  super-consistency. State the quotient and any countable-choice assumption
  for partiality, the delay monad, or weak bisimilarity. For
  universe-category or simplicial or cartesian cubical-set interpretations,
  state the role of Artin gluing, sconing, logical relations, computability,
  or parametricity. Focalization, defocalization, focused-context
  completeness, and proof transfer each require their own evidence.
- **Transport and mechanization.** Name the interpretation of observational
  or strict non-fibrant equality, setoids and quotients, univalent-parametric
  transport, structure identity, indiscernibility, local univalence,
  structure relatedness, and transport along equivalences. State any
  univalence or pointed-univalence assumption and any model of cofibrant or
  sharp exo-types. For pCuIC/PCUIC soundness, a verified typechecker,
  certified erasure or extraction, or a mechanized proof of canonicity or
  normalization, identify the artifact and the result it establishes.
- **State, effects, and concurrency.** Identify the transition system or
  monadic interpretation. Relevant models include computation graphs for
  dataflow monitors, extraction of flat finite-state monitors, effectful
  Mealy machines, causal streams, effect and coeffect demand, demand
  protocols, and transport flow control. Scoped effects can use parameterized
  algebraic theories, dynamic threads can use fork/wait axioms, and labelled
  partial orders or pomsets can support soundness, adequacy, or full
  abstraction. Explain which history or prophecy refinement map, linked-time
  auxiliary state, future-dependent linearization, or logical atomicity the
  argument uses.
- **Execution and I/O.** Examples include structured-concurrency scopes,
  timed-session timeout branches, runner or comodel finalization,
  `dynamic-wind`, `io_uring` cancellation and linked timeouts, stream EOF,
  close delimiters, full-duplex half-close and shutdown, and session
  close/wait handshakes. A multishot or one-shot rearm needs evidence about
  subscription generations, epochs, and stale references. This applies to
  `epoll` one-shot rearm as well. For a batch of `io_uring` completions or
  a `recvmmsg` or `sendmmsg` call, state the partial order or admissible
  trace permutations.

Adding a kernel plane, source term, endpoint constructor, coercion, equality
reflection, or definitional equality requires a named Koto rule. Giving a
model of an existing construct establishes only the stated correspondence.

#### Flow-policy boundary (`RA-FLOW`)

Information-flow labels, declassification sites, endorsements, attestation,
and trust transitions are explicit policy evidence over Δ, χ, Obs[P,E], and Φ.
A release point may weaken a relational indistinguishability obligation only
when the site, authority, and residual relation are named. It never creates
implicit coercion, endpoint movement, runner-owned policy, or extra Ctrl
constructors.

#### Credit boundary (`RA-CREDIT`)

A proof can count physical steps, spend a later credit, account for elapsed
or amortized time with receipts and debits, or rank the work left to
establish liveness or fairness. Record those quantities in the proof worlds,
the cost model, or `Φ`.

A transport credit has a different use. A receiver's demand or advertised
window can determine whether the sender may deliver again. Record that
observation in `χ`, `Μ`, `Φ`, or `Obs`. Both kinds of credit leave ownership
and endpoint outcomes intact. Claiming progress needs an endpoint observation,
and an `errMore` already delivered keeps its meaning.

#### Future-evidence boundary (`RA-FUT`)

A proof may relate a live request to a later observation using a history
variable, a prophecy, linked-time auxiliary state, a future-dependent
linearization witness, or logical atomicity. Record the evidence in `χ`,
`Φ`, and `Obs`. An `errMore` already delivered stays in the history.
Owning the route requires separate authority. A prophecy lives in the proof,
and the runner and the endpoint retain their existing memory and control types.

#### Cancellation/deadline boundary (`RA-CANCEL`)

Identify the observation that stops future deliveries or permits releasing a
resource once. It may be a terminal event, cancellation, a deadline or timeout,
quiescence, or finalization. Use `χ`, `Μ`, `Φ`, and `Obs` to record how
a cancellation scope, linked timeout, timeout branch, or scope finalizer
supplies that evidence. Until the named observation occurs, the live
obligation remains. A later cancellation leaves an earlier `errMore` intact,
and route ownership still needs its own witness.

#### EOF/shutdown boundary (`RA-CLOSE`)

State which direction ended and what the endpoint observed. An EOF, a close
delimiter, a shutdown, or a completed close/wait handshake can restrict
later deliveries in the indicated direction. `SHUT_RD` closes the read
direction and `SHUT_WR` the write direction. `SHUT_RDWR` applies to both
in one call. Record the relevant operation, context, session transition, runner
evidence, temporal obligation, and observation in `Δ, χ, Σ, Μ, Φ, Obs`.
Ending a live obligation requires a terminal observation. It leaves earlier
`errMore` results intact and confers no ownership of a route.

#### Rearm/generation boundary (`RA-REARM`)

A terminal completion without `MORE`, or a one-shot event, may justify
explicitly rearming a subscription. Rearming starts a fresh generation.
Record the generation, renewal step, epoch boundary and any stale
observations in `Δ, χ, Σ, Μ, Φ, Obs`. Use `user_data`, route tokens and
generation witnesses to match a completion to its generation. An old
`errMore` gives no authority over the new generation. A finalized claim
stays retired and stale observations stay with the old generation.
Endpoint controls keep their existing meanings.

#### Batch/drain boundary (`RA-BATCH`)

For a batch of completions, a vector send or receive, or a drain that
coalesces events, state which orders of observation are allowed. Record
per-route order, permitted permutations, stability, and any claim that the
group is atomic in `Δ, χ, Μ, Φ, Obs`. A claim that an endpoint has finished
needs control evidence for each member it covers. A member that
reported `errMore` still has a live obligation on its route. Grouping the
observations grants no ownership over the group of routes.

#### Short-count boundary (`RA-SHORT`)

Read the byte count and control as one observation. For example,
`(3, errMore)` records three bytes of progress and a live operation.
Account for those three bytes and keep the remaining suffix available for
the declared continuation or retry. The count establishes how far the
operation got. Completion and ownership of the suffix each require their
own evidence. Record the prefix, the remaining work, and the retry policy
in `Δ, χ, Φ, Obs, Π`.

#### Zero-count control-yield boundary (`RA-ZMORE`)

An endpoint can report `(0, errMore)`. The caller observed a live
operation and received zero bytes. No payload, completion, EOF, blocked
result, or implicit wait follows from that observation. Use `Δ, χ, Φ, Obs, Π` to describe the yield and its optional payload.
To admit repeated yields without byte progress, give the policy or fairness
bound.

#### Buffer-local continuation boundary (`RA-BUFMORE`)

A completion can carry information about both the request and the selected
buffer. A request-level `errMore` says that the request remains live.
Buffer-local `BUF_MORE` says the selected provided buffer remains reserved
for incremental consumption. Track partial consumption, release obligations,
and the buffer ID at the time of the observation in `Δ, χ, Μ, Φ, Obs`.
Permission to reuse the buffer requires evidence that `BUF_MORE` is clear or
that the runtime released it. Request liveness alone grants no buffer
ownership. Buffer status alone establishes neither request liveness nor
endpoint completion.

#### Zero-copy notification and socket hint boundary (`RA-ZCNOTIF`)

A zero-copy send completion with `MORE` can be followed by a
notification. The notification supplies evidence that the buffer may be
reused. Endpoint success and route liveness each require their own
evidence. A socket `SOCK_NONEMPTY` hint reports that data may remain
after the observed request. Deciding whether to wait, retry, or report a
control result requires the corresponding operation and policy. Record
these distinct observations and release obligations in `Δ, χ, Μ, Φ, Obs`.

#### Operation-indexed MORE boundary (`RA-OPMORE`)

To retain a route after a completion, check both the submitted operation
and the runtime route. Each must authorize multishot delivery or succession to the next
generation. An `errMore` reports a live operation. It may justify an
explicit successor submission, but the existing route still needs its own
ownership evidence in `Δ, χ, Μ, Φ, Obs`.

For a kernel completion, inspect the result as well as the flag.
`IORING_CQE_F_MORE` with a nonnegative result maps to `errMore`. With a
negative result the endpoint reports `fail(errno)`, including for `-EAGAIN`.
The flag still supplies temporal evidence about the route. [Completion
rules](../realization/coeffects.md#i16--cqe-to-control-bridge)

#### Endpoint-control namespace (`RA-OUTCOME`)

In Koto an endpoint reports `ok`, `wouldBlock`, `errMore`, or `fail(e)`.
At a Go `error` boundary, `Outcome[HostError]` carries the error on the
failure branch. The classifier `iox.Outcome` projects that result through
`π_cf : Ctrl[HostError] → Ctrl_cf` and erases the payload.

| Go classifier | Projected control |
|---|---|
| `OutcomeOK` | `ok` |
| `OutcomeWouldBlock` | `wouldBlock` |
| `OutcomeMore` | `errMore` |
| `OutcomeFailure` | `fail_cf` |

An external outcome logic, including one with probabilistic or demonic
branching, may refine `P`, `Π`, or the interpretation of `Obs[P,E]`.
For a Hoare or incorrectness logic, hyperproperty, trace refinement, or
full-abstraction claim, name the abstract domain, observation arena, strategy
or equivalence relation, and operator for combining branches. That operator
can serve as `Π` only when the endpoint policy declares it as its merge.

The same distinction applies when projecting a runtime history. The
projection can describe the following observations and witnesses.

- Histories, prophecies, future-dependent linearization, and logical
  atomicity. Runtime monitors, including dataflow and flat finite-state
  monitors, may report a yielded observation or an outstanding live
  obligation.
- Demand credits, transport credit windows, backpressure, bounded buffers,
  and causal streams. Cancellation, expiry, timeout branches, quiescence,
  and scope finalization can constrain later delivery, as can EOF, close
  delimiters, half-closes, shutdown, and terminal handshakes.
- Subscription generations, rearming, renewal, epoch fences, and stale
  observations. For batches, the projection may describe a drain order,
  coalescing, per-route permutations, stability, or atomicity across
  observations.
- Short counts, delivered prefixes, residual bytes, retry suffixes, and
  atomic count/control observations. Zero-count `errMore`, empty frontiers,
  optional payloads, yields without byte progress, and bounds on repeated
  empty yields each describe what the caller observed.
- Incremental buffer use, buffer ID history, partial consumption, separate
  request and buffer frontiers, and release obligations. Zero-copy
  notifications and their release obligations, the distinction between a
  completion and its notification, socket nonempty or readiness hints, and
  operation-specific `MORE` and route authority have their own evidence.

These projections cannot introduce endpoint controls, establish terminality
on their own, or grant implicit ownership of a route. A delivered
`errMore` retains its distinction from `wouldBlock` and `ok`.

#### Admitting a new feature (`RA-EXT`)

A proposed feature must refine at least one existing component of `J_K` or
its endpoint observations. The conditions above apply to the following cases.

- For a typing or proof-search extension, identify the fragment, bounds,
  and evidence for checking, elaboration and inference. Preserve the kernel
  partition and the distinctions among `View`, `Req` and `SuspensionView`.
- For changes to levels, universes, modes, equality or rewriting, state the
  formation, conversion, coherence and conservativity premises of `RA-LEVEL`.
  State the interpretation and evidence required by `RA-MODEL` for claims about
  models, univalence, canonicity, game strategies, resource-indexed costs and
  cubical filling. Make any assumptions about proof steps, later credits,
  time receipts, choice and productivity explicit.
- For flow policies, traces, refinement or full abstraction, identify what
  each endpoint can observe and which observations the argument equates.
  Scoped operations, fork/wait laws, parameterized algebraic theories and
  labelled partial orders must identify their own evidence.
- For runtime changes, identify what an event actually establishes about
  credit, backpressure, cancellation, deadlines, finalization, EOF or
  shutdown. Apply the corresponding rule above for history or prophecy
  evidence, generations and rearming, batching, partial or zero-byte
  progress, incremental buffers, notifications and readiness hints. Preserve
  the distinction between `wouldBlock` and `errMore`.

### IX.5  Shallow Handler Discipline

See the [shallow-handler rules](shallow-handlers.md) for continuation usage,
suspension elimination and correspondence with middleware.
