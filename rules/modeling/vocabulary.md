# Koto Modeling Vocabulary

Start with the values the program handles. Then identify its effects,
protocols and obligations, ending with the policy that interprets endpoint
control. The [kernel](../../kernel.md) defines the judgment and the
[notation tables](../../notation.md) give each symbol's level and meaning.

## 1  Layers

| Layer | Question it answers |
|-------|---------------------|
| Value types `τ` | What values does the program handle? |
| Computation types `C` | Does the computation have type `Eff[τ]`, `Cont[R, τ]`, or `Expr[τ]`? |
| Session types `S` | Which sends, receives, or choices can this endpoint make? |
| Global types `G` | How do the roles communicate in the protocol as a whole? |
| Effect rows `Δ` | Which operations may the computation perform, and which does its handler cover? |
| Modal or coeffect context `χ` | What must the environment supply, and what can the computation observe there? |
| Constraints `K` | Which conditions must the handler, dispatcher, or backend satisfy? |
| Endpoint observations `Obs[P,E]` | Which payload and control result does the endpoint observe? |
| Resources `Θ` | Which linear capabilities `R[κ]` does the role own? What can it observe through a `Shadow[κ]`? |
| Runner memory `Μ` | What finite memory records a runner step? How is it sized, what is its default, and when is it released? |
| Temporal obligations `Φ` | What must be shown about retries, liveness, the history of a request, and exact-once release? |
| Endpoint-control policy `Π` | How does the policy combine or preserve `ok`, `wouldBlock`, `errMore`, and `fail(e)`? |

Resource kinds `κ` refine the `Θ` row:

```text
κ ::= Fd | Sock | Ring | EventFd | TimerFd | BufReg
    | IoVecReg | CQEBuf | Token[κ] | SQE[κ]
```

## 2  Modeling Order

1. Pick the value types first; they constrain everything else.
2. Pick the computation type next; it decides whether the work is effectful,
   continuation-style, or represented as a defunctionalized expression.
3. Pick the session shape if the work involves communication.
4. Pick the global type if the work is multi-party.
5. List the effect row entries the work performs.
6. List the modal/coeffect context `χ`: `View`, `Req`, `ReqExpr`,
   `SuspensionView`, or indexed Kripke witnesses such as `World` and
   `Relation`.
7. List the constraints the work imposes on handlers, dispatchers, or backends.
8. State the endpoint observation carrier `Obs[P,E] = P × Ctrl[E]`.
9. State the resource ownership: who allocates, who consumes, who frees.
10. If the work crosses a `takt` / backend boundary, state the runner memory `Μ`
   and its size/default/release law separately from `Δ`, `Θ`, and the modal
   layer; treat it as run-realization data, not as a source-language effect,
   capability, or requirement.
11. State temporal obligations `Φ`, especially retry, lineage, liveness, and
    exact-once release obligations.
12. State the endpoint-control merge policy `Π` that preserves or merges endpoint control.

## 3  Authoritative Symbols

Use these symbols verbatim in Koto framework artifacts. Do not invent
ASCII-only synonyms when the symbol is part of `../../kernel.md`.

| Symbol | Meaning |
|--------|---------|
| `→ × + ∀ μ`            | function, product, sum, polymorphism, recursion |
| `Eff[τ] Cont[R, τ] Expr[τ]` | computation type categories |
| `! ? ⊕ & end`          | session send, receive, select, offer, end |
| `Δ, op : τ ⇝ σ`        | effect row extension |
| `χ, View, Req, ReqExpr, SuspensionView` | ambient context, requirement, and guarded observation carriers |
| `Γ \| Θ ⊢ e @ r : T \| Δ ▷ Θ'` | type of `e` at role `r`, with the possible effects and the resources available before and after evaluation |
| `J_K = Γ \| Θ ⊢ e @ r : T \| Δ ▷ Θ' ; χ ; Σ ; Μ ; Φ ; Π` | full Koto judgment with companion planes |
| `R[κ]  Shadow[κ]`      | an owned linear resource and its observation-only shadow |
| `Μ, openRunner_Μ, materialize_Μ, closeRunner_Μ` | runner-boundary observation carrier and its canonical lifecycle |
| `Obs[P,E] = P × Ctrl[E]` | endpoint-facing payload/control surface |
| `Ctrl[E] = {ok, wouldBlock, errMore} ∪ {fail(e) \| e ∈ E}` | endpoint control results, including the failure payload `e`. A join on these results requires a witness for the chosen policy and payload type. |
| `Φ, Π`                 | temporal proof obligations and explicit endpoint-control merge policy |
| `dual(S)`              | session duality |
| `proj(G, r)`           | endpoint projection |

## 4  Common Modeling Pitfalls

- introducing an operation without defining its type or behavior,
- choosing `Eff[τ]` when the work is actually `Cont[R, τ]`,
- forgetting the effect row when handlers are involved,
- folding ambient environment context `χ` into handler constraints `K`,
- modeling endpoint observations as plain return values instead of as
  `Obs[P,E] = P × Ctrl[E]`,
- treating `Outcome[τ_e]` as a source plane instead of an endpoint observation
  projection inside `Obs[P,E]` and `Π`,
- inventing `cancelled` / `timeout` / `failed` as extra top-level constructors
  instead of representing those host signals inside `fail(e)`,
- folding `Π` into `Σ`, `Φ`, or handler reduction,
- treating liveness obligations `Φ` as delivered observations,
- omitting resource ownership rules,
- treating runner-boundary memory as if it were the same thing as `Δ`, `Θ`, or
  the `cove` modal layer,
- forgetting that `Μ` refines the `stepObserve` boundary and therefore belongs
  to runner realization rather than source typing,
- skipping constraints `K` when the model depends on a specific handler
  or backend family.

## 5  Cross-References

- canonical calculus — `../../kernel.md`
- exact notation — `../../notation.md`
- activation and persistence — `../workflow/reasoning.md`
- two-world reasoning — `../workflow/two-world.md`
- workflow — `../../intake.md`
