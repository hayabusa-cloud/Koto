# Target Mapping

Start with the [compiler guide](../../compiler.md) to generate an endpoint. The conventions below describe how to justify a mapping to repository Markdown, Go, C#, C++, TypeScript or WebAssembly. They also cover representations beyond the current compiler’s output.

The Koto model defines the contract. Each target artifact must preserve its semantics, control flow, resource ownership and performance obligations.

## 1  Mapping Invariants

These hold for every target artifact:

1. **Semantic preservation.** Reduction in Koto must agree with the observable behavior of the target artifact.
2. **Observation/control preservation.** Every Koto `Obs[P,E]` payload/control pair and every `Ctrl[E]` case must round-trip through a target representation that is total, unambiguous, and governed by an explicit `Π`.
3. **Resource preservation.** Ownership rules from the Koto model must appear in the target as scope, RAII, defer, `using`, or equivalent.
4. **Effect-row preservation.** Operations in `Δ` must remain visible as explicit operation/handler frontiers: handled operations use declared dispatch, and residual operations remain declared boundaries.
5. **Runner-boundary preservation.** When the Koto model depends on `Μ`, the target must expose the observation medium, its frontier-materialization role, and its exact-once release law explicitly instead of hiding it inside effect, capability, or context abstractions.
6. **Coeffect preservation.** Requirements in `χ` remain explicit context witnesses; a target may not turn them into hidden operation demand or runner state.
7. **Session preservation.** Role-local transitions in `Σ` map through an explicit protocol-state correspondence; endpoint control never advances a peer or a local state implicitly.
8. **Temporal preservation.** Obligations in `Φ` remain named assumptions or proof obligations; a target scheduler does not discharge fairness by fiat.
9. **Cost preservation.** A target mapping must not hide unbounded cost (allocation, syscall, unbounded queueing) behind a smaller surface.

## 2  Per-Target Conventions

### 2.0  Standalone Repository Canon

Use this target when the request is about maintaining the Koto repository canon itself rather than producing executable code.

| Koto | Repository artifact |
|------|--------------------|
| durable law or constraint | `rules/` updates |
| reusable workflow | `skills/` updates |
| durable rationale | `notes/` |
| standalone-required external provenance | `refs/` |
| reusable demonstration | `examples/` |

### 2.1  Go

| Koto | Go |
|------|----|
| `Eff[τ]`              | `kont.Eff[⟦τ⟧_T]` |
| `Cont[R, τ]`          | `kont.Cont[⟦R⟧_T, ⟦τ⟧_T]` |
| `Expr[τ]`             | `kont.Expr[⟦τ⟧_T]` |
| `! ? ⊕ &`             | ordered `sess.Send` / `sess.Recv` / `sess.SelectL` / `sess.SelectR` / `sess.Offer` effect composition over `*sess.Endpoint`; the local session remains an explicit caller/Koto contract |
| `Outcome[τ_e]`        | closed `KOutcome[⟦τ_e⟧_T]` tag; `Outcome[HostError]` alone admits the explicit `error` bridge via `nil` / `iox.ErrWouldBlock` / `iox.ErrMore` / other error |
| `Frontier[τ_c,τ_a;Δ]` | Decode `(⟦τ_a⟧_T, step.View[⟦τ_c⟧_T,⟦τ_a⟧_T])` as done or suspended. Keep the view in both arms and the result on completion. |
| `IndexedFrontier[τ_c,τ_a;Δ]` | Decode `(⟦τ_a⟧_T, world.Frontier[⟦τ_c⟧_T,⟦τ_a⟧_T])` the same way. Bind the trace order at [observation](../../realization/compilation.md#vi11--contextual-compilation). |
| `Obs[P,E]`, `Π`       | payload plus explicit `iox` control classification and merge policy |
| `R[Fd] R[BufReg] R[Token[Ring]]` | `iofd`, buffer, and token surfaces with explicit ownership scope |
| `Shadow[Ring]`        | `uring.CQEView` or equivalent observation type |
| `Μ`                   | [`takt.CompletionMemory`](../../realization/coeffects.md#i17--runner-boundary-observation-memory--μ--meta) supplies one buffer per `takt.Loop`. Poll within the configured limit and release the original slice at drain. |
| `K` constraints       | interface satisfaction at handler/backend type |

These rows define the canonical Go profile. Function/tuple, callback, or portable-struct encodings are separate named profiles and must prove a correspondence to these `kont` carriers; they are not interchangeable defaults.

### 2.2  C\#

| Koto | C# |
|------|----|
| `Eff[τ]`              | closed operation union plus explicit handler dispatch; `ValueTask<⟦τ⟧_T>` may carry execution only after correspondence is proved |
| `Cont[R, τ]`          | answer-typed continuation or coroutine with explicit resumption semantics |
| `Expr[τ]`             | closed tagged expression/frame state machine with an explicit apply loop |
| `! ? ⊕ &`             | typed channel/session classes |
| `Outcome[τ_e]`        | `readonly struct` discriminated union |
| `Obs[P,E]`, `Π`       | payload plus explicit control tag and merge policy |
| Resource handles      | `IDisposable` / `using` |
| `Μ`                   | runner-owned slab/pool provider with explicit frontier materialization and return/dispose law |
| `K` constraints       | interface or generic constraint |

### 2.3  C++

| Koto | C++ |
|------|-----|
| `Eff[τ]`              | closed operation tags plus explicit handler dispatch; a custom awaitable may realize the dispatch |
| `Cont[R, τ]`          | answer-typed continuation passing or coroutine state with explicit resumption |
| `Expr[τ]`             | tagged expression/frame state or an explicitly corresponding coroutine state machine |
| `! ? ⊕ &`             | typed channel templates |
| `Outcome[τ_e]`        | `std::variant`-based outcome with no implicit conversions |
| `Obs[P,E]`, `Π`       | payload plus explicit control variant and merge policy |
| Resource handles      | RAII, `unique_ptr`, scope guards |
| `Μ`                   | runner-owned slab/arena witness with explicit frontier materialization and RAII finalization |
| `K` constraints       | concepts / template constraints |

### 2.4  TypeScript

| Koto | TypeScript |
|------|------------|
| `Eff[τ]`              | discriminated operation union plus explicit handler object; `Promise<τ>` may carry scheduling only |
| `Cont[R, τ]`          | continuation callbacks or generator/coroutine state with explicit resumption |
| `Expr[τ]`             | discriminated expression/frame state machine with an explicit apply loop |
| `! ? ⊕ &`             | typed channel/session objects |
| `Outcome[τ_e]`        | discriminated union with no implicit success/failure coercion |
| `Obs[P,E]`, `Π`       | payload plus explicit control tag and merge policy |
| Resource handles      | branded handle values with explicit close/finalize discipline |
| `Μ`                   | runtime-owned observation buffer or pool object distinct from effect dispatch and resource handles |
| `K` constraints       | interface or generic constraints checked before runtime dispatch |

### 2.5  WASM

| Koto | WASM |
|------|------|
| `Eff[τ]`              | explicit operation tags routed through host imports or a handler table with a declared resumption protocol |
| `Cont[R, τ]`          | answer-indexed continuation tables or checked stack-switching with explicit resumption |
| `Expr[τ]`             | tagged expression/frame state in linear memory with an explicit apply loop |
| `! ? ⊕ &`             | message-passing through host channels |
| `Outcome[τ_e]`        | numeric tag plus payload in linear memory |
| `Obs[P,E]`, `Π`       | payload slot plus explicit control tag and host-visible merge policy |
| Resource handles      | host-managed handles indexed from linear memory |
| `Μ`                   | host-managed observation buffer distinct from effect imports and handles, explicitly tied to the step frontier |
| `K` constraints       | resolved before code generation; not visible at runtime |

A task, future, promise, coroutine, or host import alone does not establish an `Eff` or `Cont` mapping. Admission requires preserved operation identity, handled-or-residual coverage, answer/resumption behavior, and exhaustive `Ctrl[E]` classification. Likewise, an ordinary pure function is not an `Expr` realization unless it carries the declared first-order expression and frame state.

## 3  Mapping Procedure

1. Read the Koto model.
2. Pick the target artifact.
3. Apply the per-target conventions row by row.
4. Record reusable mapping guidance in `rules/`, `skills/`, `notes/`, or examples when it has framework value.
5. Note any approximation or loss of precision explicitly.

## 4  Forbidden

- mapping that silently widens `Ctrl[E]`, hides `Π`, or drops the payload/control split in `Obs[P,E]`,
- mapping that claims a repository-canon task produced a code target when it did not,
- mapping that hides a session step inside a synchronous call,
- mapping that drops an effect row entry,
- mapping that allocates unboundedly when the Koto model is bounded,
- mapping that introduces a target-specific construct without recording why it preserves the Koto invariants.

## 5  Cross-References

- [Vocabulary](../modeling/vocabulary.md)
- [Workflow](../../intake.md)
- two-world reasoning — [`../workflow/two-world.md`](../workflow/two-world.md)
- [Runtime package roles](../runtime/packages.md)
