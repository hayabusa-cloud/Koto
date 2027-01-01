# Koto References

Each record identifies a source and the particular claim it supports. For example, [request lifetimes](lifetimes.md) explains which completion ends a loan. [Release order](release-order.md) covers when the owner can reclaim the resource. The [Koto specification](../kernel.md) defines how those facts enter a judgment.

| Source record | Scope |
|---------------|-------|
| [Progress in refinement](refinement.md) | Finite and infinite traces, typed peer experiments, choreography extraction, and replacement of a participant |
| [Evaluation and control](evaluation.md) | Value/computation separation, machine states, and substructural delimited control |
| [Lexical resource ownership](ownership.md) | Residual scope, returned handles, existential exports, affine control and scoped storage |
| [Protocol specifications and operation refinements](protocols.md) | HTTP/2 flow control, WebSocket masking and fragments, QUIC integers, borrowed fields, streams and datagrams, and iox classification |
| [Lean validation](proofs.md) | Proof meaning, kernel and axiom acceptance, pinned tool behavior |
| [Request lifetimes](lifetimes.md) | Linux completion flags, urex context retirement and the identity of copied notices |
| [Release order](release-order.md) | Event order, transition independence, safe reclamation, progress frontiers and terminal evidence |
| [Causal observations](causality.md) | Consistent cuts, predicate detection, instance complexity and set-cover selection |
| [Local reports](reports.md) | Independent encodings, constrained inputs, delayed reports, optional participants, precedence, live transfer and signal placement |
| [Memory during a change](role-memory.md) | Future observations, delayed questions, deterministic tables and the scope of a local update |

When adding a record, keep the verified source identity and version, the supported claim, its assumptions and the Koto plane it concerns. Prefer primary papers, standards, official documentation and source artifacts. Index the record here and keep the design rationale in [notes](../notes/INDEX.md).
