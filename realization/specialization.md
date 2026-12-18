# Checked Source Specialization

The `F_branch` certificate connects the parsed source to its specialized decision tree. [Surface.lean](../Proof/Surface.lean) defines named expressions, immutable receive and local bindings, conditionals and source execution. Lean checks the Go specializer's proposed tree against this separate model before accepting the recovered control graph.

## Source Semantics

```text
expression ::= literal v | variable name | choose test yes no
program ::= pure expression | action a program | send expression program
          | receive type name program | define name expression program
          | branch expression program program
environment ::= finite list of named Unit/Bool values
```

The encoder preserves every parsed binding and conditional, including both syntactic arms. It encodes discarded receives, close and resource release using the existing action carrier. It does not read the specialized tree.

Expressions read the current environment. The Boolean operators have one interpretation. `!a` selects false or true, `a && b` selects `b` or false, and `a || b` selects true or `b`, each according to `a`. For `a == b`, a true `a` selects `b` and a false `a` selects `!b`. Inequality reverses the two arms. Both comparisons allow the [larger operand to become the condition](../compiler.md). All three arguments of `choose` must have type Bool. Evaluation visits only the selected arm. A local definition evaluates its right-hand side in the enclosing environment and binds the result in its continuation. A successful receive binds its returned value. `Returns` follows definitions and conditional branches to the result without a host call.

Noncommitting attempts preserve the environment and resource/session state. An enclosing local definition stays pending for retry. Selecting a preceding conditional can simplify source syntax. The reply retains its exact progress, control and value fields throughout the finite-run correspondence.

## Checked Connection

Before specialization, [SurfaceTyping.lean](../Proof/SurfaceTyping.lean) checks the named source against a context of binding types and reserved resource names. It checks **both syntactic arms**, even when the condition is constant. Arms must have identical result types and residual ownership/session state. Receive bindings must be fresh and cannot shadow declared resource names.

`specialize` evaluates immutable environments into a `Branch.Program`. Named Boolean receives expand both possible continuations; Unit receives extend the environment with Unit. A condition chooses its value's arm. Unbound expressions and Unit conditions cannot specialize.

```text
specialize(source,environment) = some tree
Represents(code,pc,tree)
MachineRun(code,⟨pc,state⟩,replies,last)
────────────────────────────────────────────────────
∃ rest,environment',tree'.
  Surface.Run(⟨source,environment,state⟩,replies,
              ⟨rest,environment',last.state⟩)
  ∧ Specializes(rest,environment',tree')
  ∧ Represents(code,last.position,tree')
```

| `Koto.Surface` theorem | Guarantee |
|------------------------|-----------|
| `check_iff` | Source admission exactly matches well-formed authority and declarative all-arm typing |
| `Typed.specializable` | A typed program has a finite specialization in any matching value environment |
| `Typed.specializes`, `checked_specializes` | Specialization preserves the admitted source result and residual contract |
| `specialize_iff` | Executable specialization exactly matches the structural specialization relation |
| `Step.noncommitting` | Noncommitting source attempts retain the environment, ownership and session |
| `specialize_define` | A local definition specializes to exactly the continuation tree at the extended valuation |
| `Specializes.source_step`, `Specializes.source_run` | Every specialized-tree step/finite run has a corresponding surface execution |
| `Specializes.source_return` | A specialized return has the same source return value |
| `machine_source_run`, `machine_source_return` | Graph executions reach related surface states and return exactly the surface value |

Each branching certificate checks source admission and specialization, then derives tree typing and applies the execution/return theorems to the recovered graph. Tests bypass the Go checker to submit an invalid unreachable source arm, or corrupt the tree while preserving its typing and graph. Lean rejects both.

## Scope and Trust

The Go specializer proposes a tree; its semantic correctness is checked for each accepted program. Source parsing, direct syntax encoding, the Go target recognizer/compiler and physical host correspondence remain trusted boundaries. The Go frontend supplies diagnostics; Lean independently checks all-arm static admission of the encoded source. Parsing and resource-name encoding remain correspondence obligations.

These theorems cover finite runs. [Coupled traces](execution.md) and [conditional polling bounds](progress.md) extend that model. They supply no physical-host refinement, unconditional progress result or physical cost theorem. The [construction budget](branching.md#go-realization) counts a lexically shared continuation once. Two environments that agree on the free value names specialize to the same closed program, including sent and returned values. The certificate expands a shared receive to its two equal source branches. It checks the suffix once when both edges name the same target address and checks both destinations when an existing layout uses separate addresses. The compiler performs this work before execution. [Exact specialization, graph matching and coverage](../Proof/SharedReceive.lean)

An unused scalar definition can itself be the only reader of a received bit. When erasing such definitions allows more replies to share a continuation, the compiler can retry a construction that exceeded its budget. Lean checks the original source first. In every environment of the admitted types, the erased expression has a value and the continuation is independent of that binding. The original and pruned programs therefore specialize to the same decision tree, including every send, receive, release and return. [Erasure theorem](../Proof/UnusedDefinitions.lean)

Suppose a receive and everything after it can specialize with an empty scalar environment. Extending that environment with earlier replies gives exactly the same program. Koto uses this law when different paths reach the same receive. It checks the names the remaining source reads and reuses the compiled suffix when the paths also agree on the assignment of physical resources. The sends on the way to that receive still carry their respective values. In Lean, `prepare_eq` proves agreement with `specialize` for every finite source and every scalar environment. [Proof](../Proof/ClosedContinuation.lean)

For direct Go compilation from source, `koto/F_branch/3` records admission in every arm and `koto/F_seq/1` covers finite sequencing. Compiling either as a [finite image](endpoint-ir.md#compile-trace-and-link) produces `koto/ir-go/1` and checks the supplied graph layout. Each format identifies its proof inputs by digest. Regenerate the evidence when those inputs change.
