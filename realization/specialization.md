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
| [`Step.specialize`, `Run.machine` and `return_iff`](../Proof/SurfaceExecution.lean) | Every source run reaches a matching graph position. For the same replies, both sides return exactly the same values and residual states. |

Each branching certificate checks source admission and specialization, then derives tree typing and applies the execution/return theorems to the recovered graph. Tests bypass the Go checker to submit an invalid unreachable source arm, or corrupt the tree while preserving its typing and graph. Lean rejects both.

## Named actions across worker changes

Two sends can receive identical replies even if one sends `true` and the other sends `false`. To distinguish them, [`Surface.inspect`](../Proof/SurfaceExecution.lean) evaluates just the definitions and conditions leading to the next action or return. A poll in `Surface.History` must match that action, including its operand. A blocked receive leaves the environment unchanged. A successful release also requires the owner's retirement check.

The [echo certificate](../examples/branching/echo.kir.proof.lean) exports three results.

| Theorem | Question it answers |
| --- | --- |
| `source_result_iff` | For these replies, do the source and the graph return the same value with the same resources and session state? |
| `source_cut` | How does the starting environment correspond to the installed cursor? |
| `source_exact` | For this event history and any checked replacement plan, can the source reach the requested owner snapshot exactly when the worker accepts and the owner reproduces that snapshot? |

The relation at a cut uses the current named computation, ledger and cursor. It allows the worker to share tails or combine identical receive arms. `Cut.forward` and `Cut.backward` reestablish the relation after any finite prefix. A refused change follows the plan's fallback without consuming a poll. The [echo walkthrough](../examples/branching/README.md#change-workers-during-a-retry) checks the result on a different layout.

Under the [freely responding host model](../Proof/EndpointBehavior.lean), `Surface.equivalent_iff` gives an exact comparison. Assume the first tree is typed, owned handles are distinct and none has retired. Two specialized source configurations at the same resource, session and ledger state agree on all histories, next actions, returns and resulting states exactly when the trees have equal normal forms. A host that restricts which replies or completions can occur may distinguish fewer programs.

## Recover a local context

Suppose two players vote differently and the next instruction is the same in both cases. Its address tells the worker what to do. To check the remaining source, you may still need the value of a name used in a later test.

The [branch trace proof](../examples/branching/README.md#inspect-the-remaining-source) reconstructs the named program at the next action or return. It follows the committed polls, binds a Boolean only at a successful receive, and evaluates intervening definitions and conditions. It then keeps the scalar bindings read by the remaining syntax, including both arms of each remaining branch.

The result is minimal for **rechecking that source by deleting bindings**. For example, `if saved { return true; } else { return true; }` still needs a Boolean named `saved`. Compiled code can return the constant directly. The [source typing proof](../Proof/SurfaceContext.lean) explains why the two tasks need different information.

In the certificate, `source_checkpoint` supplies three ways to use the result.

| Field | Guarantee |
| --- | --- |
| `toLocal.minimal` | A filter preserves the source check exactly when it keeps every remaining key. |
| `append` | Starting with this checkpoint and following another segment recovers the same syntax and values as replaying both segments together. |
| `cut` | The checkpoint agrees with the installed row and the owner's ledger. Use `Cut.restart` after the next checked worker change. |

The [recovery procedure](../Proof/SurfaceRecovery.lean) assumes an accepted prefix. It gets ownership and session state from replay. The original owner must still check every identity, retain its issued set and settle outstanding loans. The generated worker stores no source environment.

## Check a source edit

Use [`koto trace -edit`](../tooling.md#check-a-continuation) to check whether a new body can reuse the current instruction. The trace determines the starting state. The proposed body supplies the remaining actions and the return.

In the saved proof, `acceptsEdit` checks a proposed continuation in the checkpoint's scope. Every arm must type-check with the original result type, final resources and session. The check then specializes the edit at the saved values and compares its normal form with the current one. An accepted edit may drop more bindings. It cannot refer to a binding already forgotten.

When the source discards a received Boolean, the check normalizes its shared continuation once. `editNormal_eq` proves that this gives the same result as expanding both branches. Receives whose values are used may still require separate checks for each answer.

For example, replace `if saved { return true; } else { return true; }` with `return saved;`. The two votes reach the same instruction. The edit passes for a saved vote of `true` and fails for `false`. Replacing the test with `return true;` passes for both and removes the last use of `saved`.

The [edit theorems](../Proof/SurfaceEdit.lean) distinguish three questions.

| Theorem | What the check tells you |
| --- | --- |
| `Cut.edit_iff` | An edit checks in the original scope and its compacted source fits the same instruction and owner exactly when the test accepts it. |
| `Checked.edit_iff` | With a freely responding host and no retired handle still owned, acceptance means precisely that the edit checks and preserves every future observation. |
| `Cut.same_edits_iff` | Compare two checkpoints at one instruction with the same static context, resources, session and result. If at least one well-typed edit can change behavior at the first checkpoint, the two agree on every edit decision exactly when all scalar lookups agree. |

The last result explains why the worker can forget a vote that the editor still needs. A differing Boolean can select between an edit that changes behavior at the first checkpoint and the unchanged continuation at the second. This distinguishes the checkpoints with one well-typed edit. The check runs in Lean, outside the worker's polling loop.

### Explain a changed behavior

When the contract agrees but behavior differs, the [search](../Proof/EditWitness.lean) follows common actions until the next offers or returns differ. At a Boolean receive it compares the two possible replies and prefers `false` on ties. At a common release it first accounts for each live request borrowing that resource. A single terminal completion can clear loans on several buffers.

Count each poll and each host event once. Suppose the `false` branch exposes a difference after two polls but must first settle two loans on distinct requests. The `true` branch exposes a difference after three polls without settling either. The shorter history uses `true`. Its cost is three events.

The lower bound covers histories that settle requests early. Count the original keys that the search still carries and the other history has already settled. Each extra terminal can increase this count by at most one. Reaching a common release requires every key blocking it to be gone. This pays for the terminals that the search inserts there. Retries, cancellations and new admissions cannot yield a shorter test.

[`Surface.diagnose_spec`](../Proof/SurfaceProposal.lean) proves that both named continuations reach the reported observations with the same resource state and ledger, and that every shorter history gives identical observations. The result assumes freely responding hosts, distinct live keys and no retired resource among the owned handles. A particular host may rule out the reported history. The check grants no permission to release, replace a worker or alter the running protocol.

## Scope and Trust

The Go specializer proposes a tree; its semantic correctness is checked for each accepted program. Source parsing, direct syntax encoding, the Go target recognizer/compiler and physical host correspondence remain trusted boundaries. The Go frontend supplies diagnostics; Lean independently checks all-arm static admission of the encoded source. Parsing and resource-name encoding remain correspondence obligations.

These theorems cover finite runs. [Coupled traces](execution.md) and [conditional polling bounds](progress.md) extend that model. They supply no physical-host refinement, unconditional progress result or physical cost theorem. The [construction budget](branching.md#go-realization) counts a lexically shared continuation once. Two environments that agree on the free value names specialize to the same closed program, including sent and returned values. The certificate expands a shared receive to its two equal source branches. It checks the suffix once when both edges name the same target address and checks both destinations when an existing layout uses separate addresses. The compiler performs this work before execution. [Exact specialization, graph matching and coverage](../Proof/SharedReceive.lean)

An unused scalar definition can itself be the only reader of a received bit. Koto checks the original source and removes unused definitions before building the tree. This lets both replies share a continuation even when the bit passes through several unused definitions. In every environment of the admitted types, the erased expression has a value and the continuation is independent of that binding. Lean proves that the original and pruned programs specialize to the same decision tree, including every send, receive, release and return. [Erasure theorem](../Proof/UnusedDefinitions.lean)

When two paths reach the same receive, which earlier answers still matter? Koto works backward from the remaining actions, conditions and return value. It shares a compiled suffix across paths that agree on the scalar names still in use and on the assignment of physical resources. The sends leading to the receive retain their own values. This works even when a [saved vote](branching.md#go-realization) must survive many rounds.

At a fixed point in a typed program each name has a fixed type. A Unit value has only one possibility and a Boolean needs one bit. [`key_exact`](../Proof/ClosedContinuation.lean) proves that equality of the key is equivalent to agreement on all free scalar names, given their types and a complete enumeration of those names. `key_specializes` proves that this agreement suffices for identical specialization. `prepare_eq` relates the Lean evaluator to ordinary specialization for every finite source and environment. The graph certificate checks the compiler's result independently of its cache.

For direct Go compilation from source, `koto/F_branch/3` records admission in every arm and `koto/F_seq/1` covers finite sequencing. Compiling either as a [finite image](endpoint-ir.md#compile-trace-and-link) produces `koto/ir-go/1` and checks the supplied graph layout. Each format identifies its proof inputs by digest. Regenerate the evidence when those inputs change.
