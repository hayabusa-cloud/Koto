# Received Values and Finite Branching

`F_branch` extends the executable language with immutable received values and terminal conditionals and typed arguments for a shared continuation. [Branch.lean](../Proof/Branch.lean) defines its finite semantics and checks the control graph recovered from emitted Go. The [example](../examples/branching/README.md) echoes a received Boolean and returns it after closing the session and releasing its resource.

## Source Contract

```text
recv Bool as reply;
if reply {
  send reply;
  return true;
} else {
  send reply;
  return false;
}
```

This body requires initial session `?Bool.!Bool.end`. Both branches leave `end` owned and return a Boolean. An omitted `as` still discards the received value. `Unit` may also be bound, sent and returned. A condition requires `Bool`.

A resource-valued `let held = payload;` moves a declared handle to a fresh local name. Its continuation uses `held`. Each arm must consume the local or move it onward and consume its successor before returning. A successful `release held;` calls the host operation bound to `release.payload`. A pending poll keeps the original physical ownership. [Runnable example](../examples/execution/README.md#moving-an-owned-buffer)

A handle declared as `resource fd session;` can move with `let held = session;`. The names `true` and `false` always denote Booleans in value expressions. To move a handle with either name, pass it to a [typed ownership parameter](#passing-arguments-to-a-common-continuation).

Received values become available when the receive commits. A pure `let` defines a fresh immutable value from literals and earlier bindings. Each name stays within its branch and must be distinct from visible bindings and resources. Use a Boolean expression when both arms would perform the same actions with different data. A terminal `if`/`else` can select different sequences of actions.

```text
recv Bool as left;
recv Bool as right;
let ready = left && right;
send ready;
return ready;
```

This body consumes two Boolean receives and one Boolean send. Its local definition adds zero graph instructions and zero host polls.

The frontend and Lean source checker check both arms, including an arm with a constant condition. Their return types, remaining owned resources and local session frontiers must agree. This is local computation over received data; it does not add a wire-level session-choice or distributed knowledge-of-choice theorem.

## Control a saved computation

In a [trap room](../examples/branching/trap.koto), the player chooses a door. The room then reveals which door was trapped. The room rule reports a hit. The player needs the opposite answer, whether they escaped.

```text
session ?Bool.?Bool.!Bool.end;
recv Bool as pickedLeft;
let escaped = reset {
  let door = shift play {
    let hit = resume play(pickedLeft);
    send !hit;
    return !hit;
  };
  recv Bool as trappedLeft;
  return door == trappedLeft;
};
close;
return escaped;
```

At `shift play`, the saved computation starts with the second receive and ends at the closing brace of `reset`. Calling `resume play(pickedLeft)` supplies the value of `door`. Once the second receive commits, the comparison returns to the clause as `hit`. The clause sends the verdict and returns it to the caller as `escaped`. The caller closes the session.

If the send has to wait, the next poll offers the same verdict. The compiled graph has the same actions and returns as two receives followed by a send of `pickedLeft != trappedLeft`, a close and a return of that same Boolean. No runtime operation saves a stack. [Check the graph on five targets](../validation.md#native-targets).

```sh
koto check examples/branching/trap.koto
koto link examples/branching/trap.json
koto link -fifo examples/branching/trap.json
koto compile -o trap.go examples/branching/trap.koto
```

The [lineup](../examples/branching/trap.json) gives the judge two sources of Boolean messages. The [player](../examples/branching/player.koto) picks the left door (`true`). The [room](../examples/branching/room.koto) traps the right door (`false`). Both the judge and the player return `true`. The FIFO run needs one slot per directed channel. Change the room to `send true;` and both return `false`. The judge stays the same.

Try replacing the clause with `return false;`. Koto rejects the change because the saved code still owes a receive. A purely local decision can end early. For example, a player who withdraws can skip a vote calculation while the enclosing endpoint still sends one answer.

```text
session ?Bool.!Bool.end;
recv Bool as withdrawn;
let accepted = reset {
  let vote = shift decide {
    if withdrawn { return false; }
    return resume decide(true);
  };
  return vote;
};
send accepted;
close;
return accepted;
```

The type of the argument to `resume` is the type of the binding at `shift`. The answer from `resume`, the clause result and the result of `reset` must agree. Either type may be `Bool` or `Unit`. A continuation name can appear only in a direct resumption in its own clause. A nested reset starts a fresh scope. When it returns, the outer clause retains exactly the permission it held on entry.

The frontend expands each resumption into ordinary bindings and branches within the finite elaboration budget. A clause can perform session actions before or after resuming. The endpoint checker verifies the resulting order. A reset leaves outer resources in place, so move or release them in the surrounding code. See the [proof correspondence](../correspondence.md#delimited-endpoints).

## Passing arguments to a common continuation

A vote can determine both the value sent to a peer and which outstanding buffer can retire first. Both paths can use the same authored body.

```text
let (bit: Bool, first: buffer, second: buffer) = if vote {
  (true, left, right)
} else {
  (false, right, left)
};
send bit;
release first;
release second;
close;
return bit;
```

Each tuple reads its arguments in the scope before the binding. All parameter names are fresh. Scalars have their declared types. Each owned argument moves one live handle of its declared kind. Supplying the same handle twice fails even on an untaken edge. Nested bindings can pass ownership onward. Both paths must discharge their local owners and reach the same result type and residual session and ownership obligations. The proof companion carries both argument vectors and one copy of the authored body. If both edges move the same owners into the same parameters, the compiler binds those owners once. A Boolean parameter selects its incoming value, and a Unit parameter takes its unique value `()`. When the edges move the same distinct owners into different slots, the compiler checks the body under one assignment and carries the other as a permutation. Each emitted release names the physical handle selected by the committed votes. A swap or a cycle adds zero instructions to perform the moves. Edges that consume different sets of names undergo separate lexical checks. [Join semantics](../Proof/JoinSoundness.lean) · [Physical assignments](../Proof/OwnerRenaming.lean) · [Complete source](../examples/joins/vote.koto)

For example, `let (bit: Bool, held: buffer) = if vote { (!last, payload) } else { (last, payload) };` passes the same buffer on either edge. Chaining 21 such bindings after one Boolean receive produces a nine-row image when the initial bit is false and the endpoint sends and returns the final bit. With 40 bindings the final bit is always false. The five-row image still polls the receive and releases the buffer. [Source and image regression](../internal/lang/join_test.go)

The compact image has 11 rows. With a true vote it offers a send of true and releases slots 0 then 1. A false vote sends false and reverses the releases. The hand-written conditional gives the same rows. An address can serve two instantiations of a fixed instruction shape exactly when every sent or returned value and every release operand used at that shape agrees. [Graph correspondence](../Proof/JoinArguments.lean) · [Frontend tests](../internal/lang/join_test.go)

From the product root, the following commands check the image, infer the two peers and replay a loan across the false branch. In the trace only the left buffer is borrowed. The right release succeeds after a nonterminal completion. The left release follows the terminal completion for that request.

```sh
GOWORK=off go run ./cmd/koto ir -o /tmp/vote.kir examples/joins/vote.koto
GOWORK=off go run ./cmd/koto link examples/joins/network.json
GOWORK=off go run ./cmd/koto trace -events examples/joins/trace.json /tmp/vote.kir
```

### When the release order matters

Compare [the vote](../examples/joins/vote.koto) with [a shorter echo](../examples/joins/echo.koto). The echo sends the received bit directly and always releases `left` first. The player gets the same answer either way. Replay the same recording against the echo.

```sh
GOWORK=off go run ./cmd/koto ir -o /tmp/echo.kir examples/joins/echo.koto
GOWORK=off go run ./cmd/koto trace -events examples/joins/trace.json /tmp/echo.kir
```

Expect the last command to reject **event 8**. The recording reports a successful release while request 9 still borrows `left`. The original endpoint can release `right` at that point. The echo must wait for `left`.

The [Lean example](../examples/joins/ReleaseOrder.lean) reads both source files, checks that they have the same input resources and result type, and derives a [shorter test](finite-contract.md#how-much-must-the-owner-reveal) from the programs alone. It needs just the successful receive, send and first release. Run it from the repository root.

```sh
lake build Proof.OwnerTests Proof.FiniteText
lake env lean -DwarningAsError=true examples/joins/ReleaseOrder.lean
```

## Semantic Model

The frontend specializes immutable values into this finite source model:

```text
p ::= pure v | seq a p | receive p_true p_false

Action.Valid(recv Bool,s,mid)
Typed(p_true,mid,out)   Typed(p_false,mid,out)
────────────────────────────────────────────
Typed(receive p_true p_false,s,out)
```

Sequencing and branching share `Action`, `State`, `Value` and `Result`. The result `out` records the return type, remaining resources and session frontier. A `Reply` pairs a progress and control observation with a Boolean. Only a successful Boolean receive reads that value. A noncommitting poll leaves the source state unchanged. The host must still retain any physical progress.

Branching uses the same value, authority, session and observation planes and the same control outcomes as sequencing. `embed` translates each sequencing term into the branching model. `check_embed` proves that both checkers give the same result. The [conservativity proofs](../Proof/Conservativity.lean) extend this agreement to composition and coupled execution.

The [surface model](specialization.md) checks named bindings and both arms of a conditional before specialization. It relates the resulting tree to finite source executions. Parsing and soundness for the full calculus remain separate proof obligations.

## Control Graph and Proofs

The selected graph contains return instructions, concrete actions with a next address, and Boolean receives with two addresses. `Represents code pc p` relates its actual instructions and edges to the finite source tree. `matchCode` checks that relation by recursion on the source, including both possible receive values. A bad edge cannot be justified by checking only the path taken in one test.

| `Koto.Branch` theorem | Guarantee |
|-----------------------|-----------|
| `check_iff` | Executable checking exactly matches well-formed initial authority and declarative typing |
| `check_embed` | Embedding preserves the sequencing checker’s result |
| `embed_injective`, `embed_then`, `depth_embed` | Embedding preserves distinct programs, sequential composition and exact action depth |
| `Step.preserves`, `Step.noncommitting` | Source steps preserve typing and ownership validity; noncommitting steps retain the configuration |
| `matchCode_iff` | Graph checking exactly matches the structural representation relation |
| `MachineStep.source_step`, `MachineRun.source_run` | Every admitted machine step/run has a source execution with the same replies |
| `MachineRun.return_run` | A returned graph value is the exact value returned by that source execution |
| `checked_machine_preserves`, `checked_return` | Checked runs preserve the residual contract; returning has the required type and exact final authority/session state |
| `checked_then`, `checked_frame` | Finite composition and resource framing preserve typing under their exact residual and well-formedness premises |
| `Run.machine_run` | Each finite source run has a graph run with the same replies |
| `machineAdvance_iff`, `machineExecute_iff` | Executable graph replay matches the declarative model, including its final position |
| `Run.poll_potential`, `Run.poll_completion` | A bounded-response premise gives a decreasing potential and conditional completion bound |

The module includes checked rejection cases for reversed receive edges and unequal branch residuals, and a proof that both received Booleans select the corresponding source value. All accepted declarations enter the product's whole-library axiom audit.

Each [finite branch certificate](../examples/branching/echo.kir.proof.lean) numbers resources in declaration order, starting at zero. `Koto.BranchCertificate.schema` proves that each number identifies the declared kind of resource. A release keeps that number even when earlier slots have retired.

`Koto.BranchCertificate.schedule_exact` connects the checked source, its specialization and the emitted table. Use the certificate’s `slots` and `schema` with a codec that recovers the Boolean reply to compare the interpreter with the installed worker and its I/O owner. The [comparison](../correspondence.md#changing-workers-between-source-steps) covers retries, pending loans and subsequent checked replacements. It counts one abstract instruction read per poll, including retries, and none for owner events.

In namespace `Koto.BranchExecution`, `advance_embed` and `execute_embed` prove that embedded sequencing reports produce exactly the same optional result:

```text
executeBranch(L, embedState(s), events.map(embedEvent))
  = (executeSequence(L, s, events)).map(embedState)
```

This equality preserves rejection as well as successful residuals, including the complete lifetime ledger. `step_embed_iff` and `run_embed_iff` connect the declarative relations; `run_embed_origin` shows that no such report acquires a genuinely branching residual. Event projections preserve observations and lifetime events. The extra Boolean reply field is unused on embedded actions. These are model conservativity results, not physical host-refinement proofs.

## Go Realization

Koto checks both arms and every local definition, then works backward from actions, branch conditions and the return value. If a received bit contributes only to unused definitions, both replies share one continuation. The receive still consumes one committed host action. [Sharing proof](../Proof/SharedReceive.lean) · [Typed erasure](../Proof/UnusedDefinitions.lean)

For example, a referee receives 16 practice votes, computes a preview of each, then closes and returns Unit. The graph needs 18 instructions. If the referee returns the last preview, only the final vote selects the result. Keeping many votes for later sends can still exhaust the construction budget. Specialization allows up to 4,096 distinct residual nodes, 4,096 relevant Boolean forks and 4,096 nodes on one path. The frontend also bounds its expansion of unshared lexical branches.

A referee can also forward each vote as it arrives. In each round, `recv Bool as vote; send vote;` needs one receive and two possible sends. Once the send commits, the next round begins at the same address for either vote. Sixteen rounds with fresh names, followed by `close; return ();`, fit in 50 instructions. If an earlier vote determines a later send or which buffer to release, the compiler keeps those possibilities distinct for as long as they matter. [Executable examples](../internal/lang/branch_test.go) · [Specialization law](specialization.md#checked-connection)

Now [save the first vote](../internal/lang/control_test.go) in a continuation, forward 40 more votes and return the first one. Each later send can still rejoin the next round. Only the first vote matters at the end, so the graph has one initial receive and two copies of the relay. That gives `1 + 2 × (3 × 40 + 2) = 245` instructions. The [image proof](endpoint-ir.md#instruction-count) checks whether a smaller table could give the same answers.

The generated machine stores one `uint32` program counter. Values that remain relevant across polls are represented by the selected control path; host calls receive concrete values. Each poll attempts at most one host action. A final successful action returns its branch result immediately. Later polls return that same result without another host call. No runtime syntax tree, closure, interface dispatch or Koto dependency is introduced.

The Go recognizer recovers actual method calls, payloads, graph edges and return values, and checks the control skeleton. A fresh Lean certificate checks all-arm source admission, source-to-tree specialization, recovered graph, source-run correspondence, residual preservation and returned values. Parsing, direct surface encoding, Go recognition/compilation and host behavior retain explicit trust premises. The Go specializer's proposed tree is checked.

Both generated and independent direct example executions are tested for matching observations and zero allocations. This is a scoped example check, not a general physical cost-preservation theorem. Static code growth, cache behavior, runtime throughput and concrete I/O still require evaluation.

## Tool Coverage

`fmt` parses branching source. `check`, `compile` and `trace` also accept a saved finite graph. `check -json` reports `koto/check/2` with `fragment: F_branch`, `graph_nodes` and `result_type`. The result can depend on the replies. `compile` records `koto/F_branch/3` for branching source and `koto/ir-go/1` for a finite image. [Report formats](../tooling.md#machine-readable-results)

`trace` checks [received values and resource loans](execution.md#branching-traces) together and reports `koto/execution/2`. The proof library supplies finite composition, framing and conditional polling bounds for the extension. General concurrent composition and live transitions remain open. Physical capture, terminal failures, scheduling and deadlines remain host obligations.
