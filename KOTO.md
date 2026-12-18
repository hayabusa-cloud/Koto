# Koto — Systems Contracts and Realizations

Koto describes a protocol one participant at a time. A local program says what the participant can observe, which messages it exchanges and which resources it owns. Linking the programs lets you check what the participants can do together.

Consider a [penalty kick](examples/penalty-kick/README.md). The striker sends a direction and waits for a verdict. The keeper follows the same protocol. Only the referee needs the scoring rule. You can check the referee before either player exists, then link the three and inspect both replies.

The [systems architecture](architecture.md) separates three questions. What does each participant promise? How does a host carry out that promise? What must survive a change of implementation while a message is in flight? The [realization interface](realization/contract.md) states the corresponding obligations for behavior, resources, timing and cost. General preservation across all implementations remains an open proof obligation.

## From one kick to a match

In a [series of kicks](realization/roles.md), each player remembers one bit of state, the side chosen for the next kick. The keeper changes sides after a goal. The striker changes sides after a save. Run these commands from the repository root with [Koto and Lean installed](README.md#installation).

```sh
koto check -timeout 30m -json examples/penalty-kick/series/keeper.koto
koto link -repeat examples/penalty-kick/series/series.json
```

The first report describes the keeper alone. Its two reachable entries (`reachable_entries`) correspond to left and right. Each turn contains two wire actions (`wire_actions_per_turn`), a send and a receive.

The second report describes the match. Its `prefix` is empty and its `period` contains four kicks. All three programs return to their starting instructions after the fourth kick.

That cycle follows from the players’ choices and the referee’s replies. The host still has to deliver the messages. A host that replaces the keeper mid-kick must also preserve the pending action and the decisions the keeper owes on future turns. [Live replacement](realization/roles.md#changing-implementations-during-play)

## Kernel

```text
J_K = Γ | Θ ⊢ e @ r : T | Δ ▷ Θ' ; χ ; Σ ; Μ ; Φ ; Π

Obs[P,E] = P × Ctrl[E]
Ctrl[E] = {ok, wouldBlock, errMore} ∪ {fail(e) | e ∈ E}
```

Read the [kernel judgment](kernel.md) at role `r`. The term `e` has type `T` and visible operations `Δ`. It starts with owned resources `Θ` and leaves `Θ'`. The [notation ledger](notation.md) defines each symbol. The compact `Σ` stands for the checked session transformer `Σ₀⇒Σ₁`, or an identity transformer where the rule permits it.

| Plane | Meaning |
|-------|---------|
| `Γ` | Unrestricted value assumptions |
| `Δ` | Visible operations and handler coverage |
| `Θ` | Linear owned authority |
| `χ` | Ambient requirements and observations |
| `Σ` | Role-local session frontier |
| `Μ` | Runner realization evidence |
| `Φ` | Temporal and proof obligations |
| `Obs` | Payload and endpoint control |
| `Π` | Explicit control policy |

These planes remain distinct. For example, closing a session changes `Σ`. A buffer in `Θ` can still be owed to the caller after that close. Translating between planes requires a named rule and its premises. [Follow a buffer through an exchange](intake.md#follow-a-buffer-through-an-exchange)

## Scope

The calculus combines typed values, computation polarity, algebraic operations and handlers, linear resources, role-local sessions, and explicit nonblocking outcomes. Target mappings must preserve the declared source contracts.

The [property sheet](metatheory/properties.md) states the obligations for soundness, completeness, conservativity, consistency and correspondence. Completeness is limited to the declared finite fragment. The [proof correspondence](correspondence.md) identifies the claims checked by Lean and the assumptions each one needs.

## Proofs and Realizations

The [compiler](compiler.md) checks finite sequencing and [received-value branching](realization/branching.md). Both fragments have proofs for composition, resource framing, execution correspondence and conditional polling bounds.

[Finite protocols](realization/ports.md) keep the order of calls fixed while the data can vary. A player who sees only one part of a game may need a move that works in several possible situations. With [`choose`](realization/ports.md#choose-from-one-observation), the author lists the legal moves in each case. Koto derives one answer for each observation or identifies the cases that rule out every answer.

Go is Koto’s default server target. The native `code.hybscloud.com` stack supplies asynchronous I/O through `urex`. Choose how the endpoint interacts with its host.

| How the host runs the endpoint | Command | Example |
| --- | --- | --- |
| Koto runs one linked role on `urex` as a Go command or an importable package. | `koto link -protocol -role name -transport provider` | [A table and two players](examples/framed/README.md#generate-the-table-and-both-players) · [Worker replacement](realization/ports.md#run-a-role-inside-a-go-service) |
| A host supplies transport and reports the peer for each completion. | `koto link -protocol -role name` | [Linked clients on five targets](realization/ports.md#portable-linked-endpoints) |
| A Go host supplies concrete methods for the endpoint to call directly. | `koto compile` | [Framed sender on the `code.hybscloud.com/urex` runtime](examples/framed/README.md) |
| A host asks for the next action and supplies its outcome. | `koto target` | [Go, C#, C++17, TypeScript and WebAssembly](realization/endpoint-ir.md#project-to-a-host-driven-target) |

Each command produces a Lean certificate. The [compiler contract](compiler.md#evidence-and-trust-boundary) and the [native role proof](correspondence.md#finite-protocols) explain the scope of these checks.

[Recurring roles](realization/roles.md) carry state across a repeated session. Each turn restores the next entry's invariant or closes and releases its resources. A finite graph can consequently support an unbounded sequence of interactions. The [Beacon referee](examples/beacon/README.md) remembers a winner through retries until the round expires.

[Checked specialization](realization/specialization.md) resolves local values and Boolean decisions into a finite tree. It checks every source arm and preserves the exact return value for each input. The branching model embeds sequencing while preserving admission, composition, polling depth and coupled execution. Applying these results to a running program requires the parser, encoder, Go implementation and host to satisfy their correspondence assumptions.

The [coupled execution model](realization/execution.md) connects source actions to request lifetimes. An endpoint can return while a request is still live. For finite endpoints, `koto trace` checks the reported events with Lean and identifies which obligations remain. The [proof requirements](rules/workflow/proofs.md) define toolchain pinning and acceptance. Each runtime mapping needs its own correctness and performance evidence.

Use the [repository index](INDEX.md) to navigate the specification and [Using Koto](intake.md) to apply it.
